-- Prove2me | solution 1 for DenserPlanarSC.Faithfulness.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:43:01.891496+00:00
-- url     : https://prove2.me/submissions/1afbf842-a497-4e16-9fbf-f7c4adad6293

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM
import Definitions.hex_5f.hex_21.Def_DenserPlanarSC_Faithfulness_CtrlProgram
import Definitions.hex_c3.hex_f3.Def_DenserPlanarSC_Faithfulness_CtrlRun
import Definitions.hex_14.hex_d0.Def_DenserPlanarSC_Faithfulness_TimingModel

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

noncomputable section

open scoped BigOperators

open DenserPlanarSC.Faithfulness
open DenserPlanarSC

namespace W3T3

variable {w : ℕ}

abbrev E (p : ℕ) := Nat.bit false p
abbrev O (p : ℕ) := Nat.bit true p

lemma bitInj {a b : Bool} {p q : ℕ} :
    Nat.bit a p = Nat.bit b q ↔ a = b ∧ p = q := by
  cases a <;> cases b <;> simp <;> omega

lemma band (a b : Bool) (p q : ℕ) :
    Nat.bit a p &&& Nat.bit b q = Nat.bit (a && b) (p &&& q) :=
  Nat.bitwise_bit (f := Bool.and) rfl a p b q

def sel (d x : ℕ) : Bool := decide (bitSubset d x)
lemma selBit (a b : Bool) (d x : ℕ) :
    sel (Nat.bit a d) (Nat.bit b x) = ((!a || b) && sel d x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sel,Bool.and_eq_true,decide_eq_true_eq]
  simp only [bitSubset,band,bitInj]
  cases a <;> cases b <;> simp

@[simp] lemma selZero (x : ℕ) : sel 0 x = true := by simp [sel,bitSubset]
lemma parO (p : ℕ) : par (O p) = E p := by
  unfold par
  rw [show O p - 1 = E p by simp [E,O], band,Nat.and_self]
  rfl
lemma parE (p : ℕ) : par (E p) = E (par p) := by
  by_cases hp : p = 0
  · subst p; rfl
  unfold par
  rw [show E p - 1 = O (p-1) by simp [E,O]; omega, band]
  rfl
lemma pbO (p : ℕ) : pbit (O p) = 1 := by
  rw [pbit,parO]; simp [O,E]
lemma pbE (p : ℕ) : pbit (E p) = E (pbit p) := by
  rw [pbit,parE]; simp [pbit,E,Nat.mul_sub]
lemma idxE {p : ℕ} (hp : p ≠ 0) : bIdx (E p) = bIdx p + 1 := by
  have h : pbit p ≠ 0 := Nat.sub_ne_zero_of_lt (par_lt hp)
  rw [bIdx,pbE,show E (pbit p) = pbit p * 2 by simp [E,mul_comm]]
  exact Nat.log_mul_base (by decide) h
lemma eneq {p : ℕ} : E p ≠ 0 ↔ p ≠ 0 := by simp [E]
lemma oneq (p : ℕ) : O p ≠ 0 := by simp [O]
lemma subO (p d : ℕ) : InSub (O p) d ↔ d = O p := by
  simp only [InSub,pbO,Nat.mod_one,Nat.sub_zero]

lemma subE (p d : ℕ) (a : Bool) :
    InSub (E p) (Nat.bit a d) ↔ InSub p d := by
  unfold InSub
  rw [pbE]
  by_cases h : pbit p = 0
  · rw [h]; cases a <;> simp [E,eq_comm]
  have lt := Nat.mod_lt d (Nat.pos_of_ne_zero h)
  have hm : (2*d+1) % (2*pbit p) = 2*(d%pbit p)+1 := by
    rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (show 1 < 2*pbit p by omega),
      Nat.mod_eq_of_lt (by omega)]
  cases a <;> simp only [E,Nat.bit_false,Nat.bit_true,Nat.mul_mod_mul_left,hm] <;> omega

lemma xorE (a : Bool) (d p : ℕ) :
    Nat.bit a d ^^^ E p = Nat.bit a (d ^^^ p) := by
  rw [Nat.xor_bit]; cases a <;> rfl
lemma xorOne (p : ℕ) : O p ^^^ 1 = E p := by
  change O p ^^^ O 0 = _
  rw [Nat.xor_bit,Nat.xor_zero]; rfl
lemma xorPar (p : ℕ) : O p ^^^ E p = 1 := by
  rw [xorE,Nat.xor_self]; rfl
lemma below (p d : ℕ) (hp : par p ≠ 0) (hd : InSub p d) :
    d ^^^ pbit p < p ∧ d ^^^ par p < p ∧ d ^^^ p < p := by
  induction p using Nat.binaryRec generalizing d with
  | zero => exact (hp rfl).elim
  | bit b p ih =>
    cases b with
    | true =>
      change par (O p) ≠ 0 at hp
      rw [parO,eneq] at hp
      obtain rfl := (subO p d).mp hd
      rw [parO,pbO,xorOne,xorPar,Nat.xor_self]
      simp [E]; omega
    | false =>
      rw [parE,eneq] at hp
      cases d using Nat.bitCasesOn with
      | bit a d =>
        obtain ⟨h1,h2,h3⟩ := ih d hp ((subE p d a).mp hd)
        rw [parE,pbE,xorE,xorE,xorE]
        cases a <;> simp only [Nat.bit_false,Nat.bit_true] <;> omega

lemma timely {n p d t : ℕ} {a b : Bool} (h : par p ≠ 0)
    (hd : d ∈ subNodes n p) (ht : t ∈ c7Targets p d a b) : t < p := by
  obtain ⟨h1,h2,h3⟩ := below p d h (Finset.mem_filter.mp hd).2
  cases a <;> cases b <;> simp [c7Targets] at ht <;> grind

lemma root (m : ℕ → Bool × Bool) (x : ℕ) : ctrlErr m x 0 = true := by rw [ctrlErr]; simp
lemma evenControl (m : ℕ → Bool × Bool) (b : Bool) (x d : ℕ) :
    ctrlErr m (Nat.bit b x) (E d) = ctrlErr (fun i => m (E i)) x d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      change ctrlErr m _ 0 = ctrlErr _ _ 0
      rw [root,root]
    conv_lhs => rw [ctrlErr]
    conv_rhs => rw [ctrlErr]
    simp only [dif_neg (eneq.mpr hd),dif_neg hd,parE,idxE hd,Nat.testBit_bit_succ]
    by_cases h : par d = 0
    · simp [h,E]
    rw [if_neg (eneq.mpr h),if_neg h,ih _ (par_lt hd)]

lemma oddControl (m : ℕ → Bool × Bool) (b : Bool) (x d : ℕ)
    (h : m (O d) = (false,false)) :
    ctrlErr m (Nat.bit b x) (O d) =
      (b && ctrlErr (fun i => m (E i)) x d) := by
  rw [ctrlErr,dif_neg (oneq d),parO,bIdx,pbO,Nat.log_one_right,Nat.testBit_bit_zero]
  by_cases hd : d = 0
  · subst d
    simp [E,root]
  rw [if_neg (eneq.mpr hd),h,evenControl]
  simp

lemma ideal (d x : ℕ) : ctrlErr noErrors x d = sel d x := by
  induction d using Nat.binaryRec generalizing x with
  | zero => rw [root,selZero]
  | bit a d ih =>
    cases x using Nat.bitCasesOn with
    | bit b x =>
      rw [selBit]
      cases a
      · rw [evenControl]; exact ih x
      · rw [oddControl _ _ _ _ rfl]; exact congrArg (fun z => b && z) (ih x)

def extra (p d x : ℕ) (a b : Bool) :=
  (a && sel (d ^^^ pbit p) x) ^^ (b && sel (d ^^^ par p) x) ^^
    (a && b && sel (d ^^^ p) x)

lemma descend (p d x : ℕ) (a b i j : Bool) :
    ctrlErr (singleError (E p) a b) (Nat.bit j x) (Nat.bit i d) =
      ((!i || j) && ctrlErr (singleError p a b) x d) := by
  have h : (fun t => singleError (E p) a b (E t)) = singleError p a b := by
    funext t; simp only [singleError,E,bitInj,true_and]
  cases i
  · rw [evenControl,h]; rfl
  · rw [oddControl _ _ _ _ (by simp only [singleError,O,E,bitInj]; simp),h]; rfl

lemma err (p d x : ℕ) (a b : Bool) (hp : par p ≠ 0) :
    ctrlErr (singleError p a b) x d =
      (sel d x ^^ (if InSub p d then extra p d x a b else false)) := by
  induction p using Nat.binaryRec generalizing d x with
  | zero => exact (hp rfl).elim
  | bit c p ih =>
    cases x using Nat.bitCasesOn with
    | bit j x =>
      cases c with
      | false =>
        rw [parE,eneq] at hp
        cases d using Nat.bitCasesOn with
        | bit i d =>
          rw [descend,ih d x hp,selBit,if_congr (subE p d i) rfl rfl]
          unfold extra
          rw [pbE,parE,xorE,xorE,xorE,selBit,selBit,selBit]
          cases i <;> cases j <;> simp
      | true =>
        rw [parO,eneq] at hp
        have h : (fun t => singleError (O p) a b (E t)) = noErrors := by
          funext t; simp only [singleError,O,E,bitInj,noErrors]; simp
        by_cases hd : d = O p
        · subst d
          rw [if_pos ((subO p _).mpr rfl),ctrlErr,dif_neg (oneq p),parO,
            if_neg (eneq.mpr hp),bIdx,pbO,Nat.log_one_right,Nat.testBit_bit_zero,
            evenControl,h,ideal,extra,pbO,parO,xorOne,xorPar,Nat.xor_self,selZero]
          have hx : sel 1 (Nat.bit j x) = j := by
            change sel (O 0) _ = _
            rw [selBit,selZero]; simp
          rw [hx,selBit,selBit]
          simp only [singleError,if_true]
          cases a <;> cases b <;> cases j <;> cases sel p x <;> rfl
        rw [if_neg (mt (subO p d).mp hd),Bool.xor_false]
        cases d using Nat.bitCasesOn with
        | bit i d =>
          rw [selBit]
          cases i
          · rw [evenControl,h,ideal]; rfl
          · rw [oddControl _ _ _ _ (if_neg hd),h,ideal]; rfl

lemma cancelWord (u : Word w) : u + u = 0 := by
  funext i
  change u i + u i = 0
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) _

def pick (b : Bool) (v : Word w) : Word w := if b then v else 0
lemma pickX (a b : Bool) (v : Word w) :
    pick (a ^^ b) v = pick a v + pick b v := by
  cases a <;> cases b <;> simp [pick,cancelWord]

def zeta (n : ℕ) (f : ℕ → Word w) (x : ℕ) :=
  ∑ d ∈ Finset.range (2^n), pick (sel d x) (f d)

lemma pairs (m : ℕ) (f : ℕ → Word w) :
    ∑ i ∈ Finset.range (m*2), f i =
      ∑ i ∈ Finset.range m, (f (E i) + f (O i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    simp [E,O,mul_comm,add_assoc]

lemma zStep (n : ℕ) (f : ℕ → Word w) (b : Bool) (x : ℕ) :
    zeta (n+1) f (Nat.bit b x) =
      zeta n (fun i => f (E i) + pick b (f (O i))) x := by
  unfold zeta
  rw [pow_succ,pairs]
  apply Finset.sum_congr rfl
  intro i _
  rw [selBit,selBit]
  cases b <;> cases sel i x <;> simp [pick]

lemma invert (n : ℕ) (f : ℕ → Word w) (x : ℕ) (hx : x < 2^n) :
    zeta n (zeta n f) x = f x := by
  induction n generalizing f x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x; simp [zeta,pick]
  | succ n ih =>
    cases x using Nat.bitCasesOn with
    | bit b x =>
      have hl : x < 2^n := by rw [pow_succ] at hx; cases b <;> simp at hx <;> omega
      rw [zStep]
      refine Eq.trans ?_ (ih (fun i => f (Nat.bit b i)) x hl)
      apply congrArg (fun g => zeta n g x)
      funext i
      rw [zStep,zStep]
      cases b
      · simp [pick,E]
      · unfold zeta
        simp only [pick,if_true,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases sel j i <;> simp [← add_assoc,cancelWord,O]

lemma skewZ (n : ℕ) (f : ℕ → Word w) (d : ℕ) (hd : d < 2^n) :
    skewData f d = zeta n f d := by
  unfold skewData zeta
  simp only [pick,sel,decide_eq_true_eq]
  apply Finset.sum_subset (Finset.range_mono hd)
  intro i _ hi
  exact if_neg (fun h => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le
    (show i ≤ d from (show i &&& d = i from h) ▸ Nat.and_le_right))))

lemma pickAdd (b : Bool) (u v : Word w) :
    pick b (u+v) = pick b u + pick b v := by cases b <;> simp [pick]

lemma pickSum (b : Bool) (S : Finset ℕ) (f : ℕ → Word w) :
    pick b (∑ i ∈ S, f i) = ∑ i ∈ S, pick b (f i) := by cases b <;> simp [pick]

lemma scatter (S : Finset ℕ) (c : ℕ → Bool) (L : List ℕ) (v : Word w)
    (h : ∀ t ∈ L, t ∈ S) :
    (∑ t ∈ S, pick (c t) ((L.count t : ZMod 2) • v)) =
      (L.map (fun t => pick (c t) v)).sum := by
  induction L with
  | nil => simp [pick]
  | cons i L ih =>
    have hi := h i (by simp)
    have step (t : ℕ) :
        pick (c t) (((i::L).count t : ZMod 2) • v) =
          (if i = t then pick (c i) v else 0) + pick (c t) ((L.count t : ZMod 2) • v) := by
      by_cases e : i = t
      · subst t; simp [add_smul,pickAdd,add_comm]
      · simp [e]
    simp_rw [step]
    rw [Finset.sum_add_distrib,ih (fun t ht => h t (by simp [ht]))]
    simp [hi]

lemma updateTerm (n p d x : ℕ) (a b : Bool) (hp : p < 2^n)
    (hh : par p ≠ 0) (hd : d ∈ subNodes n p) (v : Word w) :
    (∑ t ∈ Finset.range (2^n), pick (ctrlErr (singleError p a b) x t)
      (((c7Targets p d a b).count t : ZMod 2) • v)) =
        pick (extra p d x a b) v := by
  have lt (t) (ht : t ∈ c7Targets p d a b) := timely hh hd ht
  rw [scatter _ _ _ _ (fun t ht => Finset.mem_range.mpr ((lt t ht).trans hp))]
  have eq : (c7Targets p d a b).map (fun t => pick (ctrlErr (singleError p a b) x t) v) =
      (c7Targets p d a b).map (fun t => pick (sel t x) v) := by
    refine List.map_congr_left fun t ht => ?_
    have hn : ¬ InSub p t := by
      have := lt t ht
      unfold InSub
      omega
    rw [err _ _ _ _ _ hh,if_neg hn,Bool.xor_false]
  rw [eq,extra,pickX,pickX]
  cases a <;> cases b <;> simp [c7Targets,add_assoc,pick]

lemma corrected (n p x : ℕ) (a b : Bool) (hp : p < 2^n) (hh : par p ≠ 0)
    (s : ℕ → Word w) :
    qromOutput n (singleError p a b) (c7Update n p a b s) x = zeta n s x := by
  let c := ctrlErr (singleError p a b) x
  change (∑ t ∈ Finset.range (2^n), pick (c t) (c7Update n p a b s t)) = _
  simp only [c7Update,pickAdd,pickSum,Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  have hu : (∑ d ∈ subNodes n p, ∑ t ∈ Finset.range (2^n),
      pick (c t) (((c7Targets p d a b).count t : ZMod 2) • s d)) =
      ∑ d ∈ subNodes n p, pick (extra p d x a b) (s d) :=
    Finset.sum_congr rfl fun d hd => updateTerm n p d x a b hp hh hd _
  rw [hu,subNodes,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold c
  rw [err _ _ _ _ _ hh,pickX]
  by_cases h : InSub p d
  · rw [if_pos h,if_pos h,add_assoc,cancelWord,add_zero]
  · simp [h,pick]

/-! ## New lemmas for Theorem 3 -/

lemma oddGen (m : ℕ → Bool × Bool) (j : Bool) (x d : ℕ) :
    ctrlErr m (Nat.bit j x) (O d) = if d = 0 then j else
      ((j ^^ (m (O d)).1) && (ctrlErr (fun i => m (E i)) x d ^^ (m (O d)).2)) := by
  rw [ctrlErr, dif_neg (oneq d), parO, bIdx, pbO, Nat.log_one_right, Nat.testBit_bit_zero]
  by_cases hd : d = 0
  · subst d; simp [E]
  · rw [if_neg (eneq.mpr hd), if_neg hd, evenControl]

lemma updE (m : ℕ → Bool × Bool) (p : ℕ) (ab : Bool × Bool) :
    (fun i => Function.update m (E p) ab (E i)) = Function.update (fun i => m (E i)) p ab := by
  funext i
  by_cases h : i = p
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne]
    intro e; apply h; simpa [E] using e

lemma updO (m : ℕ → Bool × Bool) (p : ℕ) (ab : Bool × Bool) :
    (fun i => Function.update m (O p) ab (E i)) = (fun i => m (E i)) := by
  funext i
  rw [Function.update_of_ne]
  intro e; simp [E, O] at e; omega

lemma inSub_zero (t : ℕ) : InSub 0 t := by
  unfold InSub pbit par; simp

/-- Nodes outside `sub(p)` do not see the outcome at `p`. -/
lemma nonSub (p : ℕ) : ∀ (m : ℕ → Bool × Bool) (ab : Bool × Bool) (t x : ℕ), ¬ InSub p t →
    ctrlErr (Function.update m p ab) x t = ctrlErr m x t := by
  induction p using Nat.binaryRec with
  | zero => intro m ab t x h; exact absurd (inSub_zero t) h
  | bit c p ih =>
    intro m ab t x ht
    cases x using Nat.bitCasesOn with
    | bit j x =>
      cases c with
      | false =>
        cases t using Nat.bitCasesOn with
        | bit i t =>
          have ht' : ¬ InSub p t := fun h => ht ((subE p t i).mpr h)
          cases i with
          | false =>
            change ctrlErr _ _ (E t) = ctrlErr _ _ (E t)
            rw [evenControl, evenControl]
            change ctrlErr (fun i => Function.update m (E p) ab (E i)) x t = _
            rw [updE, ih _ _ _ _ ht']
          | true =>
            change ctrlErr _ _ (O t) = ctrlErr _ _ (O t)
            rw [oddGen, oddGen]
            change (if t = 0 then j else ((j ^^ (Function.update m (E p) ab (O t)).1) &&
              (ctrlErr (fun i => Function.update m (E p) ab (E i)) x t ^^
                (Function.update m (E p) ab (O t)).2))) = _
            have hne : O t ≠ E p := by simp [E, O]; omega
            rw [Function.update_of_ne hne, updE, ih _ _ _ _ ht']
      | true =>
        cases t using Nat.bitCasesOn with
        | bit i t =>
          cases i with
          | false =>
            change ctrlErr _ _ (E t) = ctrlErr _ _ (E t)
            rw [evenControl, evenControl]
            change ctrlErr (fun i => Function.update m (O p) ab (E i)) x t = _
            rw [updO]
          | true =>
            change ctrlErr _ _ (O t) = ctrlErr _ _ (O t)
            have hne : O t ≠ O p := fun h => ht ((subO p _).mpr h)
            rw [oddGen, oddGen]
            change (if t = 0 then j else ((j ^^ (Function.update m (O p) ab (O t)).1) &&
              (ctrlErr (fun i => Function.update m (O p) ab (E i)) x t ^^
                (Function.update m (O p) ab (O t)).2))) = _
            rw [Function.update_of_ne hne, updO]

/-- Outcomes at the root and at level-1 nodes are irrelevant. -/
lemma par0Irr (p : ℕ) (hp : par p = 0) (m : ℕ → Bool × Bool) (ab : Bool × Bool) (x t : ℕ) :
    ctrlErr (Function.update m p ab) x t = ctrlErr m x t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    conv_lhs => rw [ctrlErr]
    conv_rhs => rw [ctrlErr]
    by_cases h0 : t = 0
    · simp [h0]
    rw [dif_neg h0, dif_neg h0]
    by_cases h1 : par t = 0
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1]
    have htp : t ≠ p := by intro e; subst e; exact h1 hp
    rw [Function.update_of_ne htp, ih _ (par_lt h0)]

/-- Controls of nodes below `N` depend only on outcomes below `N`. -/
lemma agreeBelow (N : ℕ) (m m' : ℕ → Bool × Bool) (h : ∀ q, q < N → m q = m' q) (x : ℕ) :
    ∀ t, t < N → ctrlErr m x t = ctrlErr m' x t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    conv_lhs => rw [ctrlErr]
    conv_rhs => rw [ctrlErr]
    by_cases h0 : t = 0
    · simp [h0]
    rw [dif_neg h0, dif_neg h0]
    by_cases h1 : par t = 0
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1, h t ht, ih _ (par_lt h0) (lt_trans (par_lt h0) ht)]

/-- Path lemma: below a node `q` (a multiple of `2^c`), with no errors strictly inside the block,
the control of `q + r` is the control of `q` and the bits of `r`. -/
lemma path (c : ℕ) : ∀ (m : ℕ → Bool × Bool) (q r x : ℕ), q % 2 ^ c = 0 → r < 2 ^ c →
    (∀ r', 0 < r' → r' < 2 ^ c → m (q + r') = (false, false)) →
    ctrlErr m x (q + r) = (ctrlErr m x q && sel r x) := by
  induction c with
  | zero =>
    intro m q r x _ hr _
    have : r = 0 := by simpa using hr
    subst this; simp
  | succ c ih =>
    intro m q r x hq hr hm
    have hq2 : q % 2 = 0 := by
      have h2 : q % 2 ^ (c + 1) % 2 = q % 2 :=
        Nat.mod_mod_of_dvd q (dvd_pow_self 2 (Nat.succ_ne_zero c))
      rw [hq] at h2; omega
    obtain ⟨q', rfl⟩ : ∃ q', q = E q' := ⟨q / 2, by simp [E]; omega⟩
    have hq' : q' % 2 ^ c = 0 := by
      have h3 : E q' % 2 ^ (c + 1) = 2 * (q' % 2 ^ c) := by
        simp only [E, Nat.bit_false, pow_succ]
        rw [mul_comm (2 ^ c) 2, Nat.mul_mod_mul_left]
      omega
    cases r using Nat.bitCasesOn with
    | bit i r =>
    have hr' : r < 2 ^ c := by
      cases i <;> simp only [Nat.bit_false, Nat.bit_true, pow_succ] at hr <;> omega
    cases x using Nat.bitCasesOn with
    | bit j x =>
    have hsum : E q' + Nat.bit i r = Nat.bit i (q' + r) := by
      cases i <;> simp only [E, Nat.bit_false, Nat.bit_true] <;> ring
    have hm' : ∀ r', 0 < r' → r' < 2 ^ c → (fun t => m (E t)) (q' + r') = (false, false) := by
      intro r' h1 h2
      have h4 := hm (2 * r') (by omega) (by rw [pow_succ]; omega)
      have e : E q' + 2 * r' = E (q' + r') := by simp only [E, Nat.bit_false]; ring
      rw [e] at h4
      exact h4
    rw [hsum]
    cases i with
    | false =>
      change ctrlErr m _ (E (q' + r)) = (ctrlErr m _ (E q') && sel (Nat.bit false r) _)
      rw [evenControl, evenControl, ih _ q' r x hq' hr' hm', selBit]
      simp
    | true =>
      have h0 : m (O (q' + r)) = (false, false) := by
        have h4 := hm (2 * r + 1) (by omega) (by rw [pow_succ]; omega)
        have e : E q' + (2 * r + 1) = O (q' + r) := by
          simp only [E, O, Nat.bit_false, Nat.bit_true]; ring
        rw [e] at h4
        exact h4
      change ctrlErr m _ (O (q' + r)) = (ctrlErr m _ (E q') && sel (Nat.bit true r) _)
      rw [oddControl _ _ _ _ h0, evenControl, ih _ q' r x hq' hr' hm', selBit]
      cases j <;> simp


lemma decomp (b k : ℕ) : par (2 ^ b * (2 * k + 1)) = 2 ^ (b + 1) * k ∧
    pbit (2 ^ b * (2 * k + 1)) = 2 ^ b ∧ bIdx (2 ^ b * (2 * k + 1)) = b := by
  induction b with
  | zero =>
    have e : 2 ^ 0 * (2 * k + 1) = O k := by simp [O, Nat.bit_true]
    rw [e, parO, pbO]
    refine ⟨by simp [E, Nat.bit_false], by simp, ?_⟩
    rw [bIdx, pbO]; simp
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : 2 ^ (b + 1) * (2 * k + 1) = E (2 ^ b * (2 * k + 1)) := by
      simp only [E, Nat.bit_false, pow_succ]; ring
    have hne : 2 ^ b * (2 * k + 1) ≠ 0 := by positivity
    rw [e, parE, pbE, h1, h2]
    refine ⟨by simp only [E, Nat.bit_false, pow_succ]; ring,
      by simp only [E, Nat.bit_false, pow_succ]; ring, ?_⟩
    rw [idxE hne, h3]

lemma exists_decomp {p : ℕ} (hp : p ≠ 0) : ∃ b k, p = 2 ^ b * (2 * k + 1) := by
  obtain ⟨b, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp
  obtain ⟨k, rfl⟩ := hm
  exact ⟨b, k, by ring⟩

lemma inSub_iff (b k d : ℕ) : InSub (2 ^ b * (2 * k + 1)) d ↔
    ∃ r, r < 2 ^ b ∧ d = 2 ^ b * (2 * k + 1) + r := by
  unfold InSub
  rw [(decomp b k).2.1]
  have hpos : 0 < 2 ^ b := by positivity
  constructor
  · intro h
    refine ⟨d % 2 ^ b, Nat.mod_lt _ hpos, ?_⟩
    have := Nat.mod_le d (2 ^ b)
    omega
  · rintro ⟨r, hr, rfl⟩
    have : (2 ^ b * (2 * k + 1) + r) % 2 ^ b = r := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
    rw [this]; omega

lemma le_of_inSub {p d : ℕ} (h : InSub p d) : p ≤ d := by
  unfold InSub at h; omega

lemma xorFacts (b k : ℕ) : ∀ r, r < 2 ^ b →
    (2 ^ b * (2 * k + 1) + r) ^^^ 2 ^ b = 2 ^ (b + 1) * k + r ∧
    (2 ^ b * (2 * k + 1) + r) ^^^ 2 ^ (b + 1) * k = 2 ^ b + r ∧
    (2 ^ b * (2 * k + 1) + r) ^^^ 2 ^ b * (2 * k + 1) = r := by
  induction b with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    have e0 : 2 ^ 0 * (2 * k + 1) + 0 = O k := by simp [O, Nat.bit_true]
    have e2 : 2 ^ (0 + 1) * k = E k := by simp [E, Nat.bit_false]
    have e3 : 2 ^ 0 * (2 * k + 1) = O k := by simp [O, Nat.bit_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [e0, show (2 : ℕ) ^ 0 = 1 from rfl, xorOne, e2.symm, add_zero]
    · rw [e0, e2, xorPar]; rfl
    · rw [e0, e3, Nat.xor_self]
  | succ b ih =>
    intro r hr
    cases r using Nat.bitCasesOn with
    | bit i r =>
    have hr' : r < 2 ^ b := by
      cases i <;> simp only [Nat.bit_false, Nat.bit_true, pow_succ] at hr <;> omega
    obtain ⟨h1, h2, h3⟩ := ih r hr'
    have eA : 2 ^ (b + 1) * (2 * k + 1) + Nat.bit i r = Nat.bit i (2 ^ b * (2 * k + 1) + r) := by
      cases i <;> simp only [Nat.bit_false, Nat.bit_true, pow_succ] <;> ring
    have eB : (2 : ℕ) ^ (b + 1) = E (2 ^ b) := by simp only [E, Nat.bit_false, pow_succ]; ring
    have eC : 2 ^ (b + 1 + 1) * k = E (2 ^ (b + 1) * k) := by
      simp only [E, Nat.bit_false, pow_succ]; ring
    have eD : 2 ^ (b + 1) * (2 * k + 1) = E (2 ^ b * (2 * k + 1)) := by
      simp only [E, Nat.bit_false, pow_succ]; ring
    rw [eA]
    refine ⟨?_, ?_, ?_⟩
    · rw [eB, xorE, h1]; cases i <;> simp only [E, Nat.bit_false, Nat.bit_true, pow_succ] <;> ring
    · rw [eC, xorE, h2]; cases i <;> simp only [E, Nat.bit_false, Nat.bit_true, pow_succ] <;> ring
    · rw [eD, xorE, h3]

lemma ctrl_level1 (m : ℕ → Bool × Bool) (x b : ℕ) : ctrlErr m x (2 ^ b) = x.testBit b := by
  have h := decomp b 0
  simp only [mul_zero, zero_add, mul_one] at h
  rw [ctrlErr, dif_neg (by positivity), if_pos h.1, h.2.2]

lemma ctrl_node (m : ℕ → Bool × Bool) (x p : ℕ) (hp : p ≠ 0) (hpar : par p ≠ 0) :
    ctrlErr m x p = ((x.testBit (bIdx p) ^^ (m p).1) && (ctrlErr m x (par p) ^^ (m p).2)) := by
  rw [ctrlErr, dif_neg hp, if_neg hpar]

/-- No outcome errors so far at `p = 2^b(2k+1)` and at the nodes strictly inside the blocks of
`p`, `par p`, `pbit p` and `0`. -/
def FreshOK (b k : ℕ) (m : ℕ → Bool × Bool) : Prop :=
  m (2 ^ b * (2 * k + 1)) = (false, false) ∧
  ∀ r', 0 < r' → r' < 2 ^ b → m (2 ^ b * (2 * k + 1) + r') = (false, false) ∧
    m (2 ^ (b + 1) * k + r') = (false, false) ∧ m (2 ^ b + r') = (false, false) ∧
    m r' = (false, false)

lemma keyCtrl (b k : ℕ) (hk : k ≠ 0) (m : ℕ → Bool × Bool) (hm : FreshOK b k m) (a a' : Bool)
    (x r : ℕ) (hr : r < 2 ^ b) :
    (ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x (2 ^ b * (2 * k + 1) + r) ^^
      ctrlErr m x (2 ^ b * (2 * k + 1) + r)) =
    ((a && ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x
        ((2 ^ b * (2 * k + 1) + r) ^^^ pbit (2 ^ b * (2 * k + 1)))) ^^
      (a' && ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x
        ((2 ^ b * (2 * k + 1) + r) ^^^ par (2 ^ b * (2 * k + 1)))) ^^
      (a && a' && ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x
        ((2 ^ b * (2 * k + 1) + r) ^^^ (2 ^ b * (2 * k + 1))))) := by
  set p := 2 ^ b * (2 * k + 1) with hpdef
  set m' := Function.update m p (a, a') with hm'
  obtain ⟨hpar, hpb, hbi⟩ := decomp b k
  obtain ⟨x1, x2, x3⟩ := xorFacts b k r hr
  rw [← hpdef] at hpar hpb hbi x1 x2 x3
  rw [hpb, hpar, x1, x2, x3]
  have hp0 : p ≠ 0 := by rw [hpdef]; positivity
  have hpar0 : par p ≠ 0 := by rw [hpar]; positivity
  have hlt : ∀ t, t < p → ¬ InSub p t := fun t ht h => absurd (le_of_inSub h) (by omega)
  have hpk : 2 ^ (b + 1) * k < p := by
    rw [hpdef, pow_succ]
    have : 0 < 2 ^ b := by positivity
    nlinarith
  have hbr : 2 ^ b + r < p := by
    rw [hpdef]
    have : 0 < 2 ^ b := by positivity
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    nlinarith
  have hrp : r < p := by omega
  have hparp : par p < p := par_lt hp0
  -- targets are unaffected by the outcome at p
  have hpk_r : 2 ^ (b + 1) * k + r < p := by
    rw [hpdef, pow_succ]
    have : 0 < 2 ^ b := by positivity
    nlinarith
  rw [nonSub p m (a, a') _ x (hlt _ hpk_r), nonSub p m (a, a') _ x (hlt _ hbr),
    nonSub p m (a, a') _ x (hlt _ hrp)]
  -- path lemma applications
  have hfresh := hm.2
  have hmod1 : 2 ^ (b + 1) * k % 2 ^ b = 0 := by
    rw [pow_succ, mul_assoc]; exact Nat.mul_mod_right _ _
  have hmod2 : (2 : ℕ) ^ b % 2 ^ b = 0 := Nat.mod_self _
  have hmod3 : p % 2 ^ b = 0 := by rw [hpdef]; exact Nat.mul_mod_right _ _
  have e1 := path b m (2 ^ (b + 1) * k) r x hmod1 hr (fun r' h1 h2 => (hfresh r' h1 h2).2.1)
  have e2 := path b m (2 ^ b) r x hmod2 hr (fun r' h1 h2 => (hfresh r' h1 h2).2.2.1)
  have e3 := path b m 0 r x (Nat.zero_mod _) hr (fun r' h1 h2 => by
    simpa using (hfresh r' h1 h2).2.2.2)
  have e4 := path b m p r x hmod3 hr (fun r' h1 h2 => (hfresh r' h1 h2).1)
  have e5 := path b m' p r x hmod3 hr (fun r' h1 h2 => by
    rw [hm', Function.update_of_ne (by omega)]; exact (hfresh r' h1 h2).1)
  rw [zero_add] at e3
  rw [e1, e2, e3, e4, e5, ctrl_level1, root]
  rw [ctrl_node m' x p hp0 hpar0, ctrl_node m x p hp0 hpar0, hbi]
  have hm'p : m' p = (a, a') := by rw [hm']; simp
  rw [hm'p, hm.1, nonSub p m (a, a') _ x (hlt _ hparp), hpar]
  cases a <;> cases a' <;> cases x.testBit b <;> cases ctrlErr m x (2 ^ (b + 1) * k) <;>
    cases sel r x <;> rfl


lemma keyStep (n b k : ℕ) (hk : k ≠ 0) (p : ℕ) (hpdef : p = 2 ^ b * (2 * k + 1)) (hp : p < 2 ^ n)
    (m : ℕ → Bool × Bool) (hm : FreshOK b k m) (a a' : Bool) (v : ℕ → Word w) (x : ℕ) :
    qromOutput n (Function.update m p (a, a')) (c7Update n p a a' v) x = qromOutput n m v x := by
  subst hpdef
  have hpar0 : par (2 ^ b * (2 * k + 1)) ≠ 0 := by rw [(decomp b k).1]; positivity
  change (∑ t ∈ Finset.range (2 ^ n), pick (ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x t)
      (c7Update n (2 ^ b * (2 * k + 1)) a a' v t)) =
    (∑ t ∈ Finset.range (2 ^ n), pick (ctrlErr m x t) (v t))
  simp only [c7Update, pickAdd, pickSum, Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  have hu : (∑ d ∈ subNodes n (2 ^ b * (2 * k + 1)), ∑ t ∈ Finset.range (2 ^ n),
      pick (ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x t)
        (((c7Targets (2 ^ b * (2 * k + 1)) d a a').count t : ZMod 2) • v d)) =
      ∑ d ∈ subNodes n (2 ^ b * (2 * k + 1)),
        pick ((a && ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x
            (d ^^^ pbit (2 ^ b * (2 * k + 1)))) ^^
          (a' && ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x
            (d ^^^ par (2 ^ b * (2 * k + 1)))) ^^
          (a && a' && ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x
            (d ^^^ (2 ^ b * (2 * k + 1))))) (v d) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [scatter _ _ _ _ (fun t ht => Finset.mem_range.mpr ((timely hpar0 hd ht).trans hp))]
    rw [pickX, pickX]
    cases a <;> cases a' <;> simp [c7Targets, add_assoc, pick]
  rw [hu]
  have hmain : ∀ t ∈ Finset.range (2 ^ n),
      pick (ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x t) (v t) =
        pick (ctrlErr m x t) (v t) + (if InSub (2 ^ b * (2 * k + 1)) t then
          pick (ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x t ^^ ctrlErr m x t) (v t)
          else 0) := by
    intro t _
    by_cases h : InSub (2 ^ b * (2 * k + 1)) t
    · rw [if_pos h, ← pickX]
      congr 1
      cases ctrlErr (Function.update m (2 ^ b * (2 * k + 1)) (a, a')) x t <;>
        cases ctrlErr m x t <;> rfl
    · rw [if_neg h, add_zero, nonSub _ m (a, a') t x h]
  rw [Finset.sum_congr rfl hmain, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [add_assoc]
  conv_rhs => rw [← add_zero (∑ t ∈ Finset.range (2 ^ n), pick (ctrlErr m x t) (v t))]
  congr 1
  change (∑ t ∈ subNodes n (2 ^ b * (2 * k + 1)), _) + _ = _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨r, hr, rfl⟩ := (inSub_iff b k d).1 (Finset.mem_filter.1 hd).2
  rw [keyCtrl b k hk m hm a a' x r hr, cancelWord]


/-! ## The injection order -/

/-- Position of node `q + r` in `preorderFrom c q`. -/
def rk : ℕ → ℕ → ℕ
  | 0, _ => 0
  | c + 1, r => if r = 0 then 0 else if 2 ^ c ≤ r then 1 + rk c (r - 2 ^ c) else 2 ^ c + rk c r

lemma rk_zero (c : ℕ) : rk c 0 = 0 := by cases c <;> simp [rk]

lemma mem_preorderFrom (c q x : ℕ) (h : x ∈ preorderFrom c q) : q ≤ x ∧ x < q + 2 ^ c := by
  induction c generalizing q with
  | zero => simp [preorderFrom] at h; subst h; simp
  | succ c ih =>
    simp only [preorderFrom, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · constructor
      · omega
      · have : 0 < 2 ^ (c + 1) := by positivity
        omega
    · obtain ⟨h1, h2⟩ := ih _ h
      constructor
      · omega
      · rw [pow_succ]; omega
    · obtain ⟨h1, h2⟩ := ih q (List.mem_of_mem_tail h)
      constructor
      · omega
      · rw [pow_succ]; omega

lemma preorderFrom_head (c q : ℕ) : preorderFrom c q = q :: (preorderFrom c q).tail := by
  cases c <;> rfl

lemma length_preorderFrom (c q : ℕ) : (preorderFrom c q).length = 2 ^ c := by
  induction c generalizing q with
  | zero => rfl
  | succ c ih =>
    simp only [preorderFrom, List.length_cons, List.length_append, List.length_tail, ih, pow_succ]
    have : 0 < 2 ^ c := by positivity
    omega

lemma nodup_preorderFrom (c q : ℕ) : (preorderFrom c q).Nodup := by
  induction c generalizing q with
  | zero => simp [preorderFrom]
  | succ c ih =>
    simp only [preorderFrom]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨ih _, (ih q).sublist (List.tail_sublist _), ?_⟩⟩
    · intro h
      rcases List.mem_append.1 h with h | h
      · have := mem_preorderFrom c _ _ h; omega
      · have hn := ih q
        rw [preorderFrom_head c q] at hn
        exact (List.nodup_cons.1 hn).1 h
    · intro a ha b hb hab
      subst hab
      have h1 := mem_preorderFrom c _ _ ha
      have h2 := mem_preorderFrom c q _ (List.mem_of_mem_tail hb)
      omega

lemma rk_lt (c : ℕ) : ∀ r, r < 2 ^ c → rk c r < 2 ^ c := by
  induction c with
  | zero => intro r _; simp [rk]
  | succ c ih =>
    intro r hr
    simp only [rk]
    split_ifs with h0 h1
    · positivity
    · have := ih (r - 2 ^ c) (by rw [pow_succ] at hr; omega); rw [pow_succ]; omega
    · have := ih r (by omega); rw [pow_succ]; omega

lemma idx_preorderFrom (c : ℕ) : ∀ q r, q % 2 ^ c = 0 → r < 2 ^ c →
    (preorderFrom c q).idxOf (q + r) = rk c r := by
  induction c with
  | zero =>
    intro q r _ hr
    have : r = 0 := by simpa using hr
    subst this; simp [preorderFrom, rk]
  | succ c ih =>
    intro q r hq hr
    have hq' : q % 2 ^ c = 0 := by
      have h2 : q % 2 ^ (c + 1) % 2 ^ c = q % 2 ^ c :=
        Nat.mod_mod_of_dvd q (pow_dvd_pow 2 (Nat.le_succ c))
      rw [hq, Nat.zero_mod] at h2; exact h2.symm
    have hq2 : (q + 2 ^ c) % 2 ^ c = 0 := by rw [Nat.add_mod_right]; exact hq'
    have hr2 : r < 2 * 2 ^ c := by rw [pow_succ] at hr; omega
    simp only [preorderFrom, rk]
    by_cases r0 : r = 0
    · subst r0; simp
    rw [if_neg r0, List.idxOf_cons_ne _ (by omega : q ≠ q + r)]
    by_cases hc : 2 ^ c ≤ r
    · rw [if_pos hc]
      have e : q + r = (q + 2 ^ c) + (r - 2 ^ c) := by omega
      have key := ih (q + 2 ^ c) (r - 2 ^ c) hq2 (by omega)
      have hmem : q + r ∈ preorderFrom c (q + 2 ^ c) := by
        rw [e, ← List.idxOf_lt_length_iff, key, length_preorderFrom]
        exact rk_lt c _ (by omega)
      rw [List.idxOf_append_of_mem hmem, e, key]
      omega
    · rw [if_neg hc]
      have hnot : q + r ∉ preorderFrom c (q + 2 ^ c) := fun h => by
        have := mem_preorderFrom c _ _ h; omega
      rw [List.idxOf_append_of_notMem hnot, length_preorderFrom]
      have key := ih q r hq' (by omega)
      rw [preorderFrom_head c q, List.idxOf_cons_ne _ (by omega : q ≠ q + r)] at key
      omega

lemma idx_preorder (n q : ℕ) (hq : q < 2 ^ n) : (preorder n).idxOf q = rk n q := by
  have := idx_preorderFrom n 0 q (Nat.zero_mod _) hq
  simpa [preorder] using this

lemma mem_preorder (n q : ℕ) (hq : q < 2 ^ n) : q ∈ preorder n := by
  rw [← List.idxOf_lt_length_iff, idx_preorder n q hq, preorder, length_preorderFrom]
  exact rk_lt n q hq

lemma lt_of_mem_preorder (n q : ℕ) (h : q ∈ preorder n) : q < 2 ^ n := by
  have := mem_preorderFrom n 0 q h; omega

lemma rk_top (c : ℕ) : ∀ x, 0 < x → x < 2 ^ c →
    rk c x = 1 + (2 ^ c - 2 ^ (Nat.log 2 x + 1)) + rk (Nat.log 2 x) (x - 2 ^ Nat.log 2 x) := by
  induction c with
  | zero => intro x h0 h1; simp at h1; omega
  | succ c ih =>
    intro x h0 h1
    simp only [rk]
    rw [if_neg (by omega)]
    by_cases hc : 2 ^ c ≤ x
    · rw [if_pos hc]
      have hl : Nat.log 2 x = c := Nat.log_eq_of_pow_le_of_lt_pow hc h1
      rw [hl]; simp
    · rw [if_neg hc]
      have hlt : x < 2 ^ c := by omega
      have hl : Nat.log 2 x < c := Nat.log_lt_of_lt_pow (by omega) hlt
      rw [ih x h0 hlt]
      have hp : 2 ^ (Nat.log 2 x + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hl
      rw [pow_succ 2 c]
      omega

lemma rk_pos (c x : ℕ) (h0 : 0 < x) (h1 : x < 2 ^ c) : 1 ≤ rk c x := by
  rw [rk_top c x h0 h1]; omega

lemma log_facts (x : ℕ) (hx : 0 < x) : 2 ^ Nat.log 2 x ≤ x ∧ x < 2 ^ (Nat.log 2 x + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) x⟩

lemma G3 (c x x' : ℕ) (h0 : 0 < x) (h1 : x < 2 ^ c) (h0' : 0 < x') (h1' : x' < 2 ^ c)
    (hl : Nat.log 2 x' < Nat.log 2 x) : rk c x < rk c x' := by
  rw [rk_top c x h0 h1, rk_top c x' h0' h1']
  obtain ⟨h, hh⟩ : ∃ h, Nat.log 2 x = h := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h', Nat.log 2 x' = h' := ⟨_, rfl⟩
  have a1 : 2 ^ h ≤ x := hh ▸ Nat.pow_log_le_self 2 (by omega)
  have a2 : x < 2 ^ (h + 1) := hh ▸ Nat.lt_pow_succ_log_self (by norm_num) x
  have hc : h < c := hh ▸ Nat.log_lt_of_lt_pow (by omega) h1
  have hl' : h' + 1 ≤ h := by rw [← hh, ← hh']; exact hl
  rw [hh, hh']
  have hrk := rk_lt h (x - 2 ^ h) (by rw [pow_succ] at a2; omega)
  have p1 : 2 ^ (h + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have p2 : 2 ^ (h' + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hl'
  rw [pow_succ 2 h] at p1 ⊢
  omega

lemma mul_block (y b h : ℕ) (hy : y % 2 ^ b = 0) (hb : b ≤ h + 1) (hlt : y < 2 ^ (h + 1)) :
    y + 2 ^ b ≤ 2 ^ (h + 1) := by
  obtain ⟨y1, rfl⟩ : ∃ y1, y = 2 ^ b * y1 := ⟨y / 2 ^ b, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hy)).symm⟩
  have e : 2 ^ (h + 1) = 2 ^ b * 2 ^ (h + 1 - b) := by rw [← pow_add]; congr 1; omega
  rw [e] at hlt ⊢
  have hpos : 0 < 2 ^ b := by positivity
  have : y1 < 2 ^ (h + 1 - b) := Nat.lt_of_mul_lt_mul_left hlt
  nlinarith

lemma G1 (c : ℕ) : ∀ y b r, y % 2 ^ b = 0 → 0 < r → r < 2 ^ b → y + r < 2 ^ c →
    rk c y < rk c (y + r) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro y b r hy hr0 hr hyr
    by_cases y0 : y = 0
    · subst y0; rw [rk_zero]; simp only [zero_add]; exact rk_pos c r hr0 (by omega)
    have ypos : 0 < y := Nat.pos_of_ne_zero y0
    obtain ⟨h, hh⟩ : ∃ h, Nat.log 2 y = h := ⟨_, rfl⟩
    have a1 : 2 ^ h ≤ y := hh ▸ Nat.pow_log_le_self 2 y0
    have a2 : y < 2 ^ (h + 1) := hh ▸ Nat.lt_pow_succ_log_self (by norm_num) y
    have hb : b ≤ h := hh ▸ Nat.le_log_of_pow_le (by norm_num)
      (Nat.le_of_dvd ypos (Nat.dvd_of_mod_eq_zero hy))
    have hblk := mul_block y b h hy (by omega) a2
    have hl2 : Nat.log 2 (y + r) = h := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    have hc : h < c := hh ▸ Nat.log_lt_of_lt_pow (by omega) (by omega)
    rw [rk_top c y ypos (by omega), rk_top c (y + r) (by omega) hyr, hl2, hh]
    have hy' : (y - 2 ^ h) % 2 ^ b = 0 := by
      have hd : 2 ^ b ∣ 2 ^ h := pow_dvd_pow 2 hb
      have hd2 : 2 ^ b ∣ y := Nat.dvd_of_mod_eq_zero hy
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd2 hd)
    have key := ih h hc (y - 2 ^ h) b r hy' hr0 hr (by rw [pow_succ] at hblk; omega)
    have e : y + r - 2 ^ h = y - 2 ^ h + r := by omega
    rw [e]
    omega

lemma G2 (c : ℕ) : ∀ y b r, y % 2 ^ (b + 1) = 0 → 0 < r → r < 2 ^ b → y + 2 ^ b < 2 ^ c →
    rk c (y + 2 ^ b) < rk c (y + r) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro y b r hy hr0 hr hyr
    by_cases y0 : y = 0
    · subst y0
      simp only [zero_add] at hyr ⊢
      have hbc : b < c := by
        by_contra hcon; push Not at hcon
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hcon; omega
      rw [rk_top c (2 ^ b) (by positivity) hyr, rk_top c r hr0 (by omega),
        Nat.log_pow (by norm_num), Nat.sub_self, rk_zero]
      have hl : Nat.log 2 r < b := Nat.log_lt_of_lt_pow (by omega) hr
      have p1 : 2 ^ (Nat.log 2 r + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hl
      have p2 : 2 ^ (b + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hbc
      rw [pow_succ 2 b] at p2 ⊢
      omega
    have ypos : 0 < y := Nat.pos_of_ne_zero y0
    obtain ⟨h, hh⟩ : ∃ h, Nat.log 2 y = h := ⟨_, rfl⟩
    have a1 : 2 ^ h ≤ y := hh ▸ Nat.pow_log_le_self 2 y0
    have a2 : y < 2 ^ (h + 1) := hh ▸ Nat.lt_pow_succ_log_self (by norm_num) y
    have hb : b + 1 ≤ h := hh ▸ Nat.le_log_of_pow_le (by norm_num)
      (Nat.le_of_dvd ypos (Nat.dvd_of_mod_eq_zero hy))
    have hblk := mul_block y (b + 1) h hy (by omega) a2
    rw [pow_succ 2 b] at hblk
    have hl1 : Nat.log 2 (y + 2 ^ b) = h := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    have hl2 : Nat.log 2 (y + r) = h := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    have hc : h < c := hh ▸ Nat.log_lt_of_lt_pow (by omega) (by omega)
    rw [rk_top c (y + 2 ^ b) (by omega) hyr, rk_top c (y + r) (by omega) (by omega), hl1, hl2]
    have hy' : (y - 2 ^ h) % 2 ^ (b + 1) = 0 := by
      have hd : 2 ^ (b + 1) ∣ 2 ^ h := pow_dvd_pow 2 hb
      have hd2 : 2 ^ (b + 1) ∣ y := Nat.dvd_of_mod_eq_zero hy
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd2 hd)
    have key := ih h hc (y - 2 ^ h) b r hy' hr0 hr (by rw [pow_succ] at hblk; omega)
    have e1 : y + 2 ^ b - 2 ^ h = y - 2 ^ h + 2 ^ b := by omega
    have e2 : y + r - 2 ^ h = y - 2 ^ h + r := by omega
    rw [e1, e2]
    omega


lemma two_pow_le_node (b k : ℕ) (hk : k ≠ 0) : 2 ^ (b + 1) ≤ 2 ^ b * (2 * k + 1) := by
  have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := b)]

lemma node_add_lt (n b k r : ℕ) (hp : 2 ^ b * (2 * k + 1) < 2 ^ n) (hr : r < 2 ^ b) :
    2 ^ b * (2 * k + 1) + r < 2 ^ n := by
  have hbn : b < n := by
    by_contra hcon; push Not at hcon
    have h1 : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hcon
    have h2 : 2 ^ b ≤ 2 ^ b * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hmod : 2 ^ b * (2 * k + 1) % 2 ^ b = 0 := Nat.mul_mod_right _ _
  have := mul_block (2 ^ b * (2 * k + 1)) b (n - 1) hmod (by omega)
    (by rw [show n - 1 + 1 = n by omega]; exact hp)
  rw [show n - 1 + 1 = n by omega] at this
  omega

lemma fresh_after (n b k : ℕ) (hk : k ≠ 0) (hp : 2 ^ b * (2 * k + 1) < 2 ^ n) (r : ℕ)
    (h0 : 0 < r) (h1 : r < 2 ^ b) :
    rk n (2 ^ b * (2 * k + 1)) < rk n (2 ^ b * (2 * k + 1) + r) ∧
    rk n (2 ^ b * (2 * k + 1)) < rk n (2 ^ (b + 1) * k + r) ∧
    rk n (2 ^ b * (2 * k + 1)) < rk n (2 ^ b + r) ∧
    rk n (2 ^ b * (2 * k + 1)) < rk n r := by
  have hlt := node_add_lt n b k r hp h1
  have hp2 := two_pow_le_node b k hk
  have e : 2 ^ b * (2 * k + 1) = 2 ^ (b + 1) * k + 2 ^ b := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ b * (2 * k + 1) := by positivity
  have hlogp : b + 1 ≤ Nat.log 2 (2 ^ b * (2 * k + 1)) := Nat.le_log_of_pow_le (by norm_num) hp2
  refine ⟨G1 n _ b r (Nat.mul_mod_right _ _) h0 h1 hlt, ?_, ?_, ?_⟩
  · have := G2 n (2 ^ (b + 1) * k) b r (Nat.mul_mod_right _ _) h0 h1 (by rw [← e]; exact hp)
    rw [← e] at this; exact this
  · apply G3 n _ _ hpos hp (by omega) (by rw [pow_succ] at hp2; omega)
    have : Nat.log 2 (2 ^ b + r) = b :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    omega
  · apply G3 n _ _ hpos hp h0 (by omega)
    have : Nat.log 2 r < b := Nat.log_lt_of_lt_pow (by omega) h1
    omega

/-! ## The update rule -/

/-- The instructions of node `p`: the update (C7) applied to the current working copy. -/
def instrs (n p : ℕ) (a a' : Bool) : List XorInstr :=
  (subNodes n p).toList.flatMap (fun d => (c7Targets p d a a').map (fun t => ((t, d, false) : XorInstr)))

/-- The classical update rule of Theorem 3. -/
def Urule (n w : ℕ) : (ℕ → Word w) → (ℕ → Bool × Bool) → ℕ → List XorInstr :=
  fun _ m p => if par p ≠ 0 ∧ p < 2 ^ n then instrs n p (m p).1 (m p).2 else []

lemma exec_targets (s cur : ℕ → Word w) (d : ℕ) (T : List ℕ) (hT : ∀ t ∈ T, t ≠ d) :
    (T.map (fun t => ((t, d, false) : XorInstr))).foldl (execInstr s) cur =
      fun t => cur t + ((T.count t : ℕ) : ZMod 2) • cur d := by
  induction T generalizing cur with
  | nil => funext t; simp
  | cons t0 T ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (fun t ht => hT t (List.mem_cons_of_mem _ ht))]
    have hd : t0 ≠ d := hT t0 List.mem_cons_self
    funext t
    simp only [execInstr, Function.update_of_ne hd.symm, if_false, Bool.false_eq_true]
    rw [List.count_cons]
    by_cases ht : t = t0
    · subst ht; simp [add_smul]; abel
    · rw [Function.update_of_ne ht]
      have : (t0 == t) = false := by simp [Ne.symm ht]
      simp [this]

lemma exec_instrs (n p : ℕ) (hp : p < 2 ^ n) (hpar : par p ≠ 0) (a a' : Bool)
    (s cur : ℕ → Word w) :
    (instrs n p a a').foldl (execInstr s) cur = c7Update n p a a' cur := by
  have gen : ∀ (D : List ℕ) (cur : ℕ → Word w), (∀ d ∈ D, d ∈ subNodes n p) →
      (D.flatMap (fun d => (c7Targets p d a a').map (fun t => ((t, d, false) : XorInstr)))).foldl
        (execInstr s) cur =
      fun t => cur t + (D.map (fun d => (((c7Targets p d a a').count t : ℕ) : ZMod 2) • cur d)).sum := by
    intro D
    induction D with
    | nil => intro cur _; funext t; simp
    | cons d D ih =>
      intro cur hD
      have hd : d ∈ subNodes n p := hD d List.mem_cons_self
      rw [List.flatMap_cons, List.foldl_append]
      have htd : ∀ t ∈ c7Targets p d a a', t ≠ d := by
        intro t ht
        have h1 := timely hpar hd ht
        have h2 := le_of_inSub (Finset.mem_filter.1 hd).2
        omega
      rw [exec_targets s cur d _ htd, ih _ (fun d' hd' => hD d' (List.mem_cons_of_mem _ hd'))]
      funext t
      have hcnt : ∀ d' ∈ D, ((c7Targets p d a a').count d' : ZMod 2) = 0 := by
        intro d' hd'
        have hd'' := hD d' (List.mem_cons_of_mem _ hd')
        have : (c7Targets p d a a').count d' = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have h1 := timely hpar hd hmem
          have h2 := le_of_inSub (Finset.mem_filter.1 hd'').2
          omega
        rw [this]; simp
      have hsum : (D.map (fun d' => (((c7Targets p d' a a').count t : ℕ) : ZMod 2) •
          (cur d' + (((c7Targets p d a a').count d' : ℕ) : ZMod 2) • cur d))) =
          D.map (fun d' => (((c7Targets p d' a a').count t : ℕ) : ZMod 2) • cur d') := by
        apply List.map_congr_left
        intro d' hd'
        rw [hcnt d' hd', zero_smul, add_zero]
      rw [hsum, List.map_cons, List.sum_cons, add_assoc]
  unfold instrs
  rw [gen _ cur (fun d hd => Finset.mem_toList.1 hd)]
  funext t
  unfold c7Update
  rw [Finset.sum_map_toList]

/-- Error-free circuits load the table (Möbius inversion). -/
lemma base_case (n : ℕ) (data : ℕ → Word w) (x : ℕ) (hx : x < 2 ^ n) :
    qromOutput n (fun _ => (false, false)) (skewData data) x = data x := by
  change (∑ d ∈ Finset.range (2 ^ n), pick (ctrlErr noErrors x d) (skewData data d)) = _
  simp only [ideal]
  refine Eq.trans ?_ (invert n data x hx)
  exact Finset.sum_congr rfl fun d hd =>
    congrArg (pick (sel d x)) (skewZ n data d (Finset.mem_range.mp hd))


/-- The outcome pattern restricted to the first `k` injected nodes. -/
def patK (L : List ℕ) (m : ℕ → Bool × Bool) (k : ℕ) : ℕ → Bool × Bool :=
  fun q => if q ∈ L.take k then m q else (false, false)

def stepF (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) :
    (ℕ → Word w) → ℕ → (ℕ → Word w) :=
  fun cur p => (Urule n w data m p).foldl (execInstr (skewData data)) cur

lemma invariant (n : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) :
    ∀ k, k ≤ (preorder n).length → ∀ x < 2 ^ n,
      qromOutput n (patK (preorder n) m k)
        (((preorder n).take k).foldl (stepF n w data m) (skewData data)) x = data x := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    have : patK (preorder n) m 0 = fun _ => (false, false) := by funext q; simp [patK]
    rw [this]; simpa using base_case n data x hx
  | succ k ih =>
    intro hk x hx
    have hkL : k < (preorder n).length := by omega
    have hnd : (preorder n).Nodup := nodup_preorderFrom n 0
    obtain ⟨p, hp⟩ : ∃ p, (preorder n)[k] = p := ⟨_, rfl⟩
    have hpmem : p ∈ preorder n := hp ▸ List.getElem_mem hkL
    have hp2 : p < 2 ^ n := lt_of_mem_preorder n p hpmem
    have hidx : (preorder n).idxOf p = k := hp ▸ hnd.idxOf_getElem k hkL
    have htake : (preorder n).take (k + 1) = (preorder n).take k ++ [p] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkL, hp]; rfl
    have hnotin : p ∉ (preorder n).take k := by
      intro h
      obtain ⟨j, hj, hjp⟩ := List.mem_take_iff_getElem.1 h
      have : (preorder n).idxOf (preorder n)[j] = j := hnd.idxOf_getElem j (by omega)
      rw [hjp, hidx] at this; omega
    have hpat : patK (preorder n) m (k + 1) = Function.update (patK (preorder n) m k) p (m p) := by
      funext q
      simp only [patK, htake, List.mem_append, List.mem_singleton]
      by_cases hq : q = p
      · subst hq; simp
      · rw [Function.update_of_ne hq]; simp [patK, hq]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hpat]
    have IH := ih (by omega) x hx
    generalize ((preorder n).take k).foldl (stepF n w data m) (skewData data) = cur at IH ⊢
    by_cases hpar : par p = 0
    · have hU : Urule n w data m p = [] := by simp [Urule, hpar]
      simp only [stepF, hU, List.foldl_nil]
      have : qromOutput n (Function.update (patK (preorder n) m k) p (m p)) cur x =
          qromOutput n (patK (preorder n) m k) cur x := by
        unfold qromOutput
        apply Finset.sum_congr rfl
        intro t _
        rw [par0Irr p hpar]
      rw [this]; exact IH
    · have hU : Urule n w data m p = instrs n p (m p).1 (m p).2 := by simp [Urule, hpar, hp2]
      simp only [stepF, hU]
      rw [exec_instrs n p hp2 hpar]
      have hp0 : p ≠ 0 := by intro h; apply hpar; rw [h]; rfl
      obtain ⟨b, k', hbk⟩ := exists_decomp hp0
      subst hbk
      have hk' : k' ≠ 0 := by
        intro h; apply hpar; rw [h, (decomp b 0).1]; simp
      have notin : ∀ q, q < 2 ^ n → rk n (2 ^ b * (2 * k' + 1)) < rk n q →
          patK (preorder n) m k q = (false, false) := by
        intro q hq hrk
        simp only [patK]
        rw [if_neg]
        intro hmem
        obtain ⟨j, hj, hjq⟩ := List.mem_take_iff_getElem.1 hmem
        have h1 : (preorder n).idxOf (preorder n)[j] = j := hnd.idxOf_getElem j (by omega)
        rw [hjq] at h1
        have h2 : (preorder n).idxOf q = rk n q := idx_preorder n q hq
        have h3 : (preorder n).idxOf (2 ^ b * (2 * k' + 1)) = rk n (2 ^ b * (2 * k' + 1)) :=
          idx_preorder n _ hp2
        omega
      have hfresh : FreshOK b k' (patK (preorder n) m k) := by
        refine ⟨?_, ?_⟩
        · simp only [patK]; rw [if_neg hnotin]
        · intro r' h0 h1
          obtain ⟨f1, f2, f3, f4⟩ := fresh_after n b k' hk' hp2 r' h0 h1
          have hlt := node_add_lt n b k' r' hp2 h1
          have e : 2 ^ b * (2 * k' + 1) = 2 ^ (b + 1) * k' + 2 ^ b := by rw [pow_succ]; ring
          have hC : 0 < 2 ^ b := by positivity
          have hB : 0 < 2 ^ (b + 1) * k' := by
            have := Nat.pos_of_ne_zero hk'; positivity
          exact ⟨notin _ hlt f1, notin _ (by linarith) f2, notin _ (by linarith) f3,
            notin _ (by linarith) f4⟩
      have key := keyStep n b k' hk' _ rfl hp2 (patK (preorder n) m k) hfresh
        (m (2 ^ b * (2 * k' + 1))).1 (m (2 ^ b * (2 * k' + 1))).2 cur x
      rw [Prod.mk.eta] at key
      rw [key]; exact IH

theorem correct (n : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) (x : ℕ) (hx : x < 2 ^ n) :
    qromOutput n m (runUpdates n (skewData data) (Urule n w data m)) x = data x := by
  have h := invariant n data m (preorder n).length le_rfl x hx
  rw [List.take_length] at h
  have hagree : ∀ v : ℕ → Word w, qromOutput n m v x =
      qromOutput n (patK (preorder n) m (preorder n).length) v x := by
    intro v
    unfold qromOutput
    apply Finset.sum_congr rfl
    intro t ht
    rw [agreeBelow (2 ^ n) m (patK (preorder n) m (preorder n).length)
      (fun q hq => by simp [patK, List.take_length, mem_preorder n q hq]) x t
      (Finset.mem_range.1 ht)]
  rw [hagree]
  exact h


/-! ## Bookkeeping clauses -/

lemma mem_instrs (n p : ℕ) (a a' : Bool) (ins : XorInstr) (h : ins ∈ instrs n p a a') :
    ∃ d ∈ subNodes n p, ∃ t ∈ c7Targets p d a a', ins = (t, d, false) := by
  unfold instrs at h
  rw [List.mem_flatMap] at h
  obtain ⟨d, hd, hins⟩ := h
  rw [List.mem_map] at hins
  obtain ⟨t, ht, rfl⟩ := hins
  exact ⟨d, Finset.mem_toList.1 hd, t, ht, rfl⟩

lemma c7_len (p d : ℕ) (a a' : Bool) : (c7Targets p d a a').length ≤ 3 := by
  cases a <;> cases a' <;> simp [c7Targets]

lemma instrs_len (n p : ℕ) (a a' : Bool) : (instrs n p a a').length ≤ 3 * (subNodes n p).card := by
  unfold instrs
  rw [List.length_flatMap]
  have h := List.sum_le_card_nsmul ((subNodes n p).toList.map
    (fun d => ((c7Targets p d a a').map (fun t => ((t, d, false) : XorInstr))).length)) 3
    (by intro x hx; rw [List.mem_map] at hx; obtain ⟨d, _, rfl⟩ := hx; simpa using c7_len p d a a')
  simp only [List.length_map, Finset.length_toList, smul_eq_mul] at h
  simpa [mul_comm] using h

lemma pbit_ne_zero {p : ℕ} (hp : p ≠ 0) : pbit p ≠ 0 := Nat.sub_ne_zero_of_lt (par_lt hp)

lemma card_sub_le (n p : ℕ) (hp : p ≠ 0) : (subNodes n p).card ≤ pbit p := by
  have hpos : 0 < pbit p := Nat.pos_of_ne_zero (pbit_ne_zero hp)
  calc (subNodes n p).card ≤ ((Finset.range (pbit p)).image (fun r => p + r)).card := by
        apply Finset.card_le_card
        intro d hd
        have h := (Finset.mem_filter.1 hd).2
        unfold InSub at h
        rw [Finset.mem_image]
        refine ⟨d % pbit p, Finset.mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
        have := Nat.mod_le d (pbit p)
        omega
    _ ≤ (Finset.range (pbit p)).card := Finset.card_image_le
    _ = pbit p := Finset.card_range _

lemma pairsN (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (m * 2), f i = ∑ i ∈ Finset.range m, (f (E i) + f (O i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp [E, O, mul_comm, add_assoc]

lemma sum_pbit (n : ℕ) : ∑ p ∈ Finset.range (2 ^ n), pbit p ≤ n * 2 ^ n := by
  induction n with
  | zero => simp [pbit, par]
  | succ n ih =>
    rw [pow_succ, pairsN]
    have : ∀ i ∈ Finset.range (2 ^ n), pbit (E i) + pbit (O i) = 2 * pbit i + 1 := by
      intro i _; rw [pbE, pbO]; simp [E, Nat.bit_false]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have e : (n + 1) * (2 ^ n * 2) = 2 * (n * 2 ^ n) + 2 ^ n + 2 ^ n := by ring
    have hc : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [e]; omega

lemma total_len (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) :
    ∑ p ∈ Finset.range (2 ^ n), (Urule n w data m p).length ≤ 3 * (2 ^ n * n) := by
  calc ∑ p ∈ Finset.range (2 ^ n), (Urule n w data m p).length
      ≤ ∑ p ∈ Finset.range (2 ^ n), 3 * pbit p := by
        apply Finset.sum_le_sum
        intro p hp
        unfold Urule
        split_ifs with h
        · have hp0 : p ≠ 0 := by intro e; apply h.1; rw [e]; rfl
          exact le_trans (instrs_len n p _ _) (Nat.mul_le_mul_left 3 (card_sub_le n p hp0))
        · simp
    _ = 3 * ∑ p ∈ Finset.range (2 ^ n), pbit p := by rw [Finset.mul_sum]
    _ ≤ 3 * (n * 2 ^ n) := Nat.mul_le_mul_left 3 (sum_pbit n)
    _ = 3 * (2 ^ n * n) := by ring

lemma load_gap (n : ℕ) (dLS : ℝ) (L : ℕ → ℝ) (hL : ∀ q, q + 1 < 2 ^ n → L (q + 1) + dLS ≤ L q) :
    ∀ t j, t + j < 2 ^ n → L (t + j) + j * dLS ≤ L t := by
  intro t j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have h1 := hL (t + j) (by omega)
    have h2 := ih (by omega)
    rw [show t + (j + 1) = t + j + 1 by ring]
    push_cast
    linarith

end W3T3


namespace W3F

open W3T3

variable {w : ℕ}

/-- A run segment: `k` executed instructions from `st` to `st'`, with data-word writes `ws`. -/
inductive Seg (n : ℕ) (P : CtrlProg) (s : ℕ → Word w) :
    ℕ → CtrlState w → CtrlState w → List ℕ → Prop
  | refl (st : CtrlState w) : Seg n P s 0 st st []
  | step (st st1 st2 : CtrlState w) (k : ℕ) (ws : List ℕ) :
      ctrlStep n P s st = some st1 → Seg n P s k st1 st2 ws →
      Seg n P s (k + 1) st st2 (writeTarget P st ++ ws)

lemma Seg.trans {n : ℕ} {P : CtrlProg} {s : ℕ → Word w} {k1 k2 : ℕ} {a b c : CtrlState w}
    {ws1 ws2 : List ℕ} (h1 : Seg n P s k1 a b ws1) (h2 : Seg n P s k2 b c ws2) :
    Seg n P s (k1 + k2) a c (ws1 ++ ws2) := by
  induction h1 with
  | refl st => simpa using h2
  | step st st1 st2 k ws hs _ ih =>
    have := Seg.step st st1 c (k + k2) (ws ++ ws2) hs (ih h2)
    rw [show k + 1 + k2 = k + k2 + 1 by ring, List.append_assoc]
    exact this

lemma Seg.one {n : ℕ} {P : CtrlProg} {s : ℕ → Word w} {st st1 : CtrlState w}
    (h : ctrlStep n P s st = some st1) : Seg n P s 1 st st1 (writeTarget P st) := by
  simpa using Seg.step st st1 st1 0 [] h (Seg.refl st1)

lemma run_seg {n : ℕ} {P : CtrlProg} {s : ℕ → Word w} {k : ℕ} {st st' : CtrlState w}
    {ws : List ℕ} (h : Seg n P s k st st' ws) (f : ℕ) :
    runEvent n P s (k + f) st = (k + (runEvent n P s f st').1, ws ++ (runEvent n P s f st').2.1,
      (runEvent n P s f st').2.2.1, (runEvent n P s f st').2.2.2) := by
  induction h generalizing f with
  | refl st => simp
  | step st st1 st2 k ws hs _ ih =>
    rw [show k + 1 + f = (k + f) + 1 by ring]
    simp only [runEvent, hs]
    rw [ih f]
    simp only [List.append_assoc]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    simp only
    ring

/-- The controller program: compute `par p`, `pbit p`, then for `d = p, …, p + pbit p - 1`
apply the three conditional word XORs of (C7) to the working copy. -/
def prog : CtrlProg :=
  [.const 3 1, .sub 4 0 3, .and 5 0 4, .sub 4 0 5, .add 6 0 4, .const 3 0, .add 7 0 3, .const 8 1,
   .jeq 1 3 11, .xor 9 7 4, .xorData 9 7 false,
   .jeq 2 3 14, .xor 9 7 5, .xorData 9 7 false,
   .jeq 1 3 18, .jeq 2 3 18, .xor 9 7 0, .xorData 9 7 false,
   .add 7 7 8, .jlt 7 6 8, .halt]

def bv (b : Bool) : ℕ := if b then 1 else 0

/-- Register contents inside the loop of event `p` at current node `d`. -/
def Good (p : ℕ) (b1 b2 : Bool) (d : ℕ) (r : ℕ → ℕ) : Prop :=
  r 0 = p ∧ r 1 = bv b1 ∧ r 2 = bv b2 ∧ r 3 = 0 ∧ r 4 = pbit p ∧ r 5 = par p ∧
    r 6 = p + pbit p ∧ r 7 = d ∧ r 8 = 1


lemma sub_mod (a b M : ℕ) (hb : b ≤ a) (ha : a < M) : (a + (M - b)) % M = a - b := by
  rw [show a + (M - b) = (a - b) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma par_le (p : ℕ) : par p ≤ p := Nat.and_le_left

lemma pbit_add_le (n p : ℕ) (hp0 : p ≠ 0) (hp : p < 2 ^ n) : p + pbit p ≤ 2 ^ n := by
  obtain ⟨b, k, rfl⟩ := exists_decomp hp0
  rw [(decomp b k).2.1]
  have hmod : 2 ^ b * (2 * k + 1) % 2 ^ b = 0 := Nat.mul_mod_right _ _
  have hbn : b < n := by
    by_contra hcon; push Not at hcon
    have h1 : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hcon
    have h2 : 2 ^ b ≤ 2 ^ b * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have := mul_block (2 ^ b * (2 * k + 1)) b (n - 1) hmod (by omega)
    (by rw [show n - 1 + 1 = n by omega]; exact hp)
  rwa [show n - 1 + 1 = n by omega] at this

lemma lt_wordMod (n x : ℕ) (hx : x ≤ 2 ^ n) : x < wordMod n := by
  unfold wordMod
  have : 2 ^ n < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- The setup instructions `0..7`. -/
lemma setup (n p : ℕ) (hp0 : p ≠ 0) (hp : p < 2 ^ n) (s : ℕ → Word w) (st : CtrlState w)
    (o : Bool × Bool) :
    ∃ S : CtrlState w, Seg n prog s 8 (startEvent st p o) S [] ∧ S.pc = 8 ∧
      Good p o.1 o.2 p S.reg ∧ S.dat = st.dat := by
  refine ⟨_, Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl
    (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl
    (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.refl _)))))))), rfl, ?_, rfl⟩
  have hM : 2 ^ n < wordMod n := lt_wordMod n (2 ^ n) le_rfl
  have hpM : p < wordMod n := by omega
  have h1 : 1 % wordMod n = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (p + (wordMod n - 1)) % wordMod n = p - 1 := sub_mod p 1 _ (by omega) hpM
  have hpar : par p ≤ p := par_le p
  have h3 : (p &&& (p - 1)) % wordMod n = par p :=
    (Nat.mod_eq_of_lt (lt_of_le_of_lt hpar hpM) : par p % wordMod n = par p)
  have h4 : par p % wordMod n = par p := Nat.mod_eq_of_lt (by omega)
  have h5 : (p + (wordMod n - par p)) % wordMod n = pbit p := by
    rw [sub_mod p (par p) _ hpar hpM]; rfl
  have hpb := pbit_add_le n p hp0 hp
  have h6 : (p + pbit p) % wordMod n = p + pbit p := Nat.mod_eq_of_lt (lt_wordMod n _ hpb)
  have h7 : (p + 0) % wordMod n = p := by rw [add_zero]; exact Nat.mod_eq_of_lt hpM
  have h8 : 0 % wordMod n = 0 := Nat.zero_mod _
  simp only [Good, startEvent, Function.update_apply]
  have h9 : p % wordMod n = p := Nat.mod_eq_of_lt hpM
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, bv]


/-- Canonical controller state inside the loop of event `p` at node `d`. -/
def LS (p : ℕ) (b1 b2 : Bool) (d : ℕ) (Rr Mm : ℕ → ℕ) (D : ℕ → Word w) (pc : ℕ) : CtrlState w :=
  ⟨pc, fun i => if i = 0 then p else if i = 1 then bv b1 else if i = 2 then bv b2 else
    if i = 3 then 0 else if i = 4 then pbit p else if i = 5 then par p else
    if i = 6 then p + pbit p else if i = 7 then d else if i = 8 then 1 else Rr i, Mm, D⟩

lemma body (n p d : ℕ) (b1 b2 : Bool) (Rr Mm : ℕ → ℕ) (D : ℕ → Word w) (s : ℕ → Word w)
    (h1 : (d ^^^ pbit p) % wordMod n = d ^^^ pbit p) (h2 : (d ^^^ par p) % wordMod n = d ^^^ par p)
    (h3 : (d ^^^ p) % wordMod n = d ^^^ p) :
    ∃ (k : ℕ) (st : CtrlState w) (ws : List ℕ), k ≤ 11 ∧
      Seg n prog s k (LS p b1 b2 d Rr Mm D 8) st ws ∧
      ws = c7Targets p d b1 b2 ∧ st.pc = 19 ∧ st.mem = Mm ∧
      (∀ i, i ≠ 7 → i ≠ 9 → st.reg i = (LS p b1 b2 d Rr Mm D 8).reg i) ∧
      st.reg 7 = (d + 1) % wordMod n ∧
      st.dat = ((c7Targets p d b1 b2).map (fun t => ((t, d, false) : XorInstr))).foldl
        (execInstr s) D := by
  cases b1 <;> cases b2
  · refine ⟨4, _, _, by norm_num, Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.refl _)))), ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [writeTarget, prog, LS, Function.update_apply, c7Targets, bv]
    · intro i hi7 hi9; simp [LS, Function.update_apply, hi7, hi9]
    · simp [LS, Function.update_apply]
    · simp [LS, Function.update_apply, execInstr, c7Targets]
  · refine ⟨6, _, _, by norm_num, Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.refl _)))))), ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [writeTarget, prog, LS, Function.update_apply, c7Targets, bv, h2]
    · intro i hi7 hi9; simp [LS, Function.update_apply, hi7, hi9]
    · simp [LS, Function.update_apply]
    · simp [LS, Function.update_apply, execInstr, c7Targets, h2]
  · refine ⟨7, _, _, by norm_num, Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.refl _))))))), ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [writeTarget, prog, LS, Function.update_apply, c7Targets, bv, h1]
    · intro i hi7 hi9; simp [LS, Function.update_apply, hi7, hi9]
    · simp [LS, Function.update_apply]
    · simp [LS, Function.update_apply, execInstr, c7Targets, h1]
  · refine ⟨11, _, _, le_rfl, Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.step _ _ _ _ _ rfl (Seg.refl _))))))))))), ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [writeTarget, prog, LS, Function.update_apply, c7Targets, bv, h1, h2, h3]
    · intro i hi7 hi9; simp [LS, Function.update_apply, hi7, hi9]
    · simp [LS, Function.update_apply]
    · simp [LS, Function.update_apply, execInstr, c7Targets, h1, h2, h3]


lemma toLS (p : ℕ) (b1 b2 : Bool) (d : ℕ) (st : CtrlState w) (hG : Good p b1 b2 d st.reg) :
    st = LS p b1 b2 d st.reg st.mem st.dat st.pc := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hG
  cases st with
  | mk pc reg mem dat =>
    simp only [LS, CtrlState.mk.injEq, true_and, and_true]
    funext i
    split_ifs with e0 e1 e2 e3 e4 e5 e6 e7 e8 <;> subst_vars <;> first | assumption | rfl

lemma step_jlt (n p d : ℕ) (s : ℕ → Word w) (st : CtrlState w) (hpc : st.pc = 19)
    (h6 : st.reg 6 = p + pbit p) (h7 : st.reg 7 = d + 1) :
    ctrlStep n prog s st = some { st with pc := if d + 1 < p + pbit p then 8 else 20 } := by
  cases st with
  | mk pc reg mem dat =>
    simp only at hpc h6 h7
    subst hpc
    simp [ctrlStep, prog, h6, h7]

lemma step_halt (n : ℕ) (s : ℕ → Word w) (st : CtrlState w) (hpc : st.pc = 20) :
    ctrlStep n prog s st = some { st with pc := 21 } := by
  cases st with
  | mk pc reg mem dat =>
    simp only at hpc
    subst hpc
    rfl

lemma step_stop (n : ℕ) (s : ℕ → Word w) (st : CtrlState w) (hpc : st.pc = 21) :
    ctrlStep n prog s st = none := by
  cases st with
  | mk pc reg mem dat =>
    simp only at hpc
    subst hpc
    rfl

lemma loop (n p : ℕ) (b1 b2 : Bool) (s : ℕ → Word w)
    (hmods : ∀ d, p ≤ d → d < p + pbit p → (d ^^^ pbit p) % wordMod n = d ^^^ pbit p ∧
      (d ^^^ par p) % wordMod n = d ^^^ par p ∧ (d ^^^ p) % wordMod n = d ^^^ p ∧
      (d + 1) % wordMod n = d + 1) :
    ∀ j d (st : CtrlState w), st.pc = 8 → Good p b1 b2 d st.reg → p ≤ d → d + j = p + pbit p →
      0 < j → ∃ (k : ℕ) (st' : CtrlState w) (ws : List ℕ), k ≤ 12 * j ∧ Seg n prog s k st st' ws ∧
        st'.pc = 20 ∧ ws = (List.range' d j).flatMap (fun d' => c7Targets p d' b1 b2) ∧
        st'.dat = ((List.range' d j).flatMap (fun d' => (c7Targets p d' b1 b2).map
          (fun t => ((t, d', false) : XorInstr)))).foldl (execInstr s) st.dat := by
  intro j
  induction j with
  | zero => intro d st _ _ _ _ h; omega
  | succ j ih =>
    intro d st hpc hG hpd hdj _
    have hdlt : d < p + pbit p := by omega
    obtain ⟨m1, m2, m3, m4⟩ := hmods d hpd hdlt
    rw [toLS p b1 b2 d st hG, hpc]
    obtain ⟨k1, st1, ws1, hk1, hseg1, hws1, hpc1, hmem1, hreg1, h71, hdat1⟩ :=
      body n p d b1 b2 st.reg st.mem st.dat s m1 m2 m3
    rw [m4] at h71
    have h61 : st1.reg 6 = p + pbit p := by
      rw [hreg1 6 (by norm_num) (by norm_num)]; simp [LS]
    have hj := step_jlt n p d s st1 hpc1 h61 h71
    have hseg2 := Seg.one hj
    have hwt : writeTarget prog st1 = [] := by
      cases st1 with
      | mk pc reg mem dat => simp only at hpc1; subst hpc1; rfl
    rw [hwt] at hseg2
    by_cases hlast : d + 1 < p + pbit p
    · -- more iterations
      have hpc2 : ({ st1 with pc := if d + 1 < p + pbit p then 8 else 20 } : CtrlState w).pc = 8 := by
        simp [hlast]
      have hG2 : Good p b1 b2 (d + 1)
          ({ st1 with pc := if d + 1 < p + pbit p then 8 else 20 } : CtrlState w).reg := by
        simp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h71, ?_⟩ <;>
          (rw [hreg1 _ (by norm_num) (by norm_num)]; simp [LS])
      have hj1 : 0 < j := by omega
      obtain ⟨k2, st3, ws2, hk2, hseg3, hpc3, hws2, hdat3⟩ :=
        ih (d + 1) _ hpc2 hG2 (by omega) (by omega) hj1
      refine ⟨k1 + 1 + k2, st3, ws1 ++ [] ++ ws2, by nlinarith, (hseg1.trans hseg2).trans hseg3,
        hpc3, ?_, ?_⟩
      · rw [hws1, hws2, List.range'_succ, List.flatMap_cons]; simp
      · rw [hdat3, List.range'_succ, List.flatMap_cons, List.foldl_append]
        simp only
        rw [hdat1]
        rfl
    · have hd1 : d + 1 = p + pbit p := by omega
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨k1 + 1, _, ws1 ++ [], by omega, hseg1.trans hseg2, by simp [hlast], ?_, ?_⟩
      · rw [hws1]; simp
      · simp only
        rw [hdat1]
        simp [LS]


lemma exec_list (n p : ℕ) (hpar : par p ≠ 0) (a a' : Bool) (s : ℕ → Word w) :
    ∀ (D : List ℕ) (cur : ℕ → Word w), (∀ d ∈ D, d ∈ subNodes n p) →
      (D.flatMap (fun d => (c7Targets p d a a').map (fun t => ((t, d, false) : XorInstr)))).foldl
        (execInstr s) cur =
      fun t => cur t + (D.map (fun d => (((c7Targets p d a a').count t : ℕ) : ZMod 2) • cur d)).sum := by
  intro D
  induction D with
  | nil => intro cur _; funext t; simp
  | cons d D ih =>
    intro cur hD
    have hd : d ∈ subNodes n p := hD d List.mem_cons_self
    rw [List.flatMap_cons, List.foldl_append]
    have htd : ∀ t ∈ c7Targets p d a a', t ≠ d := by
      intro t ht
      have h1 := timely hpar hd ht
      have h2 := le_of_inSub (Finset.mem_filter.1 hd).2
      omega
    rw [exec_targets s cur d _ htd, ih _ (fun d' hd' => hD d' (List.mem_cons_of_mem _ hd'))]
    funext t
    have hcnt : ∀ d' ∈ D, ((c7Targets p d a a').count d' : ZMod 2) = 0 := by
      intro d' hd'
      have hd'' := hD d' (List.mem_cons_of_mem _ hd')
      have : (c7Targets p d a a').count d' = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have h1 := timely hpar hd hmem
        have h2 := le_of_inSub (Finset.mem_filter.1 hd'').2
        omega
      rw [this]; simp
    have hsum : (D.map (fun d' => (((c7Targets p d' a a').count t : ℕ) : ZMod 2) •
        (cur d' + (((c7Targets p d a a').count d' : ℕ) : ZMod 2) • cur d))) =
        D.map (fun d' => (((c7Targets p d' a a').count t : ℕ) : ZMod 2) • cur d') := by
      apply List.map_congr_left
      intro d' hd'
      rw [hcnt d' hd', zero_smul, add_zero]
    rw [hsum, List.map_cons, List.sum_cons, add_assoc]

lemma range_sub (n p : ℕ) (hp0 : p ≠ 0) (hp : p < 2 ^ n) :
    (List.range' p (pbit p)).toFinset = subNodes n p := by
  obtain ⟨b, k, rfl⟩ := exists_decomp hp0
  have hpb := pbit_add_le n _ hp0 hp
  ext d
  rw [List.mem_toFinset, List.mem_range'_1, subNodes, Finset.mem_filter, Finset.mem_range,
    inSub_iff, (decomp b k).2.1]
  rw [(decomp b k).2.1] at hpb
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, d - 2 ^ b * (2 * k + 1), by omega, by omega⟩
  · rintro ⟨_, r, hr, rfl⟩
    omega

lemma runEvent_stopped (n : ℕ) (s : ℕ → Word w) (st : CtrlState w) (hpc : st.pc = 21) (f : ℕ) :
    runEvent n prog s f st = (0, [], st, true) := by
  cases f with
  | zero => simp [runEvent, step_stop n s st hpc]
  | succ f => simp [runEvent, step_stop n s st hpc]

lemma event (n p : ℕ) (hp0 : p ≠ 0) (hpar : par p ≠ 0) (hp : p < 2 ^ n) (s : ℕ → Word w)
    (st : CtrlState w) (o : Bool × Bool) :
    (runEvent n prog s (21 * pbit p) (startEvent st p o)).1 ≤ 21 * pbit p ∧
    (runEvent n prog s (21 * pbit p) (startEvent st p o)).2.1 =
      (List.range' p (pbit p)).flatMap (fun d => c7Targets p d o.1 o.2) ∧
    (runEvent n prog s (21 * pbit p) (startEvent st p o)).2.2.1.dat = c7Update n p o.1 o.2 st.dat ∧
    (runEvent n prog s (21 * pbit p) (startEvent st p o)).2.2.2 = true := by
  have hpb := pbit_add_le n p hp0 hp
  have hpb1 : 1 ≤ pbit p := Nat.one_le_iff_ne_zero.mpr (pbit_ne_zero hp0)
  obtain ⟨S, hseg0, hpc0, hG0, hdat0⟩ := setup n p hp0 hp s st o
  have hmods : ∀ d, p ≤ d → d < p + pbit p → (d ^^^ pbit p) % wordMod n = d ^^^ pbit p ∧
      (d ^^^ par p) % wordMod n = d ^^^ par p ∧ (d ^^^ p) % wordMod n = d ^^^ p ∧
      (d + 1) % wordMod n = d + 1 := by
    intro d h1 h2
    have hsub : InSub p d := by
      obtain ⟨b, k, hbk⟩ := exists_decomp hp0
      subst hbk
      rw [inSub_iff]
      rw [(decomp b k).2.1] at h2
      exact ⟨d - 2 ^ b * (2 * k + 1), by omega, by omega⟩
    obtain ⟨x1, x2, x3⟩ := below p d hpar hsub
    exact ⟨Nat.mod_eq_of_lt (lt_wordMod n _ (by omega)), Nat.mod_eq_of_lt (lt_wordMod n _ (by omega)),
      Nat.mod_eq_of_lt (lt_wordMod n _ (by omega)), Nat.mod_eq_of_lt (lt_wordMod n _ (by omega))⟩
  obtain ⟨k, S', ws, hk, hseg1, hpc1, hws, hdat1⟩ :=
    loop n p o.1 o.2 s hmods (pbit p) p S hpc0 hG0 le_rfl rfl hpb1
  have hseg2 := Seg.one (step_halt n s S' hpc1)
  have hwt : writeTarget prog S' = [] := by
    cases S' with
    | mk pc reg mem dat => simp only at hpc1; subst hpc1; rfl
  rw [hwt] at hseg2
  have hall := (hseg0.trans hseg1).trans hseg2
  have hrun := run_seg hall (21 * pbit p - (8 + k + 1))
  rw [show 8 + k + 1 + (21 * pbit p - (8 + k + 1)) = 21 * pbit p by omega] at hrun
  rw [hrun, runEvent_stopped n s _ rfl]
  simp only [and_true]
  refine ⟨by omega, by rw [hws]; simp, ?_⟩
  rw [hdat1, hdat0, exec_list n p hpar o.1 o.2 s _ st.dat (fun d hd => by
    rw [← range_sub n p hp0 hp]; exact List.mem_toFinset.2 hd)]
  funext t
  unfold c7Update
  rw [← range_sub n p hp0 hp, List.sum_toFinset _ List.nodup_range']


lemma card_sub_eq (n p : ℕ) (hp0 : p ≠ 0) (hp : p < 2 ^ n) : (subNodes n p).card = pbit p := by
  rw [← range_sub n p hp0 hp, List.toFinset_card_of_nodup List.nodup_range', List.length_range']

def stepLog (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) (fuel : ℕ → ℕ)
    (L : CtrlLog w) (p : ℕ) : CtrlLog w :=
  let r := runEvent n prog (skewData data) (fuel p) (startEvent L.final p (m p))
  { final := r.2.2.1, work := Function.update L.work p r.1,
    writes := Function.update L.writes p r.2.1, halted := Function.update L.halted p r.2.2.2 }

lemma keep_log (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) (fuel : ℕ → ℕ) :
    ∀ (E : List ℕ) (L1 : CtrlLog w) (q : ℕ), q ∉ E →
      (E.foldl (stepLog n w data m fuel) L1).work q = L1.work q ∧
      (E.foldl (stepLog n w data m fuel) L1).writes q = L1.writes q ∧
      (E.foldl (stepLog n w data m fuel) L1).halted q = L1.halted q := by
  intro E
  induction E with
  | nil => intro L1 q _; simp
  | cons e E ih =>
    intro L1 q hq
    have hqe : q ≠ e := fun h => hq (h ▸ List.mem_cons_self)
    simp only [List.foldl_cons]
    obtain ⟨a1, a2, a3⟩ := ih (stepLog n w data m fuel L1 e) q (fun h => hq (List.mem_cons_of_mem _ h))
    refine ⟨?_, ?_, ?_⟩
    · rw [a1]; simp [stepLog, Function.update_of_ne hqe]
    · rw [a2]; simp [stepLog, Function.update_of_ne hqe]
    · rw [a3]; simp [stepLog, Function.update_of_ne hqe]

lemma fold_log (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) :
    ∀ (E : List ℕ) (L0 : CtrlLog w), E.Nodup → (∀ p ∈ E, p ≠ 0 ∧ par p ≠ 0 ∧ p < 2 ^ n) →
      (E.foldl (stepLog n w data m (fun p => 21 * (subNodes n p).card)) L0).final.dat =
        E.foldl (fun cur p => c7Update n p (m p).1 (m p).2 cur) L0.final.dat ∧
      (∀ p ∈ E, (E.foldl (stepLog n w data m (fun p => 21 * (subNodes n p).card)) L0).work p
          ≤ 21 * pbit p ∧
        (E.foldl (stepLog n w data m (fun p => 21 * (subNodes n p).card)) L0).writes p =
          (List.range' p (pbit p)).flatMap (fun d => c7Targets p d (m p).1 (m p).2) ∧
        (E.foldl (stepLog n w data m (fun p => 21 * (subNodes n p).card)) L0).halted p = true) := by
  intro E
  induction E with
  | nil => intro L0 _ _; simp
  | cons p E ih =>
    intro L0 hnd hE
    obtain ⟨hp0, hpar, hp⟩ := hE p List.mem_cons_self
    have hpE : p ∉ E := (List.nodup_cons.1 hnd).1
    have hndE : E.Nodup := (List.nodup_cons.1 hnd).2
    simp only [List.foldl_cons]
    obtain ⟨e1, e2, e3, e4⟩ := event n p hp0 hpar hp (skewData data) L0.final (m p)
    obtain ⟨ihd, ihp⟩ := ih (stepLog n w data m (fun p => 21 * (subNodes n p).card) L0 p) hndE
      (fun q hq => hE q (List.mem_cons_of_mem _ hq))
    refine ⟨?_, ?_⟩
    · rw [ihd]
      congr 1
      simp only [stepLog]
      rw [card_sub_eq n p hp0 hp]
      exact e3
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq'
      · obtain ⟨k1, k2, k3⟩ := keep_log n w data m (fun p => 21 * (subNodes n p).card) E
          (stepLog n w data m (fun p => 21 * (subNodes n p).card) L0 q) q hpE
        rw [k1, k2, k3]
        simp only [stepLog, Function.update_self]
        rw [card_sub_eq n q hp0 hp]
        exact ⟨e1, e2, e4⟩
      · exact ihp q hq'


lemma events_facts (n : ℕ) : (events n).Nodup ∧ ∀ p ∈ events n, p ≠ 0 ∧ par p ≠ 0 ∧ p < 2 ^ n := by
  refine ⟨(nodup_preorderFrom n 0).filter _, ?_⟩
  intro p hp
  rw [events, List.mem_filter] at hp
  obtain ⟨hmem, hpar⟩ := hp
  have hpar' : par p ≠ 0 := by simpa using hpar
  refine ⟨?_, hpar', lt_of_mem_preorder n p hmem⟩
  intro h; apply hpar'; rw [h]; rfl

lemma ctrlRun_eq (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) :
    ctrlRun n prog data m (fun p => 21 * (subNodes n p).card) =
      (events n).foldl (stepLog n w data m (fun p => 21 * (subNodes n p).card))
        ⟨initState data, fun _ => 0, fun _ => [], fun _ => true⟩ := rfl

lemma fold_filter (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) :
    ∀ (l : List ℕ) (cur : ℕ → Word w), (∀ p ∈ l, p < 2 ^ n) →
      l.foldl (fun cur p => (Urule n w data m p).foldl (execInstr (skewData data)) cur) cur =
        (l.filter (fun p => decide (par p ≠ 0))).foldl
          (fun cur p => c7Update n p (m p).1 (m p).2 cur) cur := by
  intro l
  induction l with
  | nil => intro cur _; rfl
  | cons p l ih =>
    intro cur hl
    have hp : p < 2 ^ n := hl p List.mem_cons_self
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hpar : par p = 0
    · have hU : Urule n w data m p = [] := by simp [Urule, hpar]
      rw [hU]
      simp only [List.foldl_nil, hpar, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        if_false]
      exact ih cur (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    · have hU : Urule n w data m p = instrs n p (m p).1 (m p).2 := by simp [Urule, hpar, hp]
      rw [hU, exec_instrs n p hp hpar]
      simp only [ne_eq, hpar, not_false_eq_true, decide_true, if_true, List.foldl_cons]
      exact ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))

lemma final_dat (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool) :
    (ctrlRun n prog data m (fun p => 21 * (subNodes n p).card)).final.dat =
      runUpdates n (skewData data) (Urule n w data m) := by
  obtain ⟨hnd, hE⟩ := events_facts n
  rw [ctrlRun_eq, (fold_log n w data m (events n) _ hnd hE).1]
  unfold runUpdates
  rw [fold_filter n w data m (preorder n) _ (fun p hp => lt_of_mem_preorder n p hp)]
  rfl

end W3F

open W3T3 W3F in
theorem solution :
    (∃ C C' : ℕ, ∃ P : CtrlProg, ∀ (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool),
      let R := ctrlRun n P data m (fun p => C * (subNodes n p).card)
      (∀ p ∈ events n, R.halted p = true ∧ R.work p ≤ C * (subNodes n p).card) ∧
      ((events n).map R.work).sum ≤ C' * (2 ^ n * n) ∧
      (∀ p ∈ events n, ∀ t ∈ R.writes p, t < p) ∧
      (∀ x < 2 ^ n, qromOutput n m R.final.dat x = data x) ∧
      (∀ dLS dReact τ : ℝ, 0 ≤ dReact → 0 ≤ τ → dReact + (C : ℝ) * τ ≤ dLS →
        ∀ L I F : ℕ → ℝ, LoadsSpaced n dLS L → InjectedBeforeSubtree n I L →
          UpdateLatency n dReact τ R.work I F →
          ∀ p ∈ events n, ∀ t ∈ R.writes p, F p ≤ L t)) ∧
    (∀ (n w : ℕ) (data : ℕ → Word w) (c : Bool) (x : ℕ) (z : Word w), x < 2 ^ n →
      lookupMap (2 * 2 ^ n) (ctrlTable (2 ^ n) data) ((if c then 2 ^ n else 0) + x, z) =
        ((if c then 2 ^ n else 0) + x, (ctrlLookupMap (2 ^ n) data (c, x, z)).2.2)) := by
  refine ⟨⟨21, 21, prog, fun n w data m => ?_⟩, ?_⟩
  · intro R
    have hR : R = ctrlRun n prog data m (fun p => 21 * (subNodes n p).card) := rfl
    obtain ⟨hnd, hE⟩ := events_facts n
    have hfold := (fold_log n w data m (events n) ⟨initState data, fun _ => 0, fun _ => [], fun _ => true⟩
      hnd hE).2
    rw [← ctrlRun_eq, ← hR] at hfold
    have hwr : ∀ p ∈ events n, ∀ t ∈ R.writes p, t < p := by
      intro p hp t ht
      obtain ⟨hp0, hpar, hp2⟩ := hE p hp
      rw [(hfold p hp).2.1, List.mem_flatMap] at ht
      obtain ⟨d, hd, htd⟩ := ht
      have hd' : d ∈ subNodes n p := by rw [← range_sub n p hp0 hp2]; exact List.mem_toFinset.2 hd
      exact timely hpar hd' htd
    refine ⟨?_, ?_, hwr, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp0, _, hp2⟩ := hE p hp
      rw [card_sub_eq n p hp0 hp2]
      exact ⟨(hfold p hp).2.2, (hfold p hp).1⟩
    · calc ((events n).map R.work).sum ≤ ((events n).map (fun p => 21 * pbit p)).sum :=
            List.sum_le_sum (fun p hp => (hfold p hp).1)
        _ = 21 * ((events n).map pbit).sum := by
            rw [List.sum_map_mul_left]
        _ = 21 * ∑ p ∈ (events n).toFinset, pbit p := by rw [List.sum_toFinset _ hnd]
        _ ≤ 21 * ∑ p ∈ Finset.range (2 ^ n), pbit p := by
            apply Nat.mul_le_mul_left
            apply Finset.sum_le_sum_of_subset
            intro p hp
            exact Finset.mem_range.2 (hE p (List.mem_toFinset.1 hp)).2.2
        _ ≤ 21 * (n * 2 ^ n) := Nat.mul_le_mul_left 21 (sum_pbit n)
        _ = 21 * (2 ^ n * n) := by ring
    · intro x hx
      rw [hR, final_dat]
      exact correct n data m x hx
    · intro dLS dReact τ h0 hτ hC L I F hL hI hF p hp t ht
      obtain ⟨hp0, hpar, hp2⟩ := hE p hp
      have htp := hwr p hp t ht
      have hpb := pbit_add_le n p hp0 hp2
      have hpb1 : 1 ≤ pbit p := Nat.one_le_iff_ne_zero.mpr (pbit_ne_zero hp0)
      have hdmax : p + pbit p - 1 ∈ subNodes n p := by
        rw [← range_sub n p hp0 hp2]; exact List.mem_toFinset.2 (by rw [List.mem_range'_1]; omega)
      have hIp := hI p hp2 _ hdmax
      have hgap := load_gap n dLS L hL t (p + pbit p - 1 - t) (by omega)
      rw [show t + (p + pbit p - 1 - t) = p + pbit p - 1 by omega] at hgap
      have hFp := hF p hp
      have hW : (R.work p : ℝ) ≤ 21 * (pbit p : ℝ) := by exact_mod_cast (hfold p hp).1
      have hj : (pbit p : ℝ) ≤ ((p + pbit p - 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hpb1' : (1 : ℝ) ≤ (pbit p : ℝ) := by exact_mod_cast hpb1
      have hdLS : 0 ≤ dLS := by nlinarith
      have h1 : τ * (R.work p : ℝ) ≤ τ * (21 * (pbit p : ℝ)) := mul_le_mul_of_nonneg_left hW hτ
      have h2 : dReact ≤ dReact * (pbit p : ℝ) := by nlinarith
      have h3 : (pbit p : ℝ) * dLS ≤ ((p + pbit p - 1 - t : ℕ) : ℝ) * dLS :=
        mul_le_mul_of_nonneg_right hj hdLS
      have h4 : (pbit p : ℝ) * (dReact + 21 * τ) ≤ (pbit p : ℝ) * dLS :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hC) (by positivity)
      nlinarith
  · intro n w data c x z hx
    cases c
    · simp only [Bool.false_eq_true, if_false, zero_add, lookupMap, ctrlLookupMap, ctrlTable]
      have h1 : x < 2 * 2 ^ n := by omega
      rw [if_pos h1, if_neg (by omega)]
      simp
    · simp only [if_true, lookupMap, ctrlLookupMap, ctrlTable]
      have h1 : 2 ^ n + x < 2 * 2 ^ n := by omega
      rw [if_pos h1, if_pos ⟨by omega, h1⟩, if_pos hx]
      simp
