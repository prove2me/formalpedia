-- Prove2me | solution 1 for GMProbEnc.theorem_5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T09:05:10.140063+00:00
-- url     : https://prove2.me/submissions/5c7005e2-c7c5-4260-b253-9bced3d5db37
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_c4.hex_b2.Thm_GMProbEnc_signed_output_tests
import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial
open GMProbEnc PPADSIS.SubexpSIS Finset
noncomputable section
namespace Semantic
open Classical

structure Law (A : Type) where
  S : Finset A
  w : A → ℝ
  pos : ∀ a, 0 ≤ w a
  norm : ∑ a ∈ S, w a = 1

variable {A B : Type}
def E (p : Law A) (f : A → ℝ) := ∑ a ∈ p.S, p.w a * f a
lemma mono (p : Law A) {f g : A → ℝ} (h : ∀ a ∈ p.S, f a ≤ g a) : E p f ≤ E p g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (p.pos a)
lemma const (p : Law A) (x : ℝ) : E p (fun _ => x) = x := by
  rw [E,← sum_mul,p.norm,one_mul]
lemma plus (p : Law A) (f g : A → ℝ) :
    E p (fun a => f a + g a) = E p f + E p g := by simp [E,mul_add,sum_add_distrib]
lemma sub (p : Law A) (f g : A → ℝ) :
    E p (fun a => f a - g a) = E p f - E p g := by simp [E,mul_sub,sum_sub_distrib]
lemma scale (p : Law A) (c : ℝ) (f : A → ℝ) :
    E p (fun a => c * f a) = c * E p f := by
  simp only [E,mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma swap (p : Law A) (q : Law B) (f : A → B → ℝ) :
    E p (fun a => E q (f a)) = E q (fun b => E p (fun a => f a b)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma upper (p : Law A) {f : A → ℝ} {x : ℝ} (h : ∀ a ∈ p.S, f a ≤ x) : E p f ≤ x :=
  (mono p (g := fun _ => x) h).trans_eq (const p x)
lemma absE (p : Law A) (f : A → ℝ) : |E p f| ≤ E p (fun a => |f a|) := by
  unfold E
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun a _ => by rw [abs_mul,abs_of_nonneg (p.pos a)]

def view (μ : PMF A) (h : μ.support.Finite) : Law A :=
  ⟨h.toFinset,fun a => (μ a).toReal,fun _ => ENNReal.toReal_nonneg,by
    have ht : (∑' a, μ a) = ∑ a ∈ h.toFinset, μ a := tsum_eq_sum fun a ha =>
      (μ.apply_eq_zero_iff a).mpr (by simpa using ha)
    rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a),← ht,μ.tsum_coe,ENNReal.toReal_one]⟩

@[simp] lemma mem (μ : PMF A) (h : μ.support.Finite) (a : A) :
    a ∈ (view μ h).S ↔ a ∈ μ.support := by simp [view]

def I (p : Prop) : ℝ := if p then 1 else 0
lemma probE (μ : PMF A) (h : μ.support.Finite) (f : A → Prop) :
    prob μ f = E (view μ h) (fun a => I (f a)) := by
  rw [prob,PMF.toOuterMeasure_apply,tsum_eq_sum (s := h.toFinset)]
  · rw [ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro a _
      by_cases ha : f a <;> simp [view,Set.indicator,I,ha]
    intro a _
    by_cases ha : f a <;> simp [Set.indicator,ha,μ.apply_ne_top]
  intro a ha
  have hz := (μ.apply_eq_zero_iff a).mpr (by simpa using ha)
  simp [Set.indicator,hz]

lemma coinFin {ι : Type} {code : ι → List Bool} (A : CoinAlg code) (x : ι) :
    (coinAlgLaw A x).support.Finite := by
  simp only [coinAlgLaw,coinLaw,PMF.support_map]
  exact ((Set.toFinite _).image _).image _
lemma lvFin {ι : Type} {code : ι → List Bool} (A : LVAlg code) (x : ι) :
    (A.law x).support.Finite := by
  unfold LVAlg.law
  split
  · rw [PMF.support_map,PMF.support_filter]
    exact ((coinFin A.trial x).subset Set.inter_subset_right).image _
  simp
def keys (P : PKC) (k : ℕ) := view (P.keyLaw k) (by
  simp only [PKC.keyLaw,PKC.pairLaw,PMF.support_map]
  exact ((lvFin P.gen k).image _).image _)
def msgs (M : MsgGen) (k : ℕ) := view (M.law k) (coinFin M.alg k)
def enc (P : PKC) (e m : List Bool) := view (P.encLaw e m) (lvFin P.enc (e,m))

abbrev Str := List Bool
def hard {l : ℕ} (f : Fin l → Bool) : Circuit 1 l where
  gates := [.not 0, .and 0 1, .not 2]
  out i := if f i then 3 else 2
  wf_gates := by
    intro j h
    simp at h
    interval_cases j <;> simp [Gate.args]
  wf_out := by intro i; split <;> decide

lemma hard_eval {l : ℕ} (f : Fin l → Bool) (x : Str) :
    (hard f).evalStr x = List.ofFn f := by
  unfold Circuit.evalStr
  congr 1
  funext i
  simp [Circuit.eval,hard,wireValues,Gate.eval,List.ofFn_succ]
  cases f i <;> cases wires 1 x 0 <;> simp

lemma finder (l : ℕ) (m u : Str) (hm : m.length = l) (hu : u.length = l) :
    ∃ F : MsgFinder l, F.2.size = 3 ∧ ∀ y : Str,
      (F.2.evalStr y).take l = m ∧ (F.2.evalStr y).drop l = u := by
  have hz : (m++u).length = l+l := by simp [hm,hu]
  let f : Fin (l+l) → Bool := fun i => (m++u).get (Fin.cast hz.symm i)
  have hf : List.ofFn f = m++u := by
    apply List.ext_getElem
    · simp [hz]
    intro i hi hj
    simp [f]
  refine ⟨⟨1,hard f⟩,rfl,fun y => ?_⟩
  rw [hard_eval,hf,← hm]
  simp

lemma uniform {N : Set ℕ} {P : PKC} {M : MsgGen} (h : PolySecureWrt N P M)
    (hm : M.IsMG) (B U : ℕ[X]) (hu : PosPoly U) :
    EventuallyIn N fun k => ∀ T : LineTapper, T.2.size ≤ B.eval k →
      ∀ m ∈ (M.law k).support, ∀ u ∈ (M.law k).support,
      prob (P.keyLaw k) (fun e => Distinguishes P k T U e m u) ≤ recip U k := by
  let good (k : ℕ) (T : LineTapper) := T.2.size ≤ B.eval k ∧
    ∃ m ∈ (M.law k).support, ∃ u ∈ (M.law k).support,
      prob (P.keyLaw k) (fun e => Distinguishes P k T U e m u) > recip U k
  let T := fun k => if h : ∃ t, good k t then h.choose else
    (⟨1,hard (fun _ => false)⟩ : LineTapper)
  have ht : ∀ k, (T k).2.size < (B+4).eval k := by
    intro k
    have he : (B+4).eval k = B.eval k + 4 := by simp
    rw [he]
    unfold T
    by_cases hh : ∃ t, good k t
    · rw [dif_pos hh]; exact lt_of_le_of_lt hh.choose_spec.1 (by omega)
    rw [dif_neg hh]
    change 3 < B.eval k + 4
    omega
  obtain ⟨K,hK⟩ := h (B+4) U U hu hu T ht 3
  refine ⟨K,?_⟩
  intro k hk hl t hb m hm' u hu'
  by_contra! hbad
  have hex : ∃ t, good k t := ⟨t,hb,m,hm',u,hu',hbad⟩
  have hg : good k (T k) := by unfold T; rw [dif_pos hex]; exact hex.choose_spec
  obtain ⟨m,hmm,u,huu,hp⟩ := hg.2
  obtain ⟨F,hF,hout⟩ := finder _ m u (hm.2 k m hmm) (hm.2 k u huu)
  have hs : FinderSucceeds P M k (T k) U U F := by
    simpa only [FinderSucceeds,(hout _).1,(hout _).2,hmm,huu,true_and] using hp
  have := hK k hk hl F hs
  simp [hF] at this

variable (P : PKC) (M : MsgGen) (k : ℕ)
def hit (C : AnyCircuit) (e v α : Str) := I (C.2.2.evalStr (advInput e α) = v)
def rate (C : AnyCircuit) (e m v : Str) := E (enc P e m) (hit C e v)

lemma success (f : Str → Str) (C : AnyCircuit) (e : Str) :
    semSuccess P M k f C e = E (msgs M k) (fun m => rate P C e m (f m)) := by
  unfold semSuccess prob
  rw [PMF.toOuterMeasure_bind_apply,tsum_eq_sum (s := (msgs M k).S)]
  · rw [ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro m _
      rw [ENNReal.toReal_mul,PMF.toOuterMeasure_map_apply]
      have he := probE (P.encLaw e m) (lvFin P.enc (e,m))
        (fun α => C.2.2.evalStr (advInput e α) = f m)
      exact congrArg (fun z => ((M.law k) m).toReal * z) he
    intro m _
    apply ENNReal.mul_ne_top ((M.law k).apply_ne_top m)
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  intro m hm
  rw [(M.law k).apply_eq_zero_iff m |>.mpr (fun ha => hm ((mem (M.law k) (coinFin M.alg k) m).mpr ha)),zero_mul]

lemma base (C : AnyCircuit) (e u : Str) (f : Str → Str) (d : ℝ)
    (h : ∀ v, prob (M.law k) (fun m => f m = v) + d < semSuccess P M k f C e) :
    E (msgs M k) (fun m => rate P C e u (f m)) + d ≤ semSuccess P M k f C e := by
  unfold rate
  rw [swap (msgs M k) (enc P e u) (fun m α => hit C e (f m) α)]
  apply le_sub_iff_add_le.mp
  apply upper
  intro α _
  have hv := h (C.2.2.evalStr (advInput e α))
  rw [probE _ (show (M.law k).support.Finite from coinFin M.alg k)] at hv
  apply le_sub_iff_add_le.mpr
  simpa only [hit,eq_comm,msgs] using hv.le

lemma tap (T : LineTapper) (e m : Str) :
    tapProb P T e m = E (enc P e m) (fun α => I (T.2.bit (advInput e α) = true)) :=
  probE (P.encLaw e m) (lvFin P.enc (e,m)) _

lemma tap01 (T : LineTapper) (e m : Str) : 0 ≤ tapProb P T e m ∧ tapProb P T e m ≤ 1 := by
  rw [tap]
  constructor
  · apply sum_nonneg
    intro α _
    apply mul_nonneg ((enc P e m).pos _)
    dsimp only [I]; split <;> norm_num
  apply upper
  intro α _
  dsimp only [I]; split <;> norm_num

lemma tapMean (T : LineTapper) (m u : Str) (U : ℕ[X])
    (h : prob (P.keyLaw k) (fun e => Distinguishes P k T U e m u) ≤ recip U k) :
    E (keys P k) (fun e => |tapProb P T e m - tapProb P T e u|) ≤ 2 * recip U k := by
  let g := fun e => I (Distinguishes P k T U e m u)
  have hg : E (keys P k) g ≤ recip U k := by
    have hf : (P.keyLaw k).support.Finite := by
      unfold PKC.keyLaw PKC.pairLaw
      rw [PMF.support_map,PMF.support_map]
      exact ((lvFin P.gen k).image _).image _
    rw [probE _ hf] at h
    exact h
  apply le_trans (b := E (keys P k) (fun e => g e + recip U k))
  · apply mono
    intro e _
    dsimp only [g,I,Distinguishes]
    split
    · have := tap01 P T e m
      have := tap01 P T e u
      have hz : 0 ≤ recip U k := by unfold recip; positivity
      rw [abs_le]; constructor <;> linarith [tap01 P T e m,tap01 P T e u]
    next h => linarith
  rw [plus,const]; linarith

lemma mMem (m : Str) : m ∈ (msgs M k).S ↔ m ∈ (M.law k).support :=
  mem (M.law k) (coinFin M.alg k) m
lemma kFin : (P.keyLaw k).support.Finite := by
  unfold PKC.keyLaw PKC.pairLaw
  rw [PMF.support_map,PMF.support_map]
  exact ((lvFin P.gen k).image _).image _
lemma kMem (e : Str) : e ∈ (keys P k).S ↔ e ∈ (P.keyLaw k).support :=
  mem (P.keyLaw k) (kFin P k) e

variable {r : ℕ} (D : Law (Fin r)) (T : Fin r → LineTapper) (s : Str → Fin r → ℝ)
def sign (T : LineTapper) (e α : Str) : ℝ :=
  if T.2.bit (advInput e α) = true then 1 else -1

lemma expandRate (C : AnyCircuit) (e m v : Str)
    (h : ∀ α ∈ (P.encLaw e m).support, hit C e v α =
      E D (fun i => s v i * sign (T i) e α)) :
    rate P C e m v = E D (fun i => s v i * (2 * tapProb P (T i) e m - 1)) := by
  have eq : rate P C e m v = E (enc P e m) (fun α => E D (fun i => s v i * sign (T i) e α)) := by
    apply sum_congr rfl
    intro α ha
    rw [h α ((mem (P.encLaw e m) (lvFin P.enc (e,m)) α).mp ha)]
  rw [eq,swap (enc P e m) D (fun α i => s v i * sign (T i) e α)]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [scale,tap]
  have z : sign (T i) e = fun α => 2 * I ((T i).2.bit (advInput e α) = true) - 1 := by
    ext α
    unfold sign I
    split_ifs <;> norm_num
  simp only [z,sub,scale,const]

lemma rateGap (C : AnyCircuit) (e m u v : Str)
    (hs : ∀ v i, |s v i| ≤ 1)
    (h : ∀ z ∈ (M.law k).support, rate P C e z v =
      E D (fun i => s v i * (2 * tapProb P (T i) e z - 1)))
    (hm : m ∈ (M.law k).support) (hu : u ∈ (M.law k).support) :
    rate P C e m v - rate P C e u v ≤
      E D (fun i => 2 * |tapProb P (T i) e m - tapProb P (T i) e u|) := by
  rw [h m hm,h u hu,← sub]
  apply mono
  intro i _
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hs v i)).trans
  rw [show ∀ a b : ℝ, 2*a-1-(2*b-1) = 2*(a-b) by intros; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
end Semantic
open Semantic
open Classical in
theorem solution (N' : Set ℕ) (Pk : MsgGen → PKC)
    (hPk : ∀ MG : MsgGen, MG.IsMG → (Pk MG).IsPKCFor N' MG) (hsec : PolySecure N' Pk) :
    SemSecure N' Pk := by
  intro M hm f P Q hp hq R
  let A := Pk M
  have ha := hPk M hm
  obtain ⟨B,hB⟩ := signed_output_tests A M ha.1 ha.2.1 hm R
  let U := 8 * P * Q
  have heval (k : ℕ) : U.eval k = 8 * P.eval k * Q.eval k := by simp [U]
  have hu : PosPoly U := by
    intro k
    rw [heval]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (hp k)) (hq k)
  obtain ⟨K,hK⟩ := uniform (hsec M hm) hm B U hu
  refine ⟨K,?_⟩
  intro k hk hlarge C hcomp
  by_contra! hsize
  obtain ⟨r,T,w,s,ht,hw,hw1,hs,hrep⟩ := hB k C hsize
  let D : Law (Fin r) := ⟨univ,w,hw,hw1⟩
  obtain ⟨S,hS,hsucc⟩ := hcomp
  obtain ⟨u,hu'⟩ := (M.law k).support_nonempty
  let gap := fun (e m : Str) (i : Fin r) => 2 * |tapProb A (T i) e m - tapProb A (T i) e u|
  have localGap (e : Str) (he : e ∈ (keys A k).S) :
      recip Q k * I (e ∈ S) ≤ E (msgs M k) (fun m => E D (gap e m)) := by
    by_cases h : e ∈ S
    · rw [I,if_pos h,mul_one]
      have he' := (kMem A k e).mp he
      have hbase := base A M k C e u (f k e) (recip Q k) (hsucc e h he')
      rw [success] at hbase
      apply le_trans (le_sub_iff_add_le'.mpr hbase)
      rw [← Semantic.sub]
      apply mono
      intro m hm'
      apply rateGap A M k D T s C e m u (f k e m) hs _ ((mMem M k m).mp hm') hu'
      intro z hz
      apply expandRate
      intro α hα
      have hh := hrep e he' z hz α hα (f k e m)
      change I (C.2.2.evalStr (advInput e α) = f k e m) = _
      by_cases hy : C.2.2.evalStr (advInput e α) = f k e m <;>
        simpa only [I,hy,if_true,if_false,E,D,sign] using hh
    rw [I,if_neg h,mul_zero]
    apply sum_nonneg
    intro m _
    apply mul_nonneg ((msgs M k).pos m)
    apply sum_nonneg
    intro i _
    exact mul_nonneg (D.pos i) (mul_nonneg (by norm_num) (abs_nonneg _))
  have hmean := mono (keys A k) localGap
  rw [scale,swap (keys A k) (msgs M k) (fun e m => E D (gap e m))] at hmean
  have hupper : recip Q k * E (keys A k) (fun e => I (e ∈ S)) ≤ 4 * recip U k := by
    apply hmean.trans
    apply upper
    intro m hmem
    rw [swap (keys A k) D (fun e i => gap e m i)]
    apply upper
    intro i _
    have ht' := tapMean A k (T i) m u U
      (hK k hk hlarge _ (ht i) m ((mMem M k m).mp hmem) u hu')
    unfold gap
    rw [scale]
    linarith
  have hl : recip P k ≤ E (keys A k) (fun e => I (e ∈ S)) := by
    rw [← show prob (A.keyLaw k) (fun e => e ∈ S) = E (keys A k) (fun e => I (e ∈ S))
        from probE _ (kFin A k) _]
    exact hS
  have hp' := hp k
  have hq' := hq k
  have hbad := (mul_le_mul_of_nonneg_left hl (show 0 ≤ recip Q k by unfold recip; positivity)).trans hupper
  unfold recip at hbad
  rw [heval] at hbad
  push_cast at hbad
  field_simp at hbad
  norm_num at hbad
end
