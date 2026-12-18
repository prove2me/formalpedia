-- Prove2me | solution 1 for TrapClifford.lemma_2_16
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T22:29:53.177482+00:00
-- url     : https://prove2.me/submissions/7e9122b4-39e6-4363-82f7-81784eae586c

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

open TrapClifford

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace L216

variable {F : Type} [Field F]

/-- Wire values of a construction. -/
def W (b : Bld F) (x : List F) : List F := b.gates.foldl (fun ws g => ws ++ [g.val ws]) x

lemma foldl_wires_length (gs : List (LGate F)) (init : List F) :
    (gs.foldl (fun ws g => ws ++ [g.val ws]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih]; omega

lemma foldl_wires_prefix (gs : List (LGate F)) (init : List F) :
    init <+: gs.foldl (fun ws g => ws ++ [g.val ws]) init := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact (List.prefix_append init [g.val init]).trans (ih _)

lemma W_length (b : Bld F) (x : List F) : (W b x).length = x.length + b.gates.length :=
  foldl_wires_length _ _

lemma W_append (b : Bld F) (more : List (LGate F)) (x : List F) :
    W ⟨b.nIn, b.gates ++ more⟩ x = more.foldl (fun ws g => ws ++ [g.val ws]) (W b x) := by
  simp [W, List.foldl_append]

lemma W_emit (b : Bld F) (g : LGate F) (x : List F) :
    W (b.emit g).1 x = W b x ++ [g.val (W b x)] := by
  simp [Bld.emit, W, List.foldl_append]

lemma getD_prefix {l l' : List F} (h : l <+: l') {i : ℕ} (hi : i < l.length) :
    l'.getD i 0 = l.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Extension of constructions: same inputs, more gates. -/
def Ext (b b' : Bld F) : Prop := b'.nIn = b.nIn ∧ ∃ more, b'.gates = b.gates ++ more

lemma Ext.refl (b : Bld F) : Ext b b := ⟨rfl, [], by simp⟩

lemma Ext.trans {b b' b'' : Bld F} (h₁ : Ext b b') (h₂ : Ext b' b'') : Ext b b'' := by
  obtain ⟨h1, m1, hm1⟩ := h₁
  obtain ⟨h2, m2, hm2⟩ := h₂
  exact ⟨h2.trans h1, m1 ++ m2, by rw [hm2, hm1, List.append_assoc]⟩

lemma Ext.emit (b : Bld F) (g : LGate F) : Ext b (b.emit g).1 := ⟨rfl, [g], rfl⟩

lemma Ext.prefix {b b' : Bld F} (h : Ext b b') (x : List F) : W b x <+: W b' x := by
  obtain ⟨h1, more, hm⟩ := h
  have : b' = ⟨b.nIn, b.gates ++ more⟩ := by
    cases b'; simp only at h1 hm; subst h1; subst hm; rfl
  rw [this, W_append]
  exact foldl_wires_prefix _ _

lemma Ext.val {b b' : Bld F} (h : Ext b b') (x : List F) {i : ℕ} (hi : i < (W b x).length) :
    (W b' x).getD i 0 = (W b x).getD i 0 := getD_prefix (h.prefix x) hi

lemma next_eq (b : Bld F) (x : List F) (hx : x.length = b.nIn) : (W b x).length = b.next := by
  rw [W_length, hx]; rfl

/-- Value read by a wire of a construction. -/
abbrev V (b : Bld F) (x : List F) (i : ℕ) : F := (W b x).getD i 0

lemma emit_val (b : Bld F) (g : LGate F) (x : List F) (hx : x.length = b.nIn) :
    V (b.emit g).1 x (b.emit g).2 = g.val (W b x) := by
  show (W (b.emit g).1 x).getD (b.emit g).2 0 = _
  rw [W_emit]
  have e : (b.emit g).2 = b.next := rfl
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [next_eq b x hx])]
  simp [next_eq b x hx]

/-- Semantics of `linComb` on input wires. -/
lemma linComb_spec (b : Bld F) (x : List F) (hx : x.length = b.nIn)
    (terms : List (F × ℕ)) (ht : ∀ t ∈ terms, t.2 < x.length) :
    Ext b (b.linComb terms).1 ∧ (b.linComb terms).2 < (b.linComb terms).1.next ∧
      V (b.linComb terms).1 x (b.linComb terms).2 =
        (terms.map fun t => t.1 * x.getD t.2 0).sum := by
  have hinp : ∀ (b' : Bld F), Ext b b' → ∀ j, j < x.length → V b' x j = x.getD j 0 := by
    intro b' hb' j hj
    have h0 : W b x = W b x := rfl
    have hpre : x <+: W b x := by
      unfold W; exact foldl_wires_prefix _ _
    calc V b' x j = (W b x).getD j 0 := hb'.val x (by rw [W_length]; omega)
      _ = x.getD j 0 := getD_prefix hpre hj
  cases terms with
  | nil =>
    refine ⟨Ext.emit _ _, ?_, ?_⟩
    · simp [Bld.linComb, Bld.emit, Bld.next]
    · simp only [Bld.linComb]
      rw [emit_val b _ x hx]
      simp [LGate.val]
  | cons t ts =>
    simp only [Bld.linComb]
    -- invariant for the fold
    have key : ∀ (acc : Bld F × ℕ) (s : F) (rest : List (F × ℕ)),
        (∀ t ∈ rest, t.2 < x.length) → Ext b acc.1 → acc.2 < acc.1.next → V acc.1 x acc.2 = s →
        let r := rest.foldl (fun (p : Bld F × ℕ) t' =>
            let q := p.1.emit (.smul t'.1 t'.2)
            q.1.emit (.add p.2 q.2)) acc
        Ext b r.1 ∧ r.2 < r.1.next ∧
          V r.1 x r.2 = s + (rest.map fun t => t.1 * x.getD t.2 0).sum := by
      intro acc s rest
      induction rest generalizing acc s with
      | nil =>
        intro _ h1 h2 h3
        refine ⟨h1, h2, ?_⟩
        simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
        exact h3
      | cons t' rest ih =>
        intro hrest h1 h2 h3
        simp only [List.foldl_cons]
        have hxa : x.length = acc.1.nIn := by rw [h1.1]; exact hx
        set q := acc.1.emit (.smul t'.1 t'.2) with hq
        have hq1 : Ext b q.1 := h1.trans (Ext.emit _ _)
        have hxq : x.length = q.1.nIn := by rw [hq1.1]; exact hx
        have hqv : V q.1 x q.2 = t'.1 * x.getD t'.2 0 := by
          rw [hq, emit_val _ _ x hxa]
          simp only [LGate.val]
          congr 1
          exact hinp acc.1 h1 t'.2 (hrest t' (by simp))
        set r := q.1.emit (.add acc.2 q.2) with hr
        have hr1 : Ext b r.1 := hq1.trans (Ext.emit _ _)
        have hrv : V r.1 x r.2 = s + t'.1 * x.getD t'.2 0 := by
          rw [hr, emit_val _ _ x hxq]
          simp only [LGate.val]
          have e1 : (W q.1 x).getD acc.2 0 = V acc.1 x acc.2 :=
            (Ext.emit acc.1 _).val x (by rw [next_eq _ x hxa]; exact h2)
          have e2 : (W q.1 x).getD q.2 0 = V q.1 x q.2 := rfl
          rw [e1, e2, h3, hqv]
        have hrn : r.2 < r.1.next := by
          simp [hr, Bld.emit, Bld.next]
        have := ih r (s + t'.1 * x.getD t'.2 0) (fun t ht => hrest t (by simp [ht])) hr1 hrn hrv
        simp only at this ⊢
        obtain ⟨a1, a2, a3⟩ := this
        refine ⟨a1, a2, ?_⟩
        rw [a3]
        simp only [List.map_cons, List.sum_cons]
        ring
    have h0 := emit_val b (.smul t.1 t.2) x hx
    have hv0 : V (b.emit (.smul t.1 t.2)).1 x (b.emit (.smul t.1 t.2)).2 = t.1 * x.getD t.2 0 := by
      rw [h0]; simp only [LGate.val]; congr 1
      have hpre : x <+: W b x := by unfold W; exact foldl_wires_prefix _ _
      exact getD_prefix hpre (ht t (by simp))
    have := key (b.emit (.smul t.1 t.2)) (t.1 * x.getD t.2 0) ts
      (fun t' h => ht t' (by simp [h])) (Ext.emit _ _) (by simp [Bld.emit, Bld.next]) hv0
    simp only at this
    obtain ⟨a1, a2, a3⟩ := this
    refine ⟨a1, a2, ?_⟩
    rw [a3]
    simp

/-- Semantics of `denseCircuit`. -/
lemma denseCircuit_computes {a b : ℕ} (A : Matrix (Fin a) (Fin b) F) :
    (denseCircuit A).Computes A := by
  set step : Bld F × List ℕ → Fin a → Bld F × List ℕ := fun p i =>
    let q := p.1.linComb ((List.finRange b).map fun j => (A i j, (j : ℕ)))
    (q.1, p.2 ++ [q.2]) with hstep
  have hden : denseCircuit A =
      ((List.finRange a).foldl step (⟨b, []⟩, [])).1.finish
        ((List.finRange a).foldl step (⟨b, []⟩, [])).2 := rfl
  -- invariant
  have key : ∀ (x : List F), x.length = b → ∀ (rows : List (Fin a)) (acc : Bld F × List ℕ),
      Ext (⟨b, []⟩ : Bld F) acc.1 → (∀ w ∈ acc.2, w < acc.1.next) →
      Ext (⟨b, []⟩ : Bld F) (rows.foldl step acc).1 ∧
        (∀ w ∈ (rows.foldl step acc).2, w < (rows.foldl step acc).1.next) ∧
        (rows.foldl step acc).2.map (V (rows.foldl step acc).1 x) =
          acc.2.map (V acc.1 x) ++ rows.map (fun i =>
            (((List.finRange b).map fun j => (A i j, (j : ℕ))).map
              fun t => t.1 * x.getD t.2 0).sum) := by
    intro x hx rows
    induction rows with
    | nil => intro acc h1 h2; exact ⟨h1, h2, by simp⟩
    | cons i rows ih =>
      intro acc h1 h2
      simp only [List.foldl_cons]
      have hxa : x.length = acc.1.nIn := by rw [h1.1]; exact hx
      obtain ⟨q1, q2, q3⟩ := linComb_spec acc.1 x hxa
        ((List.finRange b).map fun j => (A i j, (j : ℕ)))
        (by intro t ht; simp only [List.mem_map, List.mem_finRange, true_and] at ht
            obtain ⟨j, rfl⟩ := ht; simp [hx])
      have hacc1 : Ext (⟨b, []⟩ : Bld F) (step acc i).1 := h1.trans q1
      have hacc2 : ∀ w ∈ (step acc i).2, w < (step acc i).1.next := by
        intro w hw
        simp only [hstep, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · have := h2 w hw
          obtain ⟨e1, more, e2⟩ := q1
          simp only [Bld.next, hstep] at this ⊢
          rw [e1, e2, List.length_append]; omega
        · exact q2
      obtain ⟨r1, r2, r3⟩ := ih (step acc i) hacc1 hacc2
      refine ⟨r1, r2, ?_⟩
      rw [r3]
      have hold : (step acc i).2.map (V (step acc i).1 x) =
          acc.2.map (V acc.1 x) ++ [(((List.finRange b).map fun j => (A i j, (j : ℕ))).map
              fun t => t.1 * x.getD t.2 0).sum] := by
        simp only [hstep, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · apply List.map_congr_left
          intro w hw
          exact q1.val x (by rw [next_eq _ x hxa]; exact h2 w hw)
        · rw [q3]
      rw [hold, List.map_cons, List.append_assoc]
      rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hden]
    obtain ⟨⟨e, _⟩, _, _⟩ := key (List.replicate b 0) (by simp) (List.finRange a) (⟨b, []⟩, [])
      (Ext.refl _) (by simp)
    exact e
  · rw [hden]
    obtain ⟨_, _, h3⟩ := key (List.replicate b 0) (by simp) (List.finRange a) (⟨b, []⟩, [])
      (Ext.refl _) (by simp)
    have := congrArg List.length h3
    simp only [List.length_map, List.length_append, List.length_nil, List.length_finRange,
      zero_add] at this
    exact this
  · intro x'
    rw [hden]
    obtain ⟨_, _, h3⟩ := key (List.ofFn x') (by simp) (List.finRange a) (⟨b, []⟩, [])
      (Ext.refl _) (by simp)
    have e : (((List.finRange a).foldl step (⟨b, []⟩, [])).1.finish
        ((List.finRange a).foldl step (⟨b, []⟩, [])).2).eval (List.ofFn x') =
        ((List.finRange a).foldl step (⟨b, []⟩, [])).2.map
          (V ((List.finRange a).foldl step (⟨b, []⟩, [])).1 (List.ofFn x')) := rfl
    rw [e, h3]
    simp only [List.map_nil, List.nil_append, List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    simp only [Matrix.mulVec, dotProduct, List.map_map]
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp

/-- The adversarial circulant builder: correct, but for `c = 0` its output wires lie past the end
of the circuit (they read `0`). -/
def advCM : CircMulBuilder (ZMod 2) := fun a c =>
  if c = 0 then ⟨a, [], List.replicate a (a + 1)⟩ else denseCircuit (Matrix.circulant c)

lemma advCM_correct : CircMulCorrect advCM := by
  intro a c
  unfold advCM
  split_ifs with hc
  · subst hc
    refine ⟨rfl, by simp, ?_⟩
    intro x
    simp only [LinCircuit.eval, LinCircuit.wires, List.foldl_nil, List.map_replicate]
    have : (List.ofFn x).getD (a + 1) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]
      rfl
    rw [this]
    have h0 : Matrix.circulant (0 : Fin a → ZMod 2) *ᵥ x = 0 := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    rw [h0, show (0 : Fin a → ZMod 2) = fun _ => 0 from rfl, List.ofFn_const]
  · exact denseCircuit_computes _

/-! ### Support of Algorithm 1 -/

lemma mem_support_coin_true {p : ℝ} (hp : 0 < p) : true ∈ (coin p).support := by
  rw [PMF.mem_support_iff]
  simp only [coin, PMF.ofFintype_apply, if_true]
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact lt_min (lt_max_of_lt_left hp) one_pos

lemma mem_support_coin_false {p : ℝ} (hp : p < 1) : false ∈ (coin p).support := by
  rw [PMF.mem_support_iff]
  simp only [coin, PMF.ofFintype_apply, Bool.false_eq_true, if_false]
  rw [ne_eq, tsub_eq_zero_iff_le, not_le]
  rw [← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr
  exact min_lt_of_left_lt (max_lt hp one_pos)

lemma zero_mem_support_ber {ε : ℝ} (hε : ε < 1) : (0 : ZMod 2) ∈ (ber (ZMod 2) ε).support := by
  unfold ber
  rw [PMF.mem_support_bind_iff]
  exact ⟨false, mem_support_coin_false hε, by simp⟩

lemma one_mem_support_ber {ε : ℝ} (hε : 0 < ε) : (1 : ZMod 2) ∈ (ber (ZMod 2) ε).support := by
  unfold ber
  rw [PMF.mem_support_bind_iff]
  refine ⟨true, mem_support_coin_true hε, ?_⟩
  show (1 : ZMod 2) ∈ (unifNonzero (ZMod 2)).support
  unfold unifNonzero
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨1, ?_, rfl⟩
  show (1 : ZMod 2) ∈ ((PMF.uniformOfFintype (ZMod 2)ˣ).bind fun a => PMF.pure (a : ZMod 2)).support
  rw [PMF.mem_support_bind_iff]
  exact ⟨1, PMF.mem_support_uniformOfFintype _, by simp⟩

lemma mem_support_iid {α : Type} (p : PMF α) :
    ∀ (k : ℕ) (f : Fin k → α), (∀ i, f i ∈ p.support) → f ∈ (iid p k).support := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp only [iid, PMF.support_pure, Set.mem_singleton_iff]
    exact funext (fun i => i.elim0)
  | succ k ih =>
    intro f hf
    simp only [iid]
    rw [PMF.mem_support_bind_iff]
    refine ⟨f 0, hf 0, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨Fin.tail f, ih _ (fun i => hf i.succ), Fin.cons_self_tail f⟩

lemma mem_support_iidMat {α : Type} (p : PMF α) (a b : ℕ) (E : Matrix (Fin a) (Fin b) α)
    (hE : ∀ i j, E i j ∈ p.support) : E ∈ (iidMat p a b).support := by
  unfold iidMat
  rw [PMF.mem_support_map_iff]
  exact ⟨fun i => E i, mem_support_iid _ a _ (fun i => mem_support_iid p b _ (fun j => hE i j)),
    rfl⟩

def E0 : Matrix (Fin (3 + 3)) (Fin 3) (ZMod 2) :=
  fun i j => if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0

def tree0 : Alg1Tree (ZMod 2) :=
  Alg1Tree.node 3 3 0 E0 (Alg1Tree.leaf 3 0) (Alg1Tree.leaf 3 0)

lemma leaf_mem (d : ℕ) (hd : d ≤ 3) :
    Alg1Tree.leaf d 0 ∈ (alg1 (F := ZMod 2) 2 3 3 d).support := by
  rw [alg1, dif_pos (Or.inl hd)]
  rw [PMF.mem_support_map_iff]
  refine ⟨0, ?_, rfl⟩
  unfold unifStrictUpper
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨0, PMF.mem_support_uniformOfFintype _, by
    funext i j; simp⟩

lemma tree0_mem : tree0 ∈ (alg1 (F := ZMod 2) 2 3 3 6).support := by
  rw [alg1, dif_neg (by decide)]
  rw [PMF.mem_support_bind_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [PMF.mem_support_bind_iff]
  have hε : (2 * Real.logb 2 ((2 : ℕ) : ℝ) ^ 3 / ((6 : ℕ) : ℝ)) = 1 / 3 := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    norm_num
  refine ⟨E0, ?_, ?_⟩
  · apply mem_support_iidMat
    intro i j
    rw [hε]
    unfold E0
    split_ifs
    · exact one_mem_support_ber (by norm_num)
    · exact zero_mem_support_ber (by norm_num)
  · rw [PMF.mem_support_bind_iff]
    refine ⟨Alg1Tree.leaf 3 0, leaf_mem 3 le_rfl, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨Alg1Tree.leaf 3 0, leaf_mem 3 le_rfl, rfl⟩

lemma tree0_eval :
    (tree0.invCircuit advCM (fun _ => 1)).eval (List.ofFn ![0, 0, 0, 1, 0, 0]) =
      [0, 1, 1, 1, 0, 0] := by
  simp only [tree0, Alg1Tree.invCircuit, backSubCircuit, Matrix.add_apply, Matrix.zero_apply,
    Matrix.diagonal_apply_eq, inv_one, zero_add]
  decide

lemma tree0_sq :
    (tree0.mat 6 + Matrix.diagonal fun i : Fin 6 => (fun _ : ℕ => (1 : ZMod 2)) i) *
      (tree0.mat 6 + Matrix.diagonal fun i : Fin 6 => (fun _ : ℕ => (1 : ZMod 2)) i) = 1 := by
  decide

lemma tree0_ne :
    [0, 1, 1, 1, 0, 0] ≠ List.ofFn
      ((tree0.mat 6 + Matrix.diagonal fun i : Fin 6 => (fun _ : ℕ => (1 : ZMod 2)) i) *ᵥ
        ![0, 0, 0, 1, 0, 0]) := by
  decide

end L216

/-- **Disproof of Lemma 2.16 as formalized.** The correctness clause fails over `F = ZMod 2`: the
circulant builder `advCM` is correct, but for the zero circulant its output wires lie beyond the end
of its circuit; once embedded by `Bld.embed` these indices become live wires of later gates, and
the inversion circuit of the tree `tree0 ∈ supp(alg1 2 3 3 6)` with `D ≡ 1` is wrong on `e₃`. -/
theorem solution : ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    (∀ circMul : CircMulBuilder F, CircMulCorrect circMul →
      ∀ (n c b d : ℕ) (t : Alg1Tree F), t ∈ (alg1 n c b d).support →
        ∀ D : ℕ → F, (∀ i < d, D i ≠ 0) →
          (t.invCircuit circMul D).Computes
            (t.mat d + Matrix.diagonal fun i : Fin d => D i)⁻¹) ∧
    (∀ c : ℕ, 2 < c → ∀ (K : ℕ) (circMul : CircMulBuilder F), CircMulSize K circMul →
      ∃ C₀ : ℕ, ∀ b : ℕ → ℕ, (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          1 - μ n ≤ ((alg1 n c (b n) n).toOuterMeasure {t | ∀ D : ℕ → F,
            ((t.invCircuit circMul D).size : ℝ) ≤
              C₀ * (n * Real.logb 2 n ^ (c + 1) + n * b n)}).toReal)) := by
  intro h
  have h1 := (h (ZMod 2)).1 L216.advCM L216.advCM_correct 2 3 3 6 L216.tree0 L216.tree0_mem
    (fun _ => 1) (fun i _ => one_ne_zero)
  obtain ⟨_, _, hev⟩ := h1
  have hy := hev ![0, 0, 0, 1, 0, 0]
  rw [Matrix.inv_eq_left_inv L216.tree0_sq, L216.tree0_eval] at hy
  exact L216.tree0_ne hy
