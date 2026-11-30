-- Prove2me | solution 1 for GL2QFT.Circuits.stage_Dgate_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T18:25:31.559642+00:00
-- url     : https://prove2.me/submissions/258241d1-fb47-494f-9332-ac8578fcb871
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_15.hex_b8.Thm_GL2QFT_theorem_6_10
import Theorems.hex_e0.hex_72.Thm_GL2QFT_Circuits_canonMbr_Rfix_valid
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_fb.hex_8a.Thm_GL2QFT_Circuits_uniformlyImplementsOn_mono

set_option autoImplicit false

noncomputable section

open Classical

namespace GL2QFT_StageDgate_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity QAlgorithms.LocalHamiltonian
open scoped Matrix ComplexConjugate

/-! ### Section 1: Elementary quantum gates, `ccx3`, and `RevGate` -/

@[simp] lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl
@[simp] lemma wire2_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl
@[simp] lemma wire2_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma ket_apply {ι : Type} [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if j = i then 1 else 0 := by
  simp [ket, PiLp.single_apply]

lemma act_add {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act M (u + v) = act M u + act M v := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (c : ℂ) (u : EuclideanSpace ℂ ι) :
    act M (c • u) = c • act M u := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_smul]

lemma act_sum {ι α : Type} [Fintype ι] (M : Matrix ι ι ℂ) (s : Finset α)
    (v : α → EuclideanSpace ℂ ι) :
    act M (∑ a ∈ s, v a) = ∑ a ∈ s, act M (v a) := by
  induction s using Finset.induction_on with
  | empty => apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]

lemma ofLp_sum {ι α : Type} [Fintype ι] (s : Finset α) (f : α → EuclideanSpace ℂ ι) :
    (∑ a ∈ s, f a).ofLp = ∑ a ∈ s, (f a).ofLp := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

lemma act_ket {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (q : ι) :
    act M (ket q) = WithLp.toLp 2 (fun y => M y q) := by
  apply WithLp.ofLp_injective; funext y
  simp only [act, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, ket_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ q) hm

lemma act_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (q : ι) :
    act (permMat f) (ket q) = ket (f q) := by
  apply WithLp.ofLp_injective; funext y; simp [act_ket, permMat, ket_apply]

lemma permMat_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    permMat g * permMat f = permMat (g ∘ f) := by
  ext z x
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma permMat_id {X : Type} [DecidableEq X] : permMat (id : X → X) = 1 := by
  ext y x; simp [permMat, Matrix.one_apply]

lemma act_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (q : ι) :
    act (Matrix.diagonal d) (ket q) = d q • ket q := by
  apply WithLp.ofLp_injective; funext y
  by_cases hy : y = q <;> simp [act_ket, ket_apply, hy]

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * circUnitary [g] := by
  have h : g :: c = [g] ++ c := rfl
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      by_cases ha : ∃ i, w i = a
      · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
      · exact h1 a (fun ⟨i, hi⟩ => ha ⟨i, hi⟩)
    · rfl
    · rfl

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h1]
    let extend : Qubits k → Qubits n := fun v a =>
      if h : ∃ x : Fin k, w x = a then v (Classical.choose h) else z a
    have hex_out : ∀ v a, a ∉ Set.range w → extend v a = z a := by
      intro v a ha; dsimp only [extend]; rw [dif_neg (fun ⟨x, hx⟩ => ha ⟨x, hx⟩)]
    have hex_comp : ∀ v, extend v ∘ w = v := by
      intro v; funext x; dsimp only [extend, Function.comp_apply]
      have hx : ∃ x' : Fin k, w x' = w x := ⟨x, rfl⟩
      rw [dif_pos hx, w.injective (Classical.choose_spec hx)]
    have hex_inj : Function.Injective extend := by
      intro v₁ v₂ hv
      have h := congrArg (fun f => f ∘ w) hv
      rwa [hex_comp, hex_comp] at h
    let S : Finset (Qubits n) :=
      Finset.univ.filter (fun q => ∀ a : Fin n, a ∉ Set.range w → q a = z a)
    have hsum_range : ∀ q ∈ S, q ∈ Set.range extend := by
      intro q hq
      have hqz : ∀ a : Fin n, a ∉ Set.range w → q a = z a := (Finset.mem_filter.mp hq).2
      refine ⟨q ∘ w, ?_⟩
      funext a
      dsimp only [extend]
      by_cases ha : ∃ x : Fin k, w x = a
      · rw [dif_pos ha, Function.comp_apply, Classical.choose_spec ha]
      · rw [dif_neg ha]; exact (hqz a fun ⟨x, hx⟩ => ha ⟨x, hx⟩).symm
    symm
    calc ∑ q : Qubits n,
            (if ∀ a : Fin n, a ∉ Set.range w → y a = q a then A (y ∘ w) (q ∘ w) else 0) *
              (if ∀ a : Fin n, a ∉ Set.range w → q a = z a then B (q ∘ w) (z ∘ w) else 0)
        = ∑ q ∈ S,
            (if ∀ a : Fin n, a ∉ Set.range w → y a = q a then A (y ∘ w) (q ∘ w) else 0) *
              (if ∀ a : Fin n, a ∉ Set.range w → q a = z a then B (q ∘ w) (z ∘ w) else 0) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro q _ hq
          have hnq : ¬ ∀ a : Fin n, a ∉ Set.range w → q a = z a := fun h =>
            hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [if_neg hnq, mul_zero]
      _ = ∑ v : Qubits k, A (y ∘ w) v * B v (z ∘ w) := by
          symm
          apply Finset.sum_bij (fun (v : Qubits k) _ => extend v)
          · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_out v⟩
          · intro v₁ _ v₂ _ h; exact hex_inj h
          · intro q hq
            obtain ⟨v, hv⟩ := hsum_range q hq
            exact ⟨v, Finset.mem_univ v, hv⟩
          · intro v _
            have hyq : ∀ a : Fin n, a ∉ Set.range w → y a = extend v a := fun a ha => by
              rw [hex_out v a ha]; exact h1 a ha
            rw [if_pos hyq, if_pos (hex_out v), hex_comp]
  · rw [if_neg h1]
    symm
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq1 : ∀ a : Fin n, a ∉ Set.range w → y a = q a
    · rw [if_pos hq1]
      have hq2 : ¬ ∀ a : Fin n, a ∉ Set.range w → q a = z a := by
        intro hq2; apply h1; intro a ha; exact (hq1 a ha).trans (hq2 a ha)
      rw [if_neg hq2, mul_zero]
    · rw [if_neg hq1, zero_mul]

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w₁ : Fin k ↪ Fin m) (w₂ : Fin m ↪ Fin n) :
    embedOp (embedOp M w₁) w₂ = embedOp M (w₁.trans w₂) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (w₁.trans w₂) → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range w₂ → y a = z a) ∧
        (∀ b : Fin m, b ∉ Set.range w₁ → y (w₂ b) = z (w₂ b)) := by
    constructor
    · intro h
      refine ⟨fun a ha => h a ?_, fun b hb => h (w₂ b) ?_⟩
      · rintro ⟨x, hx⟩; apply ha; exact ⟨w₁ x, hx⟩
      · rintro ⟨x, hx⟩; apply hb; exact ⟨x, w₂.injective hx⟩
    · rintro ⟨h2, h1⟩ a ha
      by_cases ha2 : ∃ b : Fin m, w₂ b = a
      · obtain ⟨b, rfl⟩ := ha2; apply h1 b; rintro ⟨x, rfl⟩; exact ha ⟨x, rfl⟩
      · exact h2 a (fun ⟨b, hb⟩ => ha2 ⟨b, hb⟩)
  by_cases h12 : ∀ a : Fin n, a ∉ Set.range (w₁.trans w₂) → y a = z a
  · obtain ⟨h2, h1⟩ := hiff.mp h12
    rw [if_pos h12, if_pos h2]
    have h1' : ∀ b : Fin m, b ∉ Set.range w₁ → (y ∘ w₂) b = (z ∘ w₂) b := h1
    rw [if_pos h1']; rfl
  · rw [if_neg h12]
    by_cases h2 : ∀ a : Fin n, a ∉ Set.range w₂ → y a = z a
    · rw [if_pos h2]
      have hn1 : ¬ ∀ b : Fin m, b ∉ Set.range w₁ → (y ∘ w₂) b = (z ∘ w₂) b := fun h1 =>
        h12 (hiff.mpr ⟨h2, h1⟩)
      rw [if_neg hn1]
    · rw [if_neg h2]

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (Gate.ofMatrix1 M).mat (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  unfold embedOp Gate.ofMatrix1; rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a) ↔ (∀ a : Fin n, a ≠ i → y a = z a) := by
    constructor
    · intro h a ha; exact h a (by rintro ⟨x, rfl⟩; exact ha rfl)
    · intro h a ha; exact h a (fun heq => ha ⟨0, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (y z : Qubits n) :
    embedOp (Gate.ofMatrix2 M).mat (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  unfold embedOp Gate.ofMatrix2; rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a) ↔
      (∀ a : Fin n, a ≠ i → a ≠ j → y a = z a) := by
    constructor
    · intro h a hai haj; apply h a; rintro ⟨b, hb⟩; fin_cases b <;> [exact hai hb.symm; exact haj hb.symm]
    · intro h a ha; exact h a (fun heq => ha ⟨0, heq.symm⟩) (fun heq => ha ⟨1, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]; simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z i (!z i)
  · subst hy; rw [if_pos rfl, if_pos (fun a ha => by simp [ha])]; cases hzi : z i <;> simp
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i
      · rw [if_pos h2]
      · exfalso; apply hy; funext a; by_cases hai : a = i
        · subst hai; cases hza : z a <;> cases hya : y a <;> simp_all
        · simp [hai, h1 a hai]
    · rw [if_neg h1]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire2]; simp only [cnot, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z j (xor (z j) (z i))
  · subst hy; rw [if_pos rfl, if_pos (fun a _ haj => by simp [haj])]; simp [hij]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i ∧ y j = xor (z j) (z i)
      · exfalso; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simpa using h2.2
        · by_cases hai : a = i
          · subst hai; simpa [haj] using h2.1
          · simpa [haj] using h1 a hai haj
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma instr_s_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.s i] = Matrix.diagonal (fun q : Qubits n => if q i then Complex.I else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]; simp only [phaseS, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a; by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]

lemma instr_s_s_unitary {n : ℕ} (i : Fin n) :
    circUnitary ([.s i, .s i] : List (Instr n)) =
      Matrix.diagonal (fun q : Qubits n => if q i then (-1 : ℂ) else 1) := by
  have h : ([.s i, .s i] : List (Instr n)) = ([.s i] : List (Instr n)) ++ ([.s i] : List (Instr n)) := rfl
  rw [h, circUnitary_append, instr_s_unitary]
  ext y z
  by_cases hyz : y = z
  · subst hyz; cases hyi : y i <;> simp [hyi]
  · simp [hyz]

lemma instr_t_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.t i] =
      Matrix.diagonal (fun q : Qubits n => if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]; simp only [gateT, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a; by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [act_ket, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]; simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_false : y = Function.update q i false ↔ y i = false := by
      constructor
      · intro h; simp [h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, hother a ha]
    have hy_true : y = Function.update q i true ↔ y i = true := by
      constructor
      · intro h; simp [h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, hother a ha]
    cases hyi : y i
    · have hf : y = Function.update q i false := hy_false.mpr hyi
      have ht : y ≠ Function.update q i true := fun h => by have := hy_true.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : y ≠ Function.update q i false := fun h => by have := hy_false.mp h; simp_all
      have ht : y = Function.update q i true := hy_true.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hne_f : y ≠ Function.update q i false := fun h => by apply hother; intro a hai; simp [h, hai]
    have hne_t : y ≠ Function.update q i true := fun h => by apply hother; intro a hai; simp [h, hai]
    rw [if_neg hne_f, if_neg hne_t]; simp

lemma act_x_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.x i]) (ket q) = ket (Function.update q i (!q i)) := by
  rw [instr_x_unitary, act_permMat]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  rw [instr_s_unitary, act_diagonal]

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  rw [instr_t_unitary, act_diagonal]

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  let s1 : List (Instr n) := [.s i]
  let t1 : List (Instr n) := [.t i]
  have h : tdg i = s1 ++ s1 ++ s1 ++ t1 := rfl
  rw [h]; simp only [circUnitary_append, act_mul, s1, t1, act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]; congr 1
    calc Complex.I * Complex.I * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4)
        = (Complex.I * Complex.I) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring
      _ = (-1) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by rw [Complex.I_mul_I]
      _ = -Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using congrArg ((↑) : ℝ → ℂ) hr

def q3 (a b c : Bool) : Qubits 3 | 0 => a | 1 => b | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl
@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl
@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  funext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c b' : Bool) : Function.update (q3 a b c) 1 b' = q3 a b' c := by
  funext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c c' : Bool) : Function.update (q3 a b c) 2 c' = q3 a b c' := by
  funext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul]
  ext y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

def ccx3Mid : List (Instr 3) :=
  ([.h 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .h 2] : List (Instr 3))

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ ([.t 1, .cnot 0 1 (by decide), .t 0] : List (Instr 3)) ++ tdg 1 ++
  ([.cnot 0 1 (by decide)] : List (Instr 3))

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) * z := by ring
      _ = Complex.I * z := by rw [omega_sq]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  let gh2 : List (Instr 3) := [.h 2]
  let gc12 : List (Instr 3) := [.cnot 1 2 (by decide)]
  let gc02 : List (Instr 3) := [.cnot 0 2 (by decide)]
  let gt2 : List (Instr 3) := [.t 2]
  have hsplit : ccx3Mid =
      gh2 ++ gc12 ++ tdg 2 ++ gc02 ++
      gt2 ++ gc12 ++ tdg 2 ++ gc02 ++
      gt2 ++ gh2 := by
    simp [ccx3Mid, gh2, gc12, gc02, gt2, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]; simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  have h12 : ∀ u v : ℂ, s * (s * (u + v) + s * (u - v)) = u ∧ s * (s * (u + v) - s * (u - v)) = v := by
    intro u v; constructor
    · calc s * (s * (u + v) + s * (u - v)) = (s * s) * (2 * u) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * u) := by rw [hs2]
        _ = u := by ring
    · calc s * (s * (u + v) - s * (u - v)) = (s * s) * (2 * v) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * v) := by rw [hs2]
        _ = v := by ring
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      change ket3 true false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_pos rfl,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false true _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
      have hfin1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * β₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * β₀)) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have hfin2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * α₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * α₀)) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true _ _ = _
      rw [hfin1, hfin2]
      cases c <;> simp [α₀, β₀, ket3]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  have hq : q = q3 (q 0) (q 1) (q 2) := q3_eq_iff q
  rw [hq]
  set a := q 0; set b := q 1; set c := q 2
  let gt1 : List (Instr 3) := [.t 1]
  let gc01 : List (Instr 3) := [.cnot 0 1 (by decide)]
  let gt0 : List (Instr 3) := [.t 0]
  have hsplit : ccx3 =
      ccx3Mid ++ gt1 ++ gc01 ++ gt0 ++ tdg 1 ++ gc01 := by
    simp [ccx3, gt1, gc01, gt0, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket, act_smul, act_t_ket, act_cnot_ket,
    act_tdg_ket, update_q3_1, q3_0, q3_1, q3_2, gt1, gc01, gt0]
  have hup : Function.update (q3 a b c) 2 (xor c (a && b)) = q3 a b (xor c (a && b)) :=
    update_q3_2 a b c _
  rw [hup]
  cases a <;> cases b <;> simp [q3, update_q3_1]
  · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
      calc -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4)))
          = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) := by ring
        _ = -(Complex.I * Complex.I) := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I], one_smul]
  · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
      calc -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4)))
          = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) := by ring
        _ = -(Complex.I * Complex.I) := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I], one_smul]
  · rw [smul_smul, smul_smul, ← neg_smul, show -(Complex.I * Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) = 1 by
      rw [mul_assoc, omega_sq]; simp [Complex.I_mul_I], one_smul]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  ext y q
  have hy := congrArg (fun v : EuclideanSpace ℂ (Qubits 3) => v.ofLp y)
    ((act_ccx3_ket q).trans (act_permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) q).symm)
  simpa [act_ket] using hy

def mapInstr {k n : ℕ} (w : Fin k ↪ Fin n) : Instr k → Instr n
  | .h i => .h (w i)
  | .s i => .s (w i)
  | .t i => .t (w i)
  | .x i => .x (w i)
  | .cnot i j hij => .cnot (w i) (w j) (w.injective.ne hij)

def mapCirc {k n : ℕ} (w : Fin k ↪ Fin n) (c : List (Instr k)) : List (Instr n) :=
  c.map (mapInstr w)

lemma wire1_trans {k n : ℕ} (w : Fin k ↪ Fin n) (i : Fin k) :
    wire1 (w i) = (wire1 i).trans w := by ext x; rfl

lemma wire2_trans {k n : ℕ} (w : Fin k ↪ Fin n) (i j : Fin k) (hij : i ≠ j) :
    wire2 (w i) (w j) (w.injective.ne hij) = (wire2 i j hij).trans w := by
  ext x; fin_cases x <;> rfl

lemma circUnitary_singleton_mapInstr {k n : ℕ} (w : Fin k ↪ Fin n) (g : Instr k) :
    circUnitary [mapInstr w g] = embedOp (circUnitary [g]) w := by
  cases g with
  | h i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 hadamard).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 hadamard).mat (wire1 i) w).symm
  | s i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 phaseS).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 phaseS).mat (wire1 i) w).symm
  | t i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 gateT).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 gateT).mat (wire1 i) w).symm
  | x i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 pauliX).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 pauliX).mat (wire1 i) w).symm
  | cnot i j hij =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire2 (w i) (w j) (w.injective.ne hij) : Fin (Gate.ofMatrix2 cnot).arity ↪ Fin n) =
      (wire2 i j hij).trans w from wire2_trans w i j hij]
    exact (embedOp_trans (Gate.ofMatrix2 cnot).mat (wire2 i j hij) w).symm

lemma circUnitary_mapCirc {k n : ℕ} (w : Fin k ↪ Fin n) (c : List (Instr k)) :
    circUnitary (mapCirc w c) = embedOp (circUnitary c) w := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g cs ih =>
    rw [show mapCirc w (g :: cs) = mapInstr w g :: mapCirc w cs from rfl,
      circUnitary_cons, ih, circUnitary_singleton_mapInstr w g]
    conv_rhs => rw [circUnitary_cons, embedOp_mul]

def wire3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n where
  toFun := ![a, b, c]
  inj' := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

@[simp] lemma wire3_0 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wire3 a b c hab hac hbc 0 = a := rfl
@[simp] lemma wire3_1 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wire3 a b c hab hac hbc 1 = b := rfl
@[simp] lemma wire3_2 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wire3 a b c hab hac hbc 2 = c := rfl

lemma embedOp_wire3_ccx {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 a b c hab hac hbc) =
      permMat (fun q : Qubits n => Function.update q c (xor (q c) (q a && q b))) := by
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  have hiff_out : (∀ t : Fin n, t ∉ Set.range (wire3 a b c hab hac hbc) → y t = z t) ↔
      ∀ t : Fin n, t ≠ a → t ≠ b → t ≠ c → y t = z t := by
    constructor
    · intro h t hta htb htc; apply h t; rintro ⟨i, rfl⟩; fin_cases i <;> contradiction
    · intro h t ht; exact h t (fun hta => ht ⟨0, hta.symm⟩) (fun htb => ht ⟨1, htb.symm⟩)
        (fun htc => ht ⟨2, htc.symm⟩)
  by_cases hy : y = Function.update z c (xor (z c) (z a && z b))
  · subst hy
    have hout : ∀ t : Fin n, t ∉ Set.range (wire3 a b c hab hac hbc) →
        Function.update z c (xor (z c) (z a && z b)) t = z t :=
      hiff_out.mpr (fun t _ _ htc => by simp [htc])
    rw [if_pos hout, if_pos rfl]
    have hcomp : (Function.update z c (xor (z c) (z a && z b))) ∘ wire3 a b c hab hac hbc =
        Function.update (z ∘ wire3 a b c hab hac hbc) 2
          (xor ((z ∘ wire3 a b c hab hac hbc) 2)
            ((z ∘ wire3 a b c hab hac hbc) 0 && (z ∘ wire3 a b c hab hac hbc) 1)) := by
      funext i; fin_cases i
      · simp [hac]
      · simp [hbc]
      · simp
    rw [if_pos hcomp]
  · rw [if_neg hy]
    by_cases hout : ∀ t : Fin n, t ∉ Set.range (wire3 a b c hab hac hbc) → y t = z t
    · rw [if_pos hout]
      have hout' := hiff_out.mp hout
      have hne : y ∘ wire3 a b c hab hac hbc ≠
          Function.update (z ∘ wire3 a b c hab hac hbc) 2
            (xor ((z ∘ wire3 a b c hab hac hbc) 2)
              ((z ∘ wire3 a b c hab hac hbc) 0 && (z ∘ wire3 a b c hab hac hbc) 1)) := by
        intro hcomp; apply hy; funext t
        by_cases htc : t = c
        · subst htc; simpa using congrFun hcomp 2
        · by_cases hta : t = a
          · subst hta; simpa [hac] using congrFun hcomp 0
          · by_cases htb : t = b
            · subst htb; simpa [hbc] using congrFun hcomp 1
            · simp [htc, hout' t hta htb htc]
      rw [if_neg hne]
    · rw [if_neg hout]

inductive RevGate (n : ℕ) : Type
  | x (i : Fin n)
  | cnot (c t : Fin n) (h : c ≠ t)
  | ccx (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)

def evalRev {n : ℕ} : RevGate n → Qubits n → Qubits n
  | .x i, q => Function.update q i (!q i)
  | .cnot c t _, q => Function.update q t (xor (q t) (q c))
  | .ccx a b t _ _ _, q => Function.update q t (xor (q t) (q a && q b))

@[simp] lemma evalRev_x {n : ℕ} (i : Fin n) (q : Qubits n) :
    evalRev (.x i) q = Function.update q i (!q i) := rfl
@[simp] lemma evalRev_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) (q : Qubits n) :
    evalRev (.cnot c t h) q = Function.update q t (xor (q t) (q c)) := rfl
@[simp] lemma evalRev_ccx {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (q : Qubits n) :
    evalRev (.ccx a b t hab hat hbt) q = Function.update q t (xor (q t) (q a && q b)) := rfl

lemma evalRev_involutive {n : ℕ} (g : RevGate n) (q : Qubits n) :
    evalRev g (evalRev g q) = q := by
  cases g with
  | x i =>
    funext k; by_cases hk : k = i
    · subst hk; cases h : q k <;> simp [h]
    · simp [hk]
  | cnot c t h =>
    funext k; by_cases hkt : k = t
    · subst hkt; have hc : c ≠ k := h
      cases hqk : q k <;> cases hqc : q c <;> simp [hqk, hqc, hc]
    · simp [hkt]
  | ccx a b t hab hat hbt =>
    funext k; by_cases hkt : k = t
    · subst hkt; cases hqk : q k <;> cases hqa : q a <;> cases hqb : q b <;> simp [hqk, hqa, hqb, hat, hbt]
    · simp [hkt]

def evalRevList {n : ℕ} (c : List (RevGate n)) (q : Qubits n) : Qubits n :=
  c.foldl (fun acc g => evalRev g acc) q

@[simp] lemma evalRevList_nil {n : ℕ} (q : Qubits n) : evalRevList [] q = q := rfl
@[simp] lemma evalRevList_cons {n : ℕ} (g : RevGate n) (c : List (RevGate n)) (q : Qubits n) :
    evalRevList (g :: c) q = evalRevList c (evalRev g q) := rfl
lemma evalRevList_append {n : ℕ} (c₁ c₂ : List (RevGate n)) (q : Qubits n) :
    evalRevList (c₁ ++ c₂) q = evalRevList c₂ (evalRevList c₁ q) := List.foldl_append

lemma evalRevList_reverse {n : ℕ} (c : List (RevGate n)) (q : Qubits n) :
    evalRevList c.reverse (evalRevList c q) = q := by
  induction c generalizing q with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, evalRevList_cons, evalRevList_append, ih]
    simp only [evalRevList, List.foldl_cons, List.foldl_nil]
    exact evalRev_involutive g q

def compileRevGate {n : ℕ} : RevGate n → List (Instr n)
  | .x i => [.x i]
  | .cnot c t h => [.cnot c t h]
  | .ccx a b t hab hat hbt => mapCirc (wire3 a b t hab hat hbt) ccx3

def compileRev {n : ℕ} (c : List (RevGate n)) : List (Instr n) :=
  c.flatMap compileRevGate

lemma ccx3_length : ccx3.length = 24 := by decide

lemma compileRevGate_length_le {n : ℕ} (g : RevGate n) :
    (compileRevGate g).length ≤ 24 := by
  cases g with
  | x i => simp [compileRevGate]
  | cnot c t h => simp [compileRevGate]
  | ccx a b t hab hat hbt => simp [compileRevGate, mapCirc, List.length_map, ccx3_length]

lemma compileRev_length_le {n : ℕ} (c : List (RevGate n)) :
    (compileRev c).length ≤ 24 * c.length := by
  induction c with
  | nil => simp [compileRev]
  | cons g gs ih =>
    simp only [compileRev, List.flatMap_cons, List.length_append, List.length_cons]
    have hg := compileRevGate_length_le g
    have hgs : (gs.flatMap compileRevGate).length ≤ 24 * gs.length := ih
    omega

lemma circUnitary_compileRevGate {n : ℕ} (g : RevGate n) :
    circUnitary (compileRevGate g) = permMat (evalRev g) := by
  cases g with
  | x i => exact instr_x_unitary i
  | cnot c t h => exact instr_cnot_unitary c t h
  | ccx a b t hab hat hbt =>
    simp only [compileRevGate]
    rw [circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]; rfl

lemma circUnitary_compileRev {n : ℕ} (c : List (RevGate n)) :
    circUnitary (compileRev c) = permMat (evalRevList c) := by
  induction c with
  | nil =>
    have h : evalRevList ([] : List (RevGate n)) = id := rfl
    rw [h, permMat_id]; simp [compileRev, circUnitary_nil]
  | cons g gs ih =>
    have h1 : compileRev (g :: gs) = compileRevGate g ++ compileRev gs := rfl
    rw [h1, circUnitary_append, ih, circUnitary_compileRevGate, permMat_mul]; congr 1

lemma embedVec_eq_sum_ket {X : Type} [Fintype X] {n : ℕ}
    (code : X → Qubits n) (ψ : EuclideanSpace ℂ X) :
    embedVec code ψ = ∑ x : X, ψ.ofLp x • ket (code x) := by
  apply WithLp.ofLp_injective; funext y
  simp only [embedVec, WithLp.ofLp_toLp]
  have hsum : (WithLp.ofLp (∑ x : X, ψ.ofLp x • ket (code x))) y =
      ∑ x : X, ψ.ofLp x * (if y = code x then 1 else 0) := by
    induction (Finset.univ : Finset X) using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; simp [ket_apply, ih]
  rw [hsum]; refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : code x = y
  · subst h; simp
  · simp [h, Ne.symm h]

lemma implements_of_permMat {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (f : Qubits n → Qubits n) (cin : X → Qubits n) (cout : Y → Qubits n) (g : X → Y)
    (hmap : ∀ x : X, f (cin x) = cout (g x)) (ε : ℝ) (hε : 0 ≤ ε) :
    Implements (permMat f) cin cout (permMat g) ε := by
  intro ψ
  have heq : act (permMat f) (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat g).mulVec ψ.ofLp)) := by
    rw [embedVec_eq_sum_ket, act_sum]
    have hL : (∑ x : X, act (permMat f) (ψ.ofLp x • ket (cin x))) =
        ∑ x : X, ψ.ofLp x • ket (cout (g x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, act_permMat, hmap x]
    rw [hL, embedVec_eq_sum_ket]
    have hR1 : (∑ y : Y, (∑ x : X, (if y = g x then 1 else 0) * ψ.ofLp x) • ket (cout y)) =
        ∑ y : Y, ∑ x : X, (if y = g x then ψ.ofLp x else 0) • ket (cout y) := by
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
    simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply] at hR1 ⊢
    rw [hR1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (g x)]
    · simp
    · intro y _ hy; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [heq, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

lemma implements_of_act_ket_diagonal {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin cout : X → Qubits n) (d : X → ℂ)
    (hact : ∀ x : X, act U (ket (cin x)) = d x • ket (cout x)) (ε : ℝ) (hε : 0 ≤ ε) :
    Implements U cin cout (Matrix.diagonal d) ε := by
  intro ψ
  have hL : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((Matrix.diagonal d).mulVec (WithLp.ofLp ψ))) := by
    rw [embedVec_eq_sum_ket, embedVec_eq_sum_ket, act_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [act_smul, hact x, smul_smul]; simp [Matrix.mulVec_diagonal, mul_comm]
  rw [hL, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

/-! ### Section 2: Reversible modular subtraction and `dgatePrepRev` -/

def regVal {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (q (X j)).toNat * 2 ^ j

@[simp] lemma regVal_zero {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) : regVal q X 0 = 0 := rfl

lemma regVal_succ {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) (k : ℕ) :
    regVal q X (k + 1) = regVal q X k + (q (X k)).toNat * 2 ^ k := by
  simp [regVal, Finset.sum_range_succ]

lemma regVal_lt {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) (k : ℕ) :
    regVal q X k < 2 ^ k := by
  induction k with
  | zero => simp [regVal]
  | succ k ih => rw [regVal_succ, pow_succ]; cases q (X k) <;> simp <;> nlinarith

lemma regVal_eq_of_eq {n : ℕ} {q₁ q₂ : Qubits n} {X : ℕ → Fin n} {k : ℕ}
    (h : ∀ j < k, q₁ (X j) = q₂ (X j)) : regVal q₁ X k = regVal q₂ X k :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

lemma sum_bool_lt (f : ℕ → Bool) (k : ℕ) :
    ∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; cases f k <;> simp <;> omega

lemma sum_bits_testBit (f : ℕ → Bool) (k i : ℕ) :
    (∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j).testBit i =
      if i < k then f i else false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j
    have hS : S < 2 ^ k := sum_bool_lt f k
    have hS' : S + (f k).toNat * 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; cases f k <;> simp <;> omega
    by_cases hik : i < k
    · rw [if_pos (by omega), Nat.testBit_eq_decide_div_mod_eq]
      have hk : k = i + 1 + (k - i - 1) := by omega
      have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
        calc 2 ^ k = 2 ^ (i + 1 + (k - i - 1)) := by rw [← hk]
          _ = 2 ^ (i + 1) * 2 ^ (k - i - 1) := pow_add 2 (i + 1) (k - i - 1)
          _ = (2 ^ i * 2) * 2 ^ (k - i - 1) := by rw [pow_succ]
          _ = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by ring
      have hdiv : (S + (f k).toNat * 2 ^ k) / 2 ^ i =
          S / 2 ^ i + 2 * ((f k).toNat * 2 ^ (k - i - 1)) := by
        rw [hpow, show (f k).toNat * (2 ^ i * (2 * 2 ^ (k - i - 1))) =
            (2 * ((f k).toNat * 2 ^ (k - i - 1))) * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv, Nat.add_mul_mod_self_left]
      have ih' := ih; rw [if_pos hik, Nat.testBit_eq_decide_div_mod_eq] at ih'; exact ih'
    · by_cases hieq : i = k
      · subst hieq
        rw [if_pos (Nat.lt_succ_self i), Nat.testBit_eq_decide_div_mod_eq,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hS, zero_add]
        cases f i <;> simp
      · have hgt : k + 1 ≤ i := by omega
        rw [if_neg (by omega)]
        apply Nat.testBit_lt_two_pow
        have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
        omega

lemma regVal_testBit {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) {k j : ℕ} (hj : j < k) :
    (regVal q X k).testBit j = q (X j) := by
  unfold regVal; rw [sum_bits_testBit (fun t => q (X t)) k j, if_pos hj]

lemma regVal_eq_of_testBit {n : ℕ} {q : Qubits n} {X : ℕ → Fin n} {k m : ℕ}
    (hm : m < 2 ^ k) (h : ∀ j < k, q (X j) = m.testBit j) :
    regVal q X k = m := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · rw [regVal_testBit q X hi, h i hi]
  · have h1 : regVal q X k < 2 ^ i := lt_of_lt_of_le (regVal_lt q X k)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : m < 2 ^ i := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

structure AddWires (n k : ℕ) where
  A : ℕ → Fin n
  B : ℕ → Fin n
  S : ℕ → Fin n
  C : ℕ → Fin n
  S_inj : ∀ i < k, ∀ j < k, S i = S j → i = j
  C_inj : ∀ i ≤ k, ∀ j ≤ k, C i = C j → i = j
  AB : ∀ i < k, ∀ j < k, A i ≠ B j
  AS : ∀ i < k, ∀ j < k, A i ≠ S j
  AC : ∀ i < k, ∀ j ≤ k, A i ≠ C j
  BS : ∀ i < k, ∀ j < k, B i ≠ S j
  BC : ∀ i < k, ∀ j ≤ k, B i ≠ C j
  SC : ∀ i < k, ∀ j ≤ k, S i ≠ C j

def rippleAddStep {n k : ℕ} (w : AddWires n k) (j : ℕ) (hj : j < k) : List (RevGate n) :=
  [ .cnot (w.A j) (w.S j) (w.AS j hj j hj),
    .cnot (w.B j) (w.S j) (w.BS j hj j hj),
    .ccx (w.A j) (w.B j) (w.C (j + 1)) (w.AB j hj j hj) (w.AC j hj (j + 1) hj) (w.BC j hj (j + 1) hj),
    .ccx (w.C j) (w.S j) (w.C (j + 1)) (w.SC j hj j (Nat.le_of_lt hj)).symm
      (w.C_inj j (Nat.le_of_lt hj) (j + 1) hj |>.mt (by omega))
      (w.SC j hj (j + 1) hj),
    .cnot (w.C j) (w.S j) (w.SC j hj j (Nat.le_of_lt hj)).symm ]

def rippleAddGo {n k : ℕ} (w : AddWires n k) : ∀ m ≤ k, List (RevGate n)
  | 0, _ => []
  | m + 1, hm => rippleAddGo w m (Nat.le_of_lt hm) ++ rippleAddStep w m hm

def rippleAdd {n k : ℕ} (w : AddWires n k) : List (RevGate n) := rippleAddGo w k le_rfl

lemma rippleAddGo_length {n k : ℕ} (w : AddWires n k) :
    ∀ m (hm : m ≤ k), (rippleAddGo w m hm).length = 5 * m
  | 0, _ => rfl
  | m + 1, hm => by simp [rippleAddGo, rippleAddGo_length w m (Nat.le_of_lt hm), rippleAddStep, Nat.mul_succ]

lemma rippleAdd_length {n k : ℕ} (w : AddWires n k) : (rippleAdd w).length = 5 * k :=
  rippleAddGo_length w k le_rfl

lemma rippleAddStep_spec {n k : ℕ} (w : AddWires n k) (j : ℕ) (hj : j < k) (q : Qubits n)
    (hSj : q (w.S j) = false) (hCj : q (w.C (j + 1)) = false) :
    let q' := evalRevList (rippleAddStep w j hj) q
    (∀ z : Fin n, z ≠ w.S j → z ≠ w.C (j + 1) → q' z = q z) ∧
      (q' (w.S j)).toNat + 2 * (q' (w.C (j + 1))).toNat =
        (q (w.A j)).toNat + (q (w.B j)).toNat + (q (w.C j)).toNat := by
  intro q'
  have h1 : w.A j ≠ w.B j := w.AB j hj j hj
  have h2 : w.A j ≠ w.S j := w.AS j hj j hj
  have h3 : w.A j ≠ w.C j := w.AC j hj j (Nat.le_of_lt hj)
  have h4 : w.A j ≠ w.C (j + 1) := w.AC j hj (j + 1) hj
  have h5 : w.B j ≠ w.S j := w.BS j hj j hj
  have h6 : w.B j ≠ w.C j := w.BC j hj j (Nat.le_of_lt hj)
  have h7 : w.B j ≠ w.C (j + 1) := w.BC j hj (j + 1) hj
  have h8 : w.S j ≠ w.C j := w.SC j hj j (Nat.le_of_lt hj)
  have h9 : w.S j ≠ w.C (j + 1) := w.SC j hj (j + 1) hj
  have h10 : w.C j ≠ w.C (j + 1) := fun h => by
    have := w.C_inj j (Nat.le_of_lt hj) (j + 1) hj h; omega
  have hS : q' (w.S j) = xor (xor (q (w.A j)) (q (w.B j))) (q (w.C j)) := by
    simp only [q', rippleAddStep, evalRevList_cons, evalRevList_nil, evalRev_cnot, evalRev_ccx]
    cases ha : q (w.A j) <;> cases hb : q (w.B j) <;> cases hc : q (w.C j) <;>
      simp [hSj, hCj, ha, hb, hc, h2, h5, h8.symm, h9, h10, h9.symm]
  have hC : q' (w.C (j + 1)) =
      xor (q (w.A j) && q (w.B j)) (q (w.C j) && xor (q (w.A j)) (q (w.B j))) := by
    simp only [q', rippleAddStep, evalRevList_cons, evalRevList_nil, evalRev_cnot, evalRev_ccx]
    cases ha : q (w.A j) <;> cases hb : q (w.B j) <;> cases hc : q (w.C j) <;>
      simp [hSj, hCj, ha, hb, hc, h2, h5, h8.symm, h9, h10, h9.symm]
  refine ⟨?_, ?_⟩
  · intro z hzS hzC
    simp only [q', rippleAddStep, evalRevList_cons, evalRevList_nil, evalRev_cnot, evalRev_ccx]
    simp [hzS, hzC]
  · rw [hS, hC]; cases q (w.A j) <;> cases q (w.B j) <;> cases q (w.C j) <;> decide

lemma rippleAddGo_spec {n k : ℕ} (w : AddWires n k) :
    ∀ m (hm : m ≤ k) (q : Qubits n),
      (∀ t < m, q (w.S t) = false) → (∀ t, 1 ≤ t → t ≤ m → q (w.C t) = false) →
      let q' := evalRevList (rippleAddGo w m hm) q
      (∀ z : Fin n, (∀ t < m, z ≠ w.S t) → (∀ t, 1 ≤ t → t ≤ m → z ≠ w.C t) → q' z = q z) ∧
        regVal q' w.S m + (q' (w.C m)).toNat * 2 ^ m =
          regVal q w.A m + regVal q w.B m + (q (w.C 0)).toNat
  | 0, _, q, _, _ => ⟨fun _ _ _ => rfl, by simp [rippleAddGo, regVal]⟩
  | m + 1, hm, q, hS, hC => by
    have hm' : m ≤ k := Nat.le_of_lt hm
    have ih := rippleAddGo_spec w m hm' q (fun t ht => hS t (by omega)) (fun t ht1 ht2 => hC t ht1 (by omega))
    set q₁ := evalRevList (rippleAddGo w m hm') q
    have hSm : q₁ (w.S m) = false := by
      rw [ih.1 (w.S m) (fun t ht heq => by have := w.S_inj m hm t (by omega) heq; omega)
        (fun t _ ht heq => w.SC m hm t (by omega) heq)]; exact hS m (Nat.lt_succ_self m)
    have hCm1 : q₁ (w.C (m + 1)) = false := by
      rw [ih.1 (w.C (m + 1)) (fun t ht heq => w.SC t (by omega) (m + 1) hm heq.symm)
        (fun t _ ht heq => by have := w.C_inj (m + 1) hm t (by omega) heq; omega)]
      exact hC (m + 1) (by omega) (le_refl _)
    have hstep := rippleAddStep_spec w m hm q₁ hSm hCm1
    set q₂ := evalRevList (rippleAddStep w m hm) q₁
    have hq₂_eq : evalRevList (rippleAddGo w (m + 1) hm) q = q₂ := by
      simp [rippleAddGo, evalRevList_append, q₁, q₂]
    rw [hq₂_eq]
    refine ⟨?_, ?_⟩
    · intro z hzS hzC
      rw [hstep.1 z (hzS m (Nat.lt_succ_self m)) (hzC (m + 1) (by omega) (le_refl _))]
      exact ih.1 z (fun t ht => hzS t (by omega)) (fun t ht1 ht2 => hzC t ht1 (by omega))
    · have hS_eq : regVal q₂ w.S m = regVal q₁ w.S m := regVal_eq_of_eq fun t ht =>
        hstep.1 (w.S t) (fun heq => by have := w.S_inj t (by omega) m hm heq; omega)
          (w.SC t (by omega) (m + 1) hm)
      have hAm_eq : q₁ (w.A m) = q (w.A m) :=
        ih.1 (w.A m) (fun t ht => w.AS m hm t (by omega)) (fun t _ ht => w.AC m hm t (by omega))
      have hBm_eq : q₁ (w.B m) = q (w.B m) :=
        ih.1 (w.B m) (fun t ht => w.BS m hm t (by omega)) (fun t _ ht => w.BC m hm t (by omega))
      rw [regVal_succ q₂ w.S m, hS_eq, regVal_succ q w.A m, regVal_succ q w.B m, pow_succ]
      have hs := hstep.2; rw [hAm_eq, hBm_eq] at hs
      have hm_mul := congrArg (· * 2 ^ m) hs
      nlinarith [ih.2]

lemma rippleAdd_spec {n k : ℕ} (w : AddWires n k) (q : Qubits n)
    (hS : ∀ t < k, q (w.S t) = false) (hC : ∀ t ≤ k, q (w.C t) = false) :
    let q' := evalRevList (rippleAdd w) q
    (∀ z : Fin n, (∀ t < k, z ≠ w.S t) → (∀ t, 1 ≤ t → t ≤ k → z ≠ w.C t) → q' z = q z) ∧
      regVal q' w.S k + (q' (w.C k)).toNat * 2 ^ k = regVal q w.A k + regVal q w.B k := by
  have h := rippleAddGo_spec w k le_rfl q hS (fun t _ ht2 => hC t ht2)
  have hC0 : q (w.C 0) = false := hC 0 (Nat.zero_le k)
  simpa [rippleAdd, hC0] using h

structure SubWires (n k : ℕ) where
  X : ℕ → Fin n
  Y : ℕ → Fin n
  D : ℕ → Fin n
  Br : ℕ → Fin n
  D_inj : ∀ i < k, ∀ j < k, D i = D j → i = j
  Br_inj : ∀ i ≤ k, ∀ j ≤ k, Br i = Br j → i = j
  XY : ∀ i < k, ∀ j < k, X i ≠ Y j
  XD : ∀ i < k, ∀ j < k, X i ≠ D j
  XBr : ∀ i < k, ∀ j ≤ k, X i ≠ Br j
  YD : ∀ i < k, ∀ j < k, Y i ≠ D j
  YBr : ∀ i < k, ∀ j ≤ k, Y i ≠ Br j
  DBr : ∀ i < k, ∀ j ≤ k, D i ≠ Br j

def rippleSubStep {n k : ℕ} (w : SubWires n k) (j : ℕ) (hj : j < k) : List (RevGate n) :=
  [ .cnot (w.X j) (w.D j) (w.XD j hj j hj),
    .x (w.D j),
    .ccx (w.D j) (w.Y j) (w.Br (j + 1)) (w.YD j hj j hj).symm
      (w.DBr j hj (j + 1) hj) (w.YBr j hj (j + 1) hj),
    .cnot (w.Y j) (w.D j) (w.YD j hj j hj),
    .ccx (w.Br j) (w.D j) (w.Br (j + 1)) (w.DBr j hj j (Nat.le_of_lt hj)).symm
      (w.Br_inj j (Nat.le_of_lt hj) (j + 1) hj |>.mt (by omega))
      (w.DBr j hj (j + 1) hj),
    .x (w.D j),
    .cnot (w.Br j) (w.D j) (w.DBr j hj j (Nat.le_of_lt hj)).symm ]

def rippleSubGo {n k : ℕ} (w : SubWires n k) : ∀ m ≤ k, List (RevGate n)
  | 0, _ => []
  | m + 1, hm => rippleSubGo w m (Nat.le_of_lt hm) ++ rippleSubStep w m hm

def rippleSub {n k : ℕ} (w : SubWires n k) : List (RevGate n) := rippleSubGo w k le_rfl

lemma rippleSubGo_length {n k : ℕ} (w : SubWires n k) :
    ∀ m (hm : m ≤ k), (rippleSubGo w m hm).length = 7 * m
  | 0, _ => rfl
  | m + 1, hm => by simp [rippleSubGo, rippleSubGo_length w m (Nat.le_of_lt hm), rippleSubStep, Nat.mul_succ]

lemma rippleSub_length {n k : ℕ} (w : SubWires n k) : (rippleSub w).length = 7 * k :=
  rippleSubGo_length w k le_rfl

lemma rippleSubStep_spec {n k : ℕ} (w : SubWires n k) (j : ℕ) (hj : j < k) (q : Qubits n)
    (hDj : q (w.D j) = false) (hBrj : q (w.Br (j + 1)) = false) :
    let q' := evalRevList (rippleSubStep w j hj) q
    (∀ z : Fin n, z ≠ w.D j → z ≠ w.Br (j + 1) → q' z = q z) ∧
      (q' (w.D j)).toNat + (q (w.Y j)).toNat + (q (w.Br j)).toNat =
        (q (w.X j)).toNat + 2 * (q' (w.Br (j + 1))).toNat := by
  intro q'
  have h1 : w.X j ≠ w.Y j := w.XY j hj j hj
  have h2 : w.X j ≠ w.D j := w.XD j hj j hj
  have h3 : w.X j ≠ w.Br j := w.XBr j hj j (Nat.le_of_lt hj)
  have h4 : w.X j ≠ w.Br (j + 1) := w.XBr j hj (j + 1) hj
  have h5 : w.Y j ≠ w.D j := w.YD j hj j hj
  have h6 : w.Y j ≠ w.Br j := w.YBr j hj j (Nat.le_of_lt hj)
  have h7 : w.Y j ≠ w.Br (j + 1) := w.YBr j hj (j + 1) hj
  have h8 : w.D j ≠ w.Br j := w.DBr j hj j (Nat.le_of_lt hj)
  have h9 : w.D j ≠ w.Br (j + 1) := w.DBr j hj (j + 1) hj
  have h10 : w.Br j ≠ w.Br (j + 1) := fun h => by
    have := w.Br_inj j (Nat.le_of_lt hj) (j + 1) hj h; omega
  have hD : q' (w.D j) = xor (xor (q (w.X j)) (q (w.Y j))) (q (w.Br j)) := by
    simp only [q', rippleSubStep, evalRevList_cons, evalRevList_nil, evalRev_cnot, evalRev_x, evalRev_ccx]
    cases hx : q (w.X j) <;> cases hy : q (w.Y j) <;> cases hbr : q (w.Br j) <;>
      simp [hDj, hBrj, hy, hbr, h5, h7, h9, h10, h8.symm, h9.symm]
  have hB : q' (w.Br (j + 1)) =
      xor ((!(q (w.X j))) && q (w.Y j)) (q (w.Br j) && !(xor (q (w.X j)) (q (w.Y j)))) := by
    simp only [q', rippleSubStep, evalRevList_cons, evalRevList_nil, evalRev_cnot, evalRev_x, evalRev_ccx]
    cases hx : q (w.X j) <;> cases hy : q (w.Y j) <;> cases hbr : q (w.Br j) <;>
      simp [hDj, hBrj, hy, hbr, h5, h7, h9, h10, h8.symm, h9.symm]
  refine ⟨?_, ?_⟩
  · intro z hzD hzBr
    simp only [q', rippleSubStep, evalRevList_cons, evalRevList_nil, evalRev_cnot, evalRev_x, evalRev_ccx]
    simp [hzD, hzBr]
  · rw [hD, hB]; cases q (w.X j) <;> cases q (w.Y j) <;> cases q (w.Br j) <;> decide

lemma rippleSubGo_spec {n k : ℕ} (w : SubWires n k) :
    ∀ m (hm : m ≤ k) (q : Qubits n),
      (∀ t < m, q (w.D t) = false) → (∀ t, 1 ≤ t → t ≤ m → q (w.Br t) = false) →
      let q' := evalRevList (rippleSubGo w m hm) q
      (∀ z : Fin n, (∀ t < m, z ≠ w.D t) → (∀ t, 1 ≤ t → t ≤ m → z ≠ w.Br t) → q' z = q z) ∧
        regVal q' w.D m + regVal q w.Y m + (q (w.Br 0)).toNat =
          regVal q w.X m + (q' (w.Br m)).toNat * 2 ^ m
  | 0, _, q, _, _ => ⟨fun _ _ _ => rfl, by simp [rippleSubGo, regVal]⟩
  | m + 1, hm, q, hD, hBr => by
    have hm' : m ≤ k := Nat.le_of_lt hm
    have ih := rippleSubGo_spec w m hm' q (fun t ht => hD t (by omega))
      (fun t ht1 ht2 => hBr t ht1 (by omega))
    set q₁ := evalRevList (rippleSubGo w m hm') q
    have hDm : q₁ (w.D m) = false := by
      rw [ih.1 (w.D m) (fun t ht heq => by have := w.D_inj m hm t (by omega) heq; omega)
        (fun t _ ht heq => w.DBr m hm t (by omega) heq)]; exact hD m (Nat.lt_succ_self m)
    have hBrm1 : q₁ (w.Br (m + 1)) = false := by
      rw [ih.1 (w.Br (m + 1)) (fun t ht heq => w.DBr t (by omega) (m + 1) hm heq.symm)
        (fun t _ ht heq => by have := w.Br_inj (m + 1) hm t (by omega) heq; omega)]
      exact hBr (m + 1) (by omega) (le_refl _)
    have hstep := rippleSubStep_spec w m hm q₁ hDm hBrm1
    set q₂ := evalRevList (rippleSubStep w m hm) q₁
    have hq₂_eq : evalRevList (rippleSubGo w (m + 1) hm) q = q₂ := by
      simp [rippleSubGo, evalRevList_append, q₁, q₂]
    rw [hq₂_eq]
    refine ⟨?_, ?_⟩
    · intro z hzD hzBr
      rw [hstep.1 z (hzD m (Nat.lt_succ_self m)) (hzBr (m + 1) (by omega) (le_refl _))]
      exact ih.1 z (fun t ht => hzD t (by omega)) (fun t ht1 ht2 => hzBr t ht1 (by omega))
    · have hD_eq : regVal q₂ w.D m = regVal q₁ w.D m := regVal_eq_of_eq fun t ht =>
        hstep.1 (w.D t) (fun heq => by have := w.D_inj t (by omega) m hm heq; omega)
          (w.DBr t (by omega) (m + 1) hm)
      have hXm_eq : q₁ (w.X m) = q (w.X m) :=
        ih.1 (w.X m) (fun t ht => w.XD m hm t (by omega)) (fun t _ ht => w.XBr m hm t (by omega))
      have hYm_eq : q₁ (w.Y m) = q (w.Y m) :=
        ih.1 (w.Y m) (fun t ht => w.YD m hm t (by omega)) (fun t _ ht => w.YBr m hm t (by omega))
      rw [regVal_succ q₂ w.D m, hD_eq, regVal_succ q w.X m, regVal_succ q w.Y m, pow_succ]
      have hs := hstep.2; rw [hXm_eq, hYm_eq] at hs
      have hm_mul := congrArg (· * 2 ^ m) hs
      nlinarith [ih.2]

lemma rippleSub_spec {n k : ℕ} (w : SubWires n k) (q : Qubits n)
    (hD : ∀ t < k, q (w.D t) = false) (hBr : ∀ t ≤ k, q (w.Br t) = false) :
    let q' := evalRevList (rippleSub w) q
    (∀ z : Fin n, (∀ t < k, z ≠ w.D t) → (∀ t, 1 ≤ t → t ≤ k → z ≠ w.Br t) → q' z = q z) ∧
      q' (w.Br k) = decide (regVal q w.X k < regVal q w.Y k) ∧
      (regVal q w.Y k ≤ regVal q w.X k → regVal q' w.D k = regVal q w.X k - regVal q w.Y k) := by
  have h := rippleSubGo_spec w k le_rfl q hD (fun t _ ht2 => hBr t ht2)
  have hBr0 : q (w.Br 0) = false := hBr 0 (Nat.zero_le k)
  simp only [hBr0, Bool.toNat_false, add_zero] at h
  change (∀ z : Fin n, (∀ t < k, z ≠ w.D t) → (∀ t, 1 ≤ t → t ≤ k → z ≠ w.Br t) →
      evalRevList (rippleSub w) q z = q z) ∧
    regVal (evalRevList (rippleSub w) q) w.D k + regVal q w.Y k =
      regVal q w.X k + (evalRevList (rippleSub w) q (w.Br k)).toNat * 2 ^ k at h
  have hltD := regVal_lt (evalRevList (rippleSub w) q) w.D k
  have hltX := regVal_lt q w.X k
  have hltY := regVal_lt q w.Y k
  have hpow_pos : 0 < 2 ^ k := by positivity
  rcases h with ⟨h1, h2⟩
  refine ⟨h1, ?_, ?_⟩
  · by_cases hxy : regVal q w.X k < regVal q w.Y k
    · rw [decide_eq_true hxy]
      cases hbk : evalRevList (rippleSub w) q (w.Br k)
      · simp [hbk] at h2; linarith
      · rfl
    · rw [decide_eq_false hxy]
      cases hbk : evalRevList (rippleSub w) q (w.Br k)
      · rfl
      · simp [hbk] at h2; linarith
  · intro hle
    cases hbk : evalRevList (rippleSub w) q (w.Br k)
    · simp [hbk] at h2; omega
    · simp [hbk] at h2; linarith

def gateAvoids {n : ℕ} (P : Fin n → Prop) : RevGate n → Prop
  | .x i => ¬ P i
  | .cnot c t _ => ¬ P c ∧ ¬ P t
  | .ccx a b t _ _ _ => ¬ P a ∧ ¬ P b ∧ ¬ P t

lemma evalRev_update_comm {n : ℕ} (P : Fin n → Prop) (g : RevGate n) (hg : gateAvoids P g)
    (q₁ q₂ : Qubits n) (hagree : ∀ z, ¬ P z → q₁ z = q₂ z) :
    (∀ z, ¬ P z → evalRev g q₁ z = evalRev g q₂ z) ∧ (∀ z, P z → evalRev g q₂ z = q₂ z) := by
  cases g with
  | x i =>
    have hi : ¬ P i := hg
    constructor
    · intro z hz; by_cases hzi : z = i
      · subst hzi; rw [evalRev_x, evalRev_x, Function.update_self, Function.update_self, hagree z hz]
      · simp [hzi, hagree z hz]
    · intro z hz; have hne : z ≠ i := fun h => by subst h; exact hi hz
      rw [evalRev_x, Function.update_of_ne hne]
  | cnot c t hct =>
    have hc : ¬ P c := hg.1; have ht : ¬ P t := hg.2
    constructor
    · intro z hz; by_cases hzt : z = t
      · rw [hzt, evalRev_cnot, evalRev_cnot, Function.update_self, Function.update_self, hagree c hc, hagree t ht]
      · simp [hzt, hagree z hz]
    · intro z hz; have hne : z ≠ t := fun h => by subst h; exact ht hz
      rw [evalRev_cnot, Function.update_of_ne hne]
  | ccx a b t hab hat hbt =>
    have ha : ¬ P a := hg.1; have hb : ¬ P b := hg.2.1; have ht : ¬ P t := hg.2.2
    constructor
    · intro z hz; by_cases hzt : z = t
      · rw [hzt, evalRev_ccx, evalRev_ccx, Function.update_self, Function.update_self,
          hagree a ha, hagree b hb, hagree t ht]
      · simp [hzt, hagree z hz]
    · intro z hz; have hne : z ≠ t := fun h => by subst h; exact ht hz
      rw [evalRev_ccx, Function.update_of_ne hne]

lemma evalRevList_update_comm {n : ℕ} (P : Fin n → Prop) (c : List (RevGate n))
    (hc : ∀ g ∈ c, gateAvoids P g) (q₁ q₂ : Qubits n)
    (hagree : ∀ z, ¬ P z → q₁ z = q₂ z) :
    (∀ z, ¬ P z → evalRevList c q₁ z = evalRevList c q₂ z) ∧
      (∀ z, P z → evalRevList c q₂ z = q₂ z) := by
  induction c generalizing q₁ q₂ with
  | nil => exact ⟨hagree, fun _ _ => rfl⟩
  | cons g gs ih =>
    have hg : gateAvoids P g := hc g (by simp)
    have hgs : ∀ g' ∈ gs, gateAvoids P g' := fun g' hg' => hc g' (by simp [hg'])
    have hstep := evalRev_update_comm P g hg q₁ q₂ hagree
    have ih' := ih hgs (evalRev g q₁) (evalRev g q₂) hstep.1
    refine ⟨ih'.1, fun z hz => ?_⟩
    rw [evalRevList_cons, ih'.2 z hz, hstep.2 z hz]

def initNatGo {n : ℕ} (M : ℕ) (X : ℕ → Fin n) : ℕ → List (RevGate n)
  | 0 => []
  | m + 1 => initNatGo M X m ++ (if M.testBit m then [.x (X m)] else [])

def initNat {n : ℕ} (M k : ℕ) (X : ℕ → Fin n) : List (RevGate n) := initNatGo M X k

lemma initNatGo_length {n : ℕ} (M : ℕ) (X : ℕ → Fin n) : ∀ m, (initNatGo M X m).length ≤ m
  | 0 => le_refl 0
  | m + 1 => by have ih := initNatGo_length M X m; simp only [initNatGo, List.length_append]; split_ifs <;> simp <;> omega

lemma initNat_length {n : ℕ} (M k : ℕ) (X : ℕ → Fin n) : (initNat M k X).length ≤ k :=
  initNatGo_length M X k

lemma initNat_avoid {n : ℕ} (P : Fin n → Prop) (M k : ℕ) (X : ℕ → Fin n)
    (hX : ∀ j < k, ¬ P (X j)) : ∀ g ∈ initNat M k X, gateAvoids P g := by
  unfold initNat
  have go : ∀ m ≤ k, ∀ g ∈ initNatGo M X m, gateAvoids P g := by
    intro m hm; induction m with
    | zero => intro g hg; simp [initNatGo] at hg
    | succ m ih =>
      intro g hg; simp only [initNatGo, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · split_ifs at hg
        · simp only [List.mem_singleton] at hg; subst hg; exact hX m hm
        · simp at hg
  exact go k le_rfl

lemma initNatGo_spec {n : ℕ} (M : ℕ) (X : ℕ → Fin n) :
    ∀ m (_ : ∀ i < m, ∀ j < m, X i = X j → i = j) (q : Qubits n),
      (∀ z : Fin n, (∀ j < m, z ≠ X j) → evalRevList (initNatGo M X m) q z = q z) ∧
        (∀ j < m, evalRevList (initNatGo M X m) q (X j) = xor (q (X j)) (M.testBit j))
  | 0, _, q => ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | m + 1, hX, q => by
    have ih := initNatGo_spec M X m (fun i hi j hj => hX i (by omega) j (by omega)) q
    set q₁ := evalRevList (initNatGo M X m) q
    have hq₁_eq : evalRevList (initNatGo M X (m + 1)) q =
        evalRevList (if M.testBit m then [.x (X m)] else []) q₁ := by
      simp [initNatGo, evalRevList_append, q₁]
    rw [hq₁_eq]; constructor
    · intro z hz
      have hzm : z ≠ X m := hz m (Nat.lt_succ_self m)
      have h1 := ih.1 z (fun j hj => hz j (by omega))
      split_ifs <;> simp [hzm, h1]
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        have h1 := ih.1 (X j) (fun i hi heq => by have := hX i (by omega) j (Nat.lt_succ_self j) heq.symm; omega)
        cases hb : M.testBit j <;> simp [h1]
      · have hne : X j ≠ X m := fun heq => by have := hX j (by omega) m (Nat.lt_succ_self m) heq; omega
        have h1 := ih.2 j (by omega)
        split_ifs <;> simp [hne, h1]

lemma initNat_spec {n : ℕ} (M k : ℕ) (X : ℕ → Fin n)
    (hX : ∀ i < k, ∀ j < k, X i = X j → i = j) (q : Qubits n) :
    (∀ z : Fin n, (∀ j < k, z ≠ X j) → evalRevList (initNat M k X) q z = q z) ∧
      (∀ j < k, evalRevList (initNat M k X) q (X j) = xor (q (X j)) (M.testBit j)) :=
  initNatGo_spec M X k hX q

def ccxLoopGo {n k : ℕ} (ctrl : Fin n) (src dst : ℕ → Fin n)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ j < k, src j ≠ dst j) : ∀ m ≤ k, List (RevGate n)
  | 0, _ => []
  | m + 1, hm => ccxLoopGo ctrl src dst hcs hcd hsd m (Nat.le_of_lt hm) ++
      [.ccx ctrl (src m) (dst m) (hcs m hm) (hcd m hm) (hsd m hm)]

def ccxLoop {n : ℕ} (ctrl : Fin n) (src dst : ℕ → Fin n) (k : ℕ)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ j < k, src j ≠ dst j) : List (RevGate n) :=
  ccxLoopGo ctrl src dst hcs hcd hsd k le_rfl

lemma ccxLoopGo_length {n k : ℕ} (ctrl : Fin n) (src dst : ℕ → Fin n)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ j < k, src j ≠ dst j) :
    ∀ m (hm : m ≤ k), (ccxLoopGo ctrl src dst hcs hcd hsd m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [ccxLoopGo, List.length_append, ccxLoopGo_length ctrl src dst hcs hcd hsd m (Nat.le_of_lt hm)]; rfl

lemma ccxLoop_length {n : ℕ} (ctrl : Fin n) (src dst : ℕ → Fin n) (k : ℕ)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ j < k, src j ≠ dst j) :
    (ccxLoop ctrl src dst k hcs hcd hsd).length = k :=
  ccxLoopGo_length ctrl src dst hcs hcd hsd k le_rfl

lemma ccxLoopGo_avoid {n k : ℕ} (P : Fin n → Prop) (ctrl : Fin n) (src dst : ℕ → Fin n)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ j < k, src j ≠ dst j)
    (hc : ¬ P ctrl) (hs : ∀ j < k, ¬ P (src j)) (hd : ∀ j < k, ¬ P (dst j)) :
    ∀ m (hm : m ≤ k), ∀ g ∈ ccxLoopGo ctrl src dst hcs hcd hsd m hm, gateAvoids P g
  | 0, _, _, hg => by simp [ccxLoopGo] at hg
  | m + 1, hm, g, hg => by
    simp only [ccxLoopGo, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ccxLoopGo_avoid P ctrl src dst hcs hcd hsd hc hs hd m (Nat.le_of_lt hm) g hg
    · exact ⟨hc, hs m hm, hd m hm⟩

lemma ccxLoop_avoid {n : ℕ} (P : Fin n → Prop) (ctrl : Fin n) (src dst : ℕ → Fin n) (k : ℕ)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ j < k, src j ≠ dst j)
    (hc : ¬ P ctrl) (hs : ∀ j < k, ¬ P (src j)) (hd : ∀ j < k, ¬ P (dst j)) :
    ∀ g ∈ ccxLoop ctrl src dst k hcs hcd hsd, gateAvoids P g :=
  ccxLoopGo_avoid P ctrl src dst hcs hcd hsd hc hs hd k le_rfl

lemma ccxLoopGo_spec {n k : ℕ} (ctrl : Fin n) (src dst : ℕ → Fin n)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ i < k, ∀ j < k, src i ≠ dst j)
    (hd_inj : ∀ i < k, ∀ j < k, dst i = dst j → i = j) :
    ∀ m (hm : m ≤ k) (q : Qubits n),
      (∀ z : Fin n, (∀ j < m, z ≠ dst j) →
        evalRevList (ccxLoopGo ctrl src dst hcs hcd (fun j hj => hsd j hj j hj) m hm) q z = q z) ∧
      (∀ j < m, evalRevList (ccxLoopGo ctrl src dst hcs hcd (fun j hj => hsd j hj j hj) m hm) q (dst j) =
        xor (q (dst j)) (q ctrl && q (src j)))
  | 0, _, q => ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | m + 1, hm, q => by
    have ih := ccxLoopGo_spec ctrl src dst hcs hcd hsd hd_inj m (Nat.le_of_lt hm) q
    set q₁ := evalRevList (ccxLoopGo ctrl src dst hcs hcd (fun j hj => hsd j hj j hj) m (Nat.le_of_lt hm)) q
    have hq₁_eq : evalRevList (ccxLoopGo ctrl src dst hcs hcd (fun j hj => hsd j hj j hj) (m + 1) hm) q =
        evalRev (.ccx ctrl (src m) (dst m) (hcs m hm) (hcd m hm) (hsd m hm m hm)) q₁ := by
      simp [ccxLoopGo, evalRevList_append, q₁]
    rw [hq₁_eq]
    have hctrl : q₁ ctrl = q ctrl := ih.1 ctrl (fun j hj => hcd j (by omega))
    have hsrc : q₁ (src m) = q (src m) := ih.1 (src m) (fun j hj => hsd m hm j (by omega))
    constructor
    · intro z hz; rw [evalRev_ccx, Function.update_of_ne (hz m (Nat.lt_succ_self m))]
      exact ih.1 z (fun j hj => hz j (by omega))
    · intro j hj; by_cases hjm : j = m
      · subst hjm
        have hdj := ih.1 (dst j) (fun i hi heq => by have := hd_inj j hm i (by omega) heq; omega)
        simp only [evalRev_ccx, Function.update_self, hctrl, hsrc, hdj]
      · have hne : dst j ≠ dst m := fun heq => by have := hd_inj j (by omega) m hm heq; omega
        rw [evalRev_ccx, Function.update_of_ne hne]; exact ih.2 j (by omega)

lemma ccxLoop_spec {n : ℕ} (ctrl : Fin n) (src dst : ℕ → Fin n) (k : ℕ)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ i < k, ∀ j < k, src i ≠ dst j)
    (hd_inj : ∀ i < k, ∀ j < k, dst i = dst j → i = j) (q : Qubits n) :
    let q' := evalRevList (ccxLoop ctrl src dst k hcs hcd (fun j hj => hsd j hj j hj)) q
    (∀ z : Fin n, (∀ j < k, z ≠ dst j) → q' z = q z) ∧
      (∀ j < k, q' (dst j) = xor (q (dst j)) (q ctrl && q (src j))) :=
  ccxLoopGo_spec ctrl src dst hcs hcd hsd hd_inj k le_rfl q

/-! #### Wire layout for `dgatePrepRev` -/

def dgateInW (r L : ℕ) : ℕ := (r + 2) * L
def dgateMidW (r L : ℕ) : ℕ := (2 * r + 3) * L
def dgatePrepW (r L : ℕ) : ℕ := (2 * r + 15) * L + 14

lemma dgatePrepW_eq (r L : ℕ) : dgatePrepW r L = dgateMidW r L + 12 * L + 14 := by
  simp only [dgatePrepW, dgateMidW]; ring

lemma dgateInW_add_eq (r L : ℕ) : dgateInW r L + (r + 1) * L = dgateMidW r L := by
  simp only [dgateInW, dgateMidW]; ring

lemma three_L_le_dgateMidW (r L : ℕ) : 3 * L ≤ dgateMidW r L :=
  Nat.mul_le_mul_right L (by omega)

lemma two_L_le_mul_succ (r L : ℕ) (hr : 1 ≤ r) : 2 * L ≤ (r + 1) * L :=
  Nat.mul_le_mul_right L (by omega)

def regγ_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨min j L, by have := three_L_le_dgateMidW r L; have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def wireF_w (r L : ℕ) : Fin (dgatePrepW r L) :=
  ⟨L, by have := three_L_le_dgateMidW r L; rw [dgatePrepW_eq]; omega⟩

def regα_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨2 * L + min j L, by have := three_L_le_dgateMidW r L; have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def outF_w (r L : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateInW r L, by have := dgateInW_add_eq r L; rw [dgatePrepW_eq]; omega⟩

def outδ_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateInW r L + L + min j L, by
    have := dgateInW_add_eq r L; have := Nat.min_le_right j L
    have hL1 : L ≤ (r + 1) * L := by simpa using Nat.mul_le_mul_right L (by omega : 1 ≤ r + 1)
    rw [dgatePrepW_eq]; omega⟩

def regβ_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + min j L, by have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def regδ_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + L + min j L, by have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def regAnd_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 2 * L + min j L, by have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def regM_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 3 * L + min j L, by have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def regS_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 4 * L + 1 + min j L, by have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def regC_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 5 * L + 2 + min j (L + 1), by have := Nat.min_le_right j (L + 1); rw [dgatePrepW_eq]; omega⟩

def regD1_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 6 * L + 4 + min j L, by have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def regBr1_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 7 * L + 5 + min j (L + 1), by have := Nat.min_le_right j (L + 1); rw [dgatePrepW_eq]; omega⟩

def regD2_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 8 * L + 7 + min j L, by have := Nat.min_le_right j L; rw [dgatePrepW_eq]; omega⟩

def regBr2_w (r L j : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 9 * L + 8 + min j (L + 1), by have := Nat.min_le_right j (L + 1); rw [dgatePrepW_eq]; omega⟩

def zA_w (r L : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 10 * L + 10, by rw [dgatePrepW_eq]; omega⟩

def zB_w (r L : ℕ) : Fin (dgatePrepW r L) :=
  ⟨dgateMidW r L + 10 * L + 11, by rw [dgatePrepW_eq]; omega⟩

def InScratch (r L : ℕ) (z : Fin (dgatePrepW r L)) : Prop :=
  dgateMidW r L + 3 * L ≤ z.val ∧ z.val < dgateMidW r L + 10 * L + 10

lemma regM_inScratch {r L j : ℕ} : InScratch r L (regM_w r L j) := by simp [InScratch, regM_w]; omega
lemma regS_inScratch {r L j : ℕ} : InScratch r L (regS_w r L j) := by simp [InScratch, regS_w]; omega
lemma regC_inScratch {r L j : ℕ} : InScratch r L (regC_w r L j) := by simp [InScratch, regC_w]; omega
lemma regD1_inScratch {r L j : ℕ} : InScratch r L (regD1_w r L j) := by simp [InScratch, regD1_w]; omega
lemma regBr1_inScratch {r L j : ℕ} : InScratch r L (regBr1_w r L j) := by simp [InScratch, regBr1_w]; omega
lemma regD2_inScratch {r L j : ℕ} : InScratch r L (regD2_w r L j) := by simp [InScratch, regD2_w]; omega
lemma regBr2_inScratch {r L j : ℕ} : InScratch r L (regBr2_w r L j) := by simp [InScratch, regBr2_w]; omega

lemma regM_inj {r L i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (heq : regM_w r L i = regM_w r L j) : i = j := by
  simp only [regM_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega
lemma regS_inj {r L i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (heq : regS_w r L i = regS_w r L j) : i = j := by
  simp only [regS_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega
lemma regC_inj {r L i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1) (heq : regC_w r L i = regC_w r L j) : i = j := by
  simp only [regC_w, Fin.ext_iff] at heq; rw [min_eq_left hi, min_eq_left hj] at heq; omega
lemma regD1_inj {r L i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (heq : regD1_w r L i = regD1_w r L j) : i = j := by
  simp only [regD1_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega
lemma regBr1_inj {r L i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1) (heq : regBr1_w r L i = regBr1_w r L j) : i = j := by
  simp only [regBr1_w, Fin.ext_iff] at heq; rw [min_eq_left hi, min_eq_left hj] at heq; omega
lemma regD2_inj {r L i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (heq : regD2_w r L i = regD2_w r L j) : i = j := by
  simp only [regD2_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega
lemma regBr2_inj {r L i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1) (heq : regBr2_w r L i = regBr2_w r L j) : i = j := by
  simp only [regBr2_w, Fin.ext_iff] at heq; rw [min_eq_left hi, min_eq_left hj] at heq; omega

lemma regM_ne_regS {r L i j : ℕ} : regM_w r L i ≠ regS_w r L j := by
  intro heq; simp only [regM_w, regS_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regM_ne_regC {r L i j : ℕ} : regM_w r L i ≠ regC_w r L j := by
  intro heq; simp only [regM_w, regC_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regM_ne_regD1 {r L i j : ℕ} : regM_w r L i ≠ regD1_w r L j := by
  intro heq; simp only [regM_w, regD1_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regM_ne_regBr1 {r L i j : ℕ} : regM_w r L i ≠ regBr1_w r L j := by
  intro heq; simp only [regM_w, regBr1_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regM_ne_regD2 {r L i j : ℕ} : regM_w r L i ≠ regD2_w r L j := by
  intro heq; simp only [regM_w, regD2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regM_ne_regBr2 {r L i j : ℕ} : regM_w r L i ≠ regBr2_w r L j := by
  intro heq; simp only [regM_w, regBr2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regS_ne_regC {r L i j : ℕ} : regS_w r L i ≠ regC_w r L j := by
  intro heq; simp only [regS_w, regC_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regS_ne_regD1 {r L i j : ℕ} : regS_w r L i ≠ regD1_w r L j := by
  intro heq; simp only [regS_w, regD1_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regS_ne_regBr1 {r L i j : ℕ} : regS_w r L i ≠ regBr1_w r L j := by
  intro heq; simp only [regS_w, regBr1_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regS_ne_regD2 {r L i j : ℕ} : regS_w r L i ≠ regD2_w r L j := by
  intro heq; simp only [regS_w, regD2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regS_ne_regBr2 {r L i j : ℕ} : regS_w r L i ≠ regBr2_w r L j := by
  intro heq; simp only [regS_w, regBr2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regC_ne_regD1 {r L i j : ℕ} : regC_w r L i ≠ regD1_w r L j := by
  intro heq; simp only [regC_w, regD1_w, Fin.ext_iff] at heq; have := Nat.min_le_right i (L + 1); omega
lemma regC_ne_regBr1 {r L i j : ℕ} : regC_w r L i ≠ regBr1_w r L j := by
  intro heq; simp only [regC_w, regBr1_w, Fin.ext_iff] at heq; have := Nat.min_le_right i (L + 1); omega
lemma regC_ne_regD2 {r L i j : ℕ} : regC_w r L i ≠ regD2_w r L j := by
  intro heq; simp only [regC_w, regD2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i (L + 1); omega
lemma regC_ne_regBr2 {r L i j : ℕ} : regC_w r L i ≠ regBr2_w r L j := by
  intro heq; simp only [regC_w, regBr2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i (L + 1); omega
lemma regD1_ne_regBr1 {r L i j : ℕ} : regD1_w r L i ≠ regBr1_w r L j := by
  intro heq; simp only [regD1_w, regBr1_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regD1_ne_regD2 {r L i j : ℕ} : regD1_w r L i ≠ regD2_w r L j := by
  intro heq; simp only [regD1_w, regD2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regD1_ne_regBr2 {r L i j : ℕ} : regD1_w r L i ≠ regBr2_w r L j := by
  intro heq; simp only [regD1_w, regBr2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regBr1_ne_regD2 {r L i j : ℕ} : regBr1_w r L i ≠ regD2_w r L j := by
  intro heq; simp only [regBr1_w, regD2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i (L + 1); omega
lemma regBr1_ne_regBr2 {r L i j : ℕ} : regBr1_w r L i ≠ regBr2_w r L j := by
  intro heq; simp only [regBr1_w, regBr2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i (L + 1); omega
lemma regD2_ne_regBr2 {r L i j : ℕ} : regD2_w r L i ≠ regBr2_w r L j := by
  intro heq; simp only [regD2_w, regBr2_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
lemma regBr1_ne_regS {r L i j : ℕ} : regBr1_w r L i ≠ regS_w r L j := regS_ne_regBr1.symm
lemma regBr1_ne_regD1 {r L i j : ℕ} : regBr1_w r L i ≠ regD1_w r L j := regD1_ne_regBr1.symm

lemma rippleAdd_avoid {n k : ℕ} (w : AddWires n k) (Q : Fin n → Prop)
    (ha : ∀ j < k, ¬ Q (w.A j)) (hb : ∀ j < k, ¬ Q (w.B j))
    (hs : ∀ j < k, ¬ Q (w.S j)) (hc : ∀ j ≤ k, ¬ Q (w.C j)) :
    ∀ g ∈ rippleAdd w, gateAvoids Q g := by
  have go : ∀ m (hm : m ≤ k), ∀ g ∈ rippleAddGo w m hm, gateAvoids Q g := by
    intro m hm; induction m with
    | zero => intro g hg; simp [rippleAddGo] at hg
    | succ m ih =>
      intro g hg; simp only [rippleAddGo, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (Nat.le_of_lt hm) g hg
      · simp only [rippleAddStep, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact ⟨ha m hm, hs m hm⟩
        · exact ⟨hb m hm, hs m hm⟩
        · exact ⟨ha m hm, hb m hm, hc (m + 1) hm⟩
        · exact ⟨hc m (by omega), hs m hm, hc (m + 1) hm⟩
        · exact ⟨hc m (by omega), hs m hm⟩
  exact go k le_rfl

lemma rippleSub_avoid {n k : ℕ} (w : SubWires n k) (Q : Fin n → Prop)
    (hx : ∀ j < k, ¬ Q (w.X j)) (hy : ∀ j < k, ¬ Q (w.Y j))
    (hd : ∀ j < k, ¬ Q (w.D j)) (hbr : ∀ j ≤ k, ¬ Q (w.Br j)) :
    ∀ g ∈ rippleSub w, gateAvoids Q g := by
  have go : ∀ m (hm : m ≤ k), ∀ g ∈ rippleSubGo w m hm, gateAvoids Q g := by
    intro m hm; induction m with
    | zero => intro g hg; simp [rippleSubGo] at hg
    | succ m ih =>
      intro g hg; simp only [rippleSubGo, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (Nat.le_of_lt hm) g hg
      · simp only [rippleSubStep, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hx m hm, hd m hm⟩
        · exact hd m hm
        · exact ⟨hd m hm, hy m hm, hbr (m + 1) hm⟩
        · exact ⟨hy m hm, hd m hm⟩
        · exact ⟨hbr m (by omega), hd m hm, hbr (m + 1) hm⟩
        · exact hd m hm
        · exact ⟨hbr m (by omega), hd m hm⟩
  exact go k le_rfl

structure ValidModIO (r L : ℕ) (X Y Out : ℕ → Fin (dgatePrepW r L)) where
  Out_inj : ∀ i < L, ∀ j < L, Out i = Out j → i = j
  XY : ∀ i ≤ L, ∀ j ≤ L, X i ≠ Y j
  XOut : ∀ i ≤ L, ∀ j < L, X i ≠ Out j
  YOut : ∀ i ≤ L, ∀ j < L, Y i ≠ Out j
  X_ns : ∀ i ≤ L, ¬ InScratch r L (X i)
  Y_ns : ∀ i ≤ L, ¬ InScratch r L (Y i)
  Out_ns : ∀ j < L, ¬ InScratch r L (Out j)

def mkAdd_XM_S {r L : ℕ} (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) : AddWires (dgatePrepW r L) (L + 1) where
  A := X; B := regM_w r L; S := regS_w r L; C := regC_w r L
  S_inj := fun _ hi _ hj => regS_inj hi hj
  C_inj := fun _ hi _ hj => regC_inj hi hj
  AB := fun i hi j _ heq => h.X_ns i (by omega) (heq ▸ regM_inScratch)
  AS := fun i hi j _ heq => h.X_ns i (by omega) (heq ▸ regS_inScratch)
  AC := fun i hi j _ heq => h.X_ns i (by omega) (heq ▸ regC_inScratch)
  BS := fun _ _ _ _ => regM_ne_regS
  BC := fun _ _ _ _ => regM_ne_regC
  SC := fun _ _ _ _ => regS_ne_regC

def mkSub_XY_D1 {r L : ℕ} (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) : SubWires (dgatePrepW r L) (L + 1) where
  X := X; Y := Y; D := regD1_w r L; Br := regBr1_w r L
  D_inj := fun _ hi _ hj => regD1_inj hi hj
  Br_inj := fun _ hi _ hj => regBr1_inj hi hj
  XY := fun i hi j hj => h.XY i (by omega) j (by omega)
  XD := fun i hi j _ heq => h.X_ns i (by omega) (heq ▸ regD1_inScratch)
  XBr := fun i hi j _ heq => h.X_ns i (by omega) (heq ▸ regBr1_inScratch)
  YD := fun i hi j _ heq => h.Y_ns i (by omega) (heq ▸ regD1_inScratch)
  YBr := fun i hi j _ heq => h.Y_ns i (by omega) (heq ▸ regBr1_inScratch)
  DBr := fun _ _ _ _ => regD1_ne_regBr1

def mkSub_SY_D2 {r L : ℕ} (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) : SubWires (dgatePrepW r L) (L + 1) where
  X := regS_w r L; Y := Y; D := regD2_w r L; Br := regBr2_w r L
  D_inj := fun _ hi _ hj => regD2_inj hi hj
  Br_inj := fun _ hi _ hj => regBr2_inj hi hj
  XY := fun _ _ j hj heq => h.Y_ns j (by omega) (heq ▸ regS_inScratch)
  XD := fun _ _ _ _ => regS_ne_regD2
  XBr := fun _ _ _ _ => regS_ne_regBr2
  YD := fun i hi j _ heq => h.Y_ns i (by omega) (heq ▸ regD2_inScratch)
  YBr := fun i hi j _ heq => h.Y_ns i (by omega) (heq ▸ regBr2_inScratch)
  DBr := fun _ _ _ _ => regD2_ne_regBr2

def subModMPre {r L : ℕ} (M : ℕ) (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) : List (RevGate (dgatePrepW r L)) :=
  initNat M (L + 1) (regM_w r L) ++
    rippleAdd (mkAdd_XM_S X Y Out h) ++
    rippleSub (mkSub_XY_D1 X Y Out h) ++
    rippleSub (mkSub_SY_D2 X Y Out h)

def subModMCopy {r L : ℕ} (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) : List (RevGate (dgatePrepW r L)) :=
  let xBr1 : List (RevGate (dgatePrepW r L)) := [.x (regBr1_w r L (L + 1))]
  ccxLoop (regBr1_w r L (L + 1)) (regD2_w r L) Out L
      (fun j _ heq => by simp only [regBr1_w, regD2_w, Fin.ext_iff] at heq; omega)
      (fun j hj heq => h.Out_ns j hj (by rw [← heq]; exact regBr1_inScratch))
      (fun j hj heq => h.Out_ns j hj (by rw [← heq]; exact regD2_inScratch)) ++
    xBr1 ++
    ccxLoop (regBr1_w r L (L + 1)) (regD1_w r L) Out L
      (fun j _ heq => by simp only [regBr1_w, regD1_w, Fin.ext_iff] at heq; omega)
      (fun j hj heq => h.Out_ns j hj (by rw [← heq]; exact regBr1_inScratch))
      (fun j hj heq => h.Out_ns j hj (by rw [← heq]; exact regD1_inScratch)) ++
    xBr1

def subModM {r L : ℕ} (M : ℕ) (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) : List (RevGate (dgatePrepW r L)) :=
  subModMPre M X Y Out h ++ subModMCopy X Y Out h ++ (subModMPre M X Y Out h).reverse

lemma subModM_length {r L : ℕ} (M : ℕ) (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) :
    (subModM M X Y Out h).length ≤ 42 * L + 42 := by
  have hpre : (subModMPre M X Y Out h).length ≤ 20 * L + 20 := by
    simp only [subModMPre, List.length_append, rippleAdd_length, rippleSub_length]
    have hi := initNat_length M (L + 1) (regM_w r L); omega
  have hcopy : (subModMCopy X Y Out h).length = 2 * L + 2 := by
    simp [subModMCopy, ccxLoop_length]; omega
  simp only [subModM, List.length_append, List.length_reverse]; omega

lemma subModMPre_avoid_Out {r L : ℕ} (M : ℕ) (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) (P : Fin (dgatePrepW r L) → Prop)
    (hPX : ∀ i ≤ L, ¬ P (X i)) (hPY : ∀ i ≤ L, ¬ P (Y i))
    (hPS : ∀ z, InScratch r L z → ¬ P z) :
    ∀ g ∈ subModMPre M X Y Out h, gateAvoids P g := by
  have hM : ∀ j < L + 1, ¬ P (regM_w r L j) := fun _ _ => hPS _ regM_inScratch
  have hS : ∀ j < L + 1, ¬ P (regS_w r L j) := fun _ _ => hPS _ regS_inScratch
  have hC : ∀ j ≤ L + 1, ¬ P (regC_w r L j) := fun _ _ => hPS _ regC_inScratch
  have hD1 : ∀ j < L + 1, ¬ P (regD1_w r L j) := fun _ _ => hPS _ regD1_inScratch
  have hBr1 : ∀ j ≤ L + 1, ¬ P (regBr1_w r L j) := fun _ _ => hPS _ regBr1_inScratch
  have hD2 : ∀ j < L + 1, ¬ P (regD2_w r L j) := fun _ _ => hPS _ regD2_inScratch
  have hBr2 : ∀ j ≤ L + 1, ¬ P (regBr2_w r L j) := fun _ _ => hPS _ regBr2_inScratch
  intro g hg; simp only [subModMPre, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact initNat_avoid P M (L + 1) (regM_w r L) hM g hg
  · exact rippleAdd_avoid (mkAdd_XM_S X Y Out h) P (fun j hj => hPX j (by omega)) hM hS hC g hg
  · exact rippleSub_avoid (mkSub_XY_D1 X Y Out h) P (fun j hj => hPX j (by omega))
      (fun j hj => hPY j (by omega)) hD1 hBr1 g hg
  · exact rippleSub_avoid (mkSub_SY_D2 X Y Out h) P hS (fun j hj => hPY j (by omega)) hD2 hBr2 g hg

lemma subModM_avoid {r L : ℕ} (M : ℕ) (X Y Out : ℕ → Fin (dgatePrepW r L))
    (h : ValidModIO r L X Y Out) (P : Fin (dgatePrepW r L) → Prop)
    (hPX : ∀ i ≤ L, ¬ P (X i)) (hPY : ∀ i ≤ L, ¬ P (Y i))
    (hPOut : ∀ j < L, ¬ P (Out j)) (hPS : ∀ z, InScratch r L z → ¬ P z) :
    ∀ g ∈ subModM M X Y Out h, gateAvoids P g := by
  have hpre := subModMPre_avoid_Out M X Y Out h P hPX hPY hPS
  have hcopy : ∀ g ∈ subModMCopy X Y Out h, gateAvoids P g := by
    intro g hg; simp only [subModMCopy, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg | rfl) | hg) | rfl
    · exact ccxLoop_avoid P _ _ _ L _ _ _ (hPS _ regBr1_inScratch)
        (fun _ _ => hPS _ regD2_inScratch) hPOut g hg
    · exact hPS _ regBr1_inScratch
    · exact ccxLoop_avoid P _ _ _ L _ _ _ (hPS _ regBr1_inScratch)
        (fun _ _ => hPS _ regD1_inScratch) hPOut g hg
    · exact hPS _ regBr1_inScratch
  intro g hg; simp only [subModM, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact hpre g hg
  · exact hcopy g hg
  · exact hpre g hg

lemma subModM_spec {r L : ℕ} (M : ℕ) (_ : 1 ≤ M) (hML : M < 2 ^ L)
    (X Y Out : ℕ → Fin (dgatePrepW r L)) (h : ValidModIO r L X Y Out)
    (q : Qubits (dgatePrepW r L))
    (hq_scr : ∀ z, InScratch r L z → q z = false)
    (hq_out : ∀ j < L, q (Out j) = false)
    (hqX : regVal q X (L + 1) < M) (hqY : regVal q Y (L + 1) < M) :
    let q' := evalRevList (subModM M X Y Out h) q
    (∀ z, (∀ j < L, z ≠ Out j) → q' z = q z) ∧
      (∀ z, InScratch r L z → q' z = false) ∧
      (∀ j < L, q' (Out j) = ((M + regVal q X (L + 1) - regVal q Y (L + 1)) % M).testBit j) := by
  intro q'
  let c1 := initNat M (L + 1) (regM_w r L)
  let c2 := rippleAdd (mkAdd_XM_S X Y Out h)
  let c3 := rippleSub (mkSub_XY_D1 X Y Out h)
  let c4 := rippleSub (mkSub_SY_D2 X Y Out h)
  let q1 := evalRevList c1 q
  let q2 := evalRevList c2 q1
  let q3 := evalRevList c3 q2
  let q4 := evalRevList c4 q3
  have hpre_eq : evalRevList (subModMPre M X Y Out h) q = q4 := by
    simp [subModMPre, evalRevList_append, c1, c2, c3, c4, q1, q2, q3, q4]
  have h1 := initNat_spec M (L + 1) (regM_w r L) (fun _ hi _ hj => regM_inj hi hj) q
  have hM_val : regVal q1 (regM_w r L) (L + 1) = M := by
    apply regVal_eq_of_testBit (by omega)
    intro j hj
    rw [show q1 (regM_w r L j) = evalRevList c1 q (regM_w r L j) from rfl,
      h1.2 j hj, hq_scr _ regM_inScratch, Bool.false_xor]
  have hS_zero : ∀ t < L + 1, q1 (regS_w r L t) = false := fun t _ => by
    rw [show q1 (regS_w r L t) = evalRevList c1 q (regS_w r L t) from rfl,
      h1.1 (regS_w r L t) (fun _ _ => regM_ne_regS.symm)]; exact hq_scr _ regS_inScratch
  have hC_zero : ∀ t ≤ L + 1, q1 (regC_w r L t) = false := fun t _ => by
    rw [show q1 (regC_w r L t) = evalRevList c1 q (regC_w r L t) from rfl,
      h1.1 (regC_w r L t) (fun _ _ => regM_ne_regC.symm)]; exact hq_scr _ regC_inScratch
  have h2 := rippleAdd_spec (mkAdd_XM_S X Y Out h) q1 hS_zero hC_zero
  have hX1 : regVal q1 X (L + 1) = regVal q X (L + 1) := regVal_eq_of_eq fun j hj =>
    h1.1 (X j) (fun _ _ heq => h.X_ns j (by omega) (heq ▸ regM_inScratch))
  have hS_val : regVal q2 (regS_w r L) (L + 1) = regVal q X (L + 1) + M := by
    have h2a := h2.2
    change regVal q2 (regS_w r L) (L + 1) + (q2 (regC_w r L (L + 1))).toNat * 2 ^ (L + 1) =
        regVal q1 X (L + 1) + regVal q1 (regM_w r L) (L + 1) at h2a
    rw [hX1, hM_val] at h2a
    have hlt : regVal q X (L + 1) + M < 2 ^ (L + 1) := by rw [pow_succ]; omega
    cases hc : q2 (regC_w r L (L + 1)) <;> simp [hc] at h2a <;> omega
  have hX2 : regVal q2 X (L + 1) = regVal q X (L + 1) := by
    rw [← hX1]; apply regVal_eq_of_eq; intro j hj
    exact h2.1 (X j) (fun _ _ heq => h.X_ns j (by omega) (heq ▸ regS_inScratch))
      (fun _ _ _ heq => h.X_ns j (by omega) (heq ▸ regC_inScratch))
  have hY2 : regVal q2 Y (L + 1) = regVal q Y (L + 1) := regVal_eq_of_eq fun j hj => by
    have h2y := h2.1 (Y j) (fun _ _ heq => h.Y_ns j (by omega) (heq ▸ regS_inScratch))
      (fun _ _ _ heq => h.Y_ns j (by omega) (heq ▸ regC_inScratch))
    exact h2y.trans (h1.1 (Y j) (fun _ _ heq => h.Y_ns j (by omega) (heq ▸ regM_inScratch)))
  have hD1_zero : ∀ t < L + 1, q2 (regD1_w r L t) = false := fun t _ => by
    rw [show q2 (regD1_w r L t) = evalRevList c2 q1 (regD1_w r L t) from rfl,
      h2.1 (regD1_w r L t) (fun _ _ => regS_ne_regD1.symm) (fun _ _ _ => regC_ne_regD1.symm),
      show q1 (regD1_w r L t) = evalRevList c1 q (regD1_w r L t) from rfl,
      h1.1 (regD1_w r L t) (fun _ _ => regM_ne_regD1.symm)]
    exact hq_scr _ regD1_inScratch
  have hBr1_zero : ∀ t ≤ L + 1, q2 (regBr1_w r L t) = false := fun t _ => by
    rw [show q2 (regBr1_w r L t) = evalRevList c2 q1 (regBr1_w r L t) from rfl,
      h2.1 (regBr1_w r L t) (fun _ _ => regS_ne_regBr1.symm) (fun _ _ _ => regC_ne_regBr1.symm),
      show q1 (regBr1_w r L t) = evalRevList c1 q (regBr1_w r L t) from rfl,
      h1.1 (regBr1_w r L t) (fun _ _ => regM_ne_regBr1.symm)]
    exact hq_scr _ regBr1_inScratch
  have h3 := rippleSub_spec (mkSub_XY_D1 X Y Out h) q2 hD1_zero hBr1_zero
  have hS3 : regVal q3 (regS_w r L) (L + 1) = regVal q X (L + 1) + M := by
    rw [← hS_val]; apply regVal_eq_of_eq; intro j hj
    exact h3.1 (regS_w r L j) (fun _ _ => regS_ne_regD1) (fun _ _ _ => regS_ne_regBr1)
  have hY3 : regVal q3 Y (L + 1) = regVal q Y (L + 1) := by
    rw [← hY2]; apply regVal_eq_of_eq; intro j hj
    exact h3.1 (Y j) (fun _ _ heq => h.Y_ns j (by omega) (heq ▸ regD1_inScratch))
      (fun _ _ _ heq => h.Y_ns j (by omega) (heq ▸ regBr1_inScratch))
  have hD2_zero : ∀ t < L + 1, q3 (regD2_w r L t) = false := fun t _ => by
    rw [show q3 (regD2_w r L t) = evalRevList c3 q2 (regD2_w r L t) from rfl,
      h3.1 (regD2_w r L t) (fun _ _ => regD1_ne_regD2.symm) (fun _ _ _ => regBr1_ne_regD2.symm),
      show q2 (regD2_w r L t) = evalRevList c2 q1 (regD2_w r L t) from rfl,
      h2.1 (regD2_w r L t) (fun _ _ => regS_ne_regD2.symm) (fun _ _ _ => regC_ne_regD2.symm),
      show q1 (regD2_w r L t) = evalRevList c1 q (regD2_w r L t) from rfl,
      h1.1 (regD2_w r L t) (fun _ _ => regM_ne_regD2.symm)]
    exact hq_scr _ regD2_inScratch
  have hBr2_zero : ∀ t ≤ L + 1, q3 (regBr2_w r L t) = false := fun t _ => by
    rw [show q3 (regBr2_w r L t) = evalRevList c3 q2 (regBr2_w r L t) from rfl,
      h3.1 (regBr2_w r L t) (fun _ _ => regD1_ne_regBr2.symm) (fun _ _ _ => regBr1_ne_regBr2.symm),
      show q2 (regBr2_w r L t) = evalRevList c2 q1 (regBr2_w r L t) from rfl,
      h2.1 (regBr2_w r L t) (fun _ _ => regS_ne_regBr2.symm) (fun _ _ _ => regC_ne_regBr2.symm),
      show q1 (regBr2_w r L t) = evalRevList c1 q (regBr2_w r L t) from rfl,
      h1.1 (regBr2_w r L t) (fun _ _ => regM_ne_regBr2.symm)]
    exact hq_scr _ regBr2_inScratch
  have h4 := rippleSub_spec (mkSub_SY_D2 X Y Out h) q3 hD2_zero hBr2_zero
  have hBr1_val : q4 (regBr1_w r L (L + 1)) = decide (regVal q X (L + 1) < regVal q Y (L + 1)) := by
    dsimp only [q4, c4]
    rw [h4.1 _ (fun _ _ => regBr1_ne_regD2) (fun _ _ _ => regBr1_ne_regBr2)]
    have h3b := h3.2.1
    change q3 (regBr1_w r L (L + 1)) = decide (regVal q2 X (L + 1) < regVal q2 Y (L + 1)) at h3b
    rwa [hX2, hY2] at h3b
  have hD1_diff : regVal q Y (L + 1) ≤ regVal q X (L + 1) →
      regVal q4 (regD1_w r L) (L + 1) = regVal q X (L + 1) - regVal q Y (L + 1) := by
    intro hle
    have hD1_eq : regVal q4 (regD1_w r L) (L + 1) = regVal q3 (regD1_w r L) (L + 1) :=
      regVal_eq_of_eq fun j hj => by
        dsimp only [q4, c4]; exact h4.1 _ (fun _ _ => regD1_ne_regD2) (fun _ _ _ => regD1_ne_regBr2)
    rw [hD1_eq]
    have h3d := h3.2.2
    change regVal q2 Y (L + 1) ≤ regVal q2 X (L + 1) →
        regVal q3 (regD1_w r L) (L + 1) = regVal q2 X (L + 1) - regVal q2 Y (L + 1) at h3d
    rw [hX2, hY2] at h3d; exact h3d hle
  have hD2_diff : regVal q4 (regD2_w r L) (L + 1) = regVal q X (L + 1) + M - regVal q Y (L + 1) := by
    have h4d := h4.2.2
    change regVal q3 Y (L + 1) ≤ regVal q3 (regS_w r L) (L + 1) →
        regVal q4 (regD2_w r L) (L + 1) = regVal q3 (regS_w r L) (L + 1) - regVal q3 Y (L + 1) at h4d
    rw [hS3, hY3] at h4d; exact h4d (by omega)
  have hq4_out : ∀ j < L, q4 (Out j) = false := fun j hj => by
    dsimp only [q4, c4]
    rw [h4.1 _ (fun _ _ heq => h.Out_ns j hj (by rw [heq]; exact regD2_inScratch))
        (fun _ _ _ heq => h.Out_ns j hj (by rw [heq]; exact regBr2_inScratch))]
    dsimp only [q3, c3]
    rw [h3.1 _ (fun _ _ heq => h.Out_ns j hj (by rw [heq]; exact regD1_inScratch))
        (fun _ _ _ heq => h.Out_ns j hj (by rw [heq]; exact regBr1_inScratch))]
    dsimp only [q2, c2]
    rw [h2.1 _ (fun _ _ heq => h.Out_ns j hj (by rw [heq]; exact regS_inScratch))
        (fun _ _ _ heq => h.Out_ns j hj (by rw [heq]; exact regC_inScratch))]
    dsimp only [q1, c1]
    rw [h1.1 _ (fun _ _ heq => h.Out_ns j hj (by rw [heq]; exact regM_inScratch)), hq_out j hj]
  let cCopy1 := ccxLoop (regBr1_w r L (L + 1)) (regD2_w r L) Out L
      (fun _ _ => regBr1_ne_regD2)
      (fun j hj heq => h.Out_ns j hj (heq ▸ regBr1_inScratch))
      (fun j hj heq => h.Out_ns j hj (heq ▸ regD2_inScratch))
  let cCopy2 := ccxLoop (regBr1_w r L (L + 1)) (regD1_w r L) Out L
      (fun _ _ => regBr1_ne_regD1)
      (fun j hj heq => h.Out_ns j hj (heq ▸ regBr1_inScratch))
      (fun j hj heq => h.Out_ns j hj (heq ▸ regD1_inScratch))
  have hc1_spec := ccxLoop_spec (regBr1_w r L (L + 1)) (regD2_w r L) Out L
    (fun _ _ => regBr1_ne_regD2)
    (fun j hj heq => h.Out_ns j hj (heq ▸ regBr1_inScratch))
    (fun _ _ j hj heq => h.Out_ns j hj (heq ▸ regD2_inScratch)) h.Out_inj q4
  let q5 := evalRevList cCopy1 q4
  let q6 := evalRev (.x (regBr1_w r L (L + 1))) q5
  have hc2_spec := ccxLoop_spec (regBr1_w r L (L + 1)) (regD1_w r L) Out L
    (fun _ _ => regBr1_ne_regD1)
    (fun j hj heq => h.Out_ns j hj (heq ▸ regBr1_inScratch))
    (fun _ _ j hj heq => h.Out_ns j hj (heq ▸ regD1_inScratch)) h.Out_inj q6
  let q7 := evalRevList cCopy2 q6
  let q8 := evalRev (.x (regBr1_w r L (L + 1))) q7
  have hcopy_eq : evalRevList (subModMCopy X Y Out h) q4 = q8 := by
    simp [subModMCopy, evalRevList_append, cCopy1, cCopy2, q5, q6, q7, q8]
  have hq8_non_out : ∀ z, (∀ j < L, z ≠ Out j) → q8 z = q4 z := by
    intro z hz
    have h5z := hc1_spec.1 z hz; have h7z := hc2_spec.1 z hz
    by_cases hzb : z = regBr1_w r L (L + 1)
    · rw [hzb]
      have h7b : q7 (regBr1_w r L (L + 1)) = q6 (regBr1_w r L (L + 1)) := hzb ▸ h7z
      have h5b : q5 (regBr1_w r L (L + 1)) = q4 (regBr1_w r L (L + 1)) := hzb ▸ h5z
      dsimp only [q8]; rw [evalRev_x, Function.update_self, h7b]
      dsimp only [q6]; rw [evalRev_x, Function.update_self, h5b, Bool.not_not]
    · dsimp only [q8]; rw [evalRev_x, Function.update_of_ne hzb]
      dsimp only [q7]; rw [h7z]
      dsimp only [q6]; rw [evalRev_x, Function.update_of_ne hzb]
      dsimp only [q5]; rw [h5z]
  have hq8_out : ∀ j < L, q8 (Out j) =
      ((M + regVal q X (L + 1) - regVal q Y (L + 1)) % M).testBit j := by
    intro j hj
    have hneBr : Out j ≠ regBr1_w r L (L + 1) := fun heq => h.Out_ns j hj (heq ▸ regBr1_inScratch)
    have hq8j : q8 (Out j) = q7 (Out j) := by simp [q8, hneBr]
    have hq6Br : q6 (regBr1_w r L (L + 1)) = !(q4 (regBr1_w r L (L + 1))) := by
      have h5Br := hc1_spec.1 (regBr1_w r L (L + 1)) (fun t ht heq => h.Out_ns t ht (by rw [← heq]; exact regBr1_inScratch))
      dsimp only [q6, q5, cCopy1]; simp [h5Br]
    have hq6D1 : q6 (regD1_w r L j) = q4 (regD1_w r L j) := by
      have h5D := hc1_spec.1 (regD1_w r L j) (fun t ht heq => h.Out_ns t ht (by rw [← heq]; exact regD1_inScratch))
      dsimp only [q6, q5, cCopy1]; simp [regD1_ne_regBr1, h5D]
    have hq6Out : q6 (Out j) = q5 (Out j) := by simp [q6, hneBr]
    have hq7Out : q7 (Out j) = evalRevList cCopy2 q6 (Out j) := rfl
    have hq5Out : q5 (Out j) = evalRevList cCopy1 q4 (Out j) := rfl
    rw [hq8j, hq7Out, hc2_spec.2 j hj, hq6Out, hq5Out, hc1_spec.2 j hj, hq4_out j hj,
      Bool.false_xor, hq6Br, hq6D1, hBr1_val]
    by_cases hlt : regVal q X (L + 1) < regVal q Y (L + 1)
    · have hsub_lt : M + regVal q X (L + 1) - regVal q Y (L + 1) < M := by omega
      have hmod : (M + regVal q X (L + 1) - regVal q Y (L + 1)) % M =
          regVal q X (L + 1) + M - regVal q Y (L + 1) := by
        rw [show M + regVal q X (L + 1) - regVal q Y (L + 1) =
            regVal q X (L + 1) + M - regVal q Y (L + 1) by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, decide_eq_true hlt]
      simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false]
      rw [← regVal_testBit q4 (regD2_w r L) (k := L + 1) (by omega), hD2_diff]
    · have hle : regVal q Y (L + 1) ≤ regVal q X (L + 1) := by omega
      have hsub_lt : regVal q X (L + 1) - regVal q Y (L + 1) < M := by omega
      have hmod : (M + regVal q X (L + 1) - regVal q Y (L + 1)) % M =
          regVal q X (L + 1) - regVal q Y (L + 1) := by
        rw [show M + regVal q X (L + 1) - regVal q Y (L + 1) =
            (regVal q X (L + 1) - regVal q Y (L + 1)) + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod, decide_eq_false hlt]
      simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
      rw [← regVal_testBit q4 (regD1_w r L) (k := L + 1) (by omega), hD1_diff hle]
  let P_out : Fin (dgatePrepW r L) → Prop := fun z => ∃ j < L, z = Out j
  have hPre_av : ∀ g ∈ (subModMPre M X Y Out h).reverse, gateAvoids P_out g := by
    intro g hg; rw [List.mem_reverse] at hg
    exact subModMPre_avoid_Out M X Y Out h P_out
      (fun i hi ⟨j, hj, heq⟩ => h.XOut i hi j hj heq)
      (fun i hi ⟨j, hj, heq⟩ => h.YOut i hi j hj heq)
      (fun z hz ⟨j, hj, heq⟩ => h.Out_ns j hj (by rw [← heq]; exact hz)) g hg
  have hcomm := evalRevList_update_comm P_out (subModMPre M X Y Out h).reverse hPre_av q4 q8
    (fun z hz => (hq8_non_out z (fun j hj heq => hz ⟨j, hj, heq⟩)).symm)
  have hrev : evalRevList (subModMPre M X Y Out h).reverse q4 = q := by
    rw [← hpre_eq]; exact evalRevList_reverse _ q
  have hq'_eq : q' = evalRevList (subModMPre M X Y Out h).reverse q8 := by
    simp [q', subModM, evalRevList_append, hpre_eq, hcopy_eq]
  rw [hq'_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz; rw [← hcomm.1 z (fun ⟨j, hj, heq⟩ => hz j hj heq), hrev]
  · intro z hz; rw [← hcomm.1 z (fun ⟨j, hj, heq⟩ => h.Out_ns j hj (by rw [← heq]; exact hz)), hrev, hq_scr z hz]
  · intro j hj; rw [hcomm.2 (Out j) ⟨j, hj, rfl⟩, hq8_out j hj]

def liftReg (L : ℕ) {n : ℕ} (X : ℕ → Fin n) (z : Fin n) (j : ℕ) : Fin n :=
  if j < L then X j else z

lemma regVal_liftReg {n : ℕ} (L : ℕ) (X : ℕ → Fin n) (z : Fin n) (q : Qubits n)
    (hz : q z = false) :
    regVal q (liftReg L X z) (L + 1) = regVal q X L := by
  rw [regVal_succ]
  have hL : liftReg L X z L = z := by simp [liftReg]
  rw [hL, hz, Bool.toNat_false, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [liftReg, Finset.mem_range.mp hj]

lemma hIO_γ_α_β (r L : ℕ) :
    ValidModIO r L (liftReg L (regγ_w r L) (zA_w r L))
      (liftReg L (regα_w r L) (zB_w r L)) (regβ_w r L) where
  Out_inj := fun i hi j hj heq => by
    simp only [regβ_w, Fin.ext_iff] at heq; rw [min_eq_left hi.le, min_eq_left hj.le] at heq; omega
  XY := fun i hi j hj heq => by
    dsimp [liftReg] at heq
    split_ifs at heq with hiL hjL
    · simp only [regγ_w, regα_w, Fin.ext_iff] at heq; rw [min_eq_left hiL.le, min_eq_left hjL.le] at heq; omega
    · simp only [regγ_w, zB_w, Fin.ext_iff, dgateMidW] at heq; have := Nat.min_le_right i L; omega
    · simp only [zA_w, regα_w, Fin.ext_iff, dgateMidW] at heq; have := Nat.min_le_right j L; omega
    · simp only [zA_w, zB_w, Fin.ext_iff] at heq; omega
  XOut := fun i hi j hj heq => by
    dsimp [liftReg] at heq; split_ifs at heq with hiL
    · simp only [regγ_w, regβ_w, Fin.ext_iff] at heq; have := three_L_le_dgateMidW r L
      rw [min_eq_left hiL.le, min_eq_left hj.le] at heq; omega
    · simp only [zA_w, regβ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; omega
  YOut := fun i hi j hj heq => by
    dsimp [liftReg] at heq; split_ifs at heq with hiL
    · simp only [regα_w, regβ_w, Fin.ext_iff] at heq; have := three_L_le_dgateMidW r L
      rw [min_eq_left hiL.le, min_eq_left hj.le] at heq; omega
    · simp only [zB_w, regβ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; omega
  X_ns := fun i hi h => by
    dsimp [liftReg] at h; split_ifs at h with hiL
    · simp only [InScratch, regγ_w, dgateMidW] at h; have := Nat.min_le_right i L; omega
    · simp only [InScratch, zA_w] at h; omega
  Y_ns := fun i hi h => by
    dsimp [liftReg] at h; split_ifs at h with hiL
    · simp only [InScratch, regα_w, dgateMidW] at h; have := Nat.min_le_right i L; omega
    · simp only [InScratch, zB_w] at h; omega
  Out_ns := fun j hj h => by
    simp only [InScratch, regβ_w] at h; have := Nat.min_le_right j L; omega

lemma hIO_β_α_δ (r L : ℕ) :
    ValidModIO r L (liftReg L (regβ_w r L) (zA_w r L))
      (liftReg L (regα_w r L) (zB_w r L)) (regδ_w r L) where
  Out_inj := fun i hi j hj heq => by
    simp only [regδ_w, Fin.ext_iff] at heq; rw [min_eq_left hi.le, min_eq_left hj.le] at heq; omega
  XY := fun i hi j hj heq => by
    dsimp [liftReg] at heq; split_ifs at heq with hiL hjL
    · simp only [regβ_w, regα_w, Fin.ext_iff] at heq; have := three_L_le_dgateMidW r L
      rw [min_eq_left hiL.le, min_eq_left hjL.le] at heq; omega
    · simp only [regβ_w, zB_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega
    · simp only [zA_w, regα_w, Fin.ext_iff] at heq; have := three_L_le_dgateMidW r L
      have := Nat.min_le_right j L; omega
    · simp only [zA_w, zB_w, Fin.ext_iff] at heq; omega
  XOut := fun i hi j hj heq => by
    dsimp [liftReg] at heq; split_ifs at heq with hiL
    · simp only [regβ_w, regδ_w, Fin.ext_iff] at heq; rw [min_eq_left hiL.le, min_eq_left hj.le] at heq; omega
    · simp only [zA_w, regδ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; omega
  YOut := fun i hi j hj heq => by
    dsimp [liftReg] at heq; split_ifs at heq with hiL
    · simp only [regα_w, regδ_w, Fin.ext_iff] at heq; have := three_L_le_dgateMidW r L
      rw [min_eq_left hiL.le, min_eq_left hj.le] at heq; omega
    · simp only [zB_w, regδ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; omega
  X_ns := fun i hi h => by
    dsimp [liftReg] at h; split_ifs at h with hiL
    · simp only [InScratch, regβ_w] at h; have := Nat.min_le_right i L; omega
    · simp only [InScratch, zA_w] at h; omega
  Y_ns := fun i hi h => by
    dsimp [liftReg] at h; split_ifs at h with hiL
    · simp only [InScratch, regα_w, dgateMidW] at h; have := Nat.min_le_right i L; omega
    · simp only [InScratch, zB_w] at h; omega
  Out_ns := fun j hj h => by
    simp only [InScratch, regδ_w] at h; have := Nat.min_le_right j L; omega

def flipRegGo (r L : ℕ) : ℕ → List (RevGate (dgatePrepW r L))
  | 0 => []
  | m + 1 => flipRegGo r L m ++ [.x (regδ_w r L m)]

lemma flipRegGo_length (r L m : ℕ) : (flipRegGo r L m).length = m := by
  induction m with | zero => rfl | succ m ih => simp [flipRegGo, ih]

lemma flipRegGo_spec (r L : ℕ) (m : ℕ) (hm : m ≤ L) (q : Qubits (dgatePrepW r L)) :
    (∀ z, (∀ j < m, z ≠ regδ_w r L j) → evalRevList (flipRegGo r L m) q z = q z) ∧
    (∀ j < m, evalRevList (flipRegGo r L m) q (regδ_w r L j) = !(q (regδ_w r L j))) := by
  induction m generalizing q with
  | zero => exact ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have ihq := ih (by omega) q
    set q₁ := evalRevList (flipRegGo r L m) q
    have hqeq : evalRevList (flipRegGo r L (m + 1)) q = evalRev (.x (regδ_w r L m)) q₁ := by
      simp [flipRegGo, evalRevList_append, q₁]
    rw [hqeq]; constructor
    · intro z hz; rw [evalRev_x, Function.update_of_ne (hz m (Nat.lt_succ_self m))]
      exact ihq.1 z (fun j hj => hz j (by omega))
    · intro j hj; by_cases hjm : j = m
      · subst hjm
        have h1 := ihq.1 (regδ_w r L j) (fun i hi heq => by
          simp only [regδ_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega)
        simp [h1]
      · have hne : regδ_w r L j ≠ regδ_w r L m := by
          intro heq; simp only [regδ_w, Fin.ext_iff] at heq
          rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega
        rw [evalRev_x, Function.update_of_ne hne]; exact ihq.2 j (by omega)

def andCascadeGo (r L : ℕ) : (k : ℕ) → k ≤ L → List (RevGate (dgatePrepW r L))
  | 0, _ => []
  | 1, hk => [.cnot (regδ_w r L 0) (regAnd_w r L 0)
      (by intro heq; simp only [regδ_w, regAnd_w, Fin.ext_iff] at heq; have := Nat.min_le_right 0 L; omega)]
  | k + 2, hk => andCascadeGo r L (k + 1) (by omega) ++
      [.ccx (regAnd_w r L k) (regδ_w r L (k + 1)) (regAnd_w r L (k + 1))
        (by intro heq; simp only [regAnd_w, regδ_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega)
        (by intro heq; simp only [regAnd_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega)
        (by intro heq; simp only [regδ_w, regAnd_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega)] at heq; omega)]

lemma andCascadeGo_length (r L k : ℕ) (hk : k ≤ L) : (andCascadeGo r L k hk).length ≤ k := by
  induction k with
  | zero => simp [andCascadeGo]
  | succ k ih =>
    cases k with
    | zero => simp [andCascadeGo]
    | succ k =>
      simp only [andCascadeGo, List.length_append, List.length_cons, List.length_nil]
      have := ih (by omega); omega

lemma andCascadeGo_spec (r L : ℕ) (k : ℕ) (hk : k ≤ L) (q : Qubits (dgatePrepW r L))
    (hanc : ∀ j < k, q (regAnd_w r L j) = false) :
    (∀ z, (∀ j < k, z ≠ regAnd_w r L j) → evalRevList (andCascadeGo r L k hk) q z = q z) ∧
    (∀ j < k, evalRevList (andCascadeGo r L k hk) q (regAnd_w r L j) =
      (List.range (j + 1)).all (fun m => q (regδ_w r L m))) := by
  induction k generalizing q with
  | zero => exact ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    cases k with
    | zero =>
      simp only [andCascadeGo, evalRevList_cons, evalRevList_nil, evalRev_cnot]
      refine ⟨fun z hz => Function.update_of_ne (hz 0 (by omega)) _ _, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; rw [Function.update_self, hanc 0 (by omega), Bool.false_xor]
      simp [List.range_succ]
    | succ k =>
      have ihq := ih (by omega) q (fun j hj => hanc j (by omega))
      set q₁ := evalRevList (andCascadeGo r L (k + 1) (by omega)) q
      have hqeq : evalRevList (andCascadeGo r L (k + 2) hk) q =
          evalRev (.ccx (regAnd_w r L k) (regδ_w r L (k + 1)) (regAnd_w r L (k + 1))
            (by intro heq; simp only [regAnd_w, regδ_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega)
            (by intro heq; simp only [regAnd_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega)
            (by intro heq; simp only [regδ_w, regAnd_w, Fin.ext_iff] at heq; rw [min_eq_left (by omega)] at heq; omega)) q₁ := by
        simp [andCascadeGo, evalRevList_append, q₁]
      rw [hqeq]
      have hq1_k : q₁ (regAnd_w r L k) = (List.range (k + 1)).all (fun m => q (regδ_w r L m)) :=
        ihq.2 k (Nat.lt_succ_self k)
      have hq1_d : q₁ (regδ_w r L (k + 1)) = q (regδ_w r L (k + 1)) :=
        ihq.1 _ (fun j _ heq => by
          simp only [regδ_w, regAnd_w, Fin.ext_iff] at heq
          have := Nat.min_le_right j L; have := Nat.min_le_right (k + 1) L; omega)
      have hq1_a : q₁ (regAnd_w r L (k + 1)) = false := by
        rw [ihq.1 _ (fun j hj heq => by
          simp only [regAnd_w, Fin.ext_iff] at heq
          rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega)]
        exact hanc (k + 1) (Nat.lt_succ_self _)
      refine ⟨fun z hz => ?_, fun j hj => ?_⟩
      · rw [evalRev_ccx, Function.update_of_ne (hz (k + 1) (Nat.lt_succ_self _))]
        exact ihq.1 z (fun j hj => hz j (by omega))
      · by_cases hjk : j < k + 1
        · have hne : regAnd_w r L j ≠ regAnd_w r L (k + 1) := by
            intro heq; simp only [regAnd_w, Fin.ext_iff] at heq
            rw [min_eq_left (by omega), min_eq_left (by omega)] at heq; omega
          rw [evalRev_ccx, Function.update_of_ne hne]; exact ihq.2 j hjk
        · have hjeq : j = k + 1 := by omega
          subst hjeq
          rw [evalRev_ccx, Function.update_self, hq1_a, Bool.false_xor, hq1_k, hq1_d]
          conv_rhs => rw [List.range_succ, List.all_append]; simp only [List.all_cons, List.all_nil, Bool.and_true]

def isNzRev (r L : ℕ) (hL : 1 ≤ L) : List (RevGate (dgatePrepW r L)) :=
  let xGate : List (RevGate (dgatePrepW r L)) := [.x (regAnd_w r L (L - 1))]
  flipRegGo r L L ++ andCascadeGo r L L le_rfl ++ flipRegGo r L L ++ xGate

lemma isNzRev_length (r L : ℕ) (hL : 1 ≤ L) : (isNzRev r L hL).length ≤ 3 * L + 1 := by
  simp only [isNzRev, List.length_append, List.length_cons, List.length_nil, flipRegGo_length]
  have ha := andCascadeGo_length r L L le_rfl; omega

lemma isNzRev_spec (r L : ℕ) (hL : 1 ≤ L) (q : Qubits (dgatePrepW r L))
    (hanc : ∀ j < L, q (regAnd_w r L j) = false) :
    let q' := evalRevList (isNzRev r L hL) q
    (∀ z, (∀ j < L, z ≠ regAnd_w r L j) → q' z = q z) ∧
    q' (regAnd_w r L (L - 1)) = !((List.range L).all (fun m => !(q (regδ_w r L m)))) := by
  intro q'
  set q1 := evalRevList (flipRegGo r L L) q
  set q2 := evalRevList (andCascadeGo r L L le_rfl) q1
  set q3 := evalRevList (flipRegGo r L L) q2
  have hq'_eq : q' = evalRev (.x (regAnd_w r L (L - 1))) q3 := by
    simp [q', isNzRev, evalRevList_append, q1, q2, q3]
  have h1 := flipRegGo_spec r L L le_rfl q
  have h2 := andCascadeGo_spec r L L le_rfl q1 fun j hj => by
    rw [show q1 (regAnd_w r L j) = evalRevList (flipRegGo r L L) q (regAnd_w r L j) from rfl,
      h1.1 _ (fun i _ heq => by simp only [regAnd_w, regδ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; have := Nat.min_le_right i L; omega)]
    exact hanc j hj
  have h3 := flipRegGo_spec r L L le_rfl q2
  rw [hq'_eq]; constructor
  · intro z hz
    rw [evalRev_x, Function.update_of_ne (hz (L - 1) (by omega))]
    by_cases hδ : ∃ j < L, z = regδ_w r L j
    · obtain ⟨j, hj, rfl⟩ := hδ
      have h2d : q2 (regδ_w r L j) = q1 (regδ_w r L j) := by
        dsimp only [q2]; exact h2.1 _ (fun i _ heq => by
          simp only [regδ_w, regAnd_w, Fin.ext_iff] at heq
          have := Nat.min_le_right j L; have := Nat.min_le_right i L; omega)
      dsimp only [q3]; rw [h3.2 j hj, h2d]; dsimp only [q1]; rw [h1.2 j hj, Bool.not_not]
    · push Not at hδ
      dsimp only [q3]; rw [h3.1 z hδ]
      dsimp only [q2]; rw [h2.1 z hz]
      dsimp only [q1]; rw [h1.1 z hδ]
  · have h3a : q3 (regAnd_w r L (L - 1)) = q2 (regAnd_w r L (L - 1)) := by
      dsimp only [q3]; exact h3.1 _ (fun j _ heq => by
        simp only [regAnd_w, regδ_w, Fin.ext_iff] at heq
        have := Nat.min_le_right (L - 1) L; have := Nat.min_le_right j L; omega)
    rw [evalRev_x, Function.update_self, h3a]
    dsimp only [q2]; rw [h2.2 (L - 1) (by omega)]
    rw [show (L - 1) + 1 = L by omega]
    congr 1
    have hall : ∀ l : List ℕ, (∀ m ∈ l, m < L) →
        l.all (fun m => q1 (regδ_w r L m)) = l.all (fun m => !(q (regδ_w r L m))) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hx; simp only [List.all_cons]
        dsimp only [q1]
        rw [h1.2 x (hx x (by simp)), ih (fun m hm => hx m (by simp [hm]))]
    exact hall (List.range L) (fun m hm => List.mem_range.mp hm)

lemma dgateInW_add_L_le_dgateMidW (r L : ℕ) : dgateInW r L + L ≤ dgateMidW r L := by
  simp only [dgateInW, dgateMidW]
  calc (r + 2) * L + L = (r + 3) * L := by ring
    _ ≤ (2 * r + 3) * L := Nat.mul_le_mul_right L (by omega)

def dgatePrepFwd (r M L : ℕ) (hL : 1 ≤ L) : List (RevGate (dgatePrepW r L)) :=
  subModM M (liftReg L (regγ_w r L) (zA_w r L)) (liftReg L (regα_w r L) (zB_w r L))
    (regβ_w r L) (hIO_γ_α_β r L) ++
  subModM M (liftReg L (regβ_w r L) (zA_w r L)) (liftReg L (regα_w r L) (zB_w r L))
    (regδ_w r L) (hIO_β_α_δ r L) ++
  isNzRev r L hL

def dgatePrepCopy (r L : ℕ) (hL : 1 ≤ L) : List (RevGate (dgatePrepW r L)) :=
  let ccxGate : List (RevGate (dgatePrepW r L)) :=
    [ .ccx (wireF_w r L) (regAnd_w r L (L - 1)) (outF_w r L)
        (by intro heq; simp only [wireF_w, regAnd_w, Fin.ext_iff] at heq; have := three_L_le_dgateMidW r L; have := Nat.min_le_right (L - 1) L; omega)
        (by intro heq; simp only [wireF_w, outF_w, Fin.ext_iff, dgateInW] at heq; have : 2 * L ≤ (r + 2) * L := Nat.mul_le_mul_right L (by omega); omega)
        (by intro heq; simp only [regAnd_w, outF_w, Fin.ext_iff] at heq; have := dgateInW_add_L_le_dgateMidW r L; have := Nat.min_le_right (L - 1) L; omega) ]
  ccxGate ++
  ccxLoop (outF_w r L) (regδ_w r L) (outδ_w r L) L
    (fun j hj heq => by simp only [outF_w, regδ_w, Fin.ext_iff] at heq; have := dgateInW_add_L_le_dgateMidW r L; have := Nat.min_le_right j L; omega)
    (fun j hj heq => by simp only [outF_w, outδ_w, Fin.ext_iff] at heq; omega)
    (fun j hj heq => by simp only [regδ_w, outδ_w, Fin.ext_iff] at heq; have := dgateInW_add_L_le_dgateMidW r L; rw [min_eq_left hj.le] at heq; omega)

def dgatePrepRev (r M L : ℕ) (hL : 1 ≤ L) : List (RevGate (dgatePrepW r L)) :=
  dgatePrepFwd r M L hL ++ dgatePrepCopy r L hL ++ (dgatePrepFwd r M L hL).reverse

lemma dgatePrepRev_length (r M L : ℕ) (hL : 1 ≤ L) :
    (dgatePrepRev r M L hL).length ≤ 176 * L + 172 := by
  have h1 := subModM_length M _ _ _ (hIO_γ_α_β r L)
  have h2 := subModM_length M _ _ _ (hIO_β_α_δ r L)
  have h3 := isNzRev_length r L hL
  have hfwd : (dgatePrepFwd r M L hL).length ≤ 87 * L + 85 := by
    simp only [dgatePrepFwd, List.length_append]; omega
  have hcopy : (dgatePrepCopy r L hL).length = L + 1 := by
    simp [dgatePrepCopy, ccxLoop_length]
  simp only [dgatePrepRev, List.length_append, List.length_reverse]; omega

lemma dgatePrepFwd_avoid_out (r M L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    let P_out : Fin (dgatePrepW r L) → Prop := fun z => z = outF_w r L ∨ ∃ j < L, z = outδ_w r L j
    ∀ g ∈ dgatePrepFwd r M L hL, gateAvoids P_out g := by
  intro P_out g hg
  have hInM : dgateInW r L + L ≤ dgateMidW r L := dgateInW_add_L_le_dgateMidW r L
  have h3L : 3 * L ≤ dgateMidW r L := three_L_le_dgateMidW r L
  have h3L_in : 3 * L ≤ dgateInW r L := by simp only [dgateInW]; exact Nat.mul_le_mul_right L (by omega)
  have h_outF : ∀ i ≤ L, liftReg L (regγ_w r L) (zA_w r L) i ≠ outF_w r L := by
    intro i _; dsimp [liftReg]; split_ifs
    · simp only [regγ_w, outF_w, Fin.ext_iff]; have := Nat.min_le_right i L; omega
    · simp only [zA_w, outF_w, Fin.ext_iff]; omega
  have h_outδ : ∀ i ≤ L, ∀ j < L, liftReg L (regγ_w r L) (zA_w r L) i ≠ outδ_w r L j := by
    intro i _ j _; dsimp [liftReg]; split_ifs
    · simp only [regγ_w, outδ_w, Fin.ext_iff]; have := Nat.min_le_right i L; omega
    · simp only [zA_w, outδ_w, Fin.ext_iff]; have := Nat.min_le_right j L; omega
  have hα_out : ∀ i ≤ L, ¬ P_out (liftReg L (regα_w r L) (zB_w r L) i) := by
    intro i _ h; dsimp [liftReg] at h; split_ifs at h
    · rcases h with h | ⟨j, hj, h⟩
      · simp only [regα_w, outF_w, Fin.ext_iff] at h; have := Nat.min_le_right i L; omega
      · simp only [regα_w, outδ_w, Fin.ext_iff] at h; have := Nat.min_le_right i L; omega
    · rcases h with h | ⟨j, hj, h⟩
      · simp only [zB_w, outF_w, Fin.ext_iff] at h; omega
      · simp only [zB_w, outδ_w, Fin.ext_iff] at h; have := Nat.min_le_right j L; omega
  have hβ_out : ∀ i ≤ L, ¬ P_out (liftReg L (regβ_w r L) (zA_w r L) i) := by
    have hInAdd := dgateInW_add_eq r L
    have h2L := two_L_le_mul_succ r L hr
    intro i _ h; dsimp [liftReg] at h; split_ifs at h
    · rcases h with h | ⟨j, hj, h⟩
      · simp only [regβ_w, outF_w, Fin.ext_iff] at h; omega
      · simp only [regβ_w, outδ_w, Fin.ext_iff] at h; rw [min_eq_left hj.le] at h; omega
    · rcases h with h | ⟨j, hj, h⟩
      · simp only [zA_w, outF_w, Fin.ext_iff] at h; omega
      · simp only [zA_w, outδ_w, Fin.ext_iff] at h; rw [min_eq_left hj.le] at h; omega
  have hδ_out : ∀ j < L, ¬ P_out (regδ_w r L j) := fun j _ h => by
    rcases h with h | ⟨i, hi, h⟩
    · simp only [regδ_w, outF_w, Fin.ext_iff] at h; omega
    · simp only [regδ_w, outδ_w, Fin.ext_iff] at h; rw [min_eq_left hi.le] at h; omega
  have hAnd_out : ∀ j < L, ¬ P_out (regAnd_w r L j) := fun j _ h => by
    rcases h with h | ⟨i, hi, h⟩
    · simp only [regAnd_w, outF_w, Fin.ext_iff] at h; omega
    · simp only [regAnd_w, outδ_w, Fin.ext_iff] at h; rw [min_eq_left hi.le] at h; omega
  have hScr_out : ∀ z, InScratch r L z → ¬ P_out z := fun z hz h => by
    rcases h with rfl | ⟨j, hj, rfl⟩
    · simp only [InScratch, outF_w] at hz; omega
    · simp only [InScratch, outδ_w] at hz; rw [min_eq_left hj.le] at hz; omega
  simp only [dgatePrepFwd, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact subModM_avoid M _ _ _ (hIO_γ_α_β r L) P_out
      (fun i hi h => by rcases h with h | ⟨j, hj, h⟩; exact h_outF i hi h; exact h_outδ i hi j hj h)
      hα_out (fun j hj h => hβ_out j (by omega) (by simpa [liftReg, hj] using h)) hScr_out g hg
  · exact subModM_avoid M _ _ _ (hIO_β_α_δ r L) P_out hβ_out hα_out hδ_out hScr_out g hg
  · have h_flip : ∀ m (hm : m ≤ L), ∀ g ∈ flipRegGo r L m, gateAvoids P_out g := by
      intro m hm; induction m with
      | zero => intro _ hg'; simp [flipRegGo] at hg'
      | succ m ih =>
        intro g' hg'; simp only [flipRegGo, List.mem_append, List.mem_singleton] at hg'
        rcases hg' with hg' | rfl
        · exact ih (by omega) g' hg'
        · exact hδ_out m hm
    have h_casc : ∀ k (hk : k ≤ L), ∀ g ∈ andCascadeGo r L k hk, gateAvoids P_out g := by
      intro k hk; induction k with
      | zero => intro _ hg'; simp [andCascadeGo] at hg'
      | succ k ih =>
        cases k with
        | zero =>
          intro g' hg'; simp only [andCascadeGo, List.mem_singleton] at hg'; subst hg'
          exact ⟨hδ_out 0 hk, hAnd_out 0 hk⟩
        | succ k =>
          intro g' hg'; simp only [andCascadeGo, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hg' | rfl
          · exact ih (by omega) g' hg'
          · exact ⟨hAnd_out k (by omega), hδ_out (k + 1) hk, hAnd_out (k + 1) hk⟩
    simp only [isNzRev, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg | hg) | hg) | rfl
    · exact h_flip L le_rfl g hg
    · exact h_casc L le_rfl g hg
    · exact h_flip L le_rfl g hg
    · exact hAnd_out (L - 1) (by omega)

lemma dgatePrepRev_spec (r M L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) (hM1 : 1 ≤ M) (hML : M < 2 ^ L)
    (γ_v α_v : ℕ) (hγ : γ_v < M) (hα : α_v < M) (f : Bool) (hf : f = false → α_v = 0)
    (q : Qubits (dgatePrepW r L))
    (hq_γ : ∀ j < L, q (regγ_w r L j) = γ_v.testBit j)
    (hq_f : q (wireF_w r L) = f)
    (hq_α : ∀ j < L, q (regα_w r L j) = α_v.testBit j)
    (hq_hi : ∀ z : Fin (dgatePrepW r L), dgateInW r L ≤ z.val → q z = false) :
    let δ_v := (M + (M + γ_v - α_v) % M - α_v) % M
    let f' := f && decide (δ_v ≠ 0)
    let q' := evalRevList (dgatePrepRev r M L hL) q
    (∀ z, z ≠ outF_w r L → (∀ j < L, z ≠ outδ_w r L j) → q' z = q z) ∧
    q' (outF_w r L) = f' ∧
    (∀ j < L, q' (outδ_w r L j) = if f' then δ_v.testBit j else false) := by
  intro δ_v f' q'
  have hInM : dgateInW r L + L ≤ dgateMidW r L := dgateInW_add_L_le_dgateMidW r L
  have h3L : 3 * L ≤ dgateMidW r L := three_L_le_dgateMidW r L
  have h3L_in : 3 * L ≤ dgateInW r L := by simp only [dgateInW]; exact Nat.mul_le_mul_right L (by omega)
  have hq_zA : q (zA_w r L) = false := hq_hi _ (by simp [zA_w]; omega)
  have hq_zB : q (zB_w r L) = false := hq_hi _ (by simp [zB_w]; omega)
  have hq_β : ∀ j < L, q (regβ_w r L j) = false := fun j _ =>
    hq_hi _ (by simp [regβ_w]; omega)
  have hq_δ : ∀ j < L, q (regδ_w r L j) = false := fun j _ =>
    hq_hi _ (by simp [regδ_w]; omega)
  have hq_and : ∀ j < L, q (regAnd_w r L j) = false := fun j _ =>
    hq_hi _ (by simp [regAnd_w]; omega)
  have hq_scr : ∀ z, InScratch r L z → q z = false := fun z hz =>
    hq_hi z (by simp only [InScratch] at hz; omega)
  have hq_outF : q (outF_w r L) = false := hq_hi _ (by simp [outF_w])
  have hq_outδ : ∀ j < L, q (outδ_w r L j) = false := fun j _ =>
    hq_hi _ (by simp [outδ_w]; omega)
  have hγ_val : regVal q (regγ_w r L) L = γ_v :=
    regVal_eq_of_testBit (lt_trans hγ hML) hq_γ
  have hα_val : regVal q (regα_w r L) L = α_v :=
    regVal_eq_of_testBit (lt_trans hα hML) hq_α
  -- Step 1: subModM into regβ
  let c1 := subModM M (liftReg L (regγ_w r L) (zA_w r L)) (liftReg L (regα_w r L) (zB_w r L))
    (regβ_w r L) (hIO_γ_α_β r L)
  set q1 := evalRevList c1 q
  have h1 := subModM_spec M hM1 hML _ _ (regβ_w r L) (hIO_γ_α_β r L) q hq_scr hq_β
    (by rw [regVal_liftReg L _ _ q hq_zA, hγ_val]; exact hγ)
    (by rw [regVal_liftReg L _ _ q hq_zB, hα_val]; exact hα)
  have hβ_val_eq : (M + regVal q (liftReg L (regγ_w r L) (zA_w r L)) (L + 1) -
      regVal q (liftReg L (regα_w r L) (zB_w r L)) (L + 1)) % M = (M + γ_v - α_v) % M := by
    rw [regVal_liftReg L _ _ q hq_zA, regVal_liftReg L _ _ q hq_zB, hγ_val, hα_val]
  have hq1_β : ∀ j < L, q1 (regβ_w r L j) = ((M + γ_v - α_v) % M).testBit j := by
    intro j hj; simpa [hβ_val_eq] using h1.2.2 j hj
  have hq1_nonβ : ∀ z, (∀ j < L, z ≠ regβ_w r L j) → q1 z = q z := h1.1
  have hq1_α : ∀ j < L, q1 (regα_w r L j) = α_v.testBit j := fun j hj => by
    rw [hq1_nonβ _ (fun i hi heq => by
      simp only [regα_w, regβ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; omega), hq_α j hj]
  have hq1_zA : q1 (zA_w r L) = false := by
    rw [hq1_nonβ _ (fun i _ heq => by simp only [zA_w, regβ_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega), hq_zA]
  have hq1_zB : q1 (zB_w r L) = false := by
    rw [hq1_nonβ _ (fun i _ heq => by simp only [zB_w, regβ_w, Fin.ext_iff] at heq; have := Nat.min_le_right i L; omega), hq_zB]
  have hq1_δ : ∀ j < L, q1 (regδ_w r L j) = false := fun j hj => by
    rw [hq1_nonβ _ (fun i hi heq => by
      simp only [regδ_w, regβ_w, Fin.ext_iff] at heq; rw [min_eq_left hj.le, min_eq_left hi.le] at heq; omega), hq_δ j hj]
  -- Step 2: subModM into regδ
  let c2 := subModM M (liftReg L (regβ_w r L) (zA_w r L)) (liftReg L (regα_w r L) (zB_w r L))
    (regδ_w r L) (hIO_β_α_δ r L)
  set q2 := evalRevList c2 q1
  have hq1_β_val : regVal q1 (regβ_w r L) L = (M + γ_v - α_v) % M :=
    regVal_eq_of_testBit (lt_trans (Nat.mod_lt _ hM1) hML) hq1_β
  have hq1_α_val : regVal q1 (regα_w r L) L = α_v :=
    regVal_eq_of_testBit (lt_trans hα hML) hq1_α
  have h2 := subModM_spec M hM1 hML _ _ (regδ_w r L) (hIO_β_α_δ r L) q1 h1.2.1 hq1_δ
    (by rw [regVal_liftReg L _ _ q1 hq1_zA, hq1_β_val]; exact Nat.mod_lt _ hM1)
    (by rw [regVal_liftReg L _ _ q1 hq1_zB, hq1_α_val]; exact hα)
  have hδ_val_eq : (M + regVal q1 (liftReg L (regβ_w r L) (zA_w r L)) (L + 1) -
      regVal q1 (liftReg L (regα_w r L) (zB_w r L)) (L + 1)) % M = δ_v := by
    rw [regVal_liftReg L _ _ q1 hq1_zA, regVal_liftReg L _ _ q1 hq1_zB, hq1_β_val, hq1_α_val]
  have hq2_δ : ∀ j < L, q2 (regδ_w r L j) = δ_v.testBit j := by
    intro j hj; simpa [hδ_val_eq] using h2.2.2 j hj
  have hq2_nonδ : ∀ z, (∀ j < L, z ≠ regδ_w r L j) → q2 z = q1 z := h2.1
  have hq2_and : ∀ j < L, q2 (regAnd_w r L j) = false := fun j hj => by
    rw [hq2_nonδ _ (fun i hi heq => by
      simp only [regAnd_w, regδ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; have := Nat.min_le_right i L; omega),
      hq1_nonβ _ (fun i hi heq => by
        simp only [regAnd_w, regβ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; have := Nat.min_le_right i L; omega),
      hq_and j hj]
  -- Step 3: isNzRev
  set q3 := evalRevList (isNzRev r L hL) q2
  have h3 := isNzRev_spec r L hL q2 hq2_and
  have hfwd_eq : evalRevList (dgatePrepFwd r M L hL) q = q3 := by
    simp [dgatePrepFwd, evalRevList_append, c1, c2, q1, q2, q3]
  have hq3_δ : ∀ j < L, q3 (regδ_w r L j) = δ_v.testBit j := fun j hj => by
    dsimp only [q3]
    rw [h3.1 _ (fun i _ heq => by
      simp only [regδ_w, regAnd_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; have := Nat.min_le_right i L; omega),
      hq2_δ j hj]
  have hq3_nz : q3 (regAnd_w r L (L - 1)) = decide (δ_v ≠ 0) := by
    dsimp only [q3]; rw [h3.2]
    have hall : (List.range L).all (fun m => !(q2 (regδ_w r L m))) = decide (δ_v = 0) := by
      by_cases h0 : δ_v = 0
      · simp only [h0, decide_true, List.all_eq_true]
        intro m hm; rw [List.mem_range] at hm; rw [hq2_δ m hm, h0, Nat.zero_testBit]; rfl
      · rw [decide_eq_false h0, Bool.eq_false_iff]; intro hall
        apply h0; apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.zero_testBit]
        by_cases hi : i < L
        · have hm := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
          rw [hq2_δ i hi] at hm; exact Bool.eq_false_iff.mpr (by simpa using hm)
        · have hlt : δ_v < 2 ^ i := lt_of_lt_of_le (lt_trans (Nat.mod_lt _ hM1) hML)
            (Nat.pow_le_pow_right (by decide) (by omega))
          exact Nat.testBit_lt_two_pow hlt
    rw [hall]
    by_cases h0 : δ_v = 0 <;> simp [h0]
  have hq3_F : q3 (wireF_w r L) = f := by
    dsimp only [q3]
    rw [h3.1 _ (fun i _ heq => by simp only [wireF_w, regAnd_w, Fin.ext_iff] at heq; omega),
      hq2_nonδ _ (fun i _ heq => by simp only [wireF_w, regδ_w, Fin.ext_iff] at heq; omega),
      hq1_nonβ _ (fun i _ heq => by simp only [wireF_w, regβ_w, Fin.ext_iff] at heq; omega),
      hq_f]
  have hq3_outF : q3 (outF_w r L) = false := by
    dsimp only [q3]
    rw [h3.1 _ (fun i _ heq => by simp only [outF_w, regAnd_w, Fin.ext_iff] at heq; omega),
      hq2_nonδ _ (fun i _ heq => by simp only [outF_w, regδ_w, Fin.ext_iff] at heq; omega),
      hq1_nonβ _ (fun i _ heq => by simp only [outF_w, regβ_w, Fin.ext_iff] at heq; omega),
      hq_outF]
  have hq3_outδ : ∀ j < L, q3 (outδ_w r L j) = false := fun j hj => by
    have hInAdd := dgateInW_add_eq r L
    have h2L := two_L_le_mul_succ r L hr
    dsimp only [q3]
    rw [h3.1 _ (fun i _ heq => by simp only [outδ_w, regAnd_w, Fin.ext_iff] at heq; rw [min_eq_left hj.le] at heq; omega),
      hq2_nonδ _ (fun i _ heq => by simp only [outδ_w, regδ_w, Fin.ext_iff] at heq; rw [min_eq_left hj.le] at heq; omega),
      hq1_nonβ _ (fun i _ heq => by simp only [outδ_w, regβ_w, Fin.ext_iff] at heq; rw [min_eq_left hj.le] at heq; omega),
      hq_outδ j hj]
  -- Step 4: dgatePrepCopy
  set q4 := evalRevList (dgatePrepCopy r L hL) q3
  have hq4_copy :
      (∀ z, z ≠ outF_w r L → (∀ j < L, z ≠ outδ_w r L j) → q4 z = q3 z) ∧
      q4 (outF_w r L) = f' ∧
      (∀ j < L, q4 (outδ_w r L j) = if f' then δ_v.testBit j else false) := by
    set q3a := evalRev (.ccx (wireF_w r L) (regAnd_w r L (L - 1)) (outF_w r L)
      (by intro heq; simp only [wireF_w, regAnd_w, Fin.ext_iff] at heq; have := three_L_le_dgateMidW r L; have := Nat.min_le_right (L - 1) L; omega)
      (by intro heq; simp only [wireF_w, outF_w, Fin.ext_iff, dgateInW] at heq; have : 2 * L ≤ (r + 2) * L := Nat.mul_le_mul_right L (by omega); omega)
      (by intro heq; simp only [regAnd_w, outF_w, Fin.ext_iff] at heq; have := dgateInW_add_L_le_dgateMidW r L; have := Nat.min_le_right (L - 1) L; omega)) q3
    have hq4_eq : q4 = evalRevList (ccxLoop (outF_w r L) (regδ_w r L) (outδ_w r L) L
      (fun j hj heq => by simp only [outF_w, regδ_w, Fin.ext_iff] at heq; have := dgateInW_add_L_le_dgateMidW r L; have := Nat.min_le_right j L; omega)
      (fun j hj heq => by simp only [outF_w, outδ_w, Fin.ext_iff] at heq; omega)
      (fun j hj heq => by simp only [regδ_w, outδ_w, Fin.ext_iff] at heq; have := dgateInW_add_L_le_dgateMidW r L; rw [min_eq_left hj.le] at heq; omega)) q3a := by
      simp [q4, dgatePrepCopy, evalRevList_append, q3a]
    have hccx := ccxLoop_spec (outF_w r L) (regδ_w r L) (outδ_w r L) L
      (fun j hj heq => by simp only [outF_w, regδ_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; omega)
      (fun j hj heq => by simp only [outF_w, outδ_w, Fin.ext_iff] at heq; omega)
      (fun i hi j hj heq => by simp only [regδ_w, outδ_w, Fin.ext_iff] at heq; rw [min_eq_left hj.le] at heq; omega)
      (fun i hi j hj heq => by simp only [outδ_w, Fin.ext_iff] at heq; rw [min_eq_left hi.le, min_eq_left hj.le] at heq; omega) q3a
    rw [hq4_eq]
    have hq3a_outF : q3a (outF_w r L) = f' := by
      simp only [q3a, evalRev_ccx, Function.update_self, hq3_outF, hq3_F, hq3_nz, Bool.false_xor, f']
    refine ⟨?_, ?_, ?_⟩
    · intro z hzF hzδ
      rw [hccx.1 z hzδ]; simp [q3a, hzF]
    · rw [hccx.1 (outF_w r L) (fun j _ heq => by simp only [outF_w, outδ_w, Fin.ext_iff] at heq; omega)]
      exact hq3a_outF
    · intro j hj
      have hne_δ : regδ_w r L j ≠ outF_w r L := by
        intro heq; simp only [regδ_w, outF_w, Fin.ext_iff] at heq; have := Nat.min_le_right j L; omega
      have hne_out : outδ_w r L j ≠ outF_w r L := by
        intro heq; simp only [outδ_w, outF_w, Fin.ext_iff] at heq; omega
      have h3a_out : q3a (outδ_w r L j) = false := by simp [q3a, hne_out, hq3_outδ j hj]
      have h3a_δ : q3a (regδ_w r L j) = δ_v.testBit j := by simp [q3a, hne_δ, hq3_δ j hj]
      rw [hccx.2 j hj, h3a_out, Bool.false_xor, hq3a_outF, h3a_δ]
      cases f' <;> simp
  -- Step 5: uncompute dgatePrepFwd
  let P_out : Fin (dgatePrepW r L) → Prop := fun z => z = outF_w r L ∨ ∃ j < L, z = outδ_w r L j
  have hRev_av : ∀ g ∈ (dgatePrepFwd r M L hL).reverse, gateAvoids P_out g := fun g hg => by
    rw [List.mem_reverse] at hg; exact dgatePrepFwd_avoid_out r M L hr hL g hg
  have hcomm := evalRevList_update_comm P_out (dgatePrepFwd r M L hL).reverse hRev_av q3 q4
    (fun z hz => (hq4_copy.1 z (fun h => hz (Or.inl h)) (fun j hj h => hz (Or.inr ⟨j, hj, h⟩))).symm)
  have hrev : evalRevList (dgatePrepFwd r M L hL).reverse q3 = q := by
    rw [← hfwd_eq]; exact evalRevList_reverse _ q
  have hq'_eq : q' = evalRevList (dgatePrepFwd r M L hL).reverse q4 := by
    simp [q', dgatePrepRev, evalRevList_append, hfwd_eq, q4]
  rw [hq'_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hzF hzδ
    rw [← hcomm.1 z (fun h => by rcases h with rfl | ⟨j, hj, rfl⟩; exact hzF rfl; exact hzδ j hj rfl), hrev]
  · rw [hcomm.2 (outF_w r L) (Or.inl rfl), hq4_copy.2.1]
  · intro j hj
    rw [hcomm.2 (outδ_w r L j) (Or.inr ⟨j, hj, rfl⟩), hq4_copy.2.2 j hj]

/-! ### Section 3: Field, `Dgate`, and `UniformlyImplementsOn` stages -/

lemma two_le_labW (D : FieldData) : 2 ≤ D.labW := by
  unfold FieldData.labW
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q ^ 2 := by nlinarith
  have hlt : 1 < Nat.clog 2 (D.q ^ 2) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  omega

lemma q_sub_one_lt_two_pow_labW (D : FieldData) : D.q - 1 < 2 ^ D.labW := by
  have h1 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have h2 : D.q ^ 2 ≤ 2 ^ D.labW := Nat.le_pow_clog (by decide) (D.q ^ 2)
  have hq : 1 < D.q := D.one_lt_q
  omega

lemma q_sub_one_pos (D : FieldData) : 1 ≤ D.q - 1 := by
  have := D.one_lt_q; omega

def prepAnc (D : FieldData) : D.Lab × Option D.Lab → Option D.Lab
  | (_, none) => none
  | (γ, some α) => if α = γ - α then none else some (γ - α - α)

lemma prepAnc_ne_some_zero (D : FieldData) (p : D.Lab × Option D.Lab) :
    prepAnc D p ≠ some 0 := by
  rcases p with ⟨γ, c⟩
  cases c with
  | none => simp [prepAnc]
  | some α =>
    simp only [prepAnc]
    split_ifs with h
    · simp
    · intro heq
      have h0 : γ - α - α = 0 := Option.some.inj heq
      apply h
      exact (sub_eq_zero.mp h0).symm

def dgateMidRawW (r L : ℕ) : ℕ := 1 * L + (r + 1) * L + (r + 1) * L

lemma dgateMidRawW_eq (r L : ℕ) : dgateMidRawW r L = dgateMidW r L := by
  simp [dgateMidRawW, dgateMidW]; ring

def dgateMidCode (D : FieldData) (p : D.Lab × Option D.Lab) :
    Qubits (dgateMidRawW D.r D.labW) :=
  appendCode D.gammaInCode (fun c' => D.tagCode (D.xEmb c')) (p, prepAnc D p)

lemma fin_append_left {n m : ℕ} (a : Qubits n) (b : Qubits m) (i : ℕ) (hi : i < n) :
    Fin.append a b ⟨i, by omega⟩ = a ⟨i, hi⟩ := by
  have heq : (⟨i, by omega⟩ : Fin (n + m)) = Fin.castAdd m ⟨i, hi⟩ := rfl
  rw [heq, Fin.append_left]

lemma fin_append_right {n m : ℕ} (a : Qubits n) (b : Qubits m) (i : ℕ) (hi : i < n + m)
    (hge : n ≤ i) :
    Fin.append a b ⟨i, hi⟩ = b ⟨i - n, by omega⟩ := by
  have heq : (⟨i, hi⟩ : Fin (n + m)) = Fin.natAdd n ⟨i - n, by omega⟩ := by
    ext; simp [hge]
  rw [heq, Fin.append_right]

lemma packNat_val (m w : ℕ) (f : Fin m → ℕ) (i : ℕ) (hi : i < m * w) (_hw : 0 < w)
    (d : ℕ) (hd : d = i / w) :
    packNat m w f ⟨i, hi⟩ =
      (f ⟨d, by rw [hd]; exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hi)⟩).testBit (i % w) := by
  subst hd; rfl

lemma tagCode_xEmb_bit_lt (D : FieldData) (c : Option D.Lab) (i : ℕ)
    (hi : i < (D.r + 1) * D.labW) :
    D.tagCode (D.xEmb c) ⟨i, hi⟩ =
      if i < D.labW then (if i = 0 then c.isSome else false)
      else if i < 2 * D.labW then (match c with | none => false | some α => α.val.testBit (i - D.labW))
      else false := by
  have hL : 2 ≤ D.labW := two_le_labW D
  have h0 : 0 < D.labW := by omega
  cases hc : c with
  | none =>
    simp only [FieldData.xEmb, FieldData.tagCode, Option.isSome_none]
    rw [packNat_val (D.r + 1) D.labW _ i hi h0 (i / D.labW) rfl]
    by_cases hiL : i < D.labW
    · rw [if_pos hiL]
      have hdiv0 : i / D.labW = 0 := Nat.div_eq_of_lt hiL
      simp only [hdiv0, ↓reduceIte, Nat.zero_testBit]
      split_ifs <;> rfl
    · rw [if_neg hiL]
      have hpos : i / D.labW ≠ 0 := by
        intro hz; have := Nat.div_add_mod i D.labW; have := Nat.mod_lt i h0
        rw [hz, mul_zero, zero_add] at *; omega
      simp only [hpos, ↓reduceIte, FieldData.digit, map_zero, Polynomial.coeff_zero, ZMod.val_zero,
        Nat.zero_testBit]
      split_ifs <;> rfl
  | some α =>
    simp only [FieldData.xEmb, FieldData.tagCode, Option.isSome_some]
    rw [packNat_val (D.r + 1) D.labW _ i hi h0 (i / D.labW) rfl]
    by_cases hiL : i < D.labW
    · rw [if_pos hiL]
      have hdiv0 : i / D.labW = 0 := Nat.div_eq_of_lt hiL
      simp only [hdiv0, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; rw [if_pos rfl, Nat.zero_mod]; decide
      · rw [if_neg hi0, Nat.mod_eq_of_lt hiL]
        cases i with
        | zero => exact absurd rfl hi0
        | succ m => rw [Nat.testBit_succ]; simp
    · rw [if_neg hiL]
      by_cases hi2 : i < 2 * D.labW
      · rw [if_pos hi2]
        have hdiv1 : i / D.labW = 1 := by
          have hle1 : i / D.labW ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h0).mpr (by omega))
          have hge1 : 1 ≤ i / D.labW := (Nat.le_div_iff_mul_le h0).mpr (by omega)
          omega
        have hmod1 : i % D.labW = i - D.labW := by
          have := Nat.div_add_mod i D.labW; rw [hdiv1, mul_one] at this; omega
        simp only [hdiv1, one_ne_zero, ↓reduceIte, hmod1]
      · rw [if_neg hi2]
        have hdiv2 : 2 ≤ i / D.labW := (Nat.le_div_iff_mul_le h0).mpr (by omega)
        simp only [show i / D.labW ≠ 0 by omega, show i / D.labW ≠ 1 by omega, ↓reduceIte, Nat.zero_testBit]

lemma gammaInCode_bit_lt (D : FieldData) (p : D.Lab × Option D.Lab) (i : ℕ)
    (hi : i < 1 * D.labW + (D.r + 1) * D.labW) :
    D.gammaInCode p ⟨i, hi⟩ =
      if i < D.labW then p.1.val.testBit i
      else if i < 2 * D.labW then (if i = D.labW then p.2.isSome else false)
      else if i < 3 * D.labW then (match p.2 with | none => false | some α => α.val.testBit (i - 2 * D.labW))
      else false := by
  have hL : 2 ≤ D.labW := two_le_labW D
  have h0 : 0 < D.labW := by omega
  unfold FieldData.gammaInCode
  by_cases hi1 : i < 1 * D.labW
  · have hiL : i < D.labW := by omega
    rw [if_pos hiL, fin_append_left _ _ i hi1, packNat_val 1 D.labW _ i hi1 h0 0 (Nat.div_eq_of_lt hiL).symm]
    simp only [Matrix.cons_val_fin_one, Nat.mod_eq_of_lt hiL]
  · have hiL : ¬ (i < D.labW) := by omega
    rw [if_neg hiL, fin_append_right _ _ i hi (by omega)]
    rw [tagCode_xEmb_bit_lt D p.2 (i - 1 * D.labW) (by omega)]
    by_cases hi2 : i < 2 * D.labW
    · rw [if_pos (by omega), if_pos hi2]
      by_cases heq : i = D.labW
      · rw [if_pos (by omega), if_pos heq]
      · rw [if_neg (by omega), if_neg heq]
    · rw [if_neg (by omega), if_neg hi2]
      by_cases hi3 : i < 3 * D.labW
      · rw [if_pos (by omega), if_pos hi3]
        rw [show i - 1 * D.labW - D.labW = i - 2 * D.labW by omega]
      · rw [if_neg (by omega), if_neg hi3]

lemma dgateMidCode_bit_lt (D : FieldData) (p : D.Lab × Option D.Lab) (i : ℕ)
    (hi : i < dgateMidRawW D.r D.labW) :
    dgateMidCode D p ⟨i, hi⟩ =
      if hi1 : i < 1 * D.labW + (D.r + 1) * D.labW then D.gammaInCode p ⟨i, hi1⟩
      else D.tagCode (D.xEmb (prepAnc D p))
        ⟨i - (1 * D.labW + (D.r + 1) * D.labW), by simp only [dgateMidRawW] at hi; omega⟩ := by
  unfold dgateMidCode appendCode
  by_cases hi1 : i < 1 * D.labW + (D.r + 1) * D.labW
  · rw [dif_pos hi1]; exact fin_append_left _ _ i hi1
  · rw [dif_neg hi1]; exact fin_append_right _ _ i hi (Nat.le_of_not_lt hi1)

lemma nat_eq_of_testBit_lt {L a b : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hbit : ∀ j < L, a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < L
  · exact hbit j hj
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

lemma gammaInCode_injective (D : FieldData) : Function.Injective D.gammaInCode := by
  rintro ⟨γ1, c1⟩ ⟨γ2, c2⟩ heq
  have hL : 2 ≤ D.labW := two_le_labW D
  have hM : D.q - 1 < 2 ^ D.labW := q_sub_one_lt_two_pow_labW D
  have hγ : γ1 = γ2 := by
    have hval : γ1.val = γ2.val := nat_eq_of_testBit_lt
      (lt_trans (ZMod.val_lt γ1) hM) (lt_trans (ZMod.val_lt γ2) hM) fun j hj => by
        have hlt : j < 1 * D.labW + (D.r + 1) * D.labW := by
          have := Nat.mul_le_mul_right D.labW (by omega : 1 ≤ D.r + 1); nlinarith
        have hb := congr_fun heq ⟨j, hlt⟩
        rw [gammaInCode_bit_lt, gammaInCode_bit_lt] at hb
        simpa [hj] using hb
    exact ZMod.val_injective _ hval
  have hc : c1 = c2 := by
    have hisSome : c1.isSome = c2.isSome := by
      have hlt : D.labW < 1 * D.labW + (D.r + 1) * D.labW := by
        have := Nat.mul_le_mul_right D.labW (by omega : 1 ≤ D.r + 1); nlinarith
      have hb := congr_fun heq ⟨D.labW, hlt⟩
      rw [gammaInCode_bit_lt, gammaInCode_bit_lt] at hb
      simpa [show ¬ (D.labW < D.labW) by omega, show D.labW < 2 * D.labW by omega] using hb
    cases c1 with
    | none => cases c2 with | none => rfl | some _ => simp at hisSome
    | some α1 =>
      cases c2 with
      | none => simp at hisSome
      | some α2 =>
        congr 1; apply ZMod.val_injective
        refine nat_eq_of_testBit_lt (lt_trans (ZMod.val_lt α1) hM)
          (lt_trans (ZMod.val_lt α2) hM) fun j hj => ?_
        have hlt : 2 * D.labW + j < 1 * D.labW + (D.r + 1) * D.labW := by
          have := two_L_le_mul_succ D.r D.labW D.hr; omega
        have hb := congr_fun heq ⟨2 * D.labW + j, hlt⟩
        rw [gammaInCode_bit_lt, gammaInCode_bit_lt] at hb
        simpa [show ¬ (2 * D.labW + j < D.labW) by omega,
          show ¬ (2 * D.labW + j < 2 * D.labW) by omega,
          show 2 * D.labW + j < 3 * D.labW by omega, Nat.add_sub_cancel_left] using hb
  exact Prod.ext hγ hc

lemma dgateMidCode_injective (D : FieldData) : Function.Injective (dgateMidCode D) := by
  intro p1 p2 heq
  apply gammaInCode_injective D
  funext ⟨i, hi⟩
  have hlt : i < dgateMidRawW D.r D.labW := by simp only [dgateMidRawW]; omega
  have hb := congr_fun heq ⟨i, hlt⟩
  rw [dgateMidCode_bit_lt, dgateMidCode_bit_lt, dif_pos hi, dif_pos hi] at hb
  exact hb

lemma card_fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Module.card_eq_pow_finrank (K := ZMod D.p), ZMod.card,
    (AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]; rfl

lemma h_ne_zero (D : FieldData) : D.h ≠ 0 := by
  intro hz
  have ho : orderOf D.h = 0 := by rw [hz, orderOf_zero]
  rw [D.h_order] at ho
  have h1 := D.one_lt_q; change 1 < D.p ^ D.r at h1
  have : 4 ≤ (D.p ^ D.r) ^ 2 := by nlinarith
  omega

lemma charP_fq (D : FieldData) : CharP D.Fq D.p :=
  charP_of_injective_algebraMap (algebraMap (ZMod D.p) D.Fq).injective D.p

lemma charP_fq2 (D : FieldData) : CharP D.Fq2 D.p := by
  have := charP_fq D
  exact charP_of_injective_algebraMap (algebraMap D.Fq D.Fq2).injective D.p

def frobPow (D : FieldData) [CharP D.Fq2 D.p] : ℕ → D.Fq2 →+* D.Fq2
  | 0 => RingHom.id D.Fq2
  | n + 1 => (frobenius D.Fq2 D.p).comp (frobPow D n)

lemma frobPow_apply (D : FieldData) [CharP D.Fq2 D.p] (n : ℕ) (z : D.Fq2) :
    frobPow D n z = z ^ (D.p ^ n) := by
  induction n with
  | zero => simp [frobPow]
  | succ n ih => simp only [frobPow, RingHom.comp_apply, frobenius_def, ih, ← pow_mul, pow_succ]

lemma gen_eq_pow (D : FieldData) :
    algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  have := charP_fq D
  have := charP_fq2 D
  let φ : D.Fq2 →+* D.Fq2 := frobPow D D.r
  have hφ_inj : Function.Injective φ := by
    let _ : Field D.Fq2 := inferInstance
    exact φ.injective
  let τ : D.Fq2 ≃ₐ[D.Fq] D.Fq2 := AlgEquiv.ofBijective
    { toFun := φ
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun c => by
        change φ (algebraMap D.Fq D.Fq2 c) = _
        rw [frobPow_apply, ← map_pow]
        change algebraMap D.Fq D.Fq2 (c ^ D.q) = algebraMap D.Fq D.Fq2 c
        rw [← card_fq D, FiniteField.pow_card] }
    (hφ_inj.bijective_of_finite)
  have hτ_apply : ∀ z : D.Fq2, τ z = z ^ D.q := fun z => frobPow_apply D D.r z
  have hτ_ne1 : τ ≠ 1 := by
    intro heq
    have hh : D.h ^ D.q = D.h := by simpa [hτ_apply] using congrFun (congrArg DFunLike.coe heq) D.h
    have hh1 : D.h ^ (D.q - 1) = 1 := by
      have hne := h_ne_zero D
      have hmul : D.h ^ (D.q - 1) * D.h = 1 * D.h := by
        rw [← pow_succ, Nat.sub_add_cancel D.one_lt_q.le, hh, one_mul]
      exact mul_right_cancel₀ hne hmul
    have hdvd : orderOf D.h ∣ D.q - 1 := orderOf_dvd_of_pow_eq_one hh1
    rw [D.h_order] at hdvd
    change D.q ^ 2 - 1 ∣ D.q - 1 at hdvd
    have hq : 2 ≤ D.q := D.one_lt_q
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hsq : D.q + 1 ≤ D.q ^ 2 := by nlinarith
    omega
  have hcard : Nat.card (D.Fq2 ≃ₐ[D.Fq] D.Fq2) = 2 := by
    rw [IsGalois.card_aut_eq_finrank D.Fq D.Fq2, (AdjoinRoot.powerBasis' D.F_monic).finrank,
      AdjoinRoot.powerBasis'_dim, D.F_deg]
  have hnorm := Algebra.norm_eq_prod_automorphisms D.Fq D.h
  change algebraMap D.Fq D.Fq2 D.gen = _ at hnorm
  have hfin : ∀ (inst : Fintype (D.Fq2 ≃ₐ[D.Fq] D.Fq2)),
      (@Finset.prod (D.Fq2 ≃ₐ[D.Fq] D.Fq2) D.Fq2 _ (@Finset.univ _ inst) (fun σ => σ D.h)) =
        D.h ^ (D.q + 1) := by
    intro inst
    have huniv : ({1, τ} : Finset (D.Fq2 ≃ₐ[D.Fq] D.Fq2)) = @Finset.univ _ inst := by
      apply Finset.eq_of_subset_of_card_le (@Finset.subset_univ _ inst _)
      change (@Finset.univ _ inst).card ≤ ({1, τ} : Finset (D.Fq2 ≃ₐ[D.Fq] D.Fq2)).card
      rw [Finset.card_pair hτ_ne1.symm, show (@Finset.univ _ inst).card = Fintype.card _ from rfl,
        Fintype.card_eq_nat_card, hcard]
    rw [← huniv, Finset.prod_pair hτ_ne1.symm]
    simp [hτ_apply, pow_succ']
  rw [hnorm]; exact hfin _

lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hq1 : 1 ≤ D.q := by omega
  have hq2 : 1 ≤ D.q ^ 2 := by nlinarith
  have hmul : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by zify [hq1, hq2]; ring
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · apply (algebraMap D.Fq D.Fq2).injective
    rw [map_pow, gen_eq_pow, map_one, ← pow_mul, ← hmul]
    change D.h ^ ((D.p ^ D.r) ^ 2 - 1) = 1
    rw [← D.h_order, pow_orderOf_eq_one]
  · intro p hp hpdvd heq
    have heq2 := congrArg (algebraMap D.Fq D.Fq2) heq
    rw [map_pow, gen_eq_pow, map_one, ← pow_mul] at heq2
    have hdvd : orderOf D.h ∣ (D.q + 1) * ((D.q - 1) / p) := orderOf_dvd_of_pow_eq_one heq2
    rw [D.h_order] at hdvd
    change D.q ^ 2 - 1 ∣ (D.q + 1) * ((D.q - 1) / p) at hdvd
    rw [hmul] at hdvd
    have hdvd' : D.q - 1 ∣ (D.q - 1) / p := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
    have hlt : (D.q - 1) / p < D.q - 1 := Nat.div_lt_self (by omega) hp.one_lt
    have hpos : 0 < (D.q - 1) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
    exact absurd (Nat.le_of_dvd hpos hdvd') (by omega)

lemma chi_neg_one_even (D : FieldData) (hq : D.q % 2 = 0) (β : D.Lab) : D.chi β (-1) = 1 := by
  have hp2 : D.p = 2 := by
    have hdvd : 2 ∣ D.p ^ D.r := Nat.dvd_of_mod_eq_zero hq
    exact (D.hp.eq_one_or_self_of_dvd 2 (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd)).resolve_left (by decide) |>.symm
  have hneg1 : (-1 : D.Fq) = 1 := by
    have h2z : (2 : D.Fq) = 0 := by
      have hz2 : ((2 : ℕ) : ZMod D.p) = 0 := (CharP.cast_eq_zero_iff (ZMod D.p) D.p 2).mpr (by rw [hp2])
      rw [← map_ofNat (algebraMap (ZMod D.p) D.Fq) 2]
      simpa using congrArg (algebraMap (ZMod D.p) D.Fq) hz2
    calc (-1 : D.Fq) = 1 - 2 := by ring
      _ = 1 := by rw [h2z, sub_zero]
  rw [hneg1]
  have hdlog1 : D.dlog 1 = 0 := by
    unfold FieldData.dlog
    rw [dif_pos ⟨0, pow_zero D.gen⟩]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' ⟨0, pow_zero D.gen⟩ (pow_zero D.gen))
  simp [FieldData.chi, hdlog1]

lemma testBit_zero_eq_mod_two (n : ℕ) : n.testBit 0 = decide (n % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, decide_eq_false (by omega), Nat.testBit_zero]; simp
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, decide_eq_true (by omega), Nat.testBit_zero]; simp

lemma chi_neg_one_odd (D : FieldData) (hq : D.q % 2 = 1) (β : D.Lab) :
    D.chi β (-1) = if β.val.testBit 0 then -1 else 1 := by
  have h2_ne0 : (2 : D.Fq) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod D.p) = 0 := (algebraMap (ZMod D.p) D.Fq).injective (by
      rw [map_natCast, map_zero]; simpa using h2)
    have hdvd : D.p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod D.p) D.p 2).mp h2'
    have hp2 : D.p = 2 := (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two D.p hdvd).resolve_left D.hp.ne_one
    have : D.q % 2 = 0 := by
      change (D.p ^ D.r) % 2 = 0; rw [hp2]
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 D.hr.ne')
    omega
  have hneg_ne1 : (-1 : D.Fq) ≠ 1 := by
    intro h; apply h2_ne0
    calc (2 : D.Fq) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  have hneg_ne0 : (-1 : D.Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  set m := (D.q - 1) / 2
  have hm_eq : D.q - 1 = 2 * m := by omega
  have hm_pos : 1 ≤ m := by have := D.one_lt_q; omega
  have hgm : D.gen ^ m = -1 := by
    have hsq : (D.gen ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hm_eq, ← orderOf_gen D, pow_orderOf_eq_one]
    have hfac : (D.gen ^ m - 1) * (D.gen ^ m + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      have hpow1 : D.gen ^ m = 1 := sub_eq_zero.mp h1
      have hdvd := orderOf_dvd_of_pow_eq_one hpow1
      rw [orderOf_gen] at hdvd
      have := Nat.le_of_dvd hm_pos hdvd; omega
    · exact eq_neg_of_add_eq_zero_left h2
  have hdlog : D.dlog (-1) = m := by
    unfold FieldData.dlog
    rw [dif_pos ⟨m, hgm⟩]
    apply le_antisymm (Nat.find_le hgm)
    by_contra! hlt
    have hk := Nat.find_spec (⟨m, hgm⟩ : ∃ n, D.gen ^ n = -1)
    set k := Nat.find (⟨m, hgm⟩ : ∃ n, D.gen ^ n = -1)
    have h2k : D.gen ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, hk]; norm_num
    have hdvd := orderOf_dvd_of_pow_eq_one h2k
    rw [orderOf_gen, hm_eq] at hdvd
    have hmk : m ∣ k := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
    have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hmk hlt
    rw [hk0, pow_zero] at hk
    exact hneg_ne1 hk.symm
  simp only [FieldData.chi, if_neg hneg_ne0, hdlog]
  rw [testBit_zero_eq_mod_two]
  by_cases hodd : β.val % 2 = 1
  · rw [decide_eq_true hodd]
    have harg : (2 * Real.pi * Complex.I * ((β.val * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) =
        ((β.val / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      have hmC : ((D.q - 1 : ℕ) : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hm_eq
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb_eq : (β.val : ℂ) = 2 * ((β.val / 2 : ℕ) : ℂ) + 1 := by
        exact_mod_cast (by omega : β.val = 2 * (β.val / 2) + 1)
      push_cast; rw [hmC, hb_eq]
      field_simp [hm_ne]
    rw [if_pos rfl, harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  · rw [decide_eq_false hodd, if_neg Bool.false_ne_true]
    have harg : (2 * Real.pi * Complex.I * ((β.val * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) =
        ((β.val / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmC : ((D.q - 1 : ℕ) : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hm_eq
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb_eq : (β.val : ℂ) = 2 * ((β.val / 2 : ℕ) : ℂ) := by
        exact_mod_cast (by omega : β.val = 2 * (β.val / 2))
      push_cast; rw [hmC, hb_eq]
      field_simp [hm_ne]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]

lemma gamma_sub_alpha_bit0 (D : FieldData) (hq : D.q % 2 = 1) (γ α : D.Lab) :
    (γ - α).val.testBit 0 = xor (γ.val.testBit 0) (α.val.testBit 0) := by
  haveI := D.instNeZeroQSubOne
  have hsum : ((γ - α) + α).val = γ.val := by simp
  rw [ZMod.val_add] at hsum
  have h1 : (γ - α).val < D.q - 1 := ZMod.val_lt _
  have h2 : α.val < D.q - 1 := ZMod.val_lt _
  have hq2 : (D.q - 1) % 2 = 0 := by omega
  have hmod : ((γ - α).val + α.val) % 2 = γ.val % 2 := by
    rw [← hsum]
    by_cases hle : (γ - α).val + α.val < D.q - 1
    · rw [Nat.mod_eq_of_lt hle]
    · have hsub : ((γ - α).val + α.val) % (D.q - 1) = (γ - α).val + α.val - (D.q - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]; omega
  rw [testBit_zero_eq_mod_two, testBit_zero_eq_mod_two, testBit_zero_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (γ - α).val with hd | hd <;>
    rcases Nat.mod_two_eq_zero_or_one α.val with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one γ.val with hg | hg <;>
    simp [hd, ha, hg] <;> omega

lemma subMat_Dgate_iso (D : FieldData) (hq : 2 < D.q) :
    (subMat (Dgate D)).conjTranspose * subMat (Dgate D) = 1 := by
  ext ⟨γ₁, c₁⟩ ⟨γ₂, c₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hγ : γ₁ = γ₂
  · subst hγ
    have hd := congrFun (congrFun (canonMbr_Rfix_valid D hq γ₁).2.2.2.1 c₁) c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hd
    calc ∑ x : D.Lab × Option D.Lab,
          star (if x.1 = γ₁ then Dgate D γ₁ x.2 c₁ else 0) *
            (if x.1 = γ₁ then Dgate D γ₁ x.2 c₂ else 0)
        = ∑ p : Option D.Lab, star (Dgate D γ₁ p c₁) * Dgate D γ₁ p c₂ := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single γ₁]
            · simp
            · intro γ _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = if c₁ = c₂ then 1 else 0 := hd
      _ = if (γ₁, c₁) = (γ₁, c₂) then 1 else 0 := by simp [Prod.ext_iff]
  · rw [Finset.sum_eq_zero, if_neg (fun h => hγ (congrArg Prod.fst h))]
    intro ⟨γ, c⟩ _
    by_cases h1 : γ = γ₁
    · subst h1; simp [hγ]
    · simp [h1]

lemma zmod_val_sub_eq (M : ℕ) [NeZero M] (a b : ZMod M) :
    (a - b).val = (M + a.val - b.val) % M := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have ha : a.val < M := ZMod.val_lt a
  have hb : b.val < M := ZMod.val_lt b
  by_cases hle : b.val ≤ a.val
  · rw [ZMod.val_sub hle, show M + a.val - b.val = (a.val - b.val) + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hlt : a.val < b.val := by omega
    have hltM : M + a.val - b.val < M := by omega
    have hcast : ((M + a.val - b.val : ℕ) : ZMod M) = a - b := by
      have hsub : (M : ZMod M) + (a.val : ZMod M) - (b.val : ZMod M) = a - b := by
        simp [ZMod.natCast_self, ZMod.natCast_zmod_val]
      rw [← hsub]
      push_cast [show b.val ≤ M + a.val by omega]
      ring
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hltM]

lemma norm_mulVec_le_of_diagonal_norm_le_one {X : Type} [Fintype X] (d : X → ℂ)
    (hd : ∀ x, ‖d x‖ ≤ 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 ((Matrix.diagonal d).mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [WithLp.ofLp_toLp, Matrix.mulVec_diagonal, norm_mul]
  have hdx : ‖d x‖ ^ 2 ≤ 1 := by nlinarith [hd x, norm_nonneg (d x)]
  nlinarith [sq_nonneg ‖ψ.ofLp x‖]

lemma norm_mulVec_le_of_isometry {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix Y X ℂ)
    (hiso : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hL : ((‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ^ 2 : ℝ) : ℂ) =
        ∑ y : Y, conj ((M.mulVec ψ.ofLp) y) * (M.mulVec ψ.ofLp) y := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.conj_mul']
    have hR : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ∑ x : X, conj (ψ.ofLp x) * ψ.ofLp x := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.conj_mul']
    rw [hL, hR]
    have hmul : ∀ y : Y, conj (M.mulVec ψ.ofLp y) * M.mulVec ψ.ofLp y =
        ∑ x : X, ∑ x' : X, conj (ψ.ofLp x) * (conj (M y x) * M y x') * ψ.ofLp x' := by
      intro y
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    calc ∑ x' : X, ∑ y : Y, conj (ψ.ofLp x) * (conj (M y x) * M y x') * ψ.ofLp x'
        = ∑ x' : X, conj (ψ.ofLp x) * (∑ y : Y, conj (M y x) * M y x') * ψ.ofLp x' := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ x' : X, conj (ψ.ofLp x) * (if x = x' then (1 : ℂ) else 0) * ψ.ofLp x' := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            have h := congrFun (congrFun hiso x) x'
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
              congrArg (fun z => conj (ψ.ofLp x) * z * ψ.ofLp x') h
      _ = conj (ψ.ofLp x) * ψ.ofLp x := by
            rw [Finset.sum_eq_single x]
            · simp
            · intro x' _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ x) hm
  nlinarith [norm_nonneg (WithLp.toLp 2 (M.mulVec ψ.ofLp)), norm_nonneg ψ]

/-! ### Section 4: PolyTime builders and the 4-stage `Dgate` composition -/

namespace PolyTimeSection

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  rw [Nat.size_eq_bits_len, Nat.size_le]

lemma bits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [natBits_length_le_iff]
  exact lt_of_le_of_lt h (natBits_length_le_iff.mp le_rfl)

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

@[fun_prop] lemma poly_natBits : Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop] lemma poly_natBits_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩; exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_natBodd : Poly Nat.bodd := ⟨PolyProgram.natOdd⟩

@[fun_prop] lemma poly_natBodd_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_natDiv : Poly (fun p : ℕ × ℕ => p.1 / p.2) := ⟨PolyProgram.natDiv⟩

@[fun_prop] lemma poly_natDiv_comp {α : Type} [Coding α] {a b : α → ℕ}
    (ha : Poly a) (hb : Poly b) : Poly (fun x => a x / b x) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩
  exact ⟨((Pa.fanout Pb).comp PolyProgram.natDiv).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_listReverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse enc default⟩

@[fun_prop] lemma poly_listReverse_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {l : α → List β} (hl : Poly l) :
    Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩; exact ⟨(Pl.comp (PolyProgram.listReverse enc default)).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_list_indices_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {l : α → List β} (hl : Poly l) :
    Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Poly.list_indices : Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_list_take_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).take (n x)) := by
  have h : Poly (fun x : List β × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
  exact Poly.comp h (Poly.pair hl hn)

def decodeBits (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

@[fun_prop] lemma poly_decodeBits : Poly decodeBits := by
  have hstep : Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by fun_prop
  have hfold : Poly (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  have hrev : Poly (fun bs : List Bool => bs.reverse) := by fun_prop
  have h0 : Poly (fun _ : List Bool => (0 : ℕ)) := by fun_prop
  rcases hrev with ⟨Prev⟩; rcases h0 with ⟨P0⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_decodeBits_comp {α : Type} [Coding α] {bs : α → List Bool} (hbs : Poly bs) :
    Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩; exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit, decodeBits]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> [exact absurd ⟨hn, hb⟩ h0; rfl]
      simp only [decodeBits, Nat.bits_append_bit n b hne, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change 2 * decodeBits n.bits + (if b then 1 else 0) = Nat.bit b n
      rw [ih]; cases b <;> simp [Nat.bit]

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

@[fun_prop] lemma poly_prodList : Poly prodList := by
  have hop : Poly (fun p : ℕ × ℕ => p.1 * p.2) := by fun_prop
  have hfold : Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  have hid : Poly (fun as : List ℕ => as) := by fun_prop
  have h1 : Poly (fun _ : List ℕ => (1 : ℕ)) := by fun_prop
  rcases hid with ⟨Pid⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_prodList_comp {α : Type} [Coding α] {as : α → List ℕ} (has : Poly as) :
    Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩; exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ (acc : ℕ), (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j => simp only [List.flatMap_cons, List.cons_append]; simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j => simp only [List.flatMap_cons, List.cons_append]; simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

@[fun_prop] lemma poly_binEndAfter_pair : Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter; fun_prop

@[fun_prop] lemma poly_binEndAfter_comp {α : Type} [Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Poly xs) (hs : Poly s) : Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

@[fun_prop] lemma poly_parseBinFrom_pair : Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom; fun_prop

@[fun_prop] lemma poly_parseBinFrom_comp {α : Type} [Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Poly xs) (hs : Poly s) : Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have him : i - pre.length < 2 * m.bits.length := by omega
      have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun i hi => by rw [List.mem_range] at hi; simp [hi]
  have h2 : ((List.range d).map (n + ·)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp
  rw [h1, h2, List.append_nil]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0
def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0
def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)
def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

@[fun_prop] lemma poly_pRaw : Poly pRaw := by unfold pRaw; fun_prop
@[fun_prop] lemma poly_pEndRaw : Poly pEndRaw := by unfold pEndRaw; fun_prop
@[fun_prop] lemma poly_rRaw : Poly rRaw := by unfold rRaw; fun_prop
@[fun_prop] lemma poly_qRaw : Poly qRaw := by unfold qRaw; fun_prop

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  have h2 : ∀ l : List ℕ, ∀ f : ℕ → ℕ, 2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
    intro l f; induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega
  unfold FieldData.encData
  have := h2 (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

def rawAdd2 (xs : List Bool) : List Bool := xs ++ [true, true]
@[fun_prop] lemma rawAdd2_poly : Poly rawAdd2 := by unfold rawAdd2; fun_prop

def rawRngSq (xs : List Bool) : List ℕ :=
  List.range ((rawAdd2 xs).flatMap (fun _ => rawAdd2 xs)).length
@[fun_prop] lemma rawRngSq_poly : Poly rawRngSq := by unfold rawRngSq; fun_prop

lemma take_range_eq {N k : ℕ} (hk : k ≤ N) : (List.range N).take k = List.range k := by
  apply List.ext_getElem
  · simp [hk]
  · intro i _ _; simp

lemma rawRngSq_take {xs : List Bool} {k : ℕ} (hk : k ≤ (xs.length + 2) ^ 2) :
    (rawRngSq xs).take k = List.range k := by
  unfold rawRngSq rawAdd2
  have hlen : ((xs ++ [true, true]).flatMap (fun _ => xs ++ [true, true])).length = (xs.length + 2) ^ 2 := by
    have hfl : ∀ (l₁ l₂ : List Bool), (l₁.flatMap fun _ => l₂).length = l₁.length * l₂.length := by
      intro l₁ l₂; induction l₁ with | nil => simp | cons _ l₁ ih => simp [ih]; ring
    rw [hfl, List.length_append, List.length_cons, List.length_cons, List.length_nil]
    ring
  rw [hlen]
  exact take_range_eq hk

def rawBigBools (xs : List Bool) : List Bool :=
  let t10 : List Bool := [true, true, true, true, true, true, true, true, true, true]
  let t100 := t10.flatMap (fun _ => t10)
  let t10000 := t100.flatMap (fun _ => t100)
  (rawAdd2 xs).flatMap (fun _ => (rawAdd2 xs).flatMap (fun _ => (rawAdd2 xs).flatMap (fun _ => t10000)))

@[fun_prop] lemma rawBigBools_poly : Poly rawBigBools := by unfold rawBigBools; fun_prop

lemma rawBigBools_length (xs : List Bool) :
    (rawBigBools xs).length = 10000 * (xs.length + 2) ^ 3 ∧
      ∀ b ∈ rawBigBools xs, b = true := by
  have hfl : ∀ {α β : Type} (l₁ : List α) (f : α → List β) (m : ℕ),
      (∀ x ∈ l₁, (f x).length = m) → (l₁.flatMap f).length = l₁.length * m := by
    intro α β l₁ f m hm
    induction l₁ with
    | nil => simp
    | cons a l₁ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hm a (by simp), ih (fun x hx => hm x (by simp [hx]))]
      ring
  have hmem : ∀ {α β : Type} (l₁ : List α) (f : α → List β) (P : β → Prop),
      (∀ x ∈ l₁, ∀ y ∈ f x, P y) → ∀ y ∈ l₁.flatMap f, P y := by
    intro α β l₁ f P hf y hy
    rcases List.mem_flatMap.mp hy with ⟨x, hx, hyx⟩
    exact hf x hx y hyx
  unfold rawBigBools
  dsimp only
  have ht10 : ([true, true, true, true, true, true, true, true, true, true] : List Bool).length = 10 := rfl
  have hm10 : ∀ b ∈ ([true, true, true, true, true, true, true, true, true, true] : List Bool), b = true := by
    decide
  set t10 := [true, true, true, true, true, true, true, true, true, true]
  set t100 := t10.flatMap (fun _ => t10)
  set t10000 := t100.flatMap (fun _ => t100)
  have ht100 : t100.length = 100 := by rw [hfl t10 _ 10 (fun _ _ => ht10), ht10]
  have hm100 : ∀ b ∈ t100, b = true := hmem t10 _ _ (fun _ _ => hm10)
  have ht10000 : t10000.length = 10000 := by rw [hfl t100 _ 100 (fun _ _ => ht100), ht100]
  have hm10000 : ∀ b ∈ t10000, b = true := hmem t100 _ _ (fun _ _ => hm100)
  have hra : (rawAdd2 xs).length = xs.length + 2 := by simp [rawAdd2]
  constructor
  · rw [hfl (rawAdd2 xs) _ ((xs.length + 2) * ((xs.length + 2) * 10000)) fun _ _ => by
      rw [hfl (rawAdd2 xs) _ ((xs.length + 2) * 10000) fun _ _ => by
        rw [hfl (rawAdd2 xs) _ 10000 (fun _ _ => ht10000), hra], hra], hra]
    ring
  · exact hmem (rawAdd2 xs) _ _ fun _ _ => hmem (rawAdd2 xs) _ _ fun _ _ =>
      hmem (rawAdd2 xs) _ _ fun _ _ => hm10000

attribute [irreducible] rawBigBools

def rawEncNat (ub : List Bool) (n : ℕ) : List Bool := ub.take n ++ [false]
@[fun_prop] lemma rawEncNat_poly : Poly (fun p : List Bool × ℕ => rawEncNat p.1 p.2) := by
  unfold rawEncNat; fun_prop

lemma rawEncNat_eq (ub : List Bool) (hub : ∀ b ∈ ub, b = true) {n : ℕ} (hn : n ≤ ub.length) :
    rawEncNat ub n = encNat n := by
  unfold rawEncNat encNat
  congr 1
  apply List.ext_getElem
  · simp [hn]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_replicate]
    exact hub _ (List.getElem_mem _)

abbrev RawGate := ℕ × ℕ × ℕ × ℕ
abbrev RawInstr := ℕ × ℕ × ℕ

def rawEncInstr (ub : List Bool) (g : RawInstr) : List Bool :=
  if g.1 = 4 then rawEncNat ub 4 ++ rawEncNat ub g.2.1 ++ rawEncNat ub g.2.2
  else rawEncNat ub g.1 ++ rawEncNat ub g.2.1
@[fun_prop] lemma rawEncInstr_poly : Poly (fun p : List Bool × RawInstr => rawEncInstr p.1 p.2) := by
  unfold rawEncInstr; fun_prop

def rawEncLayer (ub : List Bool) (l : List RawInstr) : List Bool :=
  rawEncNat ub l.length ++ l.flatMap (fun g => rawEncInstr ub g)
@[fun_prop] lemma rawEncLayer_poly : Poly (fun p : List Bool × List RawInstr => rawEncLayer p.1 p.2) := by
  unfold rawEncLayer; fun_prop

def instrToRaw {n : ℕ} : Instr n → RawInstr
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def gateToRaw {n : ℕ} : RevGate n → RawGate
  | .x i => (0, i.val, 0, 0)
  | .cnot i j _ => (1, i.val, j.val, 0)
  | .ccx a b c _ _ _ => (2, a.val, b.val, c.val)

lemma rawEncInstr_eq {n : ℕ} (ub : List Bool) (hub : ∀ b ∈ ub, b = true)
    (h4 : 4 ≤ ub.length) (hn : n ≤ ub.length) (g : Instr n) :
    rawEncInstr ub (instrToRaw g) = encInstr g := by
  cases g with
  | h i =>
    have hi : i.val ≤ ub.length := Nat.le_trans i.isLt.le hn
    simp only [instrToRaw, rawEncInstr, encInstr, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte]
    rw [rawEncNat_eq ub hub (by omega), rawEncNat_eq ub hub hi]
  | s i =>
    have hi : i.val ≤ ub.length := Nat.le_trans i.isLt.le hn
    simp only [instrToRaw, rawEncInstr, encInstr, show (1 : ℕ) ≠ 4 by decide, ↓reduceIte]
    rw [rawEncNat_eq ub hub (by omega), rawEncNat_eq ub hub hi]
  | t i =>
    have hi : i.val ≤ ub.length := Nat.le_trans i.isLt.le hn
    simp only [instrToRaw, rawEncInstr, encInstr, show (2 : ℕ) ≠ 4 by decide, ↓reduceIte]
    rw [rawEncNat_eq ub hub (by omega), rawEncNat_eq ub hub hi]
  | x i =>
    have hi : i.val ≤ ub.length := Nat.le_trans i.isLt.le hn
    simp only [instrToRaw, rawEncInstr, encInstr, show (3 : ℕ) ≠ 4 by decide, ↓reduceIte]
    rw [rawEncNat_eq ub hub (by omega), rawEncNat_eq ub hub hi]
  | cnot i j hij =>
    have hi : i.val ≤ ub.length := Nat.le_trans i.isLt.le hn
    have hj : j.val ≤ ub.length := Nat.le_trans j.isLt.le hn
    simp only [instrToRaw, rawEncInstr, encInstr, ↓reduceIte]
    rw [rawEncNat_eq ub hub (by omega), rawEncNat_eq ub hub hi, rawEncNat_eq ub hub hj]

lemma rawEncLayer_eq {n : ℕ} (ub : List Bool) (hub : ∀ b ∈ ub, b = true)
    (h4 : 4 ≤ ub.length) (hn : n ≤ ub.length) (l : List (Instr n)) (hl : l.length ≤ ub.length) :
    rawEncLayer ub (l.map instrToRaw) = encLayer l := by
  unfold rawEncLayer encLayer encStr
  simp only [List.length_map, List.flatten_eq_flatMap, List.flatMap_map, id_eq]
  rw [rawEncNat_eq ub hub hl]
  congr 1
  exact List.flatMap_congr fun g _ => rawEncInstr_eq ub hub h4 hn g

def rawCompileRevGate (g : RawGate) : List RawInstr :=
  if g.1 = 0 then [(3, g.2.1, 0)]
  else if g.1 = 1 then [(4, g.2.1, g.2.2.1)]
  else
    let a := g.2.1; let b := g.2.2.1; let c := g.2.2.2
    [(0, c, 0), (4, b, c), (1, c, 0), (1, c, 0), (1, c, 0), (2, c, 0),
     (4, a, c), (2, c, 0), (4, b, c), (1, c, 0), (1, c, 0), (1, c, 0), (2, c, 0),
     (4, a, c), (2, c, 0), (0, c, 0), (2, b, 0), (4, a, b), (2, a, 0),
     (1, b, 0), (1, b, 0), (1, b, 0), (2, b, 0), (4, a, b)]

@[fun_prop] lemma rawCompileRevGate_poly : Poly rawCompileRevGate := by
  unfold rawCompileRevGate; fun_prop

def rawCompileRev (c : List RawGate) : List RawInstr :=
  c.flatMap rawCompileRevGate
@[fun_prop] lemma rawCompileRev_poly : Poly rawCompileRev := by
  unfold rawCompileRev; fun_prop

lemma rawCompileRevGate_eq {n : ℕ} (g : RevGate n) :
    rawCompileRevGate (gateToRaw g) = (compileRevGate g).map instrToRaw := by
  cases g with
  | x i => simp [gateToRaw, rawCompileRevGate, compileRevGate, instrToRaw]
  | cnot i j hij => simp [gateToRaw, rawCompileRevGate, compileRevGate, instrToRaw]
  | ccx a b c hab hac hbc =>
    dsimp [gateToRaw, rawCompileRevGate, compileRevGate, mapCirc, ccx3, ccx3Mid, tdg, mapInstr, instrToRaw, wire3]
    rfl

lemma rawCompileRev_eq {n : ℕ} (c : List (RevGate n)) :
    rawCompileRev (c.map gateToRaw) = (compileRev c).map instrToRaw := by
  unfold rawCompileRev compileRev
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun g _ => rawCompileRevGate_eq g

def rawClog2 (n : ℕ) : ℕ := if n ≤ 1 then 0 else (n - 1).bits.length
@[fun_prop] lemma rawClog2_poly : Poly rawClog2 := by unfold rawClog2; fun_prop

lemma rawClog2_eq (n : ℕ) : rawClog2 n = Nat.clog 2 n := by
  unfold rawClog2
  by_cases hn : n ≤ 1
  · rw [if_pos hn]
    cases n with
    | zero => simp
    | succ n => cases n with | zero => simp | succ _ => omega
  · rw [if_neg hn, Nat.size_eq_bits_len]
    apply le_antisymm
    · rw [Nat.size_le]
      have := Nat.le_pow_clog (by decide : 1 < 2) n
      omega
    · rw [Nat.clog_le_iff_le_pow (by decide)]
      have : n - 1 < 2 ^ (n - 1).size := Nat.size_le.mp le_rfl
      omega

lemma encData_bounds_aux (D : FieldData) (xs : List Bool) (hxs : D.encData.length ≤ xs.length) :
    D.r < xs.length ∧
      D.labW + 1 ≤ (xs.length + 2) ^ 2 ∧
      dgatePrepW D.r D.labW ≤ 10000 * (xs.length + 2) ^ 3 ∧
      24 * (176 * D.labW + 172) ≤ 10000 * (xs.length + 2) ^ 3 := by
  have hflat_ge : ∀ (m : ℕ) (g : ℕ → ℕ),
      ((List.range m).flatMap fun j => encBin (g j)).length ≥ 2 * m := by
    intro m g; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, encBin_length]
      omega
  have hlen_enc : D.encData.length ≥
      (2 * D.p.bits.length + 2) + (2 * D.r.bits.length + 2) + 2 * (D.r + 1) := by
    unfold FieldData.encData
    simp only [List.length_append]
    rw [encBin_length D.p, encBin_length D.r]
    have h1 := hflat_ge (D.r + 1) (fun j => (D.f.coeff j).val)
    omega
  have hr_lt : D.r < xs.length := by omega
  have h2p : 2 * D.p.bits.length ≤ xs.length := by omega
  have hp_lt : D.p < 2 ^ D.p.bits.length := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mp le_rfl
  have hq_lt : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < _
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hp_lt D.hr.ne'
  have hq2_lt : D.q ^ 2 ≤ 2 ^ (2 * D.p.bits.length * D.r) := by
    have h1 := Nat.pow_le_pow_left hq_lt.le 2
    rw [← pow_mul] at h1
    simpa [show D.p.bits.length * D.r * 2 = 2 * D.p.bits.length * D.r by ring] using h1
  have hmul_le : 2 * D.p.bits.length * D.r ≤ xs.length ^ 2 := by
    calc 2 * D.p.bits.length * D.r = (2 * D.p.bits.length) * D.r := by ring
      _ ≤ xs.length * xs.length := Nat.mul_le_mul h2p hr_lt.le
      _ = xs.length ^ 2 := (sq xs.length).symm
  have hlab_le : D.labW ≤ xs.length ^ 2 := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact hq2_lt.trans (Nat.pow_le_pow_right (by decide) hmul_le)
  have hlab1 : D.labW + 1 ≤ (xs.length + 2) ^ 2 := by nlinarith
  have hdgateW : dgatePrepW D.r D.labW ≤ 10000 * (xs.length + 2) ^ 3 := by
    unfold dgatePrepW
    have hr1 : 2 * D.r + 15 ≤ 2 * xs.length + 15 := by omega
    have h3 : (2 * D.r + 15) * D.labW ≤ (2 * xs.length + 15) * (xs.length + 2) ^ 2 :=
      Nat.mul_le_mul hr1 (by omega)
    nlinarith
  have hlen_bound : 24 * (176 * D.labW + 172) ≤ 10000 * (xs.length + 2) ^ 3 := by
    have hxs2 : 1 ≤ xs.length + 2 := by omega
    nlinarith [sq_nonneg xs.length]
  exact ⟨hr_lt, hlab1, hdgateW, hlen_bound⟩

lemma encData_bounds (D : FieldData) (k : ℕ) :
    let xs := D.encData ++ encNat k
    D.r < xs.length ∧
      D.labW + 1 ≤ (xs.length + 2) ^ 2 ∧
      dgatePrepW D.r D.labW ≤ 10000 * (xs.length + 2) ^ 3 ∧
      24 * (176 * D.labW + 172) ≤ 10000 * (xs.length + 2) ^ 3 :=
  encData_bounds_aux D (D.encData ++ encNat k) (by simp)

lemma polyTimeComputable_of_automatic_poly (f : Str → Str) (h : Poly f) :
    PolyTimeComputable f :=
  ⟨(((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)).stock⟩

def rawMin (a b : ℕ) : ℕ := if a ≤ b then a else b
@[fun_prop] lemma rawMin_poly : Poly (fun x : ℕ × ℕ => rawMin x.1 x.2) := by unfold rawMin; fun_prop

def rawDgateInW (r L : ℕ) : ℕ := (r + 2) * L
def rawDgateMidW (r L : ℕ) : ℕ := (2 * r + 3) * L
def rawDgatePrepW (r L : ℕ) : ℕ := (2 * r + 15) * L + 14
def rawRegγ (j L : ℕ) : ℕ := rawMin j L
def rawWireF (L : ℕ) : ℕ := L
def rawRegα (j L : ℕ) : ℕ := 2 * L + rawMin j L
def rawOutF (r L : ℕ) : ℕ := rawDgateInW r L
def rawOutδ (r L j : ℕ) : ℕ := rawDgateInW r L + L + rawMin j L
def rawRegβ (r L j : ℕ) : ℕ := rawDgateMidW r L + rawMin j L
def rawRegδ (r L j : ℕ) : ℕ := rawDgateMidW r L + L + rawMin j L
def rawRegAnd (r L j : ℕ) : ℕ := rawDgateMidW r L + 2 * L + rawMin j L
def rawRegM (r L j : ℕ) : ℕ := rawDgateMidW r L + 3 * L + rawMin j L
def rawRegS (r L j : ℕ) : ℕ := rawDgateMidW r L + 4 * L + 1 + rawMin j L
def rawRegC (r L j : ℕ) : ℕ := rawDgateMidW r L + 5 * L + 2 + rawMin j (L + 1)
def rawRegD1 (r L j : ℕ) : ℕ := rawDgateMidW r L + 6 * L + 4 + rawMin j L
def rawRegBr1 (r L j : ℕ) : ℕ := rawDgateMidW r L + 7 * L + 5 + rawMin j (L + 1)
def rawRegD2 (r L j : ℕ) : ℕ := rawDgateMidW r L + 8 * L + 7 + rawMin j L
def rawRegBr2 (r L j : ℕ) : ℕ := rawDgateMidW r L + 9 * L + 8 + rawMin j (L + 1)
def rawZA (r L : ℕ) : ℕ := rawDgateMidW r L + 10 * L + 10
def rawZB (r L : ℕ) : ℕ := rawDgateMidW r L + 10 * L + 11

def rawAddr (k r L j : ℕ) : ℕ :=
  if k = 0 then (if j < L then rawMin j L else rawZA r L)
  else if k = 1 then (if j < L then rawRegβ r L j else rawZA r L)
  else if k = 2 then (if j < L then rawRegα j L else rawZB r L)
  else if k = 3 then rawRegβ r L j
  else rawRegδ r L j

@[fun_prop] lemma rawAddr_poly : Poly (fun a : ℕ × ℕ × ℕ × ℕ => rawAddr a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold rawAddr rawRegβ rawRegδ rawRegα rawZA rawZB rawDgateMidW; fun_prop

def rawSMInit (rng : List ℕ) (M r L : ℕ) : List RawGate :=
  (rng.take (L + 1)).flatMap fun j => if M.bits[j]?.getD false then [(0, rawRegM r L j, 0, 0)] else []

@[fun_prop] lemma rawSMInit_poly : Poly (fun a : List ℕ × ℕ × ℕ × ℕ => rawSMInit a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold rawSMInit rawRegM rawDgateMidW; fun_prop

def rawSMAdd (rng : List ℕ) (r L xk : ℕ) : List RawGate :=
  (rng.take (L + 1)).flatMap fun j =>
    [(1, rawAddr xk r L j, rawRegS r L j, 0),
     (1, rawRegM r L j, rawRegS r L j, 0),
     (2, rawAddr xk r L j, rawRegM r L j, rawRegC r L (j + 1)),
     (2, rawRegC r L j, rawRegS r L j, rawRegC r L (j + 1)),
     (1, rawRegC r L j, rawRegS r L j, 0)]

@[fun_prop] lemma rawSMAdd_poly : Poly (fun a : List ℕ × ℕ × ℕ × ℕ => rawSMAdd a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold rawSMAdd rawRegM rawRegS rawRegC rawDgateMidW; fun_prop

def rawSMSub1 (rng : List ℕ) (r L xk yk : ℕ) : List RawGate :=
  (rng.take (L + 1)).flatMap fun j =>
    [(1, rawAddr xk r L j, rawRegD1 r L j, 0),
     (0, rawRegD1 r L j, 0, 0),
     (2, rawRegD1 r L j, rawAddr yk r L j, rawRegBr1 r L (j + 1)),
     (1, rawAddr yk r L j, rawRegD1 r L j, 0),
     (2, rawRegBr1 r L j, rawRegD1 r L j, rawRegBr1 r L (j + 1)),
     (0, rawRegD1 r L j, 0, 0),
     (1, rawRegBr1 r L j, rawRegD1 r L j, 0)]

@[fun_prop] lemma rawSMSub1_poly : Poly (fun a : List ℕ × ℕ × ℕ × ℕ × ℕ => rawSMSub1 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  unfold rawSMSub1 rawRegD1 rawRegBr1 rawDgateMidW; fun_prop

def rawSMSub2 (rng : List ℕ) (r L yk : ℕ) : List RawGate :=
  (rng.take (L + 1)).flatMap fun j =>
    [(1, rawRegS r L j, rawRegD2 r L j, 0),
     (0, rawRegD2 r L j, 0, 0),
     (2, rawRegD2 r L j, rawAddr yk r L j, rawRegBr2 r L (j + 1)),
     (1, rawAddr yk r L j, rawRegD2 r L j, 0),
     (2, rawRegBr2 r L j, rawRegD2 r L j, rawRegBr2 r L (j + 1)),
     (0, rawRegD2 r L j, 0, 0),
     (1, rawRegBr2 r L j, rawRegD2 r L j, 0)]

@[fun_prop] lemma rawSMSub2_poly : Poly (fun a : List ℕ × ℕ × ℕ × ℕ => rawSMSub2 a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold rawSMSub2 rawRegS rawRegD2 rawRegBr2 rawDgateMidW; fun_prop

def rawSMPre (rng : List ℕ) (M r L xk yk : ℕ) : List RawGate :=
  rawSMInit rng M r L ++ rawSMAdd rng r L xk ++ rawSMSub1 rng r L xk yk ++ rawSMSub2 rng r L yk

@[fun_prop] lemma rawSMPre_poly :
    Poly (fun a : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => rawSMPre a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) := by
  unfold rawSMPre; fun_prop

def rawSMCopy (rng : List ℕ) (r L ok : ℕ) : List RawGate :=
  ((rng.take L).map fun j => (2, rawRegBr1 r L (L + 1), rawRegD2 r L j, rawAddr ok r L j)) ++
  [(0, rawRegBr1 r L (L + 1), 0, 0)] ++
  ((rng.take L).map fun j => (2, rawRegBr1 r L (L + 1), rawRegD1 r L j, rawAddr ok r L j)) ++
  [(0, rawRegBr1 r L (L + 1), 0, 0)]

@[fun_prop] lemma rawSMCopy_poly : Poly (fun a : List ℕ × ℕ × ℕ × ℕ => rawSMCopy a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold rawSMCopy rawRegBr1 rawRegD2 rawRegD1 rawDgateMidW; fun_prop

def rawSubModM (rng : List ℕ) (M r L xk yk ok : ℕ) : List RawGate :=
  rawSMPre rng M r L xk yk ++ rawSMCopy rng r L ok ++ (rawSMPre rng M r L xk yk).reverse

@[fun_prop] lemma rawSubModM_poly :
    Poly (fun a : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      rawSubModM a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) := by
  unfold rawSubModM; fun_prop

def rawNz (rng : List ℕ) (r L : ℕ) : List RawGate :=
  ((rng.take L).map fun m => (0, rawRegδ r L m, 0, 0)) ++
  ([(1, rawRegδ r L 0, rawRegAnd r L 0, 0)] ++
    ((rng.take (L - 1)).map fun k => (2, rawRegAnd r L k, rawRegδ r L (k + 1), rawRegAnd r L (k + 1)))) ++
  ((rng.take L).map fun m => (0, rawRegδ r L m, 0, 0)) ++
  [(0, rawRegAnd r L (L - 1), 0, 0)]

@[fun_prop] lemma rawNz_poly : Poly (fun a : List ℕ × ℕ × ℕ => rawNz a.1 a.2.1 a.2.2) := by
  unfold rawNz rawRegδ rawRegAnd rawDgateMidW; fun_prop

def rawPrepFwd (rng : List ℕ) (M r L : ℕ) : List RawGate :=
  rawSubModM rng M r L 0 2 3 ++ rawSubModM rng M r L 1 2 4 ++ rawNz rng r L

@[fun_prop] lemma rawPrepFwd_poly : Poly (fun a : List ℕ × ℕ × ℕ × ℕ => rawPrepFwd a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold rawPrepFwd; fun_prop

def rawPrepCopy (rng : List ℕ) (r L : ℕ) : List RawGate :=
  [(2, rawWireF L, rawRegAnd r L (L - 1), rawOutF r L)] ++
  ((rng.take L).map fun j => (2, rawOutF r L, rawRegδ r L j, rawOutδ r L j))

@[fun_prop] lemma rawPrepCopy_poly : Poly (fun a : List ℕ × ℕ × ℕ => rawPrepCopy a.1 a.2.1 a.2.2) := by
  unfold rawPrepCopy rawWireF rawRegAnd rawOutF rawRegδ rawOutδ rawDgateInW rawDgateMidW; fun_prop

def rawDgatePrepRev (rng : List ℕ) (M r L : ℕ) : List RawGate :=
  rawPrepFwd rng M r L ++ rawPrepCopy rng r L ++ (rawPrepFwd rng M r L).reverse

@[fun_prop] lemma rawDgatePrepRev_poly : Poly (fun a : List ℕ × ℕ × ℕ × ℕ => rawDgatePrepRev a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold rawDgatePrepRev; fun_prop

lemma rawBigBools_comp {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => rawBigBools (f x)) :=
  Poly.comp rawBigBools_poly hf

lemma rawRngSq_comp {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => rawRngSq (f x)) :=
  Poly.comp rawRngSq_poly hf

lemma rawClog2_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => rawClog2 (f x)) :=
  Poly.comp rawClog2_poly hf

lemma rawEncNat_comp {α : Type} [Coding α] {ub : α → List Bool} {n : α → ℕ}
    (hub : Poly ub) (hn : Poly n) : Poly (fun x => rawEncNat (ub x) (n x)) :=
  Poly.comp rawEncNat_poly (Poly.pair hub hn)

lemma rawEncLayer_comp {α : Type} [Coding α] {ub : α → List Bool} {l : α → List RawInstr}
    (hub : Poly ub) (hl : Poly l) : Poly (fun x => rawEncLayer (ub x) (l x)) :=
  Poly.comp rawEncLayer_poly (Poly.pair hub hl)

lemma rawCompileRev_comp {α : Type} [Coding α] {c : α → List RawGate}
    (hc : Poly c) : Poly (fun x => rawCompileRev (c x)) :=
  Poly.comp rawCompileRev_poly hc

def rawPrep (xs : List Bool) : List Bool :=
  rawEncNat (rawBigBools xs) (rawDgatePrepW (rRaw xs) (rawClog2 (qRaw xs * qRaw xs))) ++
    rawEncLayer (rawBigBools xs)
      (rawCompileRev (rawDgatePrepRev (rawRngSq xs) (qRaw xs - 1) (rRaw xs) (rawClog2 (qRaw xs * qRaw xs))))

lemma ccxLoop_map_gateToRaw {n : ℕ} (ctrl : Fin n) (src dst : ℕ → Fin n) (m : ℕ)
    {h1 : ∀ j < m, ctrl ≠ src j} {h2 : ∀ j < m, ctrl ≠ dst j} {h3 : ∀ j < m, src j ≠ dst j}
    (srcn dstn : ℕ → ℕ)
    (hsrc : ∀ j < m, (src j).val = srcn j)
    (hdst : ∀ j < m, (dst j).val = dstn j) :
    ((List.range m).map fun j => (2, ctrl.val, srcn j, dstn j)) =
      (ccxLoop ctrl src dst m h1 h2 h3).map gateToRaw := by
  unfold ccxLoop
  have go : ∀ k (hk : k ≤ m),
      ((List.range k).map fun j => (2, ctrl.val, srcn j, dstn j)) =
        (ccxLoopGo ctrl src dst h1 h2 h3 k hk).map gateToRaw := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ih (Nat.le_of_lt hk),
        ccxLoopGo, List.map_append]
      congr 1
      simp [gateToRaw, hsrc k hk, hdst k hk]
  exact go m le_rfl

lemma rawMin_eq (a b : ℕ) : rawMin a b = min a b := by unfold rawMin; split_ifs <;> omega

lemma bits_getD_eq_testBit (n j : ℕ) : n.bits[j]?.getD false = n.testBit j := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm
      · have heq : m + 1 = 2 * ((m + 1) / 2) := by omega
        have hdiv : (m + 1) / 2 ≠ 0 := by omega
        have hbits : (m + 1).bits = false :: ((m + 1) / 2).bits := by
          conv_lhs => rw [heq]; exact Nat.bit0_bits _ hdiv
        rw [hbits]
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.getD_some]
          conv_rhs => rw [heq]; simp [Nat.testBit_zero]
        | succ j =>
          simp only [List.getElem?_cons_succ, ih ((m + 1) / 2) (by omega) j]
          conv_rhs => rw [heq, Nat.testBit_succ]
          congr 1; omega
      · have heq : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
        have hbits : (m + 1).bits = true :: ((m + 1) / 2).bits := by
          conv_lhs => rw [heq]; exact Nat.bit1_bits _
        rw [hbits]
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.getD_some]
          conv_rhs => rw [heq]; simp [Nat.testBit_zero]
        | succ j =>
          simp only [List.getElem?_cons_succ, ih ((m + 1) / 2) (by omega) j]
          conv_rhs => rw [heq, Nat.testBit_succ]
          congr 1; omega

lemma rawSMPre_eq (rng : List ℕ) (M r L xk yk : ℕ) (hrng : L + 1 ≤ rng.length)
    (htake : ∀ k ≤ rng.length, rng.take k = List.range k)
    (X Y Out : ℕ → Fin (dgatePrepW r L)) (hio : ValidModIO r L X Y Out)
    (hX : ∀ j ≤ L + 1, (X j).val = rawAddr xk r L j)
    (hY : ∀ j ≤ L + 1, (Y j).val = rawAddr yk r L j) :
    rawSMPre rng M r L xk yk = (subModMPre M X Y Out hio).map gateToRaw := by
  unfold rawSMPre subModMPre initNat rippleAdd rippleSub
  simp only [List.map_append]
  have hInit : rawSMInit rng M r L = (initNatGo M (regM_w r L) (L + 1)).map gateToRaw := by
    unfold rawSMInit; rw [htake (L + 1) hrng]
    have go : ∀ m ≤ L + 1,
        ((List.range m).flatMap fun j => if M.bits[j]?.getD false then [(0, rawRegM r L j, 0, 0)] else []) =
          (initNatGo M (regM_w r L) m).map gateToRaw := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ih (by omega), initNatGo, List.map_append]
        congr 1; rw [bits_getD_eq_testBit]; split_ifs
        · simp [gateToRaw, regM_w, rawRegM, rawDgateMidW, dgateMidW, rawMin_eq]
        · rfl
    exact go (L + 1) le_rfl
  have hAdd : rawSMAdd rng r L xk = (rippleAddGo (mkAdd_XM_S X Y Out hio) (L + 1) le_rfl).map gateToRaw := by
    unfold rawSMAdd; rw [htake (L + 1) hrng]
    have go : ∀ m (hm : m ≤ L + 1),
        ((List.range m).flatMap fun j =>
          [(1, rawAddr xk r L j, rawRegS r L j, 0),
           (1, rawRegM r L j, rawRegS r L j, 0),
           (2, rawAddr xk r L j, rawRegM r L j, rawRegC r L (j + 1)),
           (2, rawRegC r L j, rawRegS r L j, rawRegC r L (j + 1)),
           (1, rawRegC r L j, rawRegS r L j, 0)]) =
          (rippleAddGo (mkAdd_XM_S X Y Out hio) m hm).map gateToRaw := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ih (Nat.le_of_lt hm), rippleAddGo, List.map_append]
        congr 1
        simp [rippleAddStep, mkAdd_XM_S, gateToRaw, hX m (by omega),
          regM_w, regS_w, regC_w, rawRegM, rawRegS, rawRegC, rawDgateMidW, dgateMidW, rawMin_eq]
    exact go (L + 1) le_rfl
  have hSub1 : rawSMSub1 rng r L xk yk = (rippleSubGo (mkSub_XY_D1 X Y Out hio) (L + 1) le_rfl).map gateToRaw := by
    unfold rawSMSub1; rw [htake (L + 1) hrng]
    have go : ∀ m (hm : m ≤ L + 1),
        ((List.range m).flatMap fun j =>
          [(1, rawAddr xk r L j, rawRegD1 r L j, 0),
           (0, rawRegD1 r L j, 0, 0),
           (2, rawRegD1 r L j, rawAddr yk r L j, rawRegBr1 r L (j + 1)),
           (1, rawAddr yk r L j, rawRegD1 r L j, 0),
           (2, rawRegBr1 r L j, rawRegD1 r L j, rawRegBr1 r L (j + 1)),
           (0, rawRegD1 r L j, 0, 0),
           (1, rawRegBr1 r L j, rawRegD1 r L j, 0)]) =
          (rippleSubGo (mkSub_XY_D1 X Y Out hio) m hm).map gateToRaw := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ih (Nat.le_of_lt hm), rippleSubGo, List.map_append]
        congr 1
        simp [rippleSubStep, mkSub_XY_D1, gateToRaw, hX m (by omega), hY m (by omega),
          regD1_w, regBr1_w, rawRegD1, rawRegBr1, rawDgateMidW, dgateMidW, rawMin_eq]
    exact go (L + 1) le_rfl
  have hSub2 : rawSMSub2 rng r L yk = (rippleSubGo (mkSub_SY_D2 X Y Out hio) (L + 1) le_rfl).map gateToRaw := by
    unfold rawSMSub2; rw [htake (L + 1) hrng]
    have go : ∀ m (hm : m ≤ L + 1),
        ((List.range m).flatMap fun j =>
          [(1, rawRegS r L j, rawRegD2 r L j, 0),
           (0, rawRegD2 r L j, 0, 0),
           (2, rawRegD2 r L j, rawAddr yk r L j, rawRegBr2 r L (j + 1)),
           (1, rawAddr yk r L j, rawRegD2 r L j, 0),
           (2, rawRegBr2 r L j, rawRegD2 r L j, rawRegBr2 r L (j + 1)),
           (0, rawRegD2 r L j, 0, 0),
           (1, rawRegBr2 r L j, rawRegD2 r L j, 0)]) =
          (rippleSubGo (mkSub_SY_D2 X Y Out hio) m hm).map gateToRaw := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ih (Nat.le_of_lt hm), rippleSubGo, List.map_append]
        congr 1
        simp [rippleSubStep, mkSub_SY_D2, gateToRaw, hY m (by omega),
          regS_w, regD2_w, regBr2_w, rawRegS, rawRegD2, rawRegBr2, rawDgateMidW, dgateMidW, rawMin_eq]
    exact go (L + 1) le_rfl
  rw [hInit, hAdd, hSub1, hSub2]

lemma rawSubModM_eq (rng : List ℕ) (M r L xk yk ok : ℕ) (hrng : L + 1 ≤ rng.length)
    (htake : ∀ k ≤ rng.length, rng.take k = List.range k)
    (X Y Out : ℕ → Fin (dgatePrepW r L)) (hio : ValidModIO r L X Y Out)
    (hX : ∀ j ≤ L + 1, (X j).val = rawAddr xk r L j)
    (hY : ∀ j ≤ L + 1, (Y j).val = rawAddr yk r L j)
    (hOut : ∀ j < L, (Out j).val = rawAddr ok r L j) :
    rawSubModM rng M r L xk yk ok = (subModM M X Y Out hio).map gateToRaw := by
  unfold rawSubModM subModM
  simp only [List.map_append, List.map_reverse]
  have hPre := rawSMPre_eq rng M r L xk yk hrng htake X Y Out hio hX hY
  have hCopy : rawSMCopy rng r L ok = (subModMCopy X Y Out hio).map gateToRaw := by
    unfold rawSMCopy subModMCopy
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [htake L (by omega)]
    have hbr : (regBr1_w r L (L + 1)).val = rawRegBr1 r L (L + 1) := by
      simp [regBr1_w, rawRegBr1, rawDgateMidW, dgateMidW, rawMin_eq]
    have hX1 : ([(0, rawRegBr1 r L (L + 1), 0, 0)] : List RawGate) =
        ([RevGate.x (regBr1_w r L (L + 1))]).map gateToRaw := by
      simp [gateToRaw, hbr]
    rw [hX1, ← hbr]
    rw [← ccxLoop_map_gateToRaw (regBr1_w r L (L + 1)) (regD2_w r L) Out L
      (rawRegD2 r L) (fun j => rawAddr ok r L j)
      (fun j _ => by simp [regD2_w, rawRegD2, rawDgateMidW, dgateMidW, rawMin_eq]) hOut]
    rw [← ccxLoop_map_gateToRaw (regBr1_w r L (L + 1)) (regD1_w r L) Out L
      (rawRegD1 r L) (fun j => rawAddr ok r L j)
      (fun j _ => by simp [regD1_w, rawRegD1, rawDgateMidW, dgateMidW, rawMin_eq]) hOut]
    simp only [List.map_cons, List.map_nil]
  rw [hPre, hCopy]

lemma rawDgatePrepRev_abs_eq (rng : List ℕ) (M r L : ℕ) (hL : 1 ≤ L) (hrng : L + 1 ≤ rng.length)
    (htake : ∀ k ≤ rng.length, rng.take k = List.range k) :
    rawDgatePrepRev rng M r L = (dgatePrepRev r M L hL).map gateToRaw := by
  have hs1 : rawSubModM rng M r L 0 2 3 =
      (subModM M (liftReg L (regγ_w r L) (zA_w r L)) (liftReg L (regα_w r L) (zB_w r L))
        (regβ_w r L) (hIO_γ_α_β r L)).map gateToRaw :=
    rawSubModM_eq rng M r L 0 2 3 hrng htake _ _ _ (hIO_γ_α_β r L)
      (fun j _ => by dsimp [liftReg, rawAddr]; split_ifs <;> simp [regγ_w, zA_w, rawZA, rawDgateMidW, dgateMidW, rawMin_eq])
      (fun j _ => by dsimp [liftReg, rawAddr]; split_ifs <;> simp [regα_w, zB_w, rawRegα, rawZB, rawDgateMidW, dgateMidW, rawMin_eq])
      (fun j _ => by simp [rawAddr, regβ_w, rawRegβ, rawDgateMidW, dgateMidW, rawMin_eq])
  have hs2 : rawSubModM rng M r L 1 2 4 =
      (subModM M (liftReg L (regβ_w r L) (zA_w r L)) (liftReg L (regα_w r L) (zB_w r L))
        (regδ_w r L) (hIO_β_α_δ r L)).map gateToRaw :=
    rawSubModM_eq rng M r L 1 2 4 hrng htake _ _ _ (hIO_β_α_δ r L)
      (fun j _ => by dsimp [liftReg, rawAddr]; split_ifs <;> simp [regβ_w, zA_w, rawRegβ, rawZA, rawDgateMidW, dgateMidW, rawMin_eq])
      (fun j _ => by dsimp [liftReg, rawAddr]; split_ifs <;> simp [regα_w, zB_w, rawRegα, rawZB, rawDgateMidW, dgateMidW, rawMin_eq])
      (fun j _ => by simp [rawAddr, regδ_w, rawRegδ, rawDgateMidW, dgateMidW, rawMin_eq])
  have hflip : ((rng.take L).map fun m => (0, rawRegδ r L m, 0, 0)) = (flipRegGo r L L).map gateToRaw := by
    rw [htake L (by omega)]
    have go : ∀ m, ((List.range m).map fun j => (0, rawRegδ r L j, 0, 0)) = (flipRegGo r L m).map gateToRaw := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ih, flipRegGo, List.map_append]
        simp [gateToRaw, regδ_w, rawRegδ, rawDgateMidW, dgateMidW, rawMin_eq]
    exact go L
  have hcasc : ([(1, rawRegδ r L 0, rawRegAnd r L 0, 0)] ++
        ((rng.take (L - 1)).map fun k => (2, rawRegAnd r L k, rawRegδ r L (k + 1), rawRegAnd r L (k + 1)))) =
      (andCascadeGo r L L le_rfl).map gateToRaw := by
    rw [htake (L - 1) (by omega)]
    have go : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ L),
        ([(1, rawRegδ r L 0, rawRegAnd r L 0, 0)] ++
          ((List.range (m - 1)).map fun k => (2, rawRegAnd r L k, rawRegδ r L (k + 1), rawRegAnd r L (k + 1)))) =
          (andCascadeGo r L m hm2).map gateToRaw := by
      intro m hm1 hm2; induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp [andCascadeGo, gateToRaw, regδ_w, regAnd_w, rawRegδ, rawRegAnd, rawDgateMidW, dgateMidW, rawMin_eq]
        | succ m =>
          have ih' := ih (by omega) (by omega)
          rw [Nat.add_sub_cancel] at ih' ⊢
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, ih',
            andCascadeGo, List.map_append]
          simp [gateToRaw, regAnd_w, regδ_w, rawRegAnd, rawRegδ, rawDgateMidW, dgateMidW, rawMin_eq]
    exact go L hL le_rfl
  have hnz : rawNz rng r L = (isNzRev r L hL).map gateToRaw := by
    unfold rawNz isNzRev
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [hflip, hcasc]
    simp [gateToRaw, regAnd_w, rawRegAnd, rawDgateMidW, dgateMidW, rawMin_eq]
  have hcopy : rawPrepCopy rng r L = (dgatePrepCopy r L hL).map gateToRaw := by
    unfold rawPrepCopy dgatePrepCopy
    rw [htake L (by omega), List.map_append]
    have houtF : (outF_w r L).val = rawOutF r L := by simp [outF_w, rawOutF, rawDgateInW, dgateInW]
    rw [← houtF]
    rw [← ccxLoop_map_gateToRaw (outF_w r L) (regδ_w r L) (outδ_w r L) L
      (rawRegδ r L) (rawOutδ r L)
      (fun j _ => by simp [regδ_w, rawRegδ, rawDgateMidW, dgateMidW, rawMin_eq])
      (fun j _ => by simp [outδ_w, rawOutδ, rawDgateInW, dgateInW, rawMin_eq])]
    congr 1
  unfold rawDgatePrepRev rawPrepFwd dgatePrepRev dgatePrepFwd
  simp only [List.map_append, List.map_reverse]
  rw [hs1, hs2, hnz, hcopy]

attribute [irreducible] rawDgatePrepRev

lemma rawDgatePrepRev_comp {α : Type} [Coding α]
    {rng : α → List ℕ} {M r L : α → ℕ}
    (hrng : Poly rng) (hM : Poly M) (hr : Poly r) (hL : Poly L) :
    Poly (fun x => rawDgatePrepRev (rng x) (M x) (r x) (L x)) := by
  have hp : Poly (fun x => (rng x, M x, r x, L x)) := Poly.pair hrng (Poly.pair hM (Poly.pair hr hL))
  exact Poly.comp rawDgatePrepRev_poly hp

@[fun_prop] lemma rawPrep_poly : Poly rawPrep := by
  have hq2 : Poly (fun xs : List Bool => qRaw xs * qRaw xs) := by fun_prop
  have hL : Poly (fun xs => rawClog2 (qRaw xs * qRaw xs)) := rawClog2_comp hq2
  have hW : Poly (fun xs => rawDgatePrepW (rRaw xs) (rawClog2 (qRaw xs * qRaw xs))) := by
    unfold rawDgatePrepW
    fun_prop
  have hub : Poly rawBigBools := rawBigBools_poly
  have h1 : Poly (fun xs => rawEncNat (rawBigBools xs) (rawDgatePrepW (rRaw xs) (rawClog2 (qRaw xs * qRaw xs)))) :=
    rawEncNat_comp hub hW
  have hM : Poly (fun xs : List Bool => qRaw xs - 1) := by fun_prop
  have h2 : Poly (fun xs => rawEncLayer (rawBigBools xs)
      (rawCompileRev (rawDgatePrepRev (rawRngSq xs) (qRaw xs - 1) (rRaw xs) (rawClog2 (qRaw xs * qRaw xs))))) :=
    rawEncLayer_comp hub (rawCompileRev_comp (rawDgatePrepRev_comp rawRngSq_poly hM poly_rRaw hL))
  unfold rawPrep
  exact Poly.comp Poly.list_append (Poly.pair h1 h2)

lemma parseEncHeader_eq (D : FieldData) (tail : List Bool) :
    let xs := D.encData ++ tail
    pRaw xs = D.p ∧ rRaw xs = D.r ∧ qRaw xs = D.q ∧ rawClog2 (D.q * D.q) = D.labW := by
  intro xs
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  have hp : pRaw xs = D.p := by
    unfold pRaw
    have h : xs = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ tail) := by
      simp [xs, hsuf, List.append_assoc]
    rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ tail) ⟨0, rfl⟩
  have hpe : pEndRaw xs = 2 * D.p.bits.length := by
    unfold pEndRaw
    have h : xs = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ tail) := by
      simp [xs, hsuf, List.append_assoc]
    rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ tail) ⟨0, rfl⟩
  have hr : rRaw xs = D.r := by
    unfold rRaw; rw [hpe]
    have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
    have h : xs = encBin D.p ++ encBin D.r ++ (suf ++ tail) := by
      simp [xs, hsuf, List.append_assoc]
    rw [h, ← hpre]
    exact parseBinFrom_eq (encBin D.p) D.r (suf ++ tail) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩
  have hq : qRaw xs = D.q := by
    have hr_le : D.r ≤ xs.length := (encData_length_ge_r D).trans (by simp [xs])
    unfold qRaw; rw [hr, hp, filter_range_lt_eq hr_le]
    have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
      apply List.ext_getElem <;> simp
    rw [hrep, prodList_replicate]; rfl
  have hL : rawClog2 (D.q * D.q) = D.labW := by rw [rawClog2_eq, ← sq]; rfl
  exact ⟨hp, hr, hq, hL⟩

lemma rawPrep_eq (D : FieldData) (k : ℕ) :
    rawPrep (D.encData ++ encNat k) =
      encNat (dgatePrepW D.r D.labW) ++
        encLayer (compileRev (dgatePrepRev D.r (D.q - 1) D.labW (by have := two_le_labW D; omega))) := by
  set xs := D.encData ++ encNat k
  obtain ⟨hp_eq, hr_eq, hq_eq, hL⟩ := parseEncHeader_eq D (encNat k)
  have hb := encData_bounds D k
  have hL1 : 1 ≤ D.labW := by have := two_le_labW D; omega
  have hrng_eq : (rawRngSq xs).length = (xs.length + 2) ^ 2 := by
    unfold rawRngSq rawAdd2
    have hfl : ∀ (l₁ l₂ : List Bool), (l₁.flatMap fun _ => l₂).length = l₁.length * l₂.length := by
      intro l₁ l₂; induction l₁ with | nil => simp | cons _ l₁ ih => simp [ih]; ring
    rw [List.length_range, hfl, List.length_append, List.length_cons, List.length_cons, List.length_nil]
    ring
  have htake : ∀ m ≤ (rawRngSq xs).length, (rawRngSq xs).take m = List.range m := fun m hm =>
    rawRngSq_take (hm.trans_eq hrng_eq)
  have hrev_eq : rawDgatePrepRev (rawRngSq xs) (D.q - 1) D.r D.labW =
      (dgatePrepRev D.r (D.q - 1) D.labW hL1).map gateToRaw :=
    rawDgatePrepRev_abs_eq (rawRngSq xs) (D.q - 1) D.r D.labW hL1
      (by rw [hrng_eq]; simpa [xs] using hb.2.1) htake
  set cs := compileRev (dgatePrepRev D.r (D.q - 1) D.labW hL1)
  have hrev_len : cs.length ≤ 24 * (176 * D.labW + 172) :=
    (compileRev_length_le _).trans (Nat.mul_le_mul_left 24 (dgatePrepRev_length _ _ _ _))
  obtain ⟨hub_len, hub_true⟩ := rawBigBools_length xs
  have hpow3 : 1 ≤ (xs.length + 2) ^ 3 := one_le_pow₀ (by omega)
  have h4_le : 4 ≤ (rawBigBools xs).length := by rw [hub_len]; omega
  have hW_le : dgatePrepW D.r D.labW ≤ (rawBigBools xs).length :=
    hb.2.2.1.trans_eq hub_len.symm
  have hL_le : cs.length ≤ (rawBigBools xs).length :=
    hrev_len.trans (hb.2.2.2.trans_eq hub_len.symm)
  have hW_eq : rawDgatePrepW D.r D.labW = dgatePrepW D.r D.labW := rfl
  unfold rawPrep
  rw [hr_eq, hq_eq, hL, hW_eq, rawEncNat_eq (rawBigBools xs) hub_true hW_le,
    hrev_eq, rawCompileRev_eq]
  exact congrArg (encNat (dgatePrepW D.r D.labW) ++ ·)
    (rawEncLayer_eq (rawBigBools xs) hub_true h4_le hW_le cs hL_le)

-- Sign stage circuit and PolyTime builder
def dgateSignW (r L : ℕ) : ℕ := dgateMidRawW r L + 2

def signFwd (r L : ℕ) (hr : 1 ≤ r) (hL : 2 ≤ L) : List (RevGate (dgateSignW r L)) :=
  let n := dgateSignW r L
  have h3L : 3 * L ≤ 1 * L + (r + 1) * L := by
    have := Nat.mul_le_mul_right L (by omega : 2 ≤ r + 1); omega
  have hM : 1 * L + (r + 1) * L < dgateMidRawW r L := by
    have : 1 ≤ (r + 1) * L := by nlinarith
    dsimp [dgateMidRawW]; omega
  have hMid : dgateMidRawW r L + 2 = n := rfl
  let w0 : Fin n := ⟨0, by omega⟩
  let w2L : Fin n := ⟨2 * L, by omega⟩
  let wIn : Fin n := ⟨1 * L + (r + 1) * L, by omega⟩
  let wXor : Fin n := ⟨dgateMidRawW r L, by omega⟩
  let wCtrl : Fin n := ⟨dgateMidRawW r L + 1, by omega⟩
  [ .cnot w0 wXor (by intro heq; simp only [w0, wXor, Fin.ext_iff] at heq; omega),
    .cnot w2L wXor (by intro heq; simp only [w2L, wXor, Fin.ext_iff] at heq; omega),
    .ccx wIn wXor wCtrl
      (by intro heq; simp only [wIn, wXor, Fin.ext_iff] at heq; omega)
      (by intro heq; simp only [wIn, wCtrl, Fin.ext_iff] at heq; omega)
      (by intro heq; simp only [wXor, wCtrl, Fin.ext_iff] at heq; omega) ]

def signCirc (r L : ℕ) (hr : 1 ≤ r) (hL : 2 ≤ L) : List (Instr (dgateSignW r L)) :=
  let wCtrl : Fin (dgateSignW r L) := ⟨dgateMidRawW r L + 1, by dsimp [dgateSignW]; omega⟩
  let sGate : List (Instr (dgateSignW r L)) := [.s wCtrl, .s wCtrl]
  compileRev (signFwd r L hr hL) ++ sGate ++ compileRev (signFwd r L hr hL).reverse

def rawSignFwdPair (p : ℕ × ℕ) : List RawGate :=
  let wIn := 1 * p.2 + (p.1 + 1) * p.2
  let wXor := wIn + (p.1 + 1) * p.2
  let wCtrl := wXor + 1
  [(1, 0, wXor, 0), (1, 2 * p.2, wXor, 0), (2, wIn, wXor, wCtrl)]

@[fun_prop] lemma rawSignFwdPair_poly : Poly rawSignFwdPair := by
  unfold rawSignFwdPair; fun_prop

def rawSignCircPair (p : ℕ × ℕ) : List RawInstr :=
  let wXor := 1 * p.2 + (p.1 + 1) * p.2 + (p.1 + 1) * p.2
  let wCtrl := wXor + 1
  let fwd := rawSignFwdPair p
  rawCompileRev fwd ++ [(1, wCtrl, 0), (1, wCtrl, 0)] ++ rawCompileRev fwd.reverse

@[fun_prop] lemma rawSignCircPair_poly : Poly rawSignCircPair := by
  have hf : Poly rawSignFwdPair := rawSignFwdPair_poly
  have h1 := rawCompileRev_comp hf
  have h2 : Poly (fun p : ℕ × ℕ =>
      [(1, 1 * p.2 + (p.1 + 1) * p.2 + (p.1 + 1) * p.2 + 1, 0),
       (1, 1 * p.2 + (p.1 + 1) * p.2 + (p.1 + 1) * p.2 + 1, 0)]) := by fun_prop
  have h3 := rawCompileRev_comp (poly_listReverse_comp hf)
  unfold rawSignCircPair
  exact Poly.comp Poly.list_append (Poly.pair (Poly.comp Poly.list_append (Poly.pair h1 h2)) h3)

def rawSign (xs : List Bool) : List Bool :=
  let r := rRaw xs
  let L := rawClog2 (qRaw xs * qRaw xs)
  let ub := rawBigBools xs
  let w := 1 * L + (r + 1) * L + (r + 1) * L + 2
  if Nat.bodd (pRaw xs) then
    rawEncNat ub w ++ rawEncLayer ub (rawSignCircPair (r, L))
  else
    rawEncNat ub w ++ rawEncLayer ub []

@[fun_prop] lemma rawSign_poly : Poly rawSign := by
  have hL : Poly (fun xs => rawClog2 (qRaw xs * qRaw xs)) :=
    rawClog2_comp (by fun_prop)
  have hr : Poly rRaw := poly_rRaw
  have hw : Poly (fun xs => 1 * rawClog2 (qRaw xs * qRaw xs) +
      (rRaw xs + 1) * rawClog2 (qRaw xs * qRaw xs) +
      (rRaw xs + 1) * rawClog2 (qRaw xs * qRaw xs) + 2) := by
    rcases hr with ⟨Pr⟩; rcases hL with ⟨PL⟩
    have hp : Poly (fun p : ℕ × ℕ => 1 * p.2 + (p.1 + 1) * p.2 + (p.1 + 1) * p.2 + 2) := by fun_prop
    rcases hp with ⟨Pp⟩
    exact ⟨((Pr.fanout PL).comp Pp).congr _ (fun _ => rfl)⟩
  have hNat := rawEncNat_comp rawBigBools_poly hw
  have hCirc : Poly (fun xs => rawSignCircPair (rRaw xs, rawClog2 (qRaw xs * qRaw xs))) := by
    rcases hr with ⟨Pr⟩; rcases hL with ⟨PL⟩; rcases rawSignCircPair_poly with ⟨Pc⟩
    exact ⟨((Pr.fanout PL).comp Pc).congr _ (fun _ => rfl)⟩
  have hLayT := rawEncLayer_comp rawBigBools_poly hCirc
  have hLayF := rawEncLayer_comp rawBigBools_poly (Automatic.Poly.const ([] : List RawInstr))
  have hCond : Poly (fun xs : List Bool => Nat.bodd (pRaw xs)) := poly_natBodd_comp poly_pRaw
  unfold rawSign
  exact Poly.ite hCond (Poly.comp Poly.list_append (Poly.pair hNat hLayT))
    (Poly.comp Poly.list_append (Poly.pair hNat hLayF))

lemma signCirc_eq_raw (r L : ℕ) (hr : 1 ≤ r) (hL : 2 ≤ L) :
    rawSignCircPair (r, L) = (signCirc r L hr hL).map instrToRaw := by
  have hf1 : rawSignFwdPair (r, L) = (signFwd r L hr hL).map gateToRaw := by
    simp [rawSignFwdPair, signFwd, gateToRaw, dgateMidRawW]
  unfold rawSignCircPair
  dsimp only
  rw [hf1, ← List.map_reverse, rawCompileRev_eq, rawCompileRev_eq]
  unfold signCirc
  simp [List.map_append, instrToRaw, dgateMidRawW]

lemma rawSign_eq (D : FieldData) (k : ℕ) :
    rawSign (D.encData ++ encNat k) =
      encNat (dgateSignW D.r D.labW) ++
        encLayer (if D.q % 2 = 1 then signCirc D.r D.labW D.hr (two_le_labW D) else []) := by
  set xs := D.encData ++ encNat k
  obtain ⟨hp_eq, hr_eq, hq_eq, hL⟩ := parseEncHeader_eq D (encNat k)
  have hb := encData_bounds D k
  obtain ⟨hub_len, hub_true⟩ := rawBigBools_length xs
  have hpow3 : 1 ≤ (xs.length + 2) ^ 3 := one_le_pow₀ (by omega)
  have h4_le : 4 ≤ (rawBigBools xs).length := by rw [hub_len]; omega
  have hsign_le_prep : dgateSignW D.r D.labW ≤ dgatePrepW D.r D.labW := by
    have hL2 : 2 ≤ D.labW := two_le_labW D
    have h : dgateSignW D.r D.labW = (2 * D.r + 3) * D.labW + 2 := by
      simp [dgateSignW, dgateMidRawW]; ring
    rw [h]; unfold dgatePrepW
    have : 2 * D.r * D.labW + 3 * D.labW + 2 ≤ 2 * D.r * D.labW + 15 * D.labW + 14 := by omega
    nlinarith
  have hsign_le_ub : dgateSignW D.r D.labW ≤ (rawBigBools xs).length :=
    hsign_le_prep.trans (hb.2.2.1.trans_eq hub_len.symm)
  have hbodd : Nat.bodd D.p = decide (D.q % 2 = 1) := by
    change Nat.bodd D.p = decide ((D.p ^ D.r) % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one D.p with hp | hp
    · have : (D.p ^ D.r) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow (Nat.dvd_of_mod_eq_zero hp) D.hr.ne')
      rw [this, decide_eq_false (by omega)]
      have heq : D.p = 2 * (D.p / 2) := by omega
      rw [heq]; simp
    · have hodd_pow : (D.p ^ D.r) % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hp).pow)
      rw [hodd_pow, decide_eq_true rfl]
      have heq : D.p = 2 * (D.p / 2) + 1 := by omega
      rw [heq]; simp
  have hW_eq : 1 * D.labW + (D.r + 1) * D.labW + (D.r + 1) * D.labW + 2 = dgateSignW D.r D.labW := by
    simp [dgateSignW, dgateMidRawW]
  unfold rawSign
  dsimp only
  rw [hp_eq, hr_eq, hq_eq, hL, hbodd, hW_eq, rawEncNat_eq (rawBigBools xs) hub_true hsign_le_ub]
  by_cases hq : D.q % 2 = 1
  · rw [decide_eq_true hq, if_pos hq, if_pos rfl]
    refine congrArg (encNat (dgateSignW D.r D.labW) ++ ·) ?_
    have hcirc_len : (signCirc D.r D.labW D.hr (two_le_labW D)).length ≤ (rawBigBools xs).length := by
      have hlen1 : (signCirc D.r D.labW D.hr (two_le_labW D)).length ≤ 146 := by
        simp only [signCirc, List.length_append, List.length_cons, List.length_nil]
        have hf1 := compileRev_length_le (signFwd D.r D.labW D.hr (two_le_labW D))
        have hf2 := compileRev_length_le (signFwd D.r D.labW D.hr (two_le_labW D)).reverse
        have hsl : (signFwd D.r D.labW D.hr (two_le_labW D)).length = 3 := by simp [signFwd]
        simp [hsl] at hf1 hf2; omega
      omega
    rw [signCirc_eq_raw D.r D.labW D.hr (two_le_labW D)]
    exact rawEncLayer_eq (rawBigBools xs) hub_true h4_le hsign_le_ub _ hcirc_len
  · rw [decide_eq_false hq, if_neg hq, if_neg Bool.false_ne_true]
    refine congrArg (encNat (dgateSignW D.r D.labW) ++ ·) ?_
    have hnil : ([] : List RawInstr) = ([] : List (Instr (dgateSignW D.r D.labW))).map instrToRaw := rfl
    rw [hnil, rawEncLayer_eq (rawBigBools xs) hub_true h4_le hsign_le_ub _ (Nat.zero_le _)]

def rawGammaInW (xs : List Bool) : List Bool :=
  rawEncNat (rawBigBools xs) (1 * rawClog2 (qRaw xs * qRaw xs) + (rRaw xs + 1) * rawClog2 (qRaw xs * qRaw xs))

@[fun_prop] lemma rawGammaInW_poly : Poly rawGammaInW := by
  unfold rawGammaInW
  exact rawEncNat_comp rawBigBools_poly (by fun_prop)

lemma rawGammaInW_eq (D : FieldData) :
    rawGammaInW D.encData = encNat (1 * D.labW + (D.r + 1) * D.labW) := by
  obtain ⟨_, hr_eq, hq_eq, hL⟩ := parseEncHeader_eq D []
  simp only [List.append_nil] at hr_eq hq_eq
  have hb := encData_bounds_aux D D.encData le_rfl
  obtain ⟨hub_len, hub_true⟩ := rawBigBools_length D.encData
  have h_le : 1 * D.labW + (D.r + 1) * D.labW ≤ (rawBigBools D.encData).length := by
    have : 1 * D.labW + (D.r + 1) * D.labW ≤ dgatePrepW D.r D.labW := by
      rw [← show dgateInW D.r D.labW = 1 * D.labW + (D.r + 1) * D.labW by simp [dgateInW]; ring]
      have := dgateInW_add_L_le_dgateMidW D.r D.labW
      rw [dgatePrepW_eq]; omega
    exact hub_len ▸ this.trans hb.2.2.1
  unfold rawGammaInW
  rw [hr_eq, hq_eq, hL, rawEncNat_eq (rawBigBools D.encData) hub_true h_le]

end PolyTimeSection

lemma prepAnc_isSome_eq (D : FieldData) (γ : D.Lab) (c : Option D.Lab) :
    (c.isSome && decide ((D.q - 1 + (D.q - 1 + γ.val -
        (match c with | none => 0 | some α => α.val)) % (D.q - 1) -
        (match c with | none => 0 | some α => α.val)) % (D.q - 1) ≠ 0)) =
      (prepAnc D (γ, c)).isSome := by
  have hδ_eq : ∀ α : D.Lab,
      (D.q - 1 + (D.q - 1 + γ.val - α.val) % (D.q - 1) - α.val) % (D.q - 1) = (γ - α - α).val := by
    intro α
    rw [← zmod_val_sub_eq (D.q - 1) γ α, ← zmod_val_sub_eq (D.q - 1) (γ - α) α]
  cases c with
  | none => simp [prepAnc]
  | some α =>
    simp only [Option.isSome_some, Bool.true_and, prepAnc, hδ_eq α]
    by_cases hα : α = γ - α
    · rw [if_pos hα, Option.isSome_none]
      have hz : (γ - α - α).val = 0 := by rw [sub_eq_zero.mpr hα.symm, ZMod.val_zero]
      simp [hz]
    · rw [if_neg hα, Option.isSome_some, decide_eq_true]
      intro h0; apply hα
      have h0' : γ - α - α = 0 := by
        rw [← ZMod.natCast_zmod_val (γ - α - α), h0, Nat.cast_zero]
      exact (sub_eq_zero.mp h0').symm

lemma stage1_prep_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.gammaInCode) (fun D => dgateMidCode D) (fun _ => 1) := by
  refine ⟨fun D _ => dgatePrepW D.r D.labW,
    fun D _ => compileRev (dgatePrepRev D.r (D.q - 1) D.labW (by have := two_le_labW D; omega)),
    PolyTimeSection.rawPrep, 15000,
    PolyTimeSection.polyTimeComputable_of_automatic_poly _ PolyTimeSection.rawPrep_poly,
    fun D _ k => PolyTimeSection.rawPrep_eq D k, ?_, ?_⟩
  · intro D _ k
    have h1 := compileRev_length_le (dgatePrepRev D.r (D.q - 1) D.labW (by have := two_le_labW D; omega))
    have h2 := dgatePrepRev_length D.r (D.q - 1) D.labW (by have := two_le_labW D; omega)
    have hlab : D.labW ≤ 2 * (Nat.log 2 D.q + 1) := by
      unfold FieldData.labW
      rw [Nat.clog_le_iff_le_pow (by decide)]
      have hq : D.q ≤ 2 ^ (Nat.log 2 D.q + 1) := (Nat.lt_pow_succ_log_self (by decide) D.q).le
      calc D.q ^ 2 ≤ (2 ^ (Nat.log 2 D.q + 1)) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = 2 ^ (2 * (Nat.log 2 D.q + 1)) := by rw [← pow_mul]; ring_nf
    have h3 : 24 * (176 * D.labW + 172) ≤ 15000 * (Nat.log 2 D.q + k + 2) := by omega
    have hpow : Nat.log 2 D.q + k + 2 ≤ (Nat.log 2 D.q + k + 2) ^ 15000 :=
      Nat.le_self_pow (by decide) _
    exact h1.trans ((Nat.mul_le_mul_left 24 h2).trans (h3.trans (Nat.mul_le_mul_left 15000 hpow)))
  · intro D _ k
    have hL2 : 2 ≤ D.labW := two_le_labW D
    have hL1 : 1 ≤ D.labW := by omega
    have hin_le : 1 * D.labW + (D.r + 1) * D.labW ≤ dgatePrepW D.r D.labW := by
      have : dgateInW D.r D.labW = 1 * D.labW + (D.r + 1) * D.labW := by simp [dgateInW]; ring
      have := dgateInW_add_L_le_dgateMidW D.r D.labW
      rw [dgatePrepW_eq]; omega
    have hmid_le : dgateMidRawW D.r D.labW ≤ dgatePrepW D.r D.labW := by
      rw [dgateMidRawW_eq, dgatePrepW_eq]; omega
    refine ⟨hin_le, hmid_le, ?_⟩
    dsimp only
    rw [circUnitary_compileRev, ← permMat_id]
    refine implements_of_permMat
      (evalRevList (dgatePrepRev D.r (D.q - 1) D.labW (by have := two_le_labW D; omega)))
      (fun x => padTo (dgatePrepW D.r D.labW) (D.gammaInCode x))
      (fun y => padTo (dgatePrepW D.r D.labW) (dgateMidCode D y))
      id ?_ ((1 / 2 : ℝ) ^ k) (by positivity)
    rintro ⟨γ, c⟩
    set q0 := padTo (dgatePrepW D.r D.labW) (D.gammaInCode (γ, c))
    have hspec := dgatePrepRev_spec D.r (D.q - 1) D.labW D.hr hL1 (q_sub_one_pos D)
      (q_sub_one_lt_two_pow_labW D) γ.val (match c with | none => 0 | some α => α.val)
      (ZMod.val_lt γ) (by cases c with | none => exact q_sub_one_pos D | some α => exact ZMod.val_lt α)
      c.isSome (by intro hc; cases c <;> simp_all) q0
      (fun j hj => by
        have hlt : j < 1 * D.labW + (D.r + 1) * D.labW := by
          have := Nat.mul_le_mul_right D.labW (by omega : 1 ≤ D.r + 1); nlinarith
        simp only [q0, padTo, regγ_w, min_eq_left hj.le, dif_pos hlt]
        rw [gammaInCode_bit_lt]; simp [hj])
      (by
        have hlt : D.labW < 1 * D.labW + (D.r + 1) * D.labW := by
          have := Nat.mul_le_mul_right D.labW (by omega : 1 ≤ D.r + 1); nlinarith
        simp only [q0, padTo, wireF_w, dif_pos hlt]
        rw [gammaInCode_bit_lt]
        simp [show ¬ (D.labW < D.labW) by omega, show D.labW < 2 * D.labW by omega])
      (fun j hj => by
        have hlt : 2 * D.labW + j < 1 * D.labW + (D.r + 1) * D.labW := by
          have := two_L_le_mul_succ D.r D.labW D.hr; omega
        simp only [q0, padTo, regα_w, min_eq_left hj.le, dif_pos hlt]
        rw [gammaInCode_bit_lt]
        simp only [show ¬ (2 * D.labW + j < D.labW) by omega, ↓reduceIte,
          show ¬ (2 * D.labW + j < 2 * D.labW) by omega,
          show 2 * D.labW + j < 3 * D.labW by omega, Nat.add_sub_cancel_left]
        cases c <;> simp)
      (fun z hz => by
        have hin_eq : dgateInW D.r D.labW = 1 * D.labW + (D.r + 1) * D.labW := by simp [dgateInW]; ring
        simp only [q0, padTo, dif_neg (by omega : ¬ z.val < 1 * D.labW + (D.r + 1) * D.labW)])
    have hδ_eq : ∀ α : D.Lab,
        (D.q - 1 + (D.q - 1 + γ.val - α.val) % (D.q - 1) - α.val) % (D.q - 1) = (γ - α - α).val := by
      intro α
      rw [← zmod_val_sub_eq (D.q - 1) γ α, ← zmod_val_sub_eq (D.q - 1) (γ - α) α]
    have hf'_eq := prepAnc_isSome_eq D γ c
    funext ⟨i, hi⟩
    by_cases hiMid : i < dgateMidRawW D.r D.labW
    · simp only [padTo, dif_pos hiMid]
      rw [dgateMidCode_bit_lt]
      by_cases hiIn : i < 1 * D.labW + (D.r + 1) * D.labW
      · rw [dif_pos hiIn]
        have hneF : (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outF_w D.r D.labW := by
          intro heq; simp only [outF_w, Fin.ext_iff, dgateInW] at heq
          have : 1 * D.labW + (D.r + 1) * D.labW = (D.r + 2) * D.labW := by ring
          omega
        have hneδ : ∀ j < D.labW, (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outδ_w D.r D.labW j := by
          intro j _ heq; simp only [outδ_w, Fin.ext_iff, dgateInW] at heq
          have : 1 * D.labW + (D.r + 1) * D.labW = (D.r + 2) * D.labW := by ring
          omega
        rw [hspec.1 ⟨i, hi⟩ hneF hneδ]
        dsimp only [q0, padTo]; rw [dif_pos hiIn]; rfl
      · rw [dif_neg hiIn, tagCode_xEmb_bit_lt]
        set k' := i - (1 * D.labW + (D.r + 1) * D.labW)
        have hin_eq : dgateInW D.r D.labW = 1 * D.labW + (D.r + 1) * D.labW := by simp [dgateInW]; ring
        by_cases hk1 : k' < D.labW
        · rw [if_pos hk1]
          by_cases hk0 : k' = 0
          · rw [if_pos hk0]
            have heqF : (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) = outF_w D.r D.labW := by
              ext; simp [outF_w, hin_eq]; omega
            rw [heqF, hspec.2.1, hf'_eq]; rfl
          · rw [if_neg hk0]
            have hneF : (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outF_w D.r D.labW := by
              intro heq; simp only [outF_w, Fin.ext_iff, hin_eq] at heq; omega
            have hneδ : ∀ j < D.labW, (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outδ_w D.r D.labW j := by
              intro j _ heq; simp only [outδ_w, Fin.ext_iff, hin_eq] at heq; omega
            rw [hspec.1 ⟨i, hi⟩ hneF hneδ]
            dsimp only [q0, padTo]; rw [dif_neg hiIn]
        · rw [if_neg hk1]
          by_cases hk2 : k' < 2 * D.labW
          · rw [if_pos hk2]
            have heqδ : (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) = outδ_w D.r D.labW (k' - D.labW) := by
              ext; simp [outδ_w, hin_eq, min_eq_left (by omega : k' - D.labW ≤ D.labW)]; omega
            rw [heqδ, hspec.2.2 (k' - D.labW) (by omega), hf'_eq]
            cases hc : c with
            | none => simp [prepAnc]
            | some α =>
              by_cases hα : α = γ - α
              · simp only [id_eq, prepAnc, hδ_eq α, if_pos hα, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte]
              · simp only [id_eq, prepAnc, hδ_eq α, if_neg hα, Option.isSome_some, ↓reduceIte]
          · rw [if_neg hk2]
            have hneF : (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outF_w D.r D.labW := by
              intro heq; simp only [outF_w, Fin.ext_iff, hin_eq] at heq; omega
            have hneδ : ∀ j < D.labW, (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outδ_w D.r D.labW j := by
              intro j hj heq; simp only [outδ_w, Fin.ext_iff, hin_eq] at heq
              rw [min_eq_left hj.le] at heq; omega
            rw [hspec.1 ⟨i, hi⟩ hneF hneδ]
            dsimp only [q0, padTo]; rw [dif_neg hiIn]
    · simp only [padTo, dif_neg hiMid]
      have hiIn : ¬ i < 1 * D.labW + (D.r + 1) * D.labW := by
        simp only [dgateMidRawW] at hiMid; omega
      have hin_eq : dgateInW D.r D.labW = 1 * D.labW + (D.r + 1) * D.labW := by simp [dgateInW]; ring
      have hneF : (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outF_w D.r D.labW := by
        intro heq; simp only [outF_w, Fin.ext_iff, hin_eq] at heq
        simp only [dgateMidRawW] at hiMid
        have : D.labW ≤ (D.r + 1) * D.labW := by simpa using Nat.mul_le_mul_right D.labW (by omega : 1 ≤ D.r + 1)
        omega
      have hneδ : ∀ j < D.labW, (⟨i, hi⟩ : Fin (dgatePrepW D.r D.labW)) ≠ outδ_w D.r D.labW j := by
        intro j hj heq; simp only [outδ_w, Fin.ext_iff, hin_eq] at heq
        simp only [dgateMidRawW] at hiMid
        have : 2 * D.labW ≤ (D.r + 1) * D.labW := two_L_le_mul_succ D.r D.labW D.hr
        rw [min_eq_left hj.le] at heq; omega
      rw [hspec.1 ⟨i, hi⟩ hneF hneδ]
      dsimp only [q0, padTo]; rw [dif_neg hiIn]

def diagSign (D : FieldData) : Matrix (D.Lab × Option D.Lab) (D.Lab × Option D.Lab) ℂ :=
  Matrix.diagonal fun p =>
    match p.2 with
    | none => 1
    | some α => if α = p.1 - α then 1 else D.chi (p.1 - α) (-1)

lemma stage2_sign_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => dgateMidCode D) (fun D => dgateMidCode D) diagSign := by
  refine ⟨fun D _ => PolyTimeSection.dgateSignW D.r D.labW,
    fun D _ => if D.q % 2 = 1 then PolyTimeSection.signCirc D.r D.labW D.hr (two_le_labW D) else [],
    PolyTimeSection.rawSign, 200,
    PolyTimeSection.polyTimeComputable_of_automatic_poly _ PolyTimeSection.rawSign_poly,
    fun D _ k => PolyTimeSection.rawSign_eq D k, ?_, ?_⟩
  · intro D _ k
    dsimp only
    split_ifs with hq
    · have hlen1 : (PolyTimeSection.signCirc D.r D.labW D.hr (two_le_labW D)).length ≤ 146 := by
        simp only [PolyTimeSection.signCirc, List.length_append, List.length_cons, List.length_nil]
        have hf1 := compileRev_length_le (PolyTimeSection.signFwd D.r D.labW D.hr (two_le_labW D))
        have hf2 := compileRev_length_le (PolyTimeSection.signFwd D.r D.labW D.hr (two_le_labW D)).reverse
        have hsl : (PolyTimeSection.signFwd D.r D.labW D.hr (two_le_labW D)).length = 3 := rfl
        simp [hsl] at hf1 hf2; omega
      have hp : 1 ≤ Nat.log 2 D.q + k + 2 := by omega
      have hpow : Nat.log 2 D.q + k + 2 ≤ (Nat.log 2 D.q + k + 2) ^ 200 :=
        Nat.le_self_pow (by decide) _
      exact hlen1.trans ((by omega : 146 ≤ 200 * (Nat.log 2 D.q + k + 2)).trans
        (Nat.mul_le_mul_left 200 hpow))
    · simp
  · intro D _ k
    have hmid_le : dgateMidRawW D.r D.labW ≤ PolyTimeSection.dgateSignW D.r D.labW := by
      unfold PolyTimeSection.dgateSignW; omega
    refine ⟨hmid_le, hmid_le, ?_⟩
    apply implements_of_act_ket_diagonal _ _ _ _ _ _ (by positivity)
    rintro ⟨γ, c⟩
    dsimp only
    set q0 := padTo (PolyTimeSection.dgateSignW D.r D.labW) (dgateMidCode D (γ, c))
    by_cases hq : D.q % 2 = 1
    · rw [if_pos hq]
      have hL2 : 2 ≤ D.labW := two_le_labW D
      have h3L : 3 * D.labW ≤ 1 * D.labW + (D.r + 1) * D.labW := by
        have := two_L_le_mul_succ D.r D.labW D.hr; omega
      have hM : 1 * D.labW + (D.r + 1) * D.labW < dgateMidRawW D.r D.labW := by
        unfold dgateMidRawW; have : 1 ≤ (D.r + 1) * D.labW := by nlinarith
        omega
      let n := PolyTimeSection.dgateSignW D.r D.labW
      let w0 : Fin n := ⟨0, by unfold n PolyTimeSection.dgateSignW; omega⟩
      let w2L : Fin n := ⟨2 * D.labW, by unfold n PolyTimeSection.dgateSignW; omega⟩
      let wIn : Fin n := ⟨1 * D.labW + (D.r + 1) * D.labW, by unfold n PolyTimeSection.dgateSignW; omega⟩
      let wXor : Fin n := ⟨dgateMidRawW D.r D.labW, by unfold n PolyTimeSection.dgateSignW; omega⟩
      let wCtrl : Fin n := ⟨dgateMidRawW D.r D.labW + 1, by unfold n PolyTimeSection.dgateSignW; omega⟩
      let fwd := PolyTimeSection.signFwd D.r D.labW D.hr hL2
      let q1 := evalRevList fwd q0
      have hq0_xor : q0 wXor = false := by
        simp [q0, wXor, padTo, show ¬ dgateMidRawW D.r D.labW < dgateMidRawW D.r D.labW by omega]
      have hq0_ctrl : q0 wCtrl = false := by
        simp [q0, wCtrl, padTo, show ¬ dgateMidRawW D.r D.labW + 1 < dgateMidRawW D.r D.labW by omega]
      have hq0_w0 : q0 w0 = γ.val.testBit 0 := by
        have hltMid : 0 < dgateMidRawW D.r D.labW := by omega
        have hltIn : 0 < 1 * D.labW + (D.r + 1) * D.labW := by omega
        simp only [q0, w0, padTo, dif_pos hltMid]
        rw [dgateMidCode_bit_lt, dif_pos hltIn, gammaInCode_bit_lt, if_pos (by omega)]
      have hq0_w2L : q0 w2L = match c with | none => false | some α => α.val.testBit 0 := by
        have hltMid : 2 * D.labW < dgateMidRawW D.r D.labW := by omega
        have hltIn : 2 * D.labW < 1 * D.labW + (D.r + 1) * D.labW := by omega
        simp only [q0, w2L, padTo, dif_pos hltMid]
        rw [dgateMidCode_bit_lt, dif_pos hltIn, gammaInCode_bit_lt,
          if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.sub_self]
      have hq0_wIn : q0 wIn = (prepAnc D (γ, c)).isSome := by
        have hltMid : 1 * D.labW + (D.r + 1) * D.labW < dgateMidRawW D.r D.labW := hM
        have hnIn : ¬ (1 * D.labW + (D.r + 1) * D.labW < 1 * D.labW + (D.r + 1) * D.labW) := by omega
        simp only [q0, wIn, padTo, dif_pos hltMid]
        rw [dgateMidCode_bit_lt, dif_neg hnIn, tagCode_xEmb_bit_lt]
        simp [Nat.sub_self, show 0 < D.labW by omega]
      have hq1_ctrl : q1 wCtrl = (q0 wIn && xor (q0 w0) (q0 w2L)) := by
        have hne1 : wCtrl ≠ wXor := by intro h; simp [wCtrl, wXor, Fin.ext_iff] at h
        have hne2 : w2L ≠ wCtrl := by intro h; simp [w2L, wCtrl, Fin.ext_iff] at h; omega
        have hne3 : w0 ≠ wXor := by intro h; simp [w0, wXor, Fin.ext_iff] at h; omega
        have hne4 : wIn ≠ wXor := by intro h; simp [wIn, wXor, Fin.ext_iff] at h; omega
        have hne5 : w2L ≠ wXor := by intro h; simp [w2L, wXor, Fin.ext_iff] at h; omega
        have hne4' : (⟨D.labW + (D.r + 1) * D.labW, by unfold n PolyTimeSection.dgateSignW; omega⟩ : Fin n) ≠ wXor := by
          intro h; simp [wXor, Fin.ext_iff] at h; omega
        simp only [q1, fwd, PolyTimeSection.signFwd, evalRevList_cons, evalRevList_nil,
          evalRev_cnot, evalRev_ccx]
        dsimp only [wCtrl, wXor, w0, w2L, wIn] at hne1 hne2 hne3 hne4 hne5 hne4' hq0_xor hq0_ctrl ⊢
        simp [Function.update_self, hne1, hne2, hne3, hne4, hne5, hne4',
          hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, hne4'.symm, hq0_xor, hq0_ctrl]
      have hdiag : (if q1 wCtrl then (-1 : ℂ) else 1) = diagSign D (γ, c) (γ, c) := by
        rw [hq1_ctrl, hq0_wIn, hq0_w0, hq0_w2L]
        cases hc : c with
        | none => simp [diagSign, prepAnc]
        | some α =>
          simp only [diagSign, Matrix.diagonal_apply_eq, prepAnc]
          by_cases hα : α = γ - α
          · simp only [if_pos hα, Option.isSome_none, Bool.false_eq_true, Bool.false_and,
              ↓reduceIte]
          · simp only [if_neg hα, Option.isSome_some, Bool.true_and,
              ← gamma_sub_alpha_bit0 D hq γ α]
            rw [chi_neg_one_odd D hq]
      let sGate : List (Instr n) := [.s wCtrl, .s wCtrl]
      change act (circUnitary (compileRev fwd ++ sGate ++ compileRev fwd.reverse)) (ket q0) = _
      simp only [circUnitary_append, act_mul, circUnitary_compileRev, act_permMat]
      change act (permMat (evalRevList fwd.reverse)) (act (circUnitary sGate) (ket q1)) = _
      have hs2 : act (circUnitary sGate) (ket q1) =
          (if q1 wCtrl then (-1 : ℂ) else 1) • ket q1 := by
        have hs1 : sGate = ([.s wCtrl] : List (Instr n)) ++ ([.s wCtrl] : List (Instr n)) := rfl
        rw [hs1, circUnitary_append, act_mul, instr_s_unitary, act_diagonal, act_smul, act_diagonal, smul_smul]
        congr 1
        by_cases h : q1 wCtrl <;> simp [h, Complex.I_mul_I]
      rw [hs2, act_smul, act_permMat, evalRevList_reverse fwd q0, hdiag]
      dsimp only [diagSign]
      rw [Matrix.diagonal_apply_eq]
    · rw [if_neg hq, circUnitary_nil]
      have hact1 : act (1 : Matrix (Qubits _) (Qubits _) ℂ) (ket q0) = ket q0 := by
        simp [act]
      rw [hact1]
      have hq0 : D.q % 2 = 0 := by omega
      have hd1 : (match (γ, c).2 with
          | none => (1 : ℂ)
          | some α => if α = (γ, c).1 - α then 1 else D.chi ((γ, c).1 - α) (-1)) = 1 := by
        cases c with
        | none => rfl
        | some α =>
          simp only
          split_ifs with hα
          · rfl
          · exact chi_neg_one_even D hq0 (γ - α)
      rw [hd1, one_smul]

def diagGauss (D : FieldData) : Matrix (D.Lab × Option D.Lab) (D.Lab × Option D.Lab) ℂ :=
  Matrix.diagonal fun p =>
    match prepAnc D p with
    | none => 1
    | some δ => D.gauss δ * FieldData.isqrt D.q

lemma stage3_gauss_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => dgateMidCode D) (fun D => dgateMidCode D) diagGauss := by
  have hTagGauss : UniformlyImplementsOn (fun _ => True)
      (fun D c => D.tagCode (D.xEmb c)) (fun D c => D.tagCode (D.xEmb c))
      (fun D => Matrix.diagonal fun c => match c with
        | none => 1
        | some δ => if δ = 0 then -1 else D.gauss δ * FieldData.isqrt D.q) :=
    GL2QFT.theorem_6_10
  have hFrame := uniformlyImplementsOn_frame (fun D => D.gammaInCode) hTagGauss
    (fun D _ => gammaInCode_injective D)
    ⟨PolyTimeSection.rawGammaInW,
      PolyTimeSection.polyTimeComputable_of_automatic_poly _ PolyTimeSection.rawGammaInW_poly,
      fun D _ => PolyTimeSection.rawGammaInW_eq D⟩
  refine uniformlyImplementsOn_eq
    (uniformlyImplementsOn_restrict
      (fun D p => (p, prepAnc D p))
      (fun D p => (p, prepAnc D p))
      hFrame
      (fun _ _ a b h => congrArg Prod.fst h)
      (fun _ _ a b h => congrArg Prod.fst h)
      (fun D _ p y hy => ?_))
    (fun D _ => ?_)
  · rcases y with ⟨p', c'⟩
    simp only [frameMat, Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs with hp hc
    · subst hp hc; exact absurd rfl (hy p')
    · rfl
    · rfl
  · ext y x
    simp only [Matrix.submatrix_apply, frameMat, Matrix.of_apply, Matrix.diagonal_apply, diagGauss]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      cases hc : prepAnc D y with
      | none => rfl
      | some δ =>
        have hδ : δ ≠ 0 := fun h0 => prepAnc_ne_some_zero D y (by rw [hc, h0])
        simp [hδ]
    · rw [if_neg hyx, if_neg hyx]

lemma stage4_unprep_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => dgateMidCode D) (fun D => D.gammaInCode) (fun _ => 1) :=
  uniformlyImplementsOn_eq
    (uniformlyImplementsOn_adjoint stage1_prep_uniform (fun _ _ =>
      ⟨by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, ne_comm],
       by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, ne_comm]⟩))
    (fun _ _ => by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, ne_comm])

lemma diagGauss_mul_diagSign_eq_subMat (D : FieldData) :
    diagGauss D * diagSign D = subMat (Dgate D) := by
  ext ⟨γ', c'⟩ ⟨γ, c⟩
  simp only [subMat, Matrix.of_apply, Dgate, Matrix.diagonal_apply, diagGauss, diagSign,
    Matrix.diagonal_mul_diagonal]
  by_cases hγ : γ' = γ
  · subst hγ
    rw [if_pos rfl]
    by_cases hc : c' = c
    · subst hc
      rw [if_pos rfl, if_pos rfl]
      cases c' with
      | none => simp [prepAnc]
      | some α =>
        by_cases hα : α = γ' - α
        · dsimp only [prepAnc]
          simp only [if_pos hα, if_neg (not_not.mpr hα), mul_one]
        · simp only [prepAnc, if_neg hα, zeta, FieldData.isqrt]
          rw [if_pos hα, Complex.ofReal_inv]
          ring
    · rw [if_neg hc, if_neg (fun h => hc (congrArg Prod.snd h))]
  · rw [if_neg hγ, if_neg (fun h => hγ (congrArg Prod.fst h))]

lemma stage_Dgate_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaInCode) (fun D => D.gammaInCode)
      (fun D => subMat (Dgate D)) := by
  have h1 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaInCode) (fun D => dgateMidCode D) (fun _ => 1) :=
    uniformlyImplementsOn_mono stage1_prep_uniform (fun _ _ => trivial)
  have h2 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => dgateMidCode D) (fun D => dgateMidCode D) diagSign :=
    uniformlyImplementsOn_mono stage2_sign_uniform (fun _ _ => trivial)
  have h3 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => dgateMidCode D) (fun D => dgateMidCode D) diagGauss :=
    uniformlyImplementsOn_mono stage3_gauss_uniform (fun _ _ => trivial)
  have h4 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => dgateMidCode D) (fun D => D.gammaInCode) (fun _ => 1) :=
    uniformlyImplementsOn_mono stage4_unprep_uniform (fun _ _ => trivial)
  have h12 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaInCode) (fun D => dgateMidCode D) diagSign :=
    uniformlyImplementsOn_eq
      (uniformlyImplementsOn_seq h1 h2 (fun D _ ψ => by
        have hmv : (1 : Matrix (D.Lab × Option D.Lab) (D.Lab × Option D.Lab) ℂ).mulVec ψ.ofLp = ψ.ofLp := by
          simp
        rw [hmv]))
      (fun D _ => Matrix.mul_one (diagSign D))
  have h123 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaInCode) (fun D => dgateMidCode D) (fun D => diagGauss D * diagSign D) :=
    uniformlyImplementsOn_seq h12 h3 (fun D _ ψ => by
      dsimp only [diagSign]
      convert norm_mulVec_le_of_diagonal_norm_le_one
        (fun p : D.Lab × Option D.Lab => match p.2 with
          | none => 1
          | some α => if α = p.1 - α then 1 else D.chi (p.1 - α) (-1))
        (fun p => by
          rcases p with ⟨γ, c⟩
          cases c with
          | none => simp
          | some α =>
            simp only
            split_ifs with hα
            · simp
            · rcases Nat.mod_two_eq_zero_or_one D.q with hq | hq
              · rw [chi_neg_one_even D hq]; simp
              · rw [chi_neg_one_odd D hq]; split_ifs <;> simp) ψ)
  have h1234 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaInCode) (fun D => D.gammaInCode)
      (fun D => subMat (Dgate D)) :=
    uniformlyImplementsOn_eq
      (uniformlyImplementsOn_seq h123 h4 (fun D hq ψ => by
        rw [diagGauss_mul_diagSign_eq_subMat D]
        exact norm_mulVec_le_of_isometry _ (by convert subMat_Dgate_iso D hq) ψ))
      (fun D _ => by rw [Matrix.one_mul, diagGauss_mul_diagSign_eq_subMat D])
  exact h1234

end GL2QFT_StageDgate_Aux

theorem _root_.solution :
    GL2QFT.UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaInCode) (fun D => D.gammaInCode)
      (fun D => GL2QFT.Circuits.subMat (GL2QFT.Supplement.AGammaGates.Dgate D)) :=
  GL2QFT_StageDgate_Aux.stage_Dgate_uniform
