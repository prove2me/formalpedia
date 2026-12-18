-- Prove2me | solution 1 for RobustLindbladLearn.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:47:36.248346+00:00
-- url     : https://prove2.me/submissions/c3139dc3-44be-405f-84b0-4dc444809558

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator
import Theorems.hex_ab.hex_48.Thm_TraceNormBasics_traceNorm_nonneg
import Theorems.hex_1a.hex_0c.Thm_TraceNormSeminorm_traceNorm_smul
import Theorems.hex_60.hex_2e.Thm_TraceNormSeminorm_traceNorm_sum_le
import Theorems.hex_09.hex_61.Thm_TraceNormSeminorm_traceNorm_add_le
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped BigOperators Matrix ComplexOrder Classical Kronecker

namespace L52Aux

open LindbladTolerant.Testing

/-! ### Unitary invariance of the trace norm -/

section TN

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
lemma tn_eq_wilde (M : Matrix ι ι ℂ) : QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  rw [CFC.sqrt_eq_real_sqrt (Mᴴ * M) (Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_conjTranspose_mul_self M)), cfcₙ_eq_cfc]

lemma tn_mul_unitary_left (W M : Matrix ι ι ℂ) (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    QAlgorithms.traceNorm (W * M) = QAlgorithms.traceNorm M := by
  unfold QAlgorithms.traceNorm
  have h : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ,
    show Wᴴ = star W from rfl, h, Matrix.one_mul]

lemma tn_mul_unitary_right (M V : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    QAlgorithms.traceNorm (M * V) = QAlgorithms.traceNorm M := by
  rw [tn_eq_wilde, tn_eq_wilde]
  have h1 := (BenyOreshkov.AQEC.traceNorm_dual (M * V)).1
  have h2 := (BenyOreshkov.AQEC.traceNorm_dual M).1
  have hVs : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hset : {t : ℝ | ∃ U ∈ Matrix.unitaryGroup ι ℂ, t = ‖(M * V * U).trace‖} =
      {t : ℝ | ∃ U ∈ Matrix.unitaryGroup ι ℂ, t = ‖(M * U).trace‖} := by
    ext t
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨V * U, mul_mem hV hU, by rw [Matrix.mul_assoc]⟩
    · rintro ⟨U, hU, rfl⟩
      refine ⟨star V * U, mul_mem (Unitary.star_mem hV) hU, ?_⟩
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hVs, Matrix.one_mul]
  rw [hset] at h1
  exact h1.unique h2

lemma tn_neg (M : Matrix ι ι ℂ) : QAlgorithms.traceNorm (-M) = QAlgorithms.traceNorm M := by
  rw [show -M = (-1 : ℂ) • M by simp, TraceNormSeminorm.traceNorm_smul]
  simp

lemma tn_sub_le (A B : Matrix ι ι ℂ) :
    QAlgorithms.traceNorm (A - B) ≤ QAlgorithms.traceNorm A + QAlgorithms.traceNorm B := by
  rw [sub_eq_add_neg]
  refine (TraceNormSeminorm.traceNorm_add_le A (-B)).trans ?_
  rw [tn_neg]

end TN

/-! ### Pauli matrices and Kronecker products are unitary -/

lemma onePauli_unitary (a : Fin 4) (x y : Bool) :
    ∑ b, star (onePauli a b x) * onePauli a b y = if x = y then 1 else 0 := by
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Fintype.sum_bool]

lemma pm_unitary {n : ℕ} (P : Pauli n) : pauliMatrix P ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, pauliMatrix]
  have h : (∑ z : Qubits n, star (∏ i, onePauli (P i) (z i) (x i)) * ∏ i, onePauli (P i) (z i) (y i)) =
      ∏ i, ∑ b, star (onePauli (P i) b (x i)) * onePauli (P i) b (y i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro z _
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [h]
  simp only [onePauli_unitary]
  rw [Finset.prod_boole]
  congr 1
  simp [funext_iff]

lemma kron_unitary {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : Matrix ι ι ℂ) (ha : a ∈ Matrix.unitaryGroup ι ℂ) :
    (a ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp ha,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-! ### The extension `g ⊗ id` -/

section TI

variable {I : Type} [Fintype I] [DecidableEq I]

lemma tensorId_lr (a b : Op I) (x : Op (I × I)) :
    tensorId (leftRight a b) x = (a ⊗ₖ (1 : Matrix I I ℂ)) * x * (b ⊗ₖ (1 : Matrix I I ℂ)) := by
  ext i j
  simp only [tensorId, leftRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma tensorId_add (g h : Super I I) (x : Op (I × I)) :
    tensorId (g + h) x = tensorId g x + tensorId h x := by
  ext i j
  simp only [tensorId, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma tensorId_sub (g h : Super I I) (x : Op (I × I)) :
    tensorId (g - h) x = tensorId g x - tensorId h x := by
  ext i j
  simp only [tensorId, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma tensorId_smul (c : ℂ) (g : Super I I) (x : Op (I × I)) :
    tensorId (c • g) x = c • tensorId g x := by
  ext i j
  simp only [tensorId, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma tensorId_sum {κ : Type} (s : Finset κ) (g : κ → Super I I) (x : Op (I × I)) :
    tensorId (∑ k ∈ s, g k) x = ∑ k ∈ s, tensorId (g k) x := by
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp [tensorId]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorId_add, ih]

lemma tn_tensor_lr (a b : Op I) (ha : a ∈ Matrix.unitaryGroup I ℂ) (hb : b ∈ Matrix.unitaryGroup I ℂ)
    (x : Op (I × I)) : QAlgorithms.traceNorm (tensorId (leftRight a b) x) = QAlgorithms.traceNorm x := by
  rw [tensorId_lr, tn_mul_unitary_right _ _ (kron_unitary b hb),
    tn_mul_unitary_left _ _ (kron_unitary a ha)]

end TI

/-! ### Elementary maps have diamond-type bound 2 -/

section Elem

variable {n : ℕ}

open RobustLindbladLearn

lemma one_unitary : (1 : Matrix (Qubits n) (Qubits n) ℂ) ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
  one_mem _

lemma tn_ham (P : Pauli n) (X : Op (Qubits n × Qubits n)) :
    QAlgorithms.traceNorm (tensorId (hamSuper (pm P)) X) ≤ 2 * QAlgorithms.traceNorm X := by
  unfold hamSuper
  rw [tensorId_smul, TraceNormSeminorm.traceNorm_smul, tensorId_sub]
  have h1 := tn_tensor_lr (pm P) 1 (pm_unitary P) one_unitary X
  have h2 := tn_tensor_lr 1 (pm P) one_unitary (pm_unitary P) X
  have h3 := tn_sub_le (tensorId (leftRight (pm P) 1) X) (tensorId (leftRight 1 (pm P)) X)
  rw [h1, h2] at h3
  have hI : ‖-Complex.I‖ = 1 := by simp
  rw [hI, one_mul]
  linarith

lemma tn_diss (P Q : Pauli n) (X : Op (Qubits n × Qubits n)) :
    QAlgorithms.traceNorm (tensorId (dissBasis P Q) X) ≤ 2 * QAlgorithms.traceNorm X := by
  unfold dissBasis
  rw [tensorId_sub, tensorId_smul, tensorId_add]
  have hQP : pm Q * pm P ∈ Matrix.unitaryGroup (Qubits n) ℂ := mul_mem (pm_unitary Q) (pm_unitary P)
  have h1 := tn_tensor_lr (pm P) (pm Q) (pm_unitary P) (pm_unitary Q) X
  have h2 := tn_tensor_lr (pm Q * pm P) 1 hQP one_unitary X
  have h3 := tn_tensor_lr 1 (pm Q * pm P) one_unitary hQP X
  have h4 := tn_sub_le (tensorId (leftRight (pm P) (pm Q)) X)
    ((1 / 2 : ℂ) • (tensorId (leftRight (pm Q * pm P) 1) X + tensorId (leftRight 1 (pm Q * pm P)) X))
  rw [TraceNormSeminorm.traceNorm_smul] at h4
  have h5 := TraceNormSeminorm.traceNorm_add_le (tensorId (leftRight (pm Q * pm P) 1) X)
    (tensorId (leftRight 1 (pm Q * pm P)) X)
  rw [h2, h3] at h5
  rw [h1] at h4
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hh] at h4
  have := TraceNormBasics.traceNorm_nonneg X
  nlinarith

end Elem

/-! ### Linearity of the generator -/

section Lin

variable {n : ℕ}

open RobustLindbladLearn

lemma lr_add_left (A B C : MOp n) : lr (A + B) C = lr A C + lr B C := by
  ext ij rs; simp only [lr, leftRight, Matrix.add_apply, add_mul]

lemma lr_add_right (A B C : MOp n) : lr C (A + B) = lr C A + lr C B := by
  ext ij rs; simp only [lr, leftRight, Matrix.add_apply, mul_add]

lemma lr_smul_left (c : ℂ) (A C : MOp n) : lr (c • A) C = c • lr A C := by
  ext ij rs; simp only [lr, leftRight, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma lr_smul_right (c : ℂ) (A C : MOp n) : lr C (c • A) = c • lr C A := by
  ext ij rs; simp only [lr, leftRight, Matrix.smul_apply, smul_eq_mul]; ring

lemma lr_zero_left (C : MOp n) : lr (0 : MOp n) C = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma lr_zero_right (C : MOp n) : lr C (0 : MOp n) = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma hamSuper_add (A B : MOp n) : hamSuper (A + B) = hamSuper A + hamSuper B := by
  unfold hamSuper
  rw [lr_add_left, lr_add_right, ← smul_add]
  congr 1
  abel

lemma hamSuper_smul (c : ℂ) (A : MOp n) : hamSuper (c • A) = c • hamSuper A := by
  unfold hamSuper
  rw [lr_smul_left, lr_smul_right, ← smul_sub, smul_comm]

lemma hamSuper_zero : hamSuper (0 : MOp n) = 0 := by
  unfold hamSuper
  rw [lr_zero_left, lr_zero_right, sub_zero, smul_zero]

lemma hamSuper_sum (s : Finset (Pauli n)) (c : Pauli n → ℂ) :
    hamSuper (∑ P ∈ s, c P • pm P) = ∑ P ∈ s, c P • hamSuper (pm P) := by
  induction s using Finset.induction_on with
  | empty => simp [hamSuper_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hamSuper_add, hamSuper_smul, ih]

lemma genHG_sub (x x' : CoeffArray n) :
    genHG x - genHG x' =
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0), (x.1 P - x'.1 P) • hamSuper (pm P) +
        ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
          ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), (x.2 P Q - x'.2 P Q) • dissBasis P Q := by
  unfold genHG
  rw [hamSuper_sum, hamSuper_sum]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

end Lin

/-! ### The two bounds -/

section Main

variable {n : ℕ}

open RobustLindbladLearn

lemma tn_main (k : ℕ) (x x' : CoeffArray n)
    (hx : ∀ P : Pauli n, P ≠ 0 → k < weight P → x.1 P = 0 ∧ x'.1 P = 0)
    (hG : ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → k < (suppPair P Q).card → x.2 P Q = 0 ∧ x'.2 P Q = 0)
    (X : Op (Qubits n × Qubits n)) :
    QAlgorithms.traceNorm (tensorId (genHG x - genHG x') X) ≤
      (2 * ∑ P ∈ hIdx n k, ‖x.1 P - x'.1 P‖ + 2 * ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2 - x'.2 v.1 v.2‖) *
        QAlgorithms.traceNorm X := by
  set F := Finset.univ.filter (fun P : Pauli n => P ≠ 0) with hF
  rw [genHG_sub, tensorId_add, tensorId_sum, tensorId_sum]
  simp only [tensorId_sum, tensorId_smul]
  have h1 : QAlgorithms.traceNorm (∑ P ∈ F, (x.1 P - x'.1 P) • tensorId (hamSuper (pm P)) X) ≤
      ∑ P ∈ F, ‖x.1 P - x'.1 P‖ * (2 * QAlgorithms.traceNorm X) := by
    refine (TraceNormSeminorm.traceNorm_sum_le _ _).trans (Finset.sum_le_sum (fun P _ => ?_))
    rw [TraceNormSeminorm.traceNorm_smul]
    exact mul_le_mul_of_nonneg_left (tn_ham P X) (norm_nonneg _)
  have h2 : QAlgorithms.traceNorm (∑ P ∈ F, ∑ Q ∈ F, (x.2 P Q - x'.2 P Q) • tensorId (dissBasis P Q) X) ≤
      ∑ P ∈ F, ∑ Q ∈ F, ‖x.2 P Q - x'.2 P Q‖ * (2 * QAlgorithms.traceNorm X) := by
    refine (TraceNormSeminorm.traceNorm_sum_le _ _).trans (Finset.sum_le_sum (fun P _ => ?_))
    refine (TraceNormSeminorm.traceNorm_sum_le _ _).trans (Finset.sum_le_sum (fun Q _ => ?_))
    rw [TraceNormSeminorm.traceNorm_smul]
    exact mul_le_mul_of_nonneg_left (tn_diss P Q X) (norm_nonneg _)
  have hs1 : ∑ P ∈ F, ‖x.1 P - x'.1 P‖ = ∑ P ∈ hIdx n k, ‖x.1 P - x'.1 P‖ := by
    symm
    apply Finset.sum_subset
    · intro P hP
      simp only [hIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hP.1
    · intro P hPF hPh
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hPF
      simp only [hIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hPh
      obtain ⟨h1, h2⟩ := hx P hPF (hPh hPF)
      rw [h1, h2, sub_zero, norm_zero]
  have hs2 : ∑ P ∈ F, ∑ Q ∈ F, ‖x.2 P Q - x'.2 P Q‖ = ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2 - x'.2 v.1 v.2‖ := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_subset
    · intro v hv
      simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [hF, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv.1, hv.2.1⟩
    · intro v hvF hvG
      simp only [hF, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hvF
      simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hvG
      obtain ⟨h1, h2⟩ := hG v.1 v.2 hvF.1 hvF.2 (hvG hvF.1 hvF.2)
      rw [h1, h2, sub_zero, norm_zero]
  refine (TraceNormSeminorm.traceNorm_add_le _ _).trans ?_
  have e1 : ∑ P ∈ F, ‖x.1 P - x'.1 P‖ * (2 * QAlgorithms.traceNorm X) =
      2 * (∑ P ∈ F, ‖x.1 P - x'.1 P‖) * QAlgorithms.traceNorm X := by
    rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro P _; ring
  have e2 : ∑ P ∈ F, ∑ Q ∈ F, ‖x.2 P Q - x'.2 P Q‖ * (2 * QAlgorithms.traceNorm X) =
      2 * (∑ P ∈ F, ∑ Q ∈ F, ‖x.2 P Q - x'.2 P Q‖) * QAlgorithms.traceNorm X := by
    rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro P _
    rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro Q _; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [hs1] at h1
  rw [hs2] at h2
  rw [add_mul]
  linarith

lemma diamond_le (g : SOp n) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ X : Op (Qubits n × Qubits n),
      QAlgorithms.traceNorm (tensorId g X) ≤ B * QAlgorithms.traceNorm X) : diamond g ≤ B := by
  unfold diamond
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, rfl⟩
  · rintro r ⟨X, _, rfl⟩
    rcases (TraceNormBasics.traceNorm_nonneg X).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact hB
    · rw [div_le_iff₀ hpos]; exact h X

lemma support_nonempty (P : Pauli n) (hP : P ≠ 0) : (support P).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hP
  funext i
  by_contra hi
  have hi' : P i ≠ 0 := by simpa using hi
  have : i ∈ support P := by simp [support, hi']
  rw [h] at this
  simp at this

lemma sum_le_locNorm (k : ℕ) (D : CoeffArray n) :
    ∑ P ∈ hIdx n k, ‖D.1 P‖ + ∑ v ∈ GIdx n k, ‖D.2 v.1 v.2‖ ≤ n * locNorm k D := by
  have hA : ∑ P ∈ hIdx n k, ‖D.1 P‖ ≤
      ∑ j : Fin n, ∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), ‖D.1 P‖ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro P hP
    simp only [hIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨i, hi⟩ := support_nonempty P hP.1
    have := Finset.single_le_sum (f := fun j : Fin n => if j ∈ support P then ‖D.1 P‖ else 0)
      (fun j _ => by split_ifs <;> simp) (Finset.mem_univ i)
    simp only [if_pos hi] at this
    exact this
  have hB : ∑ v ∈ GIdx n k, ‖D.2 v.1 v.2‖ ≤
      ∑ j : Fin n, ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖D.2 v.1 v.2‖ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v hv
    simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨i, hi⟩ := support_nonempty v.1 hv.1
    have hi' : i ∈ suppPair v.1 v.2 := Finset.mem_union_left _ hi
    have := Finset.single_le_sum (f := fun j : Fin n => if j ∈ suppPair v.1 v.2 then ‖D.2 v.1 v.2‖ else 0)
      (fun j _ => by split_ifs <;> simp) (Finset.mem_univ i)
    simp only [if_pos hi'] at this
    exact this
  have hC : ∑ j : Fin n, ((∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), ‖D.1 P‖) +
      ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖D.2 v.1 v.2‖) ≤ n * locNorm k D := by
    have : ∀ j : Fin n, ((∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), ‖D.1 P‖) +
        ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖D.2 v.1 v.2‖) ≤ locNorm k D := by
      intro j
      unfold locNorm
      exact le_ciSup (f := fun j : Fin n =>
        (∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), ‖D.1 P‖) +
          ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖D.2 v.1 v.2‖)
        (Finite.bddAbove_range _) j
    calc _ ≤ ∑ _j : Fin n, locNorm k D := Finset.sum_le_sum (fun j _ => this j)
      _ = n * locNorm k D := by simp
  rw [Finset.sum_add_distrib] at hC
  linarith

end Main

end L52Aux

open L52Aux in
/-- Lemma 5.2 (arXiv:2606.23652v2, p. 35). -/
theorem solution (n k : ℕ) (x x' : RobustLindbladLearn.CoeffArray n)
    (hx : ∀ P : LindbladTolerant.Testing.Pauli n, P ≠ 0 → k < LindbladTolerant.Testing.weight P →
      x.1 P = 0 ∧ x'.1 P = 0)
    (hG : ∀ P Q : LindbladTolerant.Testing.Pauli n, P ≠ 0 → Q ≠ 0 →
      k < (RobustLindbladLearn.suppPair P Q).card → x.2 P Q = 0 ∧ x'.2 P Q = 0) :
    LindbladTolerant.Testing.diamond (RobustLindbladLearn.genHG x - RobustLindbladLearn.genHG x') ≤
        2 * ∑ P ∈ RobustLindbladLearn.hIdx n k, ‖x.1 P - x'.1 P‖ +
          2 * ∑ v ∈ RobustLindbladLearn.GIdx n k, ‖x.2 v.1 v.2 - x'.2 v.1 v.2‖ ∧
    2 * ∑ P ∈ RobustLindbladLearn.hIdx n k, ‖x.1 P - x'.1 P‖ +
        2 * ∑ v ∈ RobustLindbladLearn.GIdx n k, ‖x.2 v.1 v.2 - x'.2 v.1 v.2‖ ≤
      2 * n * RobustLindbladLearn.locNorm k (x - x') := by
  constructor
  · apply diamond_le _ _ _ (tn_main k x x' hx hG)
    have h1 : 0 ≤ ∑ P ∈ RobustLindbladLearn.hIdx n k, ‖x.1 P - x'.1 P‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h2 : 0 ≤ ∑ v ∈ RobustLindbladLearn.GIdx n k, ‖x.2 v.1 v.2 - x'.2 v.1 v.2‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  · have := sum_le_locNorm k (x - x')
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at this
    linarith
