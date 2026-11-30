-- Prove2me | solution 1 for AgnosticTNS.Aux.S4B.proposition_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:32.449252+00:00
-- url     : https://prove2.me/submissions/c82705bd-73d1-4b60-9ece-2ffa82ad28fc

import Mathlib
import Definitions.hex_e0.hex_e7.Def_AgnosticTNS_expVal
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_7e.hex_77.Def_AgnosticTNS_embedOp
import Definitions.hex_0e.hex_35.Def_AgnosticTNS_zeroProj
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_6d.hex_d8.Def_AgnosticTNS_Run_Ucomp
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_b8.hex_1a.Def_AgnosticTNS_schmidtRank
import Definitions.hex_1c.hex_19.Def_AgnosticTNS_pP
import Definitions.hex_d8.hex_ca.Def_AgnosticTNS_LambdaP
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_76.hex_66.Def_AgnosticTNS_Run_IsAccurate
import Theorems.hex_46.hex_e7.Thm_AgnosticTNS_Aux_S4_lemma_4_3
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
open Matrix
open scoped ComplexOrder MatrixOrder

namespace AgnosticTNS.P35

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def NN (v : ι → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

lemma expVal_mulVec (X A : Matrix ι ι ℂ) (v : ι → ℂ) :
    expVal X (A *ᵥ v) = expVal (Aᴴ * X * A) v := by
  unfold expVal
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma NN_eq (v : ι → ℂ) : NN v = expVal 1 v := by
  unfold NN expVal
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

lemma NN_nonneg (v : ι → ℂ) : 0 ≤ NN v := Finset.sum_nonneg fun _ _ => by positivity

lemma expVal_add (X Y : Matrix ι ι ℂ) (v : ι → ℂ) : expVal (X + Y) v = expVal X v + expVal Y v := by
  unfold expVal; rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma expVal_sub (X Y : Matrix ι ι ℂ) (v : ι → ℂ) : expVal (X - Y) v = expVal X v - expVal Y v := by
  unfold expVal; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma expVal_diag (f : ι → ℝ) (w : ι → ℂ) :
    expVal (Matrix.diagonal fun i => (f i : ℂ)) w = ∑ i, f i * ‖w i‖ ^ 2 := by
  unfold expVal
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
  norm_cast

lemma herm_quad (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (v : ι → ℂ) :
    expVal X v = ∑ i, hX.eigenvalues i *
      ‖(star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ∧
    NN (star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) = NN v := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  constructor
  · rw [← expVal_diag, expVal_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← hspec]
  · rw [NN_eq, NN_eq, expVal_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_one, ← Matrix.star_eq_conjTranspose, h1]

lemma psd_quad_le (Y : Matrix ι ι ℂ) (hY : Y.PosSemidef) (v : ι → ℂ) :
    expVal Y v ≤ NN v * Y.trace.re := by
  obtain ⟨h1, h2⟩ := herm_quad Y hY.1 v
  have htr : Y.trace.re = ∑ i, hY.1.eigenvalues i := by
    rw [hY.1.trace_eq_sum_eigenvalues]; simp
  rw [h1, ← h2, htr, mul_comm, NN, Finset.sum_mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hle : ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ≤
      ∑ j, ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  calc hY.1.eigenvalues i * ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2
      ≤ hY.1.eigenvalues i * ∑ j, ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (hY.eigenvalues_nonneg i)
    _ = _ := by rw [Finset.mul_sum]

lemma traceNorm_eq (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have conj_mul : ∀ d e : ι → ℂ, (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
    intro d e
    have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
        U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
  have trace_conj : ∀ d : ι → ℂ, Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
    intro d; rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  set B : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * star U
  have hB : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := (Matrix.PosSemidef.diagonal (R := ℂ) (n := ι)
      (d := fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) (fun i => by
        simp only [Pi.zero_apply]; exact_mod_cast abs_nonneg _)).mul_mul_conjTranspose_same U
    simpa [B, Matrix.star_eq_conjTranspose] using this
  have hBB : B * B = Xᴴ * X := by
    have e1 : Xᴴ * X = (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) := by
      rw [hX.eq, ← hspec]
    rw [e1, conj_mul, conj_mul]
    have : (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ) * ((|hX.eigenvalues i| : ℝ) : ℂ)) =
        fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ) := by
      funext i; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
    rw [this]
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_unique hBB hB, trace_conj]
  simp [Complex.ofReal_re]

lemma herm_abs_le (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (v : ι → ℂ) :
    |expVal A v| ≤ WildeQIT.traceNorm A * NN v := by
  obtain ⟨h1, h2⟩ := herm_quad A hA v
  rw [h1, traceNorm_eq A hA, ← h2, NN, Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_two_nonneg ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖)]
  have hle : ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ≤
      ∑ j, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  calc |hA.eigenvalues i| * ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2
      ≤ |hA.eigenvalues i| * ∑ j, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder Kronecker

namespace AgnosticTNS.P35

set_option linter.unusedSectionVars false
variable {n d : ℕ}

abbrev ex (d : ℕ) (A : Finset (Fin n)) :
    (Fin n → Fin d) ≃ (↥A → Fin d) × ({i // i ∉ A} → Fin d) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => Fin d)

lemma ex_symm_mem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∈ A) : (ex d A).symm (a, b) i = a ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma ex_symm_nmem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∉ A) : (ex d A).symm (a, b) i = b ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma embed_sub (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X).submatrix (ex d A).symm (ex d A).symm = X ⊗ₖ (1 : Matrix _ _ ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [submatrix_apply, embedOp, of_apply, kronecker_apply, one_apply]
  have h1 : (fun x : ↥A => (ex d A).symm (a, b) x.1) = a := by
    funext x; exact ex_symm_mem A a b x.1 x.2
  have h2 : (fun x : ↥A => (ex d A).symm (a', b') x.1) = a' := by
    funext x; exact ex_symm_mem A a' b' x.1 x.2
  rw [h1, h2]
  by_cases hb : b = b'
  · subst hb
    rw [if_pos (fun i hi => by rw [ex_symm_nmem A a b i hi, ex_symm_nmem A a' b i hi]), if_pos rfl,
      mul_one]
  · rw [if_neg hb, mul_zero, if_neg]
    intro h; apply hb; funext j
    have := h j.1 j.2
    rwa [ex_symm_nmem A a b j.1 j.2, ex_symm_nmem A a' b' j.1 j.2] at this

lemma embed_eq (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A X = (X ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (ex d A) (ex d A) := by
  rw [← embed_sub, submatrix_submatrix]; simp

lemma embed_mul (A : Finset (Fin n)) (X Y : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A (X * Y) = embedOp A X * embedOp A Y := by
  rw [embed_eq, embed_eq, embed_eq, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

lemma embed_one (A : Finset (Fin n)) :
    embedOp A (1 : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) = 1 := by
  rw [embed_eq, one_kronecker_one]; simp

lemma embed_conjTranspose (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X)ᴴ = embedOp A Xᴴ := by
  rw [embed_eq, embed_eq, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

lemma zeroProj_herm (Q : Finset (Fin n)) : (zeroProj (d := d) Q)ᴴ = zeroProj Q := by
  unfold zeroProj; rw [diagonal_conjTranspose]; congr 1; funext x
  by_cases h : ∀ q ∈ Q, (x q : ℕ) = 0 <;> simp [h]

lemma zeroProj_mul (Q Q' : Finset (Fin n)) :
    zeroProj (d := d) Q * zeroProj Q' = zeroProj (Q ∪ Q') := by
  unfold zeroProj; rw [diagonal_mul_diagonal]; congr 1; funext x
  by_cases h1 : ∀ q ∈ Q, (x q : ℕ) = 0 <;> by_cases h2 : ∀ q ∈ Q', (x q : ℕ) = 0
  · rw [if_pos h1, if_pos h2, if_pos, mul_one]
    intro q hq; rcases Finset.mem_union.1 hq with h | h; exacts [h1 q h, h2 q h]
  · rw [if_neg h2, mul_zero, if_neg]; intro h; exact h2 fun q hq => h q (Finset.mem_union_right _ hq)
  · rw [if_neg h1, zero_mul, if_neg]; intro h; exact h1 fun q hq => h q (Finset.mem_union_left _ hq)
  · rw [if_neg h1, zero_mul, if_neg]; intro h; exact h1 fun q hq => h q (Finset.mem_union_left _ hq)

lemma zeroProj_idem (Q : Finset (Fin n)) : zeroProj (d := d) Q * zeroProj Q = zeroProj Q := by
  rw [zeroProj_mul, Finset.union_self]

lemma embed_comm_zero (A Q : Finset (Fin n)) (hAQ : Disjoint A Q)
    (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A X * zeroProj Q = zeroProj Q * embedOp A X := by
  unfold zeroProj
  ext x y
  rw [mul_diagonal, diagonal_mul]
  simp only [embedOp, of_apply]
  by_cases h : ∀ i, i ∉ A → x i = y i
  · rw [if_pos h]
    have : (∀ q ∈ Q, (y q : ℕ) = 0) ↔ (∀ q ∈ Q, (x q : ℕ) = 0) := by
      constructor <;> intro hq q hqQ
      · rw [h q (Finset.disjoint_right.1 hAQ hqQ)]; exact hq q hqQ
      · rw [← h q (Finset.disjoint_right.1 hAQ hqQ)]; exact hq q hqQ
    by_cases hx : ∀ q ∈ Q, (x q : ℕ) = 0
    · rw [if_pos (this.2 hx), if_pos hx]; ring
    · rw [if_neg (fun hy => hx (this.1 hy)), if_neg hx]; ring
  · rw [if_neg h]; ring

lemma embed_zero_eq (M R : Finset (Fin n)) :
    embedOp M (Matrix.diagonal fun y : ↥M → Fin d =>
      if ∀ q : ↥M, q.1 ∉ R → (y q : ℕ) = 0 then (1 : ℂ) else 0) = zeroProj (M \ R) := by
  ext x y
  simp only [embedOp, zeroProj, of_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]
    congr 1
    apply propext; constructor
    · intro h q hq; exact h ⟨q, (Finset.mem_sdiff.1 hq).1⟩ (Finset.mem_sdiff.1 hq).2
    · intro h q hq; exact h q.1 (Finset.mem_sdiff.2 ⟨q.2, hq⟩)
  · rw [if_neg hxy]
    by_cases h : ∀ i, i ∉ M → x i = y i
    · rw [if_pos h, if_neg]
      intro he; apply hxy; funext i
      by_cases hi : i ∈ M
      · exact congrFun he ⟨i, hi⟩
      · exact h i hi
    · rw [if_neg h]

lemma ptrace_eq (A : Finset (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace A X = WildeQIT.partialTraceRight (X.submatrix (ex d A).symm (ex d A).symm) := by
  ext a b
  simp only [ptrace, of_apply, WildeQIT.partialTraceRight, submatrix_apply]
  have key : ∀ x y : Fin n → Fin d,
      ((∀ i : ↥A, x i = a i) ∧ (∀ i : ↥A, y i = b i) ∧ (∀ i, i ∉ A → x i = y i)) ↔
      ((ex d A x).1 = a ∧ (ex d A y).1 = b ∧ (ex d A x).2 = (ex d A y).2) := by
    intro x y
    simp only [ex, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
  simp_rw [key]
  rw [← (ex d A).symm.sum_comp]
  simp_rw [← (ex d A).symm.sum_comp, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; rw [if_neg]; tauto
      · simp
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
    · simp
  · intro a' _ ha'; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro b' _
    apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
  · simp

end AgnosticTNS.P35

open Matrix

namespace AgnosticTNS.P35

set_option linter.unusedSectionVars false

section lists
variable {L : ℕ}

lemma filter_split (l : List (Fin L)) (hl : l.Pairwise (· < ·)) (t : ℕ) (c : Fin L → Prop)
    [DecidablePred c] :
    l.filter (fun j => decide (j.val < t + 1 ∧ c j)) =
      l.filter (fun j => decide (j.val < t ∧ c j)) ++ l.filter (fun j => decide (j.val = t ∧ c j)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have ih := ih hl.2
    simp only [List.filter_cons, decide_eq_true_eq]
    rcases lt_trichotomy a.val t with h1 | h1 | h1
    · have h2 : a.val < t + 1 := by omega
      have h3 : a.val ≠ t := by omega
      by_cases hc : c a
      · rw [if_pos ⟨h2, hc⟩, if_pos ⟨h1, hc⟩, if_neg (fun h => h3 h.1), ih, List.cons_append]
      · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), ih]
    · have hnil : l.filter (fun j => decide (j.val < t ∧ c j)) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb
        have := hl.1 b hb
        have : t < b.val := by rw [← h1]; exact this
        simp; omega
      have h2 : a.val < t + 1 := by omega
      by_cases hc : c a
      · rw [if_pos ⟨h2, hc⟩, if_neg (fun h => by omega), if_pos ⟨h1, hc⟩, ih, hnil]; simp
      · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), ih]
    · have h2 : ¬ a.val < t + 1 := by omega
      have h3 : ¬ a.val < t := by omega
      have h4 : a.val ≠ t := by omega
      rw [if_neg (fun h => h2 h.1), if_neg (fun h => h3 h.1), if_neg (fun h => h4 h.1), ih]

lemma filter_eq_single (i : Fin L) (c : Fin L → Prop) [DecidablePred c] :
    (List.finRange L).filter (fun j => decide (j.val = i.val ∧ c j)) = if c i then [i] else [] := by
  by_cases hc : c i
  · rw [if_pos hc]
    have : (List.finRange L).filter (fun j => decide (j.val = i.val ∧ c j)) =
        (List.finRange L).filter (· = i) := by
      apply List.filter_congr; intro j _
      by_cases hj : j = i
      · subst hj; simp [hc]
      · have : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [this, hj]
    rw [this, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange L) (List.mem_finRange i)]
    rfl
  · rw [if_neg hc, List.filter_eq_nil_iff]
    intro j _ h
    simp only [decide_eq_true_eq] at h
    have : j = i := Fin.ext h.1
    exact hc (this ▸ h.2)

lemma foldl_filter_succ {β : Type*} (c : Fin L → Prop) [DecidablePred c] (f : β → Fin L → β)
    (b : β) (i : Fin L) :
    ((List.finRange L).filter fun j => decide (j.val < i.val + 1 ∧ c j)).foldl f b =
      if c i then f (((List.finRange L).filter fun j => decide (j.val < i.val ∧ c j)).foldl f b) i
      else ((List.finRange L).filter fun j => decide (j.val < i.val ∧ c j)).foldl f b := by
  rw [filter_split _ (List.pairwise_lt_finRange L), filter_eq_single, List.foldl_append]
  split_ifs <;> simp

lemma foldl_filter_big {β : Type*} (c : Fin L → Prop) [DecidablePred c] (f : β → Fin L → β)
    (b : β) (t : ℕ) (ht : L ≤ t) :
    ((List.finRange L).filter fun j => decide (j.val < t ∧ c j)).foldl f b =
      ((List.finRange L).filter fun j => decide (c j)).foldl f b := by
  congr 1; apply List.filter_congr; intro j _
  have : j.val < t := by omega
  simp [this]

lemma foldl_filter_zero {β : Type*} (c : Fin L → Prop) [DecidablePred c] (f : β → Fin L → β)
    (b : β) : ((List.finRange L).filter fun j => decide (j.val < 0 ∧ c j)).foldl f b = b := by
  simp

end lists

section seq
variable {n : ℕ} (Ls : LearningSequence n)

def Anc : Fin Ls.L → Fin Ls.L → Prop := Relation.ReflTransGen (fun a b => b ∈ Ls.I a)

lemma anc_le {a b : Fin Ls.L} (h : Anc Ls a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans (le_of_lt (Ls.I_lt _ _ hbc)) ih

lemma F_disj_S (m j : Fin Ls.L) (hmj : m < j) : Disjoint (Ls.F j) (Ls.S m) := by
  refine (WellFoundedLT.induction (motive := fun m => ∀ j, m < j → Disjoint (Ls.F j) (Ls.S m)) m ?_) j hmj
  intro m ih j hmj
  rw [Ls.S_eq m, Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
  exact ⟨Ls.F_disjoint j m (ne_of_gt hmj),
    fun c hc => ih c (Ls.I_lt m c hc) j (lt_trans (Ls.I_lt m c hc) hmj)⟩

lemma mem_S_F (k : Fin Ls.L) (x : Fin n) (hx : x ∈ Ls.S k) : ∃ m, x ∈ Ls.F m ∧ Anc Ls k m := by
  refine (WellFoundedLT.induction (motive := fun k => ∀ x, x ∈ Ls.S k → ∃ m, x ∈ Ls.F m ∧ Anc Ls k m)
    k ?_) x hx
  intro k ih x hx
  rw [Ls.S_eq k, Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with h | ⟨c, hc, hxc⟩
  · exact ⟨k, h, Relation.ReflTransGen.refl⟩
  · obtain ⟨m, hm, ha⟩ := ih c (Ls.I_lt k c hc) x hxc
    exact ⟨m, hm, Relation.ReflTransGen.head hc ha⟩

lemma parent_eq {c j p : Fin Ls.L} (hj : c ∈ Ls.I j) (hp : c ∈ Ls.I p) : j = p := by
  have hc : c.val ≠ Ls.L - 1 := by
    have := Ls.I_lt j c hj; have := j.2; omega
  exact (Ls.parent_unique c hc).unique hj hp

lemma anc_total {a b m : Fin Ls.L} (ha : Anc Ls a m) (hb : Anc Ls b m) :
    Anc Ls a b ∨ Anc Ls b a := by
  induction ha generalizing b with
  | refl => right; exact hb
  | @tail c m hac hcm ih =>
    rcases Relation.ReflTransGen.cases_tail hb with h | ⟨c', hbc', hc'm⟩
    · subst h; left; exact Relation.ReflTransGen.tail hac hcm
    · have := parent_eq Ls hcm hc'm
      subst this
      exact ih hbc'

lemma S_meet {c k : Fin Ls.L} {x : Fin n} (hc : x ∈ Ls.S c) (hk : x ∈ Ls.S k) :
    Anc Ls c k ∨ Anc Ls k c := by
  obtain ⟨m, hm, ham⟩ := mem_S_F Ls c x hc
  obtain ⟨m', hm', ham'⟩ := mem_S_F Ls k x hk
  have : m = m' := by
    by_contra hne
    exact Finset.disjoint_left.1 (Ls.F_disjoint m m' hne) hm hm'
  subst this
  exact anc_total Ls ham ham'

lemma anc_child {k c j : Fin Ls.L} (hk : Anc Ls k c) (hc : c ∈ Ls.I j) (hne : k ≠ c) :
    Anc Ls k j := by
  rcases Relation.ReflTransGen.cases_tail hk with h | ⟨p, hkp, hcp⟩
  · exact absurd h.symm hne
  · rw [parent_eq Ls hc hcp]; exact hkp

variable (R : Fin Ls.L → Finset (Fin n))

lemma M_sub_S (hR : ∀ i, R i ⊆ Mset Ls R i) (i : Fin Ls.L) : Mset Ls R i ⊆ Ls.S i := by
  refine WellFoundedLT.induction (motive := fun i => Mset Ls R i ⊆ Ls.S i) i ?_
  intro i ih
  unfold Mset; rw [Ls.S_eq i]
  exact Finset.union_subset_union le_rfl
    (Finset.biUnion_mono fun c hc => (hR c).trans (ih c (Ls.I_lt i c hc)))

lemma E_key (hR : ∀ i, R i ⊆ Mset Ls R i) (j k : Fin Ls.L) (hkj : k < j) :
    Mset Ls R j ∩ Ls.S k ⊆ R k := by
  refine (WellFoundedLT.induction (motive := fun j => ∀ k, k < j → Mset Ls R j ∩ Ls.S k ⊆ R k) j ?_) k hkj
  intro j ih k hkj x hx
  rw [Finset.mem_inter] at hx
  obtain ⟨hxM, hxS⟩ := hx
  unfold Mset at hxM
  rw [Finset.mem_union, Finset.mem_biUnion] at hxM
  rcases hxM with hF | ⟨c, hc, hxc⟩
  · exact absurd hxS (Finset.disjoint_left.1 (F_disj_S Ls k j hkj) hF)
  · rcases lt_trichotomy k c with hkc | hkc | hkc
    · exact ih c (Ls.I_lt j c hc) k hkc (Finset.mem_inter.2 ⟨hR c hxc, hxS⟩)
    · subst hkc; exact hxc
    · have hxSc : x ∈ Ls.S c := M_sub_S Ls R hR c (hR c hxc)
      rcases S_meet Ls hxSc hxS with h | h
      · exact absurd (anc_le Ls h) (not_le.2 hkc)
      · have := anc_le Ls (anc_child Ls h hc (ne_of_gt hkc))
        exact absurd this (not_le.2 hkj)

lemma Q_disj_M (hR : ∀ i, R i ⊆ Mset Ls R i) {k j : Fin Ls.L} (hkj : k < j) :
    Disjoint (Mset Ls R k \ R k) (Mset Ls R j) := by
  rw [Finset.disjoint_left]
  intro x hx hxj
  rw [Finset.mem_sdiff] at hx
  exact hx.2 (E_key Ls R hR j k hkj (Finset.mem_inter.2 ⟨hxj, M_sub_S Ls R hR k hx.1⟩))

lemma cover (hR : ∀ i, R i ⊆ Mset Ls R i) (p : Fin Ls.L → ℕ)
    (hval : ∀ i, (Mset Ls R i).card ≤ p i → R i = Mset Ls R i) (i : Fin Ls.L) (x : Fin n)
    (hx : x ∈ Ls.S i) (hxR : x ∉ R i) :
    ∃ k, p k < (Mset Ls R k).card ∧ x ∈ Mset Ls R k \ R k := by
  refine (WellFoundedLT.induction (motive := fun i => ∀ x, x ∈ Ls.S i → x ∉ R i →
    ∃ k, p k < (Mset Ls R k).card ∧ x ∈ Mset Ls R k \ R k) i ?_) x hx hxR
  intro i ih x hx hxR
  by_cases hxM : x ∈ Mset Ls R i
  · by_cases hc : p i < (Mset Ls R i).card
    · exact ⟨i, hc, Finset.mem_sdiff.2 ⟨hxM, hxR⟩⟩
    · exact absurd (hval i (not_lt.1 hc) ▸ hxM) hxR
  · rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hF | ⟨c, hc, hxc⟩
    · exact absurd (Finset.mem_union_left _ hF) hxM
    · have hxRc : x ∉ R c := fun h =>
        hxM (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, h⟩))
      exact ih c (Ls.I_lt i c hc) x hxc hxRc

lemma Q_disj_root (hR : ∀ i, R i ⊆ Mset Ls R i) (k : Fin Ls.L) :
    Disjoint (Mset Ls R k \ R k) (R Ls.root) := by
  by_cases hk : k = Ls.root
  · subst hk; exact Finset.sdiff_disjoint
  · have hlt : k < Ls.root := by
      have h1 := k.2
      have h2 : k.val ≠ Ls.L - 1 := fun h => hk (Fin.ext h)
      show k.val < Ls.L - 1; omega
    exact (Q_disj_M Ls R hR hlt).mono_right (hR _)

end seq
end AgnosticTNS.P35

open Matrix

namespace AgnosticTNS.P35

section runK
variable {n d : ℕ} {Ls : LearningSequence n} (run : Run d n Ls) (p : Fin Ls.L → ℕ)

noncomputable def Uupto (t : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((List.finRange Ls.L).filter fun j => j.val < t ∧ p j < (Mset Ls run.R j).card).foldl
    (fun U j => embedOp (Mset Ls run.R j) (run.U j) * U) 1

noncomputable def Qset (t : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin Ls.L => j.val < t ∧ p j < (Mset Ls run.R j).card).biUnion
    (fun j => Mset Ls run.R j \ run.R j)

lemma Kupto_step (i : Fin Ls.L) : run.Kupto p (i.val + 1) =
    if p i < (Mset Ls run.R i).card then
      zeroProj (Mset Ls run.R i \ run.R i) * embedOp (Mset Ls run.R i) (run.U i) * run.Kupto p i.val
    else run.Kupto p i.val := by
  unfold Run.Kupto
  exact foldl_filter_succ (fun j => p j < (Mset Ls run.R j).card) _ 1 i

lemma Uupto_step (i : Fin Ls.L) : Uupto run p (i.val + 1) =
    if p i < (Mset Ls run.R i).card then
      embedOp (Mset Ls run.R i) (run.U i) * Uupto run p i.val
    else Uupto run p i.val := by
  unfold Uupto
  exact foldl_filter_succ (fun j => p j < (Mset Ls run.R j).card) _ 1 i

lemma Kupto_big (t : ℕ) (ht : Ls.L ≤ t) : run.Kupto p (t + 1) = run.Kupto p t := by
  unfold Run.Kupto
  rw [foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 (t + 1) (by omega),
    foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 t ht]

lemma Uupto_big (t : ℕ) (ht : Ls.L ≤ t) : Uupto run p (t + 1) = Uupto run p t := by
  unfold Uupto
  rw [foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 (t + 1) (by omega),
    foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 t ht]

lemma Kupto_zero : run.Kupto p 0 = 1 := by
  unfold Run.Kupto; exact foldl_filter_zero _ _ 1

lemma Uupto_L : Uupto run p Ls.L = run.Ucomp p := by
  unfold Uupto Run.Ucomp
  exact foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 Ls.L le_rfl

lemma Qset_zero : Qset run p 0 = ∅ := by
  unfold Qset; simp

lemma Qset_step (i : Fin Ls.L) : Qset run p (i.val + 1) =
    (if p i < (Mset Ls run.R i).card then Mset Ls run.R i \ run.R i else ∅) ∪ Qset run p i.val := by
  ext x
  simp only [Qset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨j, ⟨hj, hc⟩, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact Or.inr ⟨j, ⟨h, hc⟩, hx⟩
    · have : j = i := Fin.ext h
      subst this; left; rw [if_pos hc]; exact hx
  · rintro (h | ⟨j, ⟨hj, hc⟩, hx⟩)
    · split_ifs at h with hc
      · exact ⟨i, ⟨Nat.lt_succ_self _, hc⟩, h⟩
      · simp at h
    · exact ⟨j, ⟨Nat.lt_succ_of_lt hj, hc⟩, hx⟩

lemma Qset_big (t : ℕ) (ht : Ls.L ≤ t) : Qset run p (t + 1) = Qset run p t := by
  unfold Qset; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := j.2; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma zeroProj_empty : zeroProj (d := d) (∅ : Finset (Fin n)) = 1 := by
  unfold zeroProj; simp

lemma K_eq (hR : ∀ i, run.R i ⊆ Mset Ls run.R i) (t : ℕ) :
    run.Kupto p t = zeroProj (Qset run p t) * Uupto run p t := by
  induction t with
  | zero =>
    rw [Kupto_zero, Qset_zero, zeroProj_empty, Matrix.one_mul]
    unfold Uupto; exact (foldl_filter_zero _ _ 1).symm
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Kupto_step run p ⟨t, ht⟩
      have hu := Uupto_step run p ⟨t, ht⟩
      have hq := Qset_step run p ⟨t, ht⟩
      simp only at hs hu hq
      rw [hs, hu, hq, ih]
      split_ifs with hc
      · have hdis : Disjoint (Mset Ls run.R ⟨t, ht⟩) (Qset run p t) := by
          unfold Qset; rw [Finset.disjoint_biUnion_right]; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (Q_disj_M Ls run.R hR (show j < ⟨t, ht⟩ from hj.1)).symm
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (embedOp _ _) (zeroProj _), embed_comm_zero _ _ hdis,
          Matrix.mul_assoc, ← Matrix.mul_assoc (zeroProj _) (zeroProj _), zeroProj_mul]
      · rw [Finset.empty_union]
    · have ht' : Ls.L ≤ t := not_lt.1 ht
      rw [Kupto_big run p t ht', Uupto_big run p t ht', Qset_big run p t ht', ih]

lemma Qset_L (hR : ∀ i, run.R i ⊆ Mset Ls run.R i)
    (hval : ∀ i, (Mset Ls run.R i).card ≤ p i → run.R i = Mset Ls run.R i) :
    Qset run p Ls.L = Finset.univ \ run.R Ls.root := by
  ext x
  simp only [Qset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨j, ⟨_, _⟩, hx⟩
    exact Finset.disjoint_left.1 (Q_disj_root Ls run.R hR j) (Finset.mem_sdiff.2 hx)
  · intro hx
    have hS : x ∈ Ls.S Ls.root := by
      have := Ls.S_root; unfold LearningSequence.root; rw [this]; exact Finset.mem_univ x
    obtain ⟨k, hk, hxk⟩ := cover Ls run.R hR p hval Ls.root x hS hx
    exact ⟨k, ⟨k.2, hk⟩, Finset.mem_sdiff.1 hxk⟩

end runK
end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.P35

section E1
variable {n d : ℕ}

lemma expVal_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (w : ι → ℂ) : expVal (A.submatrix e.symm e.symm) (w ∘ e.symm) = expVal A w := by
  unfold expVal
  rw [submatrix_mulVec_equiv]
  congr 1
  simp only [dotProduct, Function.comp_apply, Equiv.symm_symm, Pi.star_apply]
  have : (w ∘ e.symm) ∘ e = w := by funext x; simp
  rw [this]
  exact Equiv.sum_comp e.symm (fun x => star (w x) * (A *ᵥ w) x)

lemma NN_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (w : ι → ℂ) :
    NN (w ∘ e.symm) = NN w := by
  unfold NN; exact Equiv.sum_comp e.symm (fun x => ‖w x‖ ^ 2)

lemma trace_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (A.submatrix e.symm e.symm).trace = A.trace := by
  unfold Matrix.trace; simp only [diag_apply, submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x => A x x)

lemma NN_zero_le (Q : Finset (Fin n)) (v : (Fin n → Fin d) → ℂ) :
    NN (zeroProj Q *ᵥ v) ≤ NN v := by
  unfold NN zeroProj
  apply Finset.sum_le_sum; intro x _
  rw [mulVec_diagonal]
  split_ifs <;> simp

lemma NN_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) (hE : Eᴴ * E = 1)
    (v : ι → ℂ) : NN (E *ᵥ v) = NN v := by
  rw [NN_eq, NN_eq, expVal_mulVec, Matrix.mul_one, hE]

lemma trace_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (E Y : Matrix ι ι ℂ) (hE : Eᴴ * E = 1) :
    (E * Y * Eᴴ).trace = Y.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE, Matrix.one_mul]

lemma trace_zero_le (Q : Finset (Fin n)) (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hY : Y.PosSemidef) : (zeroProj Q * Y * (zeroProj Q)ᴴ).trace.re ≤ Y.trace.re := by
  rw [zeroProj_herm]
  unfold zeroProj Matrix.trace
  simp only [diag_apply, mul_diagonal, diagonal_mul, Complex.re_sum]
  apply Finset.sum_le_sum; intro x _
  have h0 : 0 ≤ (Y x x).re := (Complex.nonneg_iff.1 (hY.diag_nonneg)).1
  split_ifs <;> simp [h0]

lemma psd_trace_re_nonneg {ι : Type} [Fintype ι] (Y : Matrix ι ι ℂ) (hY : Y.PosSemidef) :
    0 ≤ Y.trace.re := (Complex.nonneg_iff.1 hY.trace_nonneg).1

end E1

section E1run
variable {n d : ℕ} {Ls : LearningSequence n} (run : Run d n Ls) (p : Fin Ls.L → ℕ)
  (Λ : Fin Ls.L → ℕ) (hrun : run.IsValid p Λ)
include hrun

lemma U_unit (i : Fin Ls.L) (hc : p i < (Mset Ls run.R i).card) :
    (embedOp (Mset Ls run.R i) (run.U i))ᴴ * embedOp (Mset Ls run.R i) (run.U i) = 1 := by
  rw [embed_conjTranspose, ← embed_mul, (hrun.2.1 i hc).2.2.2.1, embed_one]

lemma K_contr (t : ℕ) (v : (Fin n → Fin d) → ℂ) : NN (run.Kupto p t *ᵥ v) ≤ NN v := by
  induction t with
  | zero => rw [Kupto_zero, one_mulVec]
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Kupto_step run p ⟨t, ht⟩
      simp only at hs
      rw [hs]; split_ifs with hc
      · rw [← mulVec_mulVec, ← mulVec_mulVec]
        refine (NN_zero_le _ _).trans ?_
        rw [NN_unitary _ (U_unit run p Λ hrun ⟨t, ht⟩ hc)]; exact ih
      · exact ih
    · rw [Kupto_big run p t (not_lt.1 ht)]; exact ih

lemma K_psd (t : ℕ) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : ρ.PosSemidef) :
    (run.Kupto p t * ρ * (run.Kupto p t)ᴴ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

lemma K_trace (t : ℕ) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : ρ.PosSemidef) :
    (run.Kupto p t * ρ * (run.Kupto p t)ᴴ).trace.re ≤ ρ.trace.re := by
  induction t with
  | zero => rw [Kupto_zero]; simp
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Kupto_step run p ⟨t, ht⟩
      simp only at hs
      rw [hs]; split_ifs with hc
      · set E := embedOp (Mset Ls run.R ⟨t, ht⟩) (run.U ⟨t, ht⟩)
        set Z := zeroProj (d := d) (Mset Ls run.R ⟨t, ht⟩ \ run.R ⟨t, ht⟩)
        set K := run.Kupto p t
        have e1 : Z * E * K * ρ * (Z * E * K)ᴴ = Z * (E * (K * ρ * Kᴴ) * Eᴴ) * Zᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        rw [e1]
        refine (trace_zero_le _ _ ((K_psd run p Λ hrun t ρ hρ).mul_mul_conjTranspose_same E)).trans ?_
        rw [trace_unitary _ _ (U_unit run p Λ hrun ⟨t, ht⟩ hc)]; exact ih
      · exact ih
    · rw [Kupto_big run p t (not_lt.1 ht)]; exact ih

lemma Uup_unit (t : ℕ) : (Uupto run p t)ᴴ * Uupto run p t = 1 := by
  induction t with
  | zero => unfold Uupto; rw [foldl_filter_zero]; simp
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Uupto_step run p ⟨t, ht⟩
      simp only at hs
      rw [hs]; split_ifs with hc
      · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (embedOp _ _),
          U_unit run p Λ hrun ⟨t, ht⟩ hc, Matrix.one_mul, ih]
      · exact ih
    · rw [Uupto_big run p t (not_lt.1 ht)]; exact ih

end E1run

section restrict
variable {n d : ℕ} (R : Finset (Fin n)) (z0 : Fin d)

def pc (a : ↥R → Fin d) : Fin n → Fin d := fun i => if h : i ∈ R then a ⟨i, h⟩ else z0

def ZeroOff (x : Fin n → Fin d) : Prop := ∀ i, i ∉ R → x i = z0

lemma pc_inj : Function.Injective (pc R z0) := by
  intro a b h; funext i
  have := congrFun h i.1
  simpa [pc, i.2] using this

lemma pc_restrict (x : Fin n → Fin d) (hx : ZeroOff R z0 x) : pc R z0 (fun a => x a.1) = x := by
  funext i; unfold pc; split_ifs with h
  · rfl
  · exact (hx i h).symm

lemma pc_zero (a : ↥R → Fin d) : ZeroOff R z0 (pc R z0 a) := by
  intro i hi; simp [pc, hi]

lemma sum_restrict (g : (Fin n → Fin d) → ℂ) (hg : ∀ x, ¬ ZeroOff R z0 x → g x = 0) :
    ∑ x, g x = ∑ a, g (pc R z0 a) := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => pc_inj R z0 h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hg; intro hz
  apply hx; rw [Finset.mem_image]
  exact ⟨fun a => x a.1, Finset.mem_univ _, pc_restrict R z0 x hz⟩

lemma expVal_restrict (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (v : (Fin n → Fin d) → ℂ)
    (hM : ∀ x y, M x y ≠ 0 → ZeroOff R z0 x ∧ ZeroOff R z0 y) :
    expVal M v = expVal (M.submatrix (pc R z0) (pc R z0)) (v ∘ pc R z0) := by
  unfold expVal; congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply, Function.comp_apply]
  rw [sum_restrict R z0]
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [sum_restrict R z0]
    intro y hy
    by_cases h : M (pc R z0 a) y = 0
    · rw [h, zero_mul]
    · exact absurd (hM _ _ h).2 hy
  · intro x hx
    have : ∑ y, M x y * v y = 0 := by
      apply Finset.sum_eq_zero; intro y _
      by_cases h : M x y = 0
      · rw [h, zero_mul]
      · exact absurd (hM _ _ h).1 hx
    rw [this, mul_zero]

end restrict
end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.P35

section final
variable {n d : ℕ}

lemma zp_iff (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0) (x : Fin n → Fin d) :
    (∀ q ∈ Finset.univ \ R, (x q : ℕ) = 0) ↔ ZeroOff R z0 x := by
  constructor
  · intro h i hi; apply Fin.ext; rw [hz0]; exact h i (by simp [hi])
  · intro h q hq; rw [h q (Finset.mem_sdiff.1 hq).2, hz0]

lemma ZYZ_apply (R : Finset (Fin n)) (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (x y : Fin n → Fin d) :
    ((zeroProj (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) x y =
      (if ∀ q ∈ Finset.univ \ R, (x q : ℕ) = 0 then 1 else 0) * Y x y *
        (if ∀ q ∈ Finset.univ \ R, (y q : ℕ) = 0 then 1 else 0) := by
  unfold zeroProj; rw [mul_diagonal, diagonal_mul]

lemma ZYZ_vanish (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (x y : Fin n → Fin d)
    (h : ((zeroProj (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) x y ≠ 0) :
    ZeroOff R z0 x ∧ ZeroOff R z0 y := by
  rw [ZYZ_apply] at h
  constructor
  · rw [← zp_iff R z0 hz0]; by_contra hc; rw [if_neg hc] at h; simp at h
  · rw [← zp_iff R z0 hz0]; by_contra hc; rw [if_neg hc] at h; simp at h

lemma ZYZ_sub (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (zeroProj (d := d) (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R)).submatrix (pc R z0) (pc R z0) =
      Y.submatrix (pc R z0) (pc R z0) := by
  ext a b
  rw [submatrix_apply, ZYZ_apply, if_pos ((zp_iff R z0 hz0 _).2 (pc_zero R z0 a)),
    if_pos ((zp_iff R z0 hz0 _).2 (pc_zero R z0 b))]
  simp

lemma pc_restr (R : Finset (Fin n)) (z0 : Fin d) (a : ↥R → Fin d) :
    (fun i : ↥R => pc R z0 a i.1) = a := by
  funext i; simp [pc, i.2]

lemma ptrace_ZYZ (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace R (zeroProj (d := d) (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R)) =
      Y.submatrix (pc R z0) (pc R z0) := by
  ext a b
  simp only [ptrace, of_apply, submatrix_apply]
  rw [sum_restrict R z0]
  · rw [Finset.sum_eq_single a]
    · rw [sum_restrict R z0]
      · rw [Finset.sum_eq_single b]
        · rw [if_pos ⟨fun i => by simp [pc, i.2], fun i => by simp [pc, i.2],
            fun i hi => by rw [pc_zero R z0 a i hi, pc_zero R z0 b i hi]⟩]
          have := congrFun (congrFun (ZYZ_sub R z0 hz0 Y) a) b
          simpa using this
        · intro b' _ hb'; rw [if_neg]; intro h; apply hb'
          funext i; have := h.2.1 i; simpa [pc, i.2] using this
        · simp
      · intro y hy; rw [if_neg]; intro h
        exact hy (fun i hi => (h.2.2 i hi).symm.trans (pc_zero R z0 a i hi))
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro y _; rw [if_neg]; intro h; apply ha'
      funext i; have := h.1 i; simpa [pc, i.2] using this
    · simp
  · intro x hx; apply Finset.sum_eq_zero; intro y _
    split_ifs with h
    · by_contra hne; exact hx (ZYZ_vanish R z0 hz0 Y x y hne).1
    · rfl

lemma NN_comp_pc_le (R : Finset (Fin n)) (z0 : Fin d) (u : (Fin n → Fin d) → ℂ) :
    NN (u ∘ pc R z0) ≤ NN u := by
  classical
  unfold NN
  simp only [Function.comp_apply]
  rw [← Finset.sum_image (f := fun x => ‖u x‖ ^ 2) (fun a _ b _ h => pc_inj R z0 h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

end final
end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.LamAux

variable {n : ℕ}

def desc (Ls : LearningSequence n) (k i : Fin Ls.L) : Prop :=
  Relation.ReflTransGen (fun a b : Fin Ls.L => a ∈ Ls.I b) k i

theorem desc_le (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) : k ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (le_of_lt (Ls.I_lt _ _ hbc))

theorem desc_trans (Ls : LearningSequence n) {a b c : Fin Ls.L} (h1 : desc Ls a b)
    (h2 : desc Ls b c) : desc Ls a c := Relation.ReflTransGen.trans h1 h2

theorem mem_S_aux (Ls : LearningSequence n) : ∀ (m : ℕ) (i : Fin Ls.L), i.val = m →
    ∀ v, v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi v
    rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨c, hc, hv⟩)
      · exact ⟨i, Relation.ReflTransGen.refl, h⟩
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        obtain ⟨k, hk, hkv⟩ := (ih c.val hlt c rfl v).1 hv
        exact ⟨k, Relation.ReflTransGen.tail hk hc, hkv⟩
    · rintro ⟨k, hk, hkv⟩
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hk with h | ⟨c, hkc, hc⟩
      · subst h; exact Or.inl hkv
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        exact Or.inr ⟨c, hc, (ih c.val hlt c rfl v).2 ⟨k, hkc, hkv⟩⟩

theorem mem_S (Ls : LearningSequence n) (i : Fin Ls.L) (v : Fin n) :
    v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := mem_S_aux Ls i.val i rfl v

theorem not_root_of_mem (Ls : LearningSequence n) {k c : Fin Ls.L} (h : k ∈ Ls.I c) :
    k.val ≠ Ls.L - 1 := by
  intro hk
  apply Ls.root_no_parent c
  have : k = ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := Fin.ext hk
  rw [← this]; exact h

theorem desc_chain (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) :
    ∀ j, desc Ls k j → desc Ls i j ∨ desc Ls j i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro j hj; exact Or.inl hj
  | head h' hrest ih =>
    rename_i a c
    intro j hj
    rcases Relation.ReflTransGen.cases_head hj with h | ⟨c', hac', hc'j⟩
    · subst h
      exact Or.inr (Relation.ReflTransGen.head h' hrest)
    · have hu := Ls.parent_unique a (not_root_of_mem Ls h')
      have : c = c' := hu.unique h' hac'
      subst this
      exact ih j hc'j

theorem S_sub_of_desc (Ls : LearningSequence n) {i j : Fin Ls.L} (h : desc Ls i j) :
    Ls.S i ⊆ Ls.S j := by
  intro v hv
  obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hv
  exact (mem_S Ls j v).2 ⟨k, desc_trans Ls hk h, hkv⟩

theorem nested_or_disjoint (Ls : LearningSequence n) (i j : Fin Ls.L) :
    Disjoint (Ls.S i) (Ls.S j) ∨ desc Ls i j ∨ desc Ls j i := by
  by_cases hd : Disjoint (Ls.S i) (Ls.S j)
  · exact Or.inl hd
  · right
    obtain ⟨v, hvi, hvj⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hvi
    obtain ⟨k', hk', hkv'⟩ := (mem_S Ls j v).1 hvj
    have hkk : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.1 (Ls.F_disjoint k k' hne) hkv hkv'
    subst hkk
    exact desc_chain Ls hk j hk'

end AgnosticTNS.LamAux

namespace AgnosticTNS.RkAux

open Classical Matrix
noncomputable section
set_option linter.unusedSectionVars false

section split
variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : κ → Type} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (P1 P3 : κ → Prop)

def glue (j1 : (e : {e // P1 e}) → X e.1) (j3 : (e : {e // ¬P1 e ∧ P3 e}) → X e.1)
    (j2 : (e : {e // ¬P1 e ∧ ¬P3 e}) → X e.1) : (e : κ) → X e := fun e =>
  if h1 : P1 e then j1 ⟨e, h1⟩ else if h3 : P3 e then j3 ⟨e, ⟨h1, h3⟩⟩ else j2 ⟨e, ⟨h1, h3⟩⟩

theorem glue_bij : Function.Bijective (fun p : ((e : {e // P1 e}) → X e.1) ×
    (((e : {e // ¬P1 e ∧ P3 e}) → X e.1) × ((e : {e // ¬P1 e ∧ ¬P3 e}) → X e.1)) =>
      glue P1 P3 p.1 p.2.1 p.2.2) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun j => (fun e => j e.1, fun e => j e.1, fun e => j e.1), ?_, ?_⟩
  · rintro ⟨j1, j3, j2⟩
    simp only [glue]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext ⟨e, he⟩ <;> simp_all
  · intro j; funext e; simp only [glue]
    split_ifs <;> rfl

theorem sum_split (z : ∀ e, X e) (g h : ((e : κ) → X e) → ℂ)
    (hg : ∀ j j', (∀ e, ¬P3 e → j e = j' e) → g j = g j')
    (hh : ∀ j j', (∀ e, ¬P1 e → j e = j' e) → h j = h j') :
    ∑ j, g j * h j = ∑ t : (e : {e // ¬P1 e ∧ ¬P3 e}) → X e.1,
      (∑ j1 : (e : {e // P1 e}) → X e.1, g (glue P1 P3 j1 (fun e => z e.1) t)) *
      (∑ j3 : (e : {e // ¬P1 e ∧ P3 e}) → X e.1, h (glue P1 P3 (fun e => z e.1) j3 t)) := by
  rw [← (glue_bij (X := X) P1 P3).sum_comp (fun j : ((e : κ) → X e) => g j * h j)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have e1 : ∀ j1 j3 j2, g (glue P1 P3 j1 j3 j2) = g (glue P1 P3 j1 (fun e => z e.1) j2) := by
    intro j1 j3 j2; apply hg; intro e he; simp [glue, he]
  have e2 : ∀ j1 j3 j2, h (glue P1 P3 j1 j3 j2) = h (glue P1 P3 (fun e => z e.1) j3 j2) := by
    intro j1 j3 j2; apply hh; intro e he; simp [glue, he]
  simp only [e1, e2]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun j1 _ => Finset.sum_comm), Finset.sum_comm]
end split

variable {n d : ℕ}

def SRle (S : Finset (Fin n)) (r : ℕ) (ψ : (Fin n → Fin d) → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ r ∧ ∃ (a b : ι → (Fin n → Fin d) → ℂ),
    (∀ t x y, (∀ v ∈ S, x v = y v) → a t x = a t y) ∧
    (∀ t x y, (∀ v, v ∉ S → x v = y v) → b t x = b t y) ∧
    ∀ x, ψ x = ∑ t, a t x * b t x

theorem cut_card_eq (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Fintype.card {e : G.edgeSet // ¬(∀ u ∈ (e : Sym2 (Fin n)), u ∈ S) ∧
      ¬(∀ u ∈ (e : Sym2 (Fin n)), u ∉ S)} = (cut G S).card := by
  rw [Fintype.card_subtype]
  unfold cut
  congr 1
  apply Finset.filter_congr
  rintro ⟨e, he⟩ _
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases ha : a ∈ S
      · have hb : b ∉ S := fun hb => h1 ⟨ha, hb⟩
        exact ⟨a, ha, b, hb, Or.inl ⟨rfl, rfl⟩⟩
      · have hb : b ∈ S := by by_contra hb; exact h2 ⟨ha, hb⟩
        exact ⟨b, hb, a, ha, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨u, hu, v, hv, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ⟨fun h => hv h.2, fun h => h.1 hu⟩
      · exact ⟨fun h => hv h.1, fun h => h.2 hu⟩

theorem srle_tns (G : SimpleGraph (Fin n)) (χ : ℕ) (S : Finset (Fin n))
    (φ : (Fin n → Fin d) → ℂ) (hφ : φ ∈ TNSchi d G χ) : SRle S (χ ^ (cut G S).card) φ := by
  simp only [TNSchi, Set.mem_iUnion] at hφ
  obtain ⟨w, hw, ⟨f, rfl⟩, -⟩ := hφ
  let P1 : G.edgeSet → Prop := fun e => ∀ u ∈ (e : Sym2 (Fin n)), u ∈ S
  let P3 : G.edgeSet → Prop := fun e => ∀ u ∈ (e : Sym2 (Fin n)), u ∉ S
  let z : ∀ e : G.edgeSet, Fin (w e) := fun e => ⟨0, (hw e).1⟩
  let g : (Fin n → Fin d) → ((e : G.edgeSet) → Fin (w e)) → ℂ := fun x j =>
    ∏ v ∈ Finset.univ.filter (· ∈ S), f v (x v) (fun e => j ⟨e.1, G.incidenceSet_subset v e.2⟩)
  let h : (Fin n → Fin d) → ((e : G.edgeSet) → Fin (w e)) → ℂ := fun x j =>
    ∏ v ∈ Finset.univ.filter (· ∉ S), f v (x v) (fun e => j ⟨e.1, G.incidenceSet_subset v e.2⟩)
  refine ⟨(e : {e // ¬P1 e ∧ ¬P3 e}) → Fin (w e.1), inferInstance, ?_,
    fun t x => ∑ j1 : (e : {e // P1 e}) → Fin (w e.1), g x (glue P1 P3 j1 (fun e => z e.1) t),
    fun t x => ∑ j3 : (e : {e // ¬P1 e ∧ P3 e}) → Fin (w e.1), h x (glue P1 P3 (fun e => z e.1) j3 t),
    ?_, ?_, ?_⟩
  · rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← cut_card_eq G S]
    calc ∏ e : {e // ¬P1 e ∧ ¬P3 e}, w e.1 ≤ ∏ _e : {e // ¬P1 e ∧ ¬P3 e}, χ :=
          Finset.prod_le_prod' fun e _ => (hw e.1).2
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · intro t x y hxy
    refine Finset.sum_congr rfl fun j1 _ => Finset.prod_congr rfl fun v hv => ?_
    rw [hxy v (Finset.mem_filter.1 hv).2]
  · intro t x y hxy
    refine Finset.sum_congr rfl fun j3 _ => Finset.prod_congr rfl fun v hv => ?_
    rw [hxy v (Finset.mem_filter.1 hv).2]
  · intro x
    have key := sum_split P1 P3 z (g x) (h x) ?_ ?_
    · beta_reduce
      refine Eq.trans ?_ (key.trans ?_)
      · unfold tnState
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S) _).symm
      · congr 1
        · exact (by ext; simp)
        · funext t; congr 1 <;> exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
    · intro j j' hjj
      refine Finset.prod_congr rfl fun v hv => ?_
      congr 1; funext e; apply hjj
      intro h3; exact h3 v ((G.incidenceSet_subset v e.2) |> fun _ => e.2.2) (Finset.mem_filter.1 hv).2
    · intro j j' hjj
      refine Finset.prod_congr rfl fun v hv => ?_
      congr 1; funext e; apply hjj
      intro h1; exact (Finset.mem_filter.1 hv).2 (h1 v e.2.2)

theorem srle_compl {S : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) :
    SRle Sᶜ r ψ := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  refine ⟨ι, inferInstance, hc, b, a, fun t x y hxy => hb t x y fun v hv => hxy v
    (Finset.mem_compl.2 hv), fun t x y hxy => ha t x y fun v hv => hxy v
    (by simpa using hv), fun x => by rw [hψ x]; simp only [mul_comm]⟩

theorem srle_compl_iff {S : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} :
    SRle Sᶜ r ψ ↔ SRle S r ψ :=
  ⟨fun h => by simpa using srle_compl h, srle_compl⟩

theorem srle_embed_sub {S A : Finset (Fin n)} (hAS : A ⊆ S) (U : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) : SRle S r (embedOp A U *ᵥ ψ) := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  refine ⟨ι, inferInstance, hc,
    fun t x => ∑ y, (if ∀ i, i ∉ A → x i = y i then U (fun c => x c.1) (fun c => y c.1) * a t y
      else 0), b, ?_, hb, ?_⟩
  · intro t x x' hxx'
    beta_reduce
    let e : (Fin n → Fin d) ≃ (Fin n → Fin d) :=
      Equiv.piCongrRight fun v => if v ∈ S then Equiv.refl _ else Equiv.swap (x v) (x' v)
    have he : ∀ y v, e y v = if v ∈ S then y v else Equiv.swap (x v) (x' v) (y v) := by
      intro y v; simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]; split_ifs <;> rfl
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcond : (∀ i, i ∉ A → x i = y i) ↔ (∀ i, i ∉ A → x' i = e y i) := by
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      rw [he]
      split_ifs with hiS
      · rw [hxx' i hiS]
      · constructor
        · intro hxy; rw [← hxy, Equiv.swap_apply_left]
        · intro hxy
          have := congrArg (Equiv.swap (x i) (x' i)) hxy
          rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
          exact this
    have hUx : (fun c : ↥A => x' c.1) = fun c => x c.1 := by
      funext c; exact (hxx' c.1 (hAS c.2)).symm
    have hUy : (fun c : ↥A => e y c.1) = fun c => y c.1 := by
      funext c; rw [he]; simp [hAS c.2]
    have hay : a t (e y) = a t y := ha t _ _ fun v hv => by rw [he]; simp [hv]
    by_cases hc1 : ∀ i, i ∉ A → x i = y i
    · rw [if_pos hc1, if_pos (hcond.1 hc1), hUx, hUy, hay]
    · rw [if_neg hc1, if_neg (fun h' => hc1 (hcond.2 h'))]
  · intro x
    beta_reduce
    simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply, hψ, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hxy
    · have : b t y = b t x := hb t y x fun v hv => (hxy v fun hvA => hv (hAS hvA)).symm
      rw [this]; ring
    · simp

theorem srle_embed_disj {S A : Finset (Fin n)} (hAS : Disjoint A S)
    (U : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) : SRle S r (embedOp A U *ᵥ ψ) := by
  rw [← srle_compl_iff] at h ⊢
  exact srle_embed_sub (fun v hv => Finset.mem_compl.2 (Finset.disjoint_left.1 hAS hv)) U h

theorem srle_zero_sub {S Q : Finset (Fin n)} (hQS : Q ⊆ S)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) :
    SRle S r (zeroProj (d := d) Q *ᵥ ψ) := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  refine ⟨ι, inferInstance, hc,
    fun t x => (if ∀ q ∈ Q, (x q : ℕ) = 0 then 1 else 0) * a t x, b, ?_, hb, ?_⟩
  · intro t x y hxy
    have : (∀ q ∈ Q, (x q : ℕ) = 0) ↔ (∀ q ∈ Q, (y q : ℕ) = 0) :=
      forall₂_congr fun q hq => by rw [hxy q (hQS hq)]
    simp only [this, ha t x y hxy]
  · intro x
    rw [zeroProj, Matrix.mulVec_diagonal, hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

theorem srle_zero_disj {S Q : Finset (Fin n)} (hQS : Disjoint Q S)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) :
    SRle S r (zeroProj (d := d) Q *ᵥ ψ) := by
  rw [← srle_compl_iff] at h ⊢
  exact srle_zero_sub (fun v hv => Finset.mem_compl.2 (Finset.disjoint_left.1 hQS hv)) h

theorem srle_restrict (hd : 0 < d) {S M : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (hMS : M ⊆ S) (h : SRle S r ψ)
    (hz : ∀ x, ψ x ≠ 0 → ∀ v ∈ S, v ∉ M → (x v : ℕ) = 0) : SRle M r ψ := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  let z0 : Fin d := ⟨0, hd⟩
  let reset : (Fin n → Fin d) → (Fin n → Fin d) := fun x v => if v ∈ S ∧ v ∉ M then z0 else x v
  refine ⟨ι, inferInstance, hc, fun t x => a t (reset x),
    fun t x => (if ∀ v ∈ S, v ∉ M → (x v : ℕ) = 0 then 1 else 0) * b t x, ?_, ?_, ?_⟩
  · intro t x y hxy
    apply ha; intro v hv
    simp only [reset]
    split_ifs with h1
    · rfl
    · push Not at h1; exact hxy v (h1 hv)
  · intro t x y hxy
    beta_reduce
    have e1 : (∀ v ∈ S, v ∉ M → (x v : ℕ) = 0) ↔ (∀ v ∈ S, v ∉ M → (y v : ℕ) = 0) :=
      forall₂_congr fun v _ => imp_congr_right fun hvM => by rw [hxy v hvM]
    rw [hb t x y fun v hv => hxy v fun hvM => hv (hMS hvM)]
    simp only [e1]
  · intro x
    beta_reduce
    by_cases hcx : ∀ v ∈ S, v ∉ M → (x v : ℕ) = 0
    · have hr : reset x = x := by
        funext v; simp only [reset]
        split_ifs with h1
        · exact Fin.ext (hcx v h1.1 h1.2).symm
        · rfl
      simp only [hr, hψ]; rw [if_pos hcx]; simp only [one_mul]
    · have : ψ x = 0 := by
        by_contra hne; exact hcx (hz x hne)
      simp only [hcx, if_false, zero_mul, mul_zero, Finset.sum_const_zero, this]

theorem schmidtRank_le (hd : 0 < d) {M : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (h : SRle M r ψ) : schmidtRank M ψ ≤ r := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  let z0 : Fin d := ⟨0, hd⟩
  let gl : (↥M → Fin d) → ({i // i ∉ M} → Fin d) → (Fin n → Fin d) :=
    fun p q i => if h : i ∈ M then p ⟨i, h⟩ else q ⟨i, h⟩
  have hmat : (Matrix.of fun (p : ↥M → Fin d) (q : {i // i ∉ M} → Fin d) => ψ (gl p q)) =
      (Matrix.of fun p (t : ι) => a t (gl p fun _ => z0)) *
        (Matrix.of fun (t : ι) q => b t (gl (fun _ => z0) q)) := by
    ext p q
    simp only [Matrix.of_apply, Matrix.mul_apply, hψ]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    · apply ha; intro v hv; simp [gl, hv]
    · apply hb; intro v hv; simp [gl, hv]
  unfold schmidtRank
  change (Matrix.of fun (p : ↥M → Fin d) (q : {i // i ∉ M} → Fin d) => ψ (gl p q)).rank ≤ r
  rw [hmat]
  exact le_trans (Matrix.rank_mul_le_left _ _) (le_trans (Matrix.rank_le_card_width _) hc)

theorem filter_succ (L t : ℕ) (C : Fin L → Prop) [DecidablePred C] :
    (List.finRange L).filter (fun j => decide (j.val < t + 1 ∧ C j)) =
      (List.finRange L).filter (fun j => decide (j.val < t ∧ C j)) ++
        (if h : t < L then (if C ⟨t, h⟩ then [⟨t, h⟩] else []) else []) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_finRange L).filter _
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange L).filter _, ?_, ?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
      split_ifs at hb with h1 h2 <;> simp at hb
      subst hb; exact Fin.lt_def.2 ha.1
  · intro a
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · right
        have ht : t < L := h ▸ a.2
        rw [dif_pos ht]
        have : a = ⟨t, ht⟩ := Fin.ext h
        subst this
        simp [h2]
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with h1 h2 <;> simp at h
        subst h; exact ⟨by simp, h2⟩

open AgnosticTNS.LamAux

variable (Ls : LearningSequence n)

theorem kupto_succ (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : ℕ) :
    run.Kupto p (t + 1) = if h : t < Ls.L then
      (if p ⟨t, h⟩ < (Mset Ls run.R ⟨t, h⟩).card then
        zeroProj (Mset Ls run.R ⟨t, h⟩ \ run.R ⟨t, h⟩) *
          embedOp (Mset Ls run.R ⟨t, h⟩) (run.U ⟨t, h⟩) * run.Kupto p t
       else run.Kupto p t) else run.Kupto p t := by
  unfold Run.Kupto
  rw [filter_succ Ls.L t (fun j => p j < (Mset Ls run.R j).card), List.foldl_append]
  split_ifs <;> simp

theorem kupto_zero (run : Run d n Ls) (p : Fin Ls.L → ℕ) : run.Kupto p 0 = 1 := by
  unfold Run.Kupto; simp

theorem M_sub_S (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) :
    ∀ m (j : Fin Ls.L), j.val = m → Mset Ls R j ⊆ Ls.S j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj
    unfold Mset
    rw [Ls.S_eq j]
    apply Finset.union_subset_union subset_rfl
    intro v hv
    simp only [Finset.mem_biUnion] at hv ⊢
    obtain ⟨c, hc, hv⟩ := hv
    exact ⟨c, hc, ih c.val (hj ▸ Ls.I_lt j c hc) c rfl (hR c hv)⟩

theorem S_diff_M (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) (j : Fin Ls.L)
    (v : Fin n) (hv : v ∈ Ls.S j) (hvM : v ∉ Mset Ls R j) :
    ∃ c ∈ Ls.I j, v ∈ Ls.S c ∧ v ∉ R c := by
  rw [Ls.S_eq j, Finset.mem_union, Finset.mem_biUnion] at hv
  unfold Mset at hvM
  rw [Finset.mem_union, Finset.mem_biUnion] at hvM
  push Not at hvM
  rcases hv with h | ⟨c, hc, hvc⟩
  · exact absurd h hvM.1
  · exact ⟨c, hc, hvc, hvM.2 c hc⟩

theorem keyM (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) :
    ∀ m (k : Fin Ls.L), k.val = m → ∀ c, desc Ls c k → c ≠ k →
      Disjoint (Mset Ls R k) (Ls.S c \ R c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk c hck hne
    obtain ⟨c'', hcc'', hc''k⟩ : ∃ c'', desc Ls c c'' ∧ c'' ∈ Ls.I k := by
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hck with h | h
      · exact absurd h.symm hne
      · exact h
    have hSc : Ls.S c ⊆ Ls.S c'' := S_sub_of_desc Ls hcc''
    rw [Finset.disjoint_left]
    intro v hvM hvS
    rw [Finset.mem_sdiff] at hvS
    unfold Mset at hvM
    rw [Finset.mem_union, Finset.mem_biUnion] at hvM
    rcases hvM with hF | ⟨c', hc', hvR⟩
    · exact Finset.disjoint_left.1 (Ls.F_disjoint_S k c'' hc''k) hF (hSc hvS.1)
    · by_cases hcc : c' = c''
      · subst hcc
        by_cases hcc2 : c = c'
        · subst hcc2; exact hvS.2 hvR
        · have := ih c'.val (hk ▸ Ls.I_lt k c' hc') c' rfl c hcc'' hcc2
          exact Finset.disjoint_left.1 this (hR c' hvR) (Finset.mem_sdiff.2 hvS)
      · have hRS : R c' ⊆ Ls.S c' := (hR c').trans (M_sub_S Ls R hR c'.val c' rfl)
        exact Finset.disjoint_left.1 (Ls.S_disjoint k c' hc' c'' hc''k hcc) (hRS hvR) (hSc hvS.1)

def ZeroAt (ψ : (Fin n → Fin d) → ℂ) (v : Fin n) : Prop := ∀ x, ψ x ≠ 0 → (x v : ℕ) = 0

theorem zeroAt_embed {A : Finset (Fin n)} (U : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    {ψ : (Fin n → Fin d) → ℂ} {v : Fin n} (hv : v ∉ A) (h : ZeroAt ψ v) :
    ZeroAt (embedOp A U *ᵥ ψ) v := by
  intro x hx
  by_contra hne
  apply hx
  simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hxy
  · have : ψ y = 0 := by
      by_contra hy; exact hne (by rw [hxy v hv]; exact h y hy)
    rw [this, mul_zero]
  · simp

theorem zeroAt_zproj (Q : Finset (Fin n)) {ψ : (Fin n → Fin d) → ℂ} {v : Fin n}
    (h : ZeroAt ψ v) : ZeroAt (zeroProj (d := d) Q *ᵥ ψ) v := by
  intro x hx
  rw [zeroProj, Matrix.mulVec_diagonal] at hx
  exact h x (right_ne_zero_of_mul hx)

theorem zeroAt_zproj_mem (Q : Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) {v : Fin n}
    (hv : v ∈ Q) : ZeroAt (zeroProj (d := d) Q *ᵥ ψ) v := by
  intro x hx
  rw [zeroProj, Matrix.mulVec_diagonal] at hx
  by_contra hne
  apply hx
  rw [if_neg (fun h => hne (h v hv)), zero_mul]

def ZInv (R : Fin Ls.L → Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) (t : ℕ) : Prop :=
  ∀ c : Fin Ls.L, c.val < t → ∀ v ∈ Ls.S c, v ∉ R c → ZeroAt ψ v

theorem rank_gen (hd : 0 < d) (G : SimpleGraph (Fin n)) (χ : ℕ) (φ : (Fin n → Fin d) → ℂ)
    (hφ : φ ∈ TNSchi d G χ) (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hrun : run.IsValid p Λ)
    (i : Fin Ls.L) :
    schmidtRank (Mset Ls run.R i) (run.Kupto p i.val *ᵥ φ) ≤ χ ^ (cut G (Ls.S i)).card := by
  have hR : ∀ j, run.R j ⊆ Mset Ls run.R j := by
    intro j
    by_cases h : (Mset Ls run.R j).card ≤ p j
    · exact le_of_eq (hrun.1 j h)
    · exact (hrun.2.1 j (not_le.1 h)).1
  have hMS : ∀ j, Mset Ls run.R j ⊆ Ls.S j := fun j => M_sub_S Ls run.R hR j.val j rfl
  set r := χ ^ (cut G (Ls.S i)).card
  have main : ∀ t, t ≤ i.val → SRle (Ls.S i) r (run.Kupto p t *ᵥ φ) ∧
      ZInv Ls run.R (run.Kupto p t *ᵥ φ) t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [kupto_zero, Matrix.one_mulVec]
      exact ⟨srle_tns G χ (Ls.S i) φ hφ, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have htL : t < Ls.L := lt_of_lt_of_le (by omega) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.2))
      set k : Fin Ls.L := ⟨t, htL⟩ with hk
      have hki : k < i := Fin.lt_def.2 (by simp [hk]; omega)
      rw [kupto_succ, dif_pos htL]
      split_ifs with hcomp
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        refine ⟨?_, ?_⟩
        · rcases nested_or_disjoint Ls k i with hdis | hdesc | hdesc
          · apply srle_zero_disj
            · exact Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans (hMS k)) hdis
            · exact srle_embed_disj (Finset.disjoint_of_subset_left (hMS k) hdis) _ ih1
          · have hsub := (hMS k).trans (S_sub_of_desc Ls hdesc)
            exact srle_zero_sub (Finset.sdiff_subset.trans hsub) (srle_embed_sub hsub _ ih1)
          · exact absurd (desc_le Ls hdesc) (not_le.2 hki)
        · intro c hc v hvS hvR
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
          · have hvM : v ∉ Mset Ls run.R k := by
              intro hvM
              have hck : c < k := Fin.lt_def.2 (by simp [hk]; exact hc)
              rcases nested_or_disjoint Ls c k with hdis | hdesc | hdesc
              · exact Finset.disjoint_left.1 hdis hvS (hMS k hvM)
              · exact Finset.disjoint_left.1 (keyM Ls run.R hR k.val k rfl c hdesc (ne_of_lt hck))
                  hvM (Finset.mem_sdiff.2 ⟨hvS, hvR⟩)
              · exact absurd (desc_le Ls hdesc) (not_le.2 hck)
            exact zeroAt_zproj _ (zeroAt_embed _ hvM (ih2 c hc v hvS hvR))
          · have hck : c = k := Fin.ext hc
            rw [hck] at hvS hvR
            by_cases hvM : v ∈ Mset Ls run.R k
            · exact zeroAt_zproj_mem _ _ (Finset.mem_sdiff.2 ⟨hvM, hvR⟩)
            · obtain ⟨c', hc', hvS', hvR'⟩ := S_diff_M Ls run.R hR k v hvS hvM
              have : c'.val < t := Ls.I_lt k c' hc'
              exact zeroAt_zproj _ (zeroAt_embed _ hvM (ih2 c' this v hvS' hvR'))
      · refine ⟨ih1, ?_⟩
        intro c hc v hvS hvR
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
        · exact ih2 c hc v hvS hvR
        · have hck : c = k := Fin.ext hc
          rw [hck] at hvS hvR
          have hRM : run.R k = Mset Ls run.R k := hrun.1 k (not_lt.1 hcomp)
          have hvM : v ∉ Mset Ls run.R k := hRM ▸ hvR
          obtain ⟨c', hc', hvS', hvR'⟩ := S_diff_M Ls run.R hR k v hvS hvM
          have : c'.val < t := Ls.I_lt k c' hc'
          exact ih2 c' this v hvS' hvR'
  obtain ⟨h1, h2⟩ := main i.val le_rfl
  apply schmidtRank_le hd
  apply srle_restrict hd (hMS i) h1
  intro x hx v hvS hvM
  obtain ⟨c, hc, hvS', hvR'⟩ := S_diff_M Ls run.R hR i v hvS hvM
  exact h2 c (Ls.I_lt i c hc) v hvS' hvR' x hx

end
end AgnosticTNS.RkAux

open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.S4BA
variable {n d : ℕ}

lemma conj_vmv {ι : Type} [Fintype ι] (K : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    K * vecMulVec ψ (star ψ) * Kᴴ = vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
  ext x y
  simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  skip
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma ptrace_vmv (A : Finset (Fin n)) (w : (Fin n → Fin d) → ℂ) :
    ptrace A (vecMulVec w (star w)) =
      (Matrix.of fun (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) =>
        w (fun i => if h : i ∈ A then a ⟨i, h⟩ else b ⟨i, h⟩)) *
      (Matrix.of fun (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) =>
        w (fun i => if h : i ∈ A then a ⟨i, h⟩ else b ⟨i, h⟩))ᴴ := by
  rw [AgnosticTNS.P35.ptrace_eq]
  ext a b
  simp only [WildeQIT.partialTraceRight, of_apply, submatrix_apply, vecMulVec_apply, mul_apply,
    conjTranspose_apply, Pi.star_apply]
  rfl

theorem rank_bound (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ) (Ls : LearningSequence n)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ) (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ)
    (hrun : run.IsValid p Λ) (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto p i.val * vecMulVec ψ (star ψ) * (run.Kupto p i.val)ᴴ)).rank ≤ rr G χ Ls i := by
  rw [conj_vmv, ptrace_vmv, rank_self_mul_conjTranspose]
  exact AgnosticTNS.RkAux.rank_gen Ls (by omega) G χ ψ hψ run p Λ hrun i

end AgnosticTNS.S4BA

open Matrix
open scoped ComplexOrder MatrixOrder

namespace AgnosticTNS.S4BP
open AgnosticTNS.P35

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dot_self (u : ι → ℂ) : star u ⬝ᵥ u = ((NN u : ℝ) : ℂ) := by
  simp only [NN, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma vmv_mul (a b c e : ι → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star e) = (star b ⬝ᵥ c) • vecMulVec a (star e) := by
  ext x y
  simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma spec (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl

lemma conj_mul' (U : Matrix ι ι ℂ) (hU : star U * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
  have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]

lemma trace_conj' (U : Matrix ι ι ℂ) (hU : star U * U = 1) (d : ι → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma sq_eigs (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (X * X).trace.re = ∑ i, (hX.eigenvalues i) ^ 2 := by
  have hU : star (hX.eigenvectorUnitary : Matrix ι ι ℂ) * (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  have e : X * X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [spec X hX]
    exact conj_mul' _ hU _ _
  rw [e, trace_conj' _ hU]
  simp [pow_two, ← Complex.ofReal_mul]

lemma rank_le_two (u v : ι → ℂ) :
    (vecMulVec u (star u) - vecMulVec v (star v)).rank ≤ 2 := by
  unfold Matrix.rank
  have hle : LinearMap.range (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin ≤
      Submodule.span ℂ (Set.range ![u, v]) := by
    rintro y ⟨x, rfl⟩
    have : (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin x =
        (star u ⬝ᵥ x) • u - (star v ⬝ᵥ x) • v := by
      rw [mulVecLin_apply]
      funext k
      rw [sub_mulVec]
      simp only [Pi.sub_apply, mulVec, dotProduct, vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  calc Module.finrank ℂ (LinearMap.range (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin)
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range ![u, v])) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card _
    _ = 2 := by simp

lemma trace_sq (u v : ι → ℂ) (hu : NN u = 1) (hv : NN v = 1) :
    ((vecMulVec u (star u) - vecMulVec v (star v)) * (vecMulVec u (star u) - vecMulVec v (star v))).trace.re
      = 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [sub_mul, mul_sub, mul_sub, vmv_mul, vmv_mul, vmv_mul, vmv_mul]
  simp only [trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul, Complex.sub_re]
  rw [dot_self, dot_self, hu, hv]
  have h1 : u ⬝ᵥ star v = star (star u ⬝ᵥ v) := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  have h2 : v ⬝ᵥ star u = star u ⬝ᵥ v := by rw [dotProduct_comm]
  have h3 : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := star_dotProduct _ _
  rw [h1, h2, h3, dotProduct_comm u (star u), dot_self, hu, dotProduct_comm v (star v), dot_self, hv]
  have : (star (star u ⬝ᵥ v) * (star u ⬝ᵥ v)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  have h4 : ((star u ⬝ᵥ v) * star (star u ⬝ᵥ v)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [mul_comm]; exact this
  simp only [Complex.ofReal_one, one_mul, Complex.one_re]
  rw [this, h4]; ring

theorem pure_bound (u v : ι → ℂ) (hu : NN u = 1) (hv : NN v = 1) :
    WildeQIT.traceNorm (vecMulVec u (star u) - vecMulVec v (star v)) ≤
      2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2) := by
  set A := vecMulVec u (star u) - vecMulVec v (star v) with hA
  have hH : A.IsHermitian := by
    rw [hA]; unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star, star_star]
  rw [traceNorm_eq A hH]
  have hrank := rank_le_two u v
  rw [← hA, hH.rank_eq_card_non_zero_eigs] at hrank
  have hsq : ∑ i, hH.eigenvalues i ^ 2 = 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [← sq_eigs A hH]; exact trace_sq u v hu hv
  set f : ι → ℝ := fun i => if hH.eigenvalues i ≠ 0 then 1 else 0 with hf
  have hsum : ∑ i, |hH.eigenvalues i| = ∑ i, f i * |hH.eigenvalues i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : hH.eigenvalues i = 0
    · simp [hf, h]
    · simp [hf, h]
  have hf2 : ∑ i, f i ^ 2 ≤ 2 := by
    have : ∑ i, f i ^ 2 = (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) := by
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
      push_cast
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : hH.eigenvalues i = 0 <;> simp [hf, h]
    rw [this]; exact_mod_cast hrank
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun i => |hH.eigenvalues i|)
  simp only [sq_abs] at hCS
  rw [← hsum, hsq] at hCS
  have hnn : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [← hsq]; exact Finset.sum_nonneg fun i _ => sq_nonneg (hH.eigenvalues i)
  have key : (∑ i, |hH.eigenvalues i|) ^ 2 ≤ (2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  exact (pow_le_pow_iff_left₀ hnn (by positivity) (by norm_num : (2:ℕ) ≠ 0)).1 key

end AgnosticTNS.S4BP

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace AgnosticTNS.S4BB
open AgnosticTNS.P35 AgnosticTNS.S4BP AgnosticTNS.S4BA

set_option linter.unusedSectionVars false

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tn_tri (A B : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  obtain ⟨U, hU, he⟩ := (BenyOreshkov.AQEC.traceNorm_dual (A + B)).1.1
  have hUU : Uᴴ * U ≤ 1 := le_of_eq (by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU)
  rw [he, add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add ((BenyOreshkov.AQEC.traceNorm_dual A).2 U hUU)
    ((BenyOreshkov.AQEC.traceNorm_dual B).2 U hUU))

lemma proj_sum' {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ι → ℂ)
    (hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0) :
    (∑ j, vecMulVec (f j) (star (f j))) * (∑ j, vecMulVec (f j) (star (f j))) =
      ∑ j, vecMulVec (f j) (star (f j)) ∧
    (∑ j, vecMulVec (f j) (star (f j)))ᴴ = ∑ j, vecMulVec (f j) (star (f j)) := by
  constructor
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j, vecMulVec (f i) (star (f i)) * vecMulVec (f j) (star (f j)) =
        if i = j then vecMulVec (f i) (star (f i)) else 0 := by
      intro j
      rw [vmv_mul, hf]
      split_ifs with h
      · subst h; simp
      · simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_vecMulVec, star_star]

lemma mem_range_fix {P : Matrix ι ι ℂ} (hP : P * P = P) {v : ι → ℂ}
    (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨u, rfl⟩ := hv
  simp only [mulVecLin_apply, mulVec_mulVec, hP]

lemma proj_mul_of_range {P PW : Matrix ι ι ℂ} (hP : P * P = P)
    (hle : LinearMap.range PW.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    P * PW = PW := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro z
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
  exact mem_range_fix hP (hle ⟨z, rfl⟩)

lemma range_sum_vecMulVec {k : ℕ} (v : Fin k → ι → ℂ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    LinearMap.range (∑ j, vecMulVec (v j) (star (v j))).mulVecLin =
      Submodule.span ℂ (Set.range v) := by
  have hmv : ∀ z, (∑ j, vecMulVec (v j) (star (v j))) *ᵥ z = ∑ j, (star (v j) ⬝ᵥ z) • v j := by
    intro z
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [mulVecLin_apply, hmv]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨v j, ?_⟩
    rw [mulVecLin_apply, hmv]
    simp only [hv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma l43P (τ τh : Matrix ι ι ℂ) (hτ : τ.PosSemidef) (hτh : τh.PosSemidef) (r : ℕ) (η : ℝ)
    (hrank : τ.rank ≤ r) (hη : WildeQIT.traceNorm (τ - τh) ≤ η)
    (W : Submodule ℂ (ι → ℂ)) (hW : IsTopSpan τh r W)
    (P : Matrix ι ι ℂ) (hP : P * P = P) (hPh : Pᴴ = P) (hWP : W ≤ LinearMap.range P.mulVecLin) :
    τ.trace.re - 2 * η ≤ (P * τ).trace.re := by
  obtain ⟨v, μ, hv, hμ, hWv, htop⟩ := id hW
  obtain ⟨hPW1, hPW2⟩ := proj_sum' v hv
  set PW := ∑ j, vecMulVec (v j) (star (v j)) with hPWdef
  have hPWW : LinearMap.range PW.mulVecLin = W := by rw [range_sum_vecMulVec v hv, hWv]
  have h43 := AgnosticTNS.Aux.S4.lemma_4_3 τ τh hτ hτh r η hrank hη W hW PW hPW1 hPW2 hPWW
  have hPPW : P * PW = PW := proj_mul_of_range hP (hPWW ▸ hWP)
  have hPWP : PW * P = PW := by
    have := congrArg conjTranspose hPPW
    rwa [conjTranspose_mul, hPh, hPW2] at this
  have hQQ : (P - PW) * (P - PW) = P - PW := by
    rw [sub_mul, mul_sub, mul_sub, hP, hPPW, hPWP, hPW1]; abel
  have hQh : (P - PW)ᴴ = P - PW := by rw [conjTranspose_sub, hPh, hPW2]
  have hQτ : 0 ≤ ((P - PW) * τ).trace.re := by
    have e : ((P - PW) * τ).trace = ((P - PW)ᴴ * τ * (P - PW)).trace := by
      rw [hQh, Matrix.trace_mul_cycle, hQQ]
    rw [e]
    exact (Complex.nonneg_iff.1 (hτ.conjTranspose_mul_mul_same (P - PW)).trace_nonneg).1
  have e1 : (P * τ).trace.re = (PW * τ).trace.re + ((P - PW) * τ).trace.re := by
    rw [sub_mul, trace_sub, Complex.sub_re]; ring
  have e2 : ((1 - PW) * τ).trace.re = τ.trace.re - (PW * τ).trace.re := by
    rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
  linarith

end gen

section kron
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma expVal_kron (P : Matrix α α ℂ) (x : α × β → ℂ) :
    expVal (P ⊗ₖ (1 : Matrix β β ℂ)) x =
      (P * WildeQIT.partialTraceRight (vecMulVec x (star x))).trace.re := by
  unfold expVal
  congr 1
  simp only [dotProduct, mulVec, trace, diag, mul_apply, WildeQIT.partialTraceRight, of_apply,
    vecMulVec_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, Pi.star_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring

end kron
end AgnosticTNS.S4BB

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace AgnosticTNS.S4BB
open AgnosticTNS.P35 AgnosticTNS.S4BP AgnosticTNS.S4BA

set_option linter.unusedSectionVars false

section emb
variable {n d : ℕ}

lemma expVal_embed (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    (w : (Fin n → Fin d) → ℂ) :
    expVal (embedOp A X) w = (X * ptrace A (vecMulVec w (star w))).trace.re := by
  rw [ptrace_eq, ← expVal_reindex (ex d A) (embedOp A X) w, embed_sub, expVal_kron]
  rfl

lemma NN_ptrace (A : Finset (Fin n)) (w : (Fin n → Fin d) → ℂ) :
    NN w = (ptrace A (vecMulVec w (star w))).trace.re := by
  have := expVal_embed A 1 w
  rw [embed_one, Matrix.one_mul] at this
  rw [NN_eq, this]

end emb

section step
variable {n d : ℕ} {Ls : LearningSequence n}

set_option maxHeartbeats 800000 in
lemma step43 (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ) (η : ℝ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ) (run : Run d n Ls) (p : Fin Ls.L → ℕ)
    (hrun : run.IsValid p (rr G χ Ls))
    (hacc : run.IsAccurate p (vecMulVec ψ (star ψ)) (fun _ => η) η)
    (i : Fin Ls.L) (hc : p i < (Mset Ls run.R i).card) :
    NN (run.Kupto p i.val *ᵥ ψ) - 2 * η ≤ NN (run.Kupto p (i.val + 1) *ᵥ ψ) := by
  set K := run.Kupto p i.val with hKdef
  set M := Mset Ls run.R i with hM
  set U := run.U i with hU
  set E := embedOp M U with hE
  set Z := zeroProj (d := d) (M \ run.R i) with hZ
  have hK' : run.Kupto p (i.val + 1) = Z * E * K := by
    rw [Kupto_step, if_pos hc]
  obtain ⟨hRsub, hcard, hσpsd, hUU, W, hW, hvan⟩ := hrun.2.1 i hc
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hUU
  set Pz : Matrix (↥M → Fin d) (↥M → Fin d) ℂ := Matrix.diagonal fun y : ↥M → Fin d =>
    if ∀ q : ↥M, q.1 ∉ run.R i → (y q : ℕ) = 0 then (1 : ℂ) else 0 with hPz
  have hPzZ : embedOp M Pz = Z := embed_zero_eq M (run.R i)
  have hPzh : Pzᴴ = Pz := by
    rw [hPz, diagonal_conjTranspose]; congr 1; funext y
    by_cases h : ∀ q : ↥M, q.1 ∉ run.R i → (y q : ℕ) = 0 <;> simp [h]
  have hPzz : Pz * Pz = Pz := by
    rw [hPz, diagonal_mul_diagonal]; congr 1; funext y
    by_cases h : ∀ q : ↥M, q.1 ∉ run.R i → (y q : ℕ) = 0 <;> simp [h]
  set P := Uᴴ * Pz * U with hPdef
  have hPP : P * P = P := by
    calc P * P = Uᴴ * Pz * (U * Uᴴ) * Pz * U := by simp only [hPdef, Matrix.mul_assoc]
      _ = P := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc Uᴴ Pz Pz, hPzz]
  have hPh : Pᴴ = P := by
    rw [hPdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPzh,
      Matrix.mul_assoc]
  have hWP : W ≤ LinearMap.range P.mulVecLin := by
    intro v hv
    refine ⟨v, ?_⟩
    show P *ᵥ v = v
    have h1 : Pz *ᵥ (U *ᵥ v) = U *ᵥ v := by
      funext y
      rw [hPz, mulVec_diagonal]
      split_ifs with h
      · rw [one_mul]
      · rw [zero_mul]; symm
        apply hvan v hv y
        push Not at h
        obtain ⟨q, hq1, hq2⟩ := h
        exact ⟨q, hq1, hq2⟩
    rw [hPdef, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_mulVec, hUU, one_mulVec]
  have hPi : (Z * E)ᴴ * (Z * E) = embedOp M P := by
    rw [hPdef, embed_mul, embed_mul, ← embed_conjTranspose, hPzZ, conjTranspose_mul, zeroProj_herm]
    have hZZ : Z * Z = Z := zeroProj_idem _
    calc Eᴴ * Z * (Z * E) = Eᴴ * (Z * Z) * E := by simp only [Matrix.mul_assoc]
      _ = (embedOp M U)ᴴ * Z * embedOp M U := by rw [hZZ]
  set w := K *ᵥ ψ with hw
  set τ := ptrace M (vecMulVec w (star w)) with hτdef
  have hτeq : ptrace M (K * vecMulVec ψ (star ψ) * Kᴴ) = τ := by rw [conj_vmv]
  have hτpsd : τ.PosSemidef := by
    rw [hτdef, ptrace_vmv]; exact posSemidef_self_mul_conjTranspose _
  have hrank : τ.rank ≤ rr G χ Ls i := by
    rw [← hτeq]; exact rank_bound hd G χ Ls ψ hψ run p _ hrun i
  have hη : WildeQIT.traceNorm (τ - run.σhat i) ≤ η := by
    rw [← hτeq]; exact hacc.1 i hc
  have key := l43P τ (run.σhat i) hτpsd hσpsd (rr G χ Ls i) η hrank hη W hW P hPP hPh hWP
  have h1 : NN w = τ.trace.re := NN_ptrace M w
  have h2 : NN (run.Kupto p (i.val + 1) *ᵥ ψ) = (P * τ).trace.re := by
    rw [hK', ← mulVec_mulVec, NN_eq, expVal_mulVec, Matrix.mul_one, hPi, expVal_embed]
  rw [h2]
  linarith

end step
end AgnosticTNS.S4BB

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace AgnosticTNS.S4BB
open AgnosticTNS.P35 AgnosticTNS.S4BP AgnosticTNS.S4BA

set_option linter.unusedSectionVars false

section aux
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma NN_smul (c : ℂ) (x : ι → ℂ) : NN (c • x) = ‖c‖ ^ 2 * NN x := by
  simp only [NN, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma expVal_vmv (a x : ι → ℂ) : expVal (vecMulVec a (star a)) x = ‖star a ⬝ᵥ x‖ ^ 2 := by
  unfold expVal
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    star_dotProduct x a, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma dot_conjT (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]

lemma vmv_herm (a : ι → ℂ) : (vecMulVec a (star a)).IsHermitian := by
  unfold IsHermitian; rw [conjTranspose_vecMulVec, star_star]

end aux

section restr
variable {n d : ℕ}

lemma NN_zeroProj (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (u : (Fin n → Fin d) → ℂ) :
    NN (zeroProj (Finset.univ \ R) *ᵥ u) = NN (u ∘ pc R z0) := by
  rw [NN_eq, NN_eq, expVal_mulVec, zeroProj_herm,
    expVal_restrict R z0 _ _ (ZYZ_vanish R z0 hz0 1), ZYZ_sub R z0 hz0 1,
    submatrix_one _ (pc_inj R z0)]

lemma dot_restrict (R : Finset (Fin n)) (z0 : Fin d) (f g : (Fin n → Fin d) → ℂ)
    (hg : ∀ x, ¬ ZeroOff R z0 x → g x = 0) :
    star f ⬝ᵥ g = star (f ∘ pc R z0) ⬝ᵥ (g ∘ pc R z0) := by
  unfold dotProduct
  exact sum_restrict R z0 _ (fun x hx => by simp [hg x hx])

lemma zeroProj_pc (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (u : (Fin n → Fin d) → ℂ) :
    (zeroProj (Finset.univ \ R) *ᵥ u) ∘ pc R z0 = u ∘ pc R z0 := by
  funext b
  unfold zeroProj
  rw [Function.comp_apply, mulVec_diagonal, if_pos ((zp_iff R z0 hz0 _).2 (pc_zero R z0 b)),
    one_mul]
  rfl

end restr

section main
variable {n d : ℕ}

theorem prop47 (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (Ls : LearningSequence n) (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / (8 * Ls.L))
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ) (run : Run d n Ls)
    (hrun : run.IsValid (fun i => Nat.clog d (rr G χ Ls i)) (rr G χ Ls))
    (hacc : run.IsAccurate (fun i => Nat.clog d (rr G χ Ls i)) (vecMulVec ψ (star ψ))
      (fun _ => η) η) :
    WildeQIT.traceNorm (vecMulVec ψ (star ψ) -
        vecMulVec (run.psiHat (fun i => Nat.clog d (rr G χ Ls i)))
          (star (run.psiHat (fun i => Nat.clog d (rr G χ Ls i))))) ≤
      2 * Real.sqrt (2 * Ls.L * η) + 4 * Real.sqrt η := by
  set p : Fin Ls.L → ℕ := fun i => Nat.clog d (rr G χ Ls i) with hp
  have hψn : NN ψ = 1 := by
    simp only [TNSchi, TNS, Set.mem_iUnion, Set.mem_setOf_eq] at hψ
    obtain ⟨w, _, _, hw⟩ := hψ
    exact hw
  have hR : ∀ i, run.R i ⊆ Mset Ls run.R i := by
    intro i
    by_cases hc : p i < (Mset Ls run.R i).card
    · exact (hrun.2.1 i hc).1
    · exact le_of_eq (hrun.1 i (not_lt.1 hc))
  have hval : ∀ i, (Mset Ls run.R i).card ≤ p i → run.R i = Mset Ls run.R i := hrun.1
  have hL : (0 : ℝ) < Ls.L := by exact_mod_cast Ls.L_pos
  have hLη : 8 * Ls.L * η ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hη; linarith
  have hμt : ∀ t, t ≤ Ls.L → 1 - 2 * η * t ≤ NN (run.Kupto p t *ᵥ ψ) := by
    intro t
    induction t with
    | zero => intro _; rw [Kupto_zero, one_mulVec, hψn]; simp
    | succ t ih =>
      intro ht
      have ht' : t < Ls.L := by omega
      have ih := ih (by omega)
      by_cases hc : p ⟨t, ht'⟩ < (Mset Ls run.R ⟨t, ht'⟩).card
      · have := step43 hd G χ η ψ hψ run p hrun hacc ⟨t, ht'⟩ hc
        simp only at this
        push_cast
        linarith
      · have hs := Kupto_step run p ⟨t, ht'⟩
        rw [if_neg hc] at hs
        simp only at hs
        rw [hs]; push_cast; linarith
  obtain ⟨V, hV⟩ : ∃ V, V = run.Ucomp p := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      Z = zeroProj (Finset.univ \ run.R Ls.root) := ⟨_, rfl⟩
  have hK : run.Kupto p Ls.L = Z * V := by
    rw [hZ, hV, K_eq run p hR Ls.L, Qset_L run p hR hval, Uupto_L]
  have hVV : Vᴴ * V = 1 := by
    have := Uup_unit run p _ hrun Ls.L; rwa [Uupto_L, ← hV] at this
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hVV
  have hZZ : Z * Z = Z := by rw [hZ]; exact zeroProj_idem _
  have hZh : Zᴴ = Z := by rw [hZ]; exact zeroProj_herm _
  obtain ⟨z0, hz0⟩ : ∃ z0 : Fin d, (z0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = V *ᵥ ψ := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = NN (Z *ᵥ u) := ⟨_, rfl⟩
  have hμ : 1 - 2 * η * Ls.L ≤ μ := by
    have := hμt Ls.L le_rfl; rwa [hK, ← mulVec_mulVec, ← hu, ← hμdef] at this
  have hμ2 : 1 / 2 ≤ μ := by nlinarith
  have hμpos : 0 < μ := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = u ∘ pc (run.R Ls.root) z0 := ⟨_, rfl⟩
  have hμξ : μ = NN ξ := by rw [hμdef, hξ, hZ]; exact NN_zeroProj _ z0 hz0 u
  obtain ⟨Y, hY⟩ : ∃ Y, Y = V * vecMulVec ψ (star ψ) * Vᴴ := ⟨_, rfl⟩
  have hYv : Y = vecMulVec u (star u) := by rw [hY, conj_vmv, hu]
  have hX : run.Kupto p Ls.L * vecMulVec ψ (star ψ) * (run.Kupto p Ls.L)ᴴ = Z * Y * Z := by
    rw [hK, conjTranspose_mul, hZh, hY]; simp only [Matrix.mul_assoc]
  have hpt := ptrace_ZYZ (run.R Ls.root) z0 hz0 Y
  rw [← hZ] at hpt
  have hτ : ptrace (run.R Ls.root)
      (run.Kupto p Ls.L * vecMulVec ψ (star ψ) * (run.Kupto p Ls.L)ᴴ) = vecMulVec ξ (star ξ) := by
    rw [hX, hpt, hYv, hξ]; rfl

  obtain ⟨hτhpsd, hφhn, μh, hμh, hμmax⟩ := hrun.2.2
  have hφhN : NN run.φhat = 1 := hφhn
  have hμval : expVal run.τhat run.φhat = μh := by
    unfold expVal; rw [hμh, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have := NN_eq run.φhat; unfold expVal at this; rw [one_mulVec] at this
    rw [← this, hφhN, mul_one]
  have hD : (vecMulVec ξ (star ξ) - run.τhat).IsHermitian := (vmv_herm ξ).sub hτhpsd.1
  have htn : WildeQIT.traceNorm (vecMulVec ξ (star ξ) - run.τhat) ≤ η := by
    rw [← hτ]; exact hacc.2
  have hφD := herm_abs_le _ hD run.φhat
  have hξD := herm_abs_le _ hD ξ
  rw [hφhN, mul_one, expVal_sub, expVal_vmv, hμval] at hφD
  rw [expVal_sub, expVal_vmv, dot_self] at hξD
  have hnξ : ‖((NN ξ : ℝ) : ℂ)‖ ^ 2 = NN ξ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnξ, ← hμξ] at hξD
  have hξmax : expVal run.τhat ξ ≤ μh * μ := by rw [hμξ]; exact hμmax ξ
  have htn0 : 0 ≤ WildeQIT.traceNorm (vecMulVec ξ (star ξ) - run.τhat) :=
    (abs_nonneg _).trans hφD
  set s := ‖star ξ ⬝ᵥ run.φhat‖ ^ 2 with hs
  have hφ1 := (abs_le.1 hφD).1
  have hξ1 := (abs_le.1 hξD).2
  have hμh : μ - η ≤ μh := by
    have h3 : μ ^ 2 - η * μ ≤ μh * μ := by nlinarith
    have h4 : (μ - η) * μ ≤ μh * μ := by nlinarith
    exact le_of_mul_le_mul_right h4 hμpos
  have hsμ : μ - 2 * η ≤ s := by linarith

  obtain ⟨padφ, hpad⟩ : ∃ f : (Fin n → Fin d) → ℂ, f = fun x =>
      if ∀ i, i ∉ run.R Ls.root → (x i : ℕ) = 0 then run.φhat (fun a => x a.1) else 0 :=
    ⟨_, rfl⟩
  have hZpad : Z *ᵥ padφ = padφ := by
    funext x
    rw [hZ]; unfold zeroProj; rw [mulVec_diagonal]
    simp only [hpad]
    by_cases h : ∀ i, i ∉ run.R Ls.root → (x i : ℕ) = 0
    · rw [if_pos (fun q hq => h q (Finset.mem_sdiff.1 hq).2), one_mul]
    · rw [if_neg (fun hq => h fun i hi => hq i (by simp [hi])), zero_mul, if_neg h]
  have h2 : padφ ∘ pc (run.R Ls.root) z0 = run.φhat := by
    funext a
    simp only [Function.comp_apply, hpad]
    rw [if_pos (fun i hi => (congrArg Fin.val (pc_zero _ z0 a i hi)).trans hz0), pc_restr]
  have hpadvan : ∀ x, ¬ ZeroOff (run.R Ls.root) z0 x → padφ x = 0 := by
    intro x hx
    rw [hpad]; simp only
    rw [if_neg]
    intro h; apply hx; intro i hi; exact Fin.ext ((h i hi).trans hz0.symm)
  have hψhat : run.psiHat p = Vᴴ *ᵥ padφ := by rw [hV, hpad]; rfl
  have hVh : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hVV'
  have hψhn : NN (Vᴴ *ᵥ padφ) = 1 := by
    rw [NN_unitary _ hVh, ← hZpad, hZ, NN_zeroProj _ z0 hz0, h2, hφhN]
  set c : ℂ := (((Real.sqrt μ)⁻¹ : ℝ) : ℂ) with hc
  have hcn : ‖c‖ ^ 2 = 1 / μ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hμpos.le, one_div]
  set ψs := c • (Vᴴ *ᵥ (Z *ᵥ u)) with hψs
  have hψsn : NN ψs = 1 := by
    rw [hψs, NN_smul, hcn, NN_unitary _ hVh, ← hμdef]; field_simp
  have hZu : star u ⬝ᵥ (Z *ᵥ u) = ((μ : ℝ) : ℂ) := by
    have : star u ⬝ᵥ (Z *ᵥ u) = star (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) := by
      rw [← dot_conjT, hZh, mulVec_mulVec, hZZ]
    rw [this, dot_self, hμdef]
  have hov1 : star ψ ⬝ᵥ ψs = c * ((μ : ℝ) : ℂ) := by
    rw [hψs, dotProduct_smul, smul_eq_mul, dot_conjT, ← hu, hZu]
  have hov1n : ‖star ψ ⬝ᵥ ψs‖ ^ 2 = μ := by
    rw [hov1, norm_mul, mul_pow, hcn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
  have hov2 : star ψs ⬝ᵥ (Vᴴ *ᵥ padφ) = star c * (star ξ ⬝ᵥ run.φhat) := by
    rw [hψs, star_smul, smul_dotProduct, smul_eq_mul, ← dot_conjT (Vᴴ),
      conjTranspose_conjTranspose, mulVec_mulVec, hVV', one_mulVec,
      dot_restrict (run.R Ls.root) z0 _ _ hpadvan, h2, hZ, zeroProj_pc _ z0 hz0, ← hξ]
  have hov2n : ‖star ψs ⬝ᵥ (Vᴴ *ᵥ padφ)‖ ^ 2 = s / μ := by
    rw [hov2, norm_mul, mul_pow, norm_star, hcn, hs]; ring
  have t1 := pure_bound ψ ψs hψn hψsn
  have t2 := pure_bound ψs (Vᴴ *ᵥ padφ) hψsn hψhn
  rw [hov1n] at t1
  rw [hov2n] at t2
  have e1 : Real.sqrt (1 - μ) ≤ Real.sqrt (2 * Ls.L * η) := Real.sqrt_le_sqrt (by linarith)
  have e2 : 1 - s / μ ≤ 4 * η := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hμpos]
    nlinarith
  have e3 : Real.sqrt (1 - s / μ) ≤ 2 * Real.sqrt η := by
    calc Real.sqrt (1 - s / μ) ≤ Real.sqrt (4 * η) := Real.sqrt_le_sqrt e2
      _ = 2 * Real.sqrt η := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [hψhat]
  have tri := tn_tri (vecMulVec ψ (star ψ) - vecMulVec ψs (star ψs))
    (vecMulVec ψs (star ψs) - vecMulVec (Vᴴ *ᵥ padφ) (star (Vᴴ *ᵥ padφ)))
  rw [sub_add_sub_cancel] at tri
  linarith

end main
end AgnosticTNS.S4BB

open AgnosticTNS in
theorem solution {n d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (Ls : LearningSequence n) (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / (8 * Ls.L))
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ) (run : Run d n Ls)
    (hrun : run.IsValid (fun i => Nat.clog d (rr G χ Ls i)) (rr G χ Ls))
    (hacc : run.IsAccurate (fun i => Nat.clog d (rr G χ Ls i)) (vecMulVec ψ (star ψ))
      (fun _ => η) η) :
    WildeQIT.traceNorm (vecMulVec ψ (star ψ) -
        vecMulVec (run.psiHat (fun i => Nat.clog d (rr G χ Ls i)))
          (star (run.psiHat (fun i => Nat.clog d (rr G χ Ls i))))) ≤
      2 * Real.sqrt (2 * Ls.L * η) + 4 * Real.sqrt η :=
  AgnosticTNS.S4BB.prop47 hd G χ Ls η hη0 hη ψ hψ run hrun hacc
