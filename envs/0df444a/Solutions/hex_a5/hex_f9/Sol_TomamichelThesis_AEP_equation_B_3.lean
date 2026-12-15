-- Prove2me | solution 1 for TomamichelThesis.AEP.equation_B_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:11:49.987037+00:00
-- url     : https://prove2.me/submissions/f8185675-c63d-4ad5-99dc-6c93294688d2

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology
open TomamichelThesis.AEP

noncomputable section

namespace B3

def conjAlg {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1) :
    Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ where
  toFun M := U * M * Uᴴ
  map_one' := by simp [hR]
  map_mul' a b := by
    have h2 : U * a * Uᴴ * (U * b * Uᴴ) = U * a * (Uᴴ * U) * b * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [h2, hL]; simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, hR]

lemma spec_sub {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1)
    (s : ι → ℝ) (x : ℝ)
    (hx : x ∈ spectrum ℝ (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ)) : ∃ i, s i = x := by
  by_contra hne
  push Not at hne
  refine hx ?_
  show IsUnit (algebraMap ℝ (Matrix ι ι ℂ) x - _)
  have hUu : IsUnit U := ⟨⟨U, Uᴴ, hR, hL⟩, rfl⟩
  have hUu' : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hL, hR⟩, rfl⟩
  have : algebraMap ℝ (Matrix ι ι ℂ) x - U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i => ((x : ℂ) - (s i : ℂ))) * Uᴴ := by
    have h1 : algebraMap ℝ (Matrix ι ι ℂ) x = U * Matrix.diagonal (fun _ => (x : ℂ)) * Uᴴ := by
      have : Matrix.diagonal (fun _ : ι => (x : ℂ)) = algebraMap ℝ (Matrix ι ι ℂ) x := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Matrix.diagonal_apply, hij, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      rw [this, Algebra.algebraMap_eq_smul_one]; simp [hR]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [this]
  refine (hUu.mul ?_).mul hUu'
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  refine IsUnit.mk0 _ ?_
  intro h0
  apply hne i
  have : (x : ℂ) = (s i : ℂ) := sub_eq_zero.mp h0
  exact_mod_cast this.symm

lemma cfc_conj {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1)
    (s : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (s i) : ℂ)) * Uᴴ := by
  set A := U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ with hA
  have hAh : IsSelfAdjoint A := by
    show star A = A
    have : (Matrix.diagonal (fun i => (s i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
    simp [hA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, this]
  classical
  let S : Finset ℝ := Finset.univ.image s
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ i, p.eval (s i) = f (s i) := by
    intro i
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) f Function.injective_id.injOn
      (Finset.mem_image_of_mem s (Finset.mem_univ i))
    simpa [p] using this
  have h1 : cfc f A = cfc (fun x => p.eval x) A := by
    apply cfc_congr
    intro x hx
    obtain ⟨i, hi⟩ := spec_sub U hL hR s x hx
    subst hi; exact (hp i).symm
  rw [h1, cfc_polynomial p A hAh]
  have h2 : A = conjAlg U hL hR ((Matrix.diagonalAlgHom ℝ : (ι → ℂ) →ₐ[ℝ] Matrix ι ι ℂ) (fun i => (s i : ℂ))) := by
    simp [conjAlg, hA]
  rw [h2, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
  have h3 : ∀ j, Polynomial.aeval ((s j : ℝ) : ℂ) p = ((f (s j) : ℝ) : ℂ) := fun j => by
    rw [← hp j]; exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (s j) p
  simp [conjAlg, h3]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma spec_dec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℂ) (μ : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ ∧ (∀ i, μ i = hA.eigenvalues i) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ), hA.eigenvalues, ?_, ?_, ?_, fun _ => rfl⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl

lemma spec_dec_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ (U : Matrix ι ι ℂ) (μ : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ ∧ (∀ i, 0 ≤ μ i) := by
  obtain ⟨U, μ, h1, h2, h3, h4⟩ := spec_dec hA.isHermitian
  exact ⟨U, μ, h1, h2, h3, fun i => by rw [h4]; exact hA.eigenvalues_nonneg i⟩

/-- tensor product of a family -/
def tP {n : ℕ} (M : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

lemma tensorPow_eq (A : Matrix ι ι ℂ) (n : ℕ) : tensorPow A n = tP (fun _ : Fin n => A) := rfl

lemma tP_mul {n : ℕ} (A B : Fin n → Matrix ι ι ℂ) :
    tP A * tP B = tP (fun j => A j * B j) := by
  ext y y''
  simp only [tP, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (b : ι) => A j (y j) b * B j b (y'' j))]

lemma tP_conjTranspose {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (tP A)ᴴ = tP (fun j => (A j)ᴴ) := by
  ext y y'
  simp [tP, Matrix.conjTranspose_apply, star_prod]

lemma tP_one {n : ℕ} : tP (fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext y y'
  simp only [tP, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : y = y'
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (funext h'))]

lemma tP_diag {n : ℕ} (v : Fin n → ι → ℂ) :
    tP (fun j => diagonal (v j)) = diagonal (fun y => ∏ j, v j (y j)) := by
  ext y y'
  simp only [tP, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : y = y'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ y' j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma tP_trace {n : ℕ} (M : Fin n → Matrix ι ι ℂ) : (tP M).trace = ∏ j, (M j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tP, Matrix.of_apply]
  rw [Fintype.prod_sum (fun j (b : ι) => M j b b)]

lemma tP_mulVec {n : ℕ} (M : Matrix ι ι ℂ) (v : ι → ℂ) (x : Fin n → ι) :
    (tensorPow M n *ᵥ (fun y => ∏ j, v (y j))) x = ∏ j, (M *ᵥ v) (x j) := by
  simp only [Matrix.mulVec, dotProduct, tensorPow, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (b : ι) => M (x j) b * v b)]

/-- conjugation of a diagonal by tensor-power unitary -/
lemma tP_conj {n : ℕ} (U : Matrix ι ι ℂ) (d : Fin n → ι → ℂ) :
    tP (fun j => U * diagonal (d j) * Uᴴ) =
      tP (fun _ : Fin n => U) * diagonal (fun y => ∏ j, d j (y j)) * (tP (fun _ : Fin n => U))ᴴ := by
  rw [tP_conjTranspose, ← tP_diag, tP_mul, tP_mul]

lemma tP_unit {n : ℕ} (U : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1) :
    (tP (fun _ : Fin n => U))ᴴ * tP (fun _ : Fin n => U) = 1 ∧
    tP (fun _ : Fin n => U) * (tP (fun _ : Fin n => U))ᴴ = 1 := by
  rw [tP_conjTranspose, tP_mul, tP_mul, hL, hR]
  exact ⟨tP_one, tP_one⟩

lemma cfc_tP_mult {n : ℕ} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (f : ℝ → ℝ)
    (hf : ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → f (∏ j, x j) = ∏ j, f (x j)) :
    cfc f (tensorPow A n) = tensorPow (cfc f A) n := by
  obtain ⟨U, μ, hL, hR, hdec, hμ⟩ := spec_dec_psd hA
  obtain ⟨hWL, hWR⟩ := tP_unit (n := n) U hL hR
  have e1 : tensorPow A n = tP (fun _ : Fin n => U) *
      diagonal (fun y => (((∏ j, μ (y j) : ℝ)) : ℂ)) * (tP (fun _ : Fin n => U))ᴴ := by
    rw [tensorPow_eq]
    conv_lhs => rw [hdec]
    rw [tP_conj]
    congr 2; funext y; push_cast; rfl
  have e2 : cfc f A = U * diagonal (fun i => ((f (μ i) : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hdec]
    exact cfc_conj U hL hR μ f
  rw [e1, cfc_conj _ hWL hWR, tensorPow_eq, e2, tP_conj]
  refine congrArg (fun D => tP (fun _ : Fin n => U) * D * (tP (fun _ : Fin n => U))ᴴ)
    (congrArg diagonal (funext fun y => ?_))
  rw [hf _ (fun j => hμ _)]; push_cast; rfl

lemma psd_factor {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∃ C : Matrix ι ι ℂ, A = Cᴴ * C := by
  obtain ⟨U, μ, hL, hR, hdec, hμ⟩ := spec_dec_psd hA
  refine ⟨diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) * Uᴴ, ?_⟩
  have hd : (diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)))ᴴ =
      diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd]
  calc A = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ := hdec
    _ = U * (diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) *
          diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ))) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        refine congrArg (fun D => U * D * Uᴴ) (congrArg diagonal (funext fun i => ?_))
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ i)]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma psd_cfc {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    (cfc f A).PosSemidef := by
  obtain ⟨U, μ, hL, hR, hdec, hμ⟩ := spec_dec_psd hA
  rw [hdec, cfc_conj U hL hR μ f]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  show (0 : ℂ) ≤ ((f (μ i) : ℝ) : ℂ)
  exact_mod_cast hf _ (hμ i)

lemma trace_mul_psd {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ∃ t : ℝ, 0 ≤ t ∧ (P * Q).trace = (t : ℂ) := by
  obtain ⟨C, hC⟩ := psd_factor hP
  have h1 : (P * Q).trace = (C * Q * Cᴴ).trace := by
    rw [hC, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (C * Q * Cᴴ).PosSemidef := hQ.mul_mul_conjTranspose_same C
  have h3 := h2.trace_nonneg
  refine ⟨(C * Q * Cᴴ).trace.re, ?_, ?_⟩
  · exact (Complex.nonneg_iff.mp h3).1
  · rw [h1]; apply Complex.ext; simp
    exact (Complex.nonneg_iff.mp h3).2.symm
end B3
namespace B3
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ind (x : ℝ) : ℝ := if x = 0 then (0 : ℝ) else 1

lemma suppProj_eq (A : Matrix ι ι ℂ) : suppProj A = cfc ind A := rfl

/-- `B * (1 - Π_B) = 0` and `Π_B = K * B`. -/
lemma suppProj_facts {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    B * (1 - suppProj B) = 0 ∧ ∃ K : Matrix ι ι ℂ, suppProj B = K * B := by
  obtain ⟨U, μ, hL, hR, hdec, -⟩ := spec_dec hB
  have e2 : suppProj B = U * diagonal (fun i => ((ind (μ i) : ℝ) : ℂ)) * Uᴴ := by
    rw [suppProj_eq]
    conv_lhs => rw [hdec]
    exact cfc_conj U hL hR μ ind
  have key : ∀ D E : Matrix ι ι ℂ, (U * D * Uᴴ) * (U * E * Uᴴ) = U * (D * E) * Uᴴ := by
    intro D E
    calc (U * D * Uᴴ) * (U * E * Uᴴ) = U * D * (Uᴴ * U) * E * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * E) * Uᴴ := by rw [hL]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  constructor
  · rw [Matrix.mul_sub, Matrix.mul_one, e2]
    conv_lhs => rw [hdec]
    rw [key, Matrix.diagonal_mul_diagonal, sub_eq_zero]
    refine congrArg (fun D => U * D * Uᴴ) (congrArg diagonal (funext fun i => ?_))
    unfold ind; split_ifs with h <;> simp [h]
  · refine ⟨U * diagonal (fun i => (((μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ, ?_⟩
    rw [e2]
    conv_rhs => rw [hdec]
    rw [key, Matrix.diagonal_mul_diagonal]
    refine congrArg (fun D => U * D * Uᴴ) (congrArg diagonal (funext fun i => ?_))
    unfold ind; split_ifs with h
    · simp [h]
    · push_cast; rw [inv_mul_cancel₀]; exact_mod_cast h

lemma suppLE_mul_suppProj {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (h : SuppLE A B) :
    A * suppProj B = A := by
  have h0 := (suppProj_facts hB).1
  have h1 : A * (1 - suppProj B) = 0 := by
    ext i j
    have hv : B *ᵥ (fun k => (1 - suppProj B) k j) = 0 := by
      funext i'
      have := congrFun (congrFun h0 i') j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have := congrFun (h _ hv) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

lemma tensorPow_mul (X Y : Matrix ι ι ℂ) (n : ℕ) :
    tensorPow X n * tensorPow Y n = tensorPow (X * Y) n := by
  rw [tensorPow_eq, tensorPow_eq, tP_mul, tensorPow_eq]

lemma tensorPow_trace (X : Matrix ι ι ℂ) (n : ℕ) : (tensorPow X n).trace = X.trace ^ n := by
  rw [tensorPow_eq, tP_trace]; simp

lemma tensorPow_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (n : ℕ) : (tensorPow A n).PosSemidef := by
  obtain ⟨C, hC⟩ := psd_factor hA
  rw [hC, ← tensorPow_mul]
  have : tensorPow Cᴴ n = (tensorPow C n)ᴴ := by
    rw [tensorPow_eq, tensorPow_eq, tP_conjTranspose]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma ind_mult {n : ℕ} (x : Fin n → ℝ) : ind (∏ j, x j) = ∏ j, ind (x j) := by
  unfold ind
  by_cases h : ∃ j, x j = 0
  · obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, if_pos rfl]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  · push Not at h
    rw [if_neg (Finset.prod_ne_zero_iff.mpr fun j _ => h j)]
    rw [Finset.prod_eq_one]; intro j _; simp [h j]

lemma suppProj_tensorPow {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (n : ℕ) :
    suppProj (tensorPow A n) = tensorPow (suppProj A) n := by
  rw [suppProj_eq, suppProj_eq]
  exact cfc_tP_mult hA ind (fun x _ => ind_mult x)

lemma suppLE_tensorPow {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) (h : SuppLE A B) (n : ℕ) :
    SuppLE (tensorPow A n) (tensorPow B n) := by
  intro w hw
  have e : tensorPow A n = tensorPow A n * suppProj (tensorPow B n) := by
    rw [suppProj_tensorPow hB, tensorPow_mul, suppLE_mul_suppProj hB.isHermitian h]
  obtain ⟨K, hK⟩ := (suppProj_facts (tensorPow_psd hB n).isHermitian).2
  rw [e, hK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
  simp

lemma not_suppLE_tensorPow {A B : Matrix ι ι ℂ} (h : ¬ SuppLE A B) (n : ℕ) (hn : 0 < n) :
    ¬ SuppLE (tensorPow A n) (tensorPow B n) := by
  unfold SuppLE at h
  push Not at h
  obtain ⟨v, hBv, hAv⟩ := h
  intro hS
  have h1 : tensorPow B n *ᵥ (fun y => ∏ j, v (y j)) = 0 := by
    funext x
    rw [tP_mulVec, hBv]
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp
    omega
  have h2 := hS _ h1
  obtain ⟨a, ha⟩ : ∃ a, (A *ᵥ v) a ≠ 0 := by
    by_contra hc; push Not at hc; exact hAv (funext hc)
  have h3 := congrFun h2 (fun _ => a)
  rw [tP_mulVec] at h3
  simp at h3
  exact ha h3.1

lemma log_prod_id {n : ℕ} (x : Fin n → ℝ) :
    Real.logb 2 (∏ j, x j) = ∑ k, ∏ j, (if j = k then Real.logb 2 (x j) else ind (x j)) := by
  by_cases h : ∃ j, x j = 0
  · obtain ⟨j0, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j0) hj, Real.logb_zero]
    symm; apply Finset.sum_eq_zero; intro k _
    apply Finset.prod_eq_zero (Finset.mem_univ j0)
    split_ifs <;> simp [hj, ind]
  · push Not at h
    rw [Real.logb_prod _ _ (fun j _ => h j)]
    apply Finset.sum_congr rfl; intro k _
    have : ∀ j, (if j = k then Real.logb 2 (x j) else ind (x j)) =
        if j = k then Real.logb 2 (x k) else 1 := by
      intro j; split_ifs with hjk
      · rw [hjk]
      · simp [ind, h j]
    simp_rw [this]
    rw [Finset.prod_ite_eq' Finset.univ k (fun _ => Real.logb 2 (x k))]
    simp

lemma cfc_log_tensorPow {n : ℕ} {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    cfc (Real.logb 2) (tensorPow B n) =
      ∑ k : Fin n, tP (fun j => if j = k then cfc (Real.logb 2) B else suppProj B) := by
  obtain ⟨U, μ, hL, hR, hdec, hμ⟩ := spec_dec_psd hB
  obtain ⟨hWL, hWR⟩ := tP_unit (n := n) U hL hR
  have e1 : tensorPow B n = tP (fun _ : Fin n => U) *
      diagonal (fun y => (((∏ j, μ (y j) : ℝ)) : ℂ)) * (tP (fun _ : Fin n => U))ᴴ := by
    rw [tensorPow_eq]
    conv_lhs => rw [hdec]
    rw [tP_conj]
    congr 2; funext y; push_cast; rfl
  have e2 : cfc (Real.logb 2) B = U * diagonal (fun i => ((Real.logb 2 (μ i) : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hdec]
    exact cfc_conj U hL hR μ _
  have e3 : suppProj B = U * diagonal (fun i => ((ind (μ i) : ℝ) : ℂ)) * Uᴴ := by
    rw [suppProj_eq]
    conv_lhs => rw [hdec]
    exact cfc_conj U hL hR μ ind
  have e4 : ∀ k : Fin n, tP (fun j => if j = k then cfc (Real.logb 2) B else suppProj B) =
      tP (fun _ : Fin n => U) * diagonal (fun y => ∏ j,
        (if j = k then ((Real.logb 2 (μ (y j)) : ℝ) : ℂ) else ((ind (μ (y j)) : ℝ) : ℂ))) *
        (tP (fun _ : Fin n => U))ᴴ := by
    intro k
    refine Eq.trans ?_ (tP_conj U (fun j i =>
      if j = k then ((Real.logb 2 (μ i) : ℝ) : ℂ) else ((ind (μ i) : ℝ) : ℂ)))
    congr 1; funext j
    by_cases hjk : j = k
    · simp only [if_pos hjk]; exact e2
    · simp only [if_neg hjk]; exact e3
  simp_rw [e4]
  rw [← Finset.sum_mul, ← Finset.mul_sum, e1, cfc_conj _ hWL hWR]
  congr 2
  ext y y'
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_apply]
  split_ifs with hyy
  · rw [log_prod_id]; push_cast
    apply Finset.sum_congr rfl; intro k _
    apply Finset.prod_congr rfl; intro j _
    split_ifs <;> rfl
  · simp

lemma trace_log_tensorPow {n : ℕ} {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) (h : SuppLE A B)
    (hA : A.trace = 1) :
    (tensorPow A n * cfc (Real.logb 2) (tensorPow B n)).trace =
      (n : ℂ) * (A * cfc (Real.logb 2) B).trace := by
  rw [cfc_log_tensorPow hB, Matrix.mul_sum, Matrix.trace_sum]
  have : ∀ k : Fin n, (tensorPow A n * tP (fun j => if j = k then cfc (Real.logb 2) B else suppProj B)).trace
      = (A * cfc (Real.logb 2) B).trace := by
    intro k
    rw [tensorPow_eq, tP_mul, tP_trace]
    have : ∀ j : Fin n, (A * if j = k then cfc (Real.logb 2) B else suppProj B).trace =
        if j = k then (A * cfc (Real.logb 2) B).trace else 1 := by
      intro j; split_ifs
      · rfl
      · rw [suppLE_mul_suppProj hB.isHermitian h, hA]
    simp_rw [this]
    rw [Finset.prod_ite_eq' Finset.univ k (fun _ => (A * cfc (Real.logb 2) B).trace)]
    simp
  simp_rw [this]
  simp

lemma log2E_pow (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : log2E (t ^ n) = ((n : ℝ) : EReal) * log2E t := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [log2E]
  · rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      rw [zero_pow hn.ne']
      simp only [log2E, le_refl, if_true]
      rw [EReal.coe_mul_bot_of_pos (by exact_mod_cast hn)]
    · have hp : 0 < t ^ n := pow_pos hpos n
      simp only [log2E, not_le.mpr hp, not_le.mpr hpos, if_false]
      rw [← EReal.coe_mul, Real.logb_pow]

lemma suppLE_refl' (A : Matrix ι ι ℂ) : SuppLE A A := fun _ h => h

end B3

open B3 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (α : ℝ) (hα : 0 ≤ α) (h1 : α = 1 → A.trace = 1) (n : ℕ) :
    renyi α (tensorPow A n) (tensorPow B n) = ((n : ℝ) : EReal) * renyi α A B := by
  have e0 : tensorPow A 0 = tensorPow B 0 := by ext x y; simp [tensorPow]
  by_cases h0 : α = 0
  · subst h0
    simp only [renyi, if_true]
    rw [suppProj_tensorPow hA, tensorPow_mul, tensorPow_trace]
    obtain ⟨t, ht, hte⟩ := trace_mul_psd
      (psd_cfc hA ind (fun x _ => by unfold ind; split_ifs <;> norm_num)) hB
    rw [← suppProj_eq] at hte
    rw [hte, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
    exact log2E_pow t ht n
  by_cases h1' : α = 1
  · subst h1'
    have htr := h1 rfl
    simp only [renyi, if_neg one_ne_zero, if_true]
    by_cases hS : SuppLE A B
    · have hSn := suppLE_tensorPow hB hS n
      unfold relEnt; rw [if_pos hS, if_pos hSn]
      rw [← EReal.coe_mul]; congr 1
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_log_tensorPow hB hS htr,
        trace_log_tensorPow hA (suppLE_refl' A) htr, Matrix.mul_sub, Matrix.trace_sub]
      simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero]
      ring
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        unfold relEnt; rw [if_neg hS, e0, if_pos (suppLE_refl' _)]; simp
      · unfold relEnt; rw [if_neg hS, if_neg (not_suppLE_tensorPow hS n hn)]
        rw [EReal.coe_mul_bot_of_pos (by exact_mod_cast hn)]
  · simp only [renyi, if_neg h0, if_neg h1']
    have hpowA : cfc (fun x : ℝ => x ^ α) (tensorPow A n) =
        tensorPow (cfc (fun x : ℝ => x ^ α) A) n :=
      cfc_tP_mult hA _ (fun x hx => (Real.finset_prod_rpow _ _ (fun j _ => hx j) α).symm)
    have hpowB : cfc (fun x : ℝ => x ^ (1 - α)) (tensorPow B n) =
        tensorPow (cfc (fun x : ℝ => x ^ (1 - α)) B) n :=
      cfc_tP_mult hB _ (fun x hx => (Real.finset_prod_rpow _ _ (fun j _ => hx j) (1 - α)).symm)
    obtain ⟨t, ht, hte⟩ := trace_mul_psd
      (psd_cfc hA (fun x : ℝ => x ^ α) (fun x hx => Real.rpow_nonneg hx _))
      (psd_cfc hB (fun x : ℝ => x ^ (1 - α)) (fun x hx => Real.rpow_nonneg hx _))
    have hval : log2E (cfc (fun x : ℝ => x ^ α) (tensorPow A n) *
          cfc (fun x : ℝ => x ^ (1 - α)) (tensorPow B n)).trace.re =
        ((n : ℝ) : EReal) * log2E (cfc (fun x : ℝ => x ^ α) A *
          cfc (fun x : ℝ => x ^ (1 - α)) B).trace.re := by
      rw [hpowA, hpowB, tensorPow_mul, tensorPow_trace, hte, ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_re]
      exact log2E_pow t ht n
    rw [hval]
    by_cases hc : 1 < α ∧ ¬ SuppLE A B
    · rw [if_pos hc]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rw [if_neg (by rw [e0]; exact fun h => h.2 (suppLE_refl' _))]; simp
      · rw [if_pos ⟨hc.1, not_suppLE_tensorPow hc.2 n hn⟩,
          EReal.coe_mul_bot_of_pos (by exact_mod_cast hn)]
    · have hc' : ¬ (1 < α ∧ ¬ SuppLE (tensorPow A n) (tensorPow B n)) := by
        rintro ⟨ha, hs⟩
        apply hs
        apply suppLE_tensorPow hB _ n
        by_contra hh; exact hc ⟨ha, hh⟩
      rw [if_neg hc, if_neg hc']
      exact mul_left_comm _ _ _
