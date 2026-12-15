-- Prove2me | solution 1 for LindenReversibility.relEntEnt_local_unitary
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:54:28.270307+00:00
-- url     : https://prove2.me/submissions/b68a1b0a-7407-45ec-9908-ec873b18f634

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_da.hex_b1.Def_QAlgorithms_Papers_Independent_Information100_P56
import Definitions.hex_32.hex_b4.Def_LindenReversibility_relEntEnt

open QAlgorithms (IsDensityMatrix)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open scoped Matrix ENNReal ComplexOrder

noncomputable section

namespace LRHelp

lemma unit_L {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma unit_R {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

def conjAlg {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ where
  toFun M := U * M * Uᴴ
  map_one' := by simp [unit_R hU]
  map_mul' a b := by
    have h2 : U * a * Uᴴ * (U * b * Uᴴ) = U * a * (Uᴴ * U) * b * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [h2, unit_L hU]; simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, unit_R hU]

lemma spec_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (s : ι → ℝ) (x : ℝ)
    (hx : x ∈ spectrum ℝ (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ)) : ∃ i, s i = x := by
  by_contra hne
  push Not at hne
  refine hx ?_
  show IsUnit (algebraMap ℝ (Matrix ι ι ℂ) x - _)
  have hUu : IsUnit U := ⟨⟨U, Uᴴ, unit_R hU, unit_L hU⟩, rfl⟩
  have hUu' : IsUnit Uᴴ := ⟨⟨Uᴴ, U, unit_L hU, unit_R hU⟩, rfl⟩
  have : algebraMap ℝ (Matrix ι ι ℂ) x - U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i => ((x : ℂ) - (s i : ℂ))) * Uᴴ := by
    have h1 : algebraMap ℝ (Matrix ι ι ℂ) x = U * Matrix.diagonal (fun _ => (x : ℂ)) * Uᴴ := by
      have : Matrix.diagonal (fun _ : ι => (x : ℂ)) = algebraMap ℝ (Matrix ι ι ℂ) x := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Matrix.diagonal_apply, hij, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      rw [this, Algebra.algebraMap_eq_smul_one]; simp [unit_R hU]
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

lemma cfc_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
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
    obtain ⟨i, hi⟩ := spec_sub U hU s x hx
    subst hi; exact (hp i).symm
  rw [h1, cfc_polynomial p A hAh]
  have h2 : A = conjAlg U hU ((Matrix.diagonalAlgHom ℝ : (ι → ℂ) →ₐ[ℝ] Matrix ι ι ℂ) (fun i => (s i : ℂ))) := by
    simp [conjAlg, hA]
  rw [h2, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
  have h3 : ∀ j, Polynomial.aeval ((s j : ℝ) : ℂ) p = ((f (s j) : ℝ) : ℂ) := fun j => by
    rw [← hp j]; exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (s j) p
  simp [conjAlg, h3]


lemma herm_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ∃ V ∈ Matrix.unitaryGroup ι ℂ, ∃ s : ι → ℝ,
      A = V * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ), hA.eigenvectorUnitary.2, hA.eigenvalues, ?_⟩
  conv_lhs => rw [hA.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]

lemma cfc_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (W * A * Wᴴ) = W * cfc f A * Wᴴ := by
  obtain ⟨V, hV, s, rfl⟩ := herm_decomp A hA
  have hWV : W * V ∈ Matrix.unitaryGroup ι ℂ := Submonoid.mul_mem _ hW hV
  have h1 : W * (V * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ) * Wᴴ =
      (W * V) * Matrix.diagonal (fun i => (s i : ℂ)) * (W * V)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
  rw [h1, cfc_conj _ hWV, cfc_conj _ hV, Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

end LRHelp

namespace LRHelp

lemma kr_eq {α β γ δ : Type*} (X : Matrix α β ℂ) (Y : Matrix γ δ ℂ) :
    Matrix.kronecker X Y = Matrix.kroneckerMap (· * ·) X Y := rfl

lemma unitary_of {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (h1 : W * Wᴴ = 1) : W ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; simpa [Matrix.star_eq_conjTranspose] using h1

lemma kron_unitary {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (U : Matrix B B ℂ) (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (V : Matrix C C ℂ) (hV : V ∈ Matrix.unitaryGroup C ℂ) :
    Matrix.kronecker U V ∈ Matrix.unitaryGroup (B × C) ℂ := by
  apply unitary_of
  rw [kr_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, unit_R hU, unit_R hV]
  simp

lemma conjT_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  apply unitary_of; rw [Matrix.conjTranspose_conjTranspose]; exact unit_L hU

lemma density_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (hA : IsDensityMatrix A) :
    IsDensityMatrix (U * A * Uᴴ) := by
  refine ⟨hA.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_cycle, unit_L hU, Matrix.one_mul]; exact hA.2

lemma sep_conj {B C : Type*} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C]
    [Nonempty C]
    (U : Matrix B B ℂ) (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (V : Matrix C C ℂ) (hV : V ∈ Matrix.unitaryGroup C ℂ) (σ : Matrix (B × C) (B × C) ℂ)
    (hσ : QAlgorithms.Entanglement.IsSeparableDensity σ) :
    QAlgorithms.Entanglement.IsSeparableDensity
      (Matrix.kronecker U V * σ * (Matrix.kronecker U V)ᴴ) := by
  obtain ⟨q, w, A, Bm, hw, hw1, hAB, rfl⟩ := hσ
  refine ⟨q, w, fun j => U * A j * Uᴴ, fun j => V * Bm j * Vᴴ, hw, hw1,
    fun j => ⟨density_conj U hU _ (hAB j).1, density_conj V hV _ (hAB j).2⟩, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kr_eq]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

lemma sep_herm {B C : Type*} [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (σ : Matrix (B × C) (B × C) ℂ)
    (hσ : QAlgorithms.Entanglement.IsSeparableDensity σ) : σ.IsHermitian := by
  obtain ⟨q, w, A, Bm, hw, hw1, hAB, rfl⟩ := hσ
  classical
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hA := (hAB j).1.1.1
  have hB := (hAB j).2.1.1
  rw [Matrix.conjTranspose_smul, kr_eq, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]
  simp

lemma back_vec {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : Wᴴ *ᵥ (W *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, unit_L hW, Matrix.one_mulVec]

lemma conj_mulVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    (W * X * Wᴴ) *ᵥ v = 0 ↔ X *ᵥ (Wᴴ *ᵥ v) = 0 := by
  have e : (W * X * Wᴴ) *ᵥ v = W *ᵥ (X *ᵥ (Wᴴ *ᵥ v)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e]
  constructor
  · intro h
    have := congrArg (fun y => Wᴴ *ᵥ y) h
    simp only [Matrix.mulVec_zero] at this
    rwa [back_vec W hW] at this
  · intro h; rw [h, Matrix.mulVec_zero]

lemma ker_conj_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (X Y : Matrix ι ι ℂ) :
    LinearMap.ker (W * X * Wᴴ).mulVecLin ≤ LinearMap.ker (W * Y * Wᴴ).mulVecLin ↔
      LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin := by
  constructor
  · intro h v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hv' : (W * X * Wᴴ) *ᵥ (W *ᵥ v) = 0 := by
      rw [conj_mulVec_zero W hW, back_vec W hW]; exact hv
    have := h (show W *ᵥ v ∈ LinearMap.ker (W * X * Wᴴ).mulVecLin by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv')
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rwa [conj_mulVec_zero W hW, back_vec W hW] at this
  · intro h v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [conj_mulVec_zero W hW] at hv ⊢
    have := h (show Wᴴ *ᵥ v ∈ LinearMap.ker X.mulVecLin by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv)
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using this

lemma relEntropy_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    LindenReversibility.relEntropy (W * ρ * Wᴴ) (W * σ * Wᴴ) =
      LindenReversibility.relEntropy ρ σ := by
  unfold LindenReversibility.relEntropy
  rw [ker_conj_iff W hW]
  split_ifs
  · congr 2
    rw [cfc_unitary_conj W hW ρ hρ, cfc_unitary_conj W hW σ hσ]
    have : W * cfc (fun x : ℝ => x * Real.log x) ρ * Wᴴ - W * ρ * Wᴴ * (W * cfc Real.log σ * Wᴴ)
        = W * (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ) * Wᴴ := by
      have e : W * ρ * Wᴴ * (W * cfc Real.log σ * Wᴴ) = W * (ρ * cfc Real.log σ) * Wᴴ := by
        calc W * ρ * Wᴴ * (W * cfc Real.log σ * Wᴴ)
            = W * ρ * (Wᴴ * W) * cfc Real.log σ * Wᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [unit_L hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [e, Matrix.mul_sub, Matrix.sub_mul]
    rw [this, Matrix.trace_mul_cycle, unit_L hW, Matrix.one_mul]
  · rfl

end LRHelp

open LRHelp in
theorem solution {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
    (U : Matrix B B ℂ) (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (V : Matrix C C ℂ) (hV : V ∈ Matrix.unitaryGroup C ℂ)
    (ρ : Matrix (B × C) (B × C) ℂ) (hρ : IsDensityMatrix ρ)
    (W : Matrix A A ℂ) (hW : W ∈ Matrix.unitaryGroup A ℂ)
    (ρA : Matrix A A ℂ) (hρA : IsDensityMatrix ρA) :
    LindenReversibility.relEntEnt (Matrix.kronecker U V * ρ * (Matrix.kronecker U V)ᴴ) =
        LindenReversibility.relEntEnt ρ ∧
      entropy (W * ρA * Wᴴ) = entropy ρA := by
  constructor
  · set X := Matrix.kronecker U V with hX
    have hXu : X ∈ Matrix.unitaryGroup (B × C) ℂ := kron_unitary U hU V hV
    have hρh : ρ.IsHermitian := hρ.1.1
    unfold LindenReversibility.relEntEnt
    apply le_antisymm
    · refine le_iInf₂ fun σ hσ => ?_
      rw [← relEntropy_conj X hXu ρ σ hρh (sep_herm σ hσ)]
      exact iInf₂_le (X * σ * Xᴴ) (sep_conj U hU V hV σ hσ)
    · refine le_iInf₂ fun σ hσ => ?_
      have hσ' := sep_conj Uᴴ (conjT_unitary U hU) Vᴴ (conjT_unitary V hV) σ hσ
      have hk : Matrix.kronecker Uᴴ Vᴴ = Xᴴ := by rw [hX, kr_eq, kr_eq, Matrix.conjTranspose_kronecker]
      rw [hk, Matrix.conjTranspose_conjTranspose] at hσ'
      have hσeq : σ = X * (Xᴴ * σ * X) * Xᴴ := by
        calc σ = (X * Xᴴ) * σ * (X * Xᴴ) := by rw [unit_R hXu]; simp
          _ = _ := by simp only [Matrix.mul_assoc]
      calc (⨅ σ', ⨅ (_ : QAlgorithms.Entanglement.IsSeparableDensity σ'),
              LindenReversibility.relEntropy ρ σ')
          ≤ LindenReversibility.relEntropy ρ (Xᴴ * σ * X) := iInf₂_le _ hσ'
        _ = LindenReversibility.relEntropy (X * ρ * Xᴴ) (X * (Xᴴ * σ * X) * Xᴴ) :=
            (relEntropy_conj X hXu ρ _ hρh (sep_herm _ hσ')).symm
        _ = _ := by rw [← hσeq]
  · unfold entropy
    rw [cfc_unitary_conj W hW ρA hρA.1.1, Matrix.trace_mul_cycle, unit_L hW, Matrix.one_mul]
