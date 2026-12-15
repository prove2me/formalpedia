-- Prove2me | solution 1 for HolevoCQ.sec6_bounds
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:22:27.763591+00:00
-- url     : https://prove2.me/submissions/2f8db45d-4a8b-4769-be76-7784e6485a76

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_ee.hex_7f.Def_HolevoCQ_tensorPowMat
import Definitions.hex_c9.hex_7d.Def_HolevoCQ_wordState
import Definitions.hex_1d.hex_c8.Def_HolevoCQ_wordProb
import Definitions.hex_9b.hex_50.Def_HolevoCQ_avgState
import Definitions.hex_ef.hex_af.Def_HolevoCQ_typProj
import Definitions.hex_ec.hex_4f.Def_HolevoCQ_condTypProj

open QAlgorithms HolevoCQ
open scoped Matrix Kronecker ComplexOrder

private lemma cfc_isHermitian_eq {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    cfc f ρ = (hρ.eigenvectorUnitary : Matrix D D ℂ) *
      Matrix.diagonal (fun i => (f (hρ.eigenvalues i) : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix D D ℂ)ᴴ := by
  rw [hρ.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]

private lemma posSemidef_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).PosSemidef := by
  induction n with
  | zero =>
    have h1 : wordState S 0 u = 1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp [wordState]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → D) ≃ D × (Fin n → D) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    have hkron : (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).PosSemidef :=
      (hS (u 0)).kronecker (ih (fun i => u i.succ))
    have hEq : wordState S (n + 1) u =
        (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).submatrix e e := by
      ext a b
      simp [wordState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e, Fin.prod_univ_succ]
    rw [hEq]
    exact hkron.submatrix e

private lemma posSemidef_avgState {A D : Type} [Fintype A] [Fintype D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef)
    (π : A → ℝ) (hπ : ∀ i, 0 ≤ π i) :
    (avgState S π).PosSemidef := by
  classical
  unfold avgState
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have h0 : (0 : ℂ) ≤ ((π a : ℝ) : ℂ) := by exact_mod_cast hπ a
    exact ((hS a).smul h0).add ih

private lemma tensorPowMat_eq_wordState {D : Type} (ρ : Matrix D D ℂ) (n : ℕ) :
    tensorPowMat ρ n = wordState (fun _ : Unit => ρ) n (fun _ => ()) := by
  rfl

private lemma posSemidef_window_upper {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (lo hi : ℝ) (hhi : 0 ≤ hi) :
    (((hi : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      windowProj M lo hi * M * windowProj M lo hi).PosSemidef := by
  set ind : ℝ → ℝ := Set.indicator (Set.Ioo lo hi) (fun _ => (1 : ℝ))
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hPspec : windowProj M lo hi = U * Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ)) * Uᴴ :=
    cfc_isHermitian_eq hM ind
  have hMspec : M = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hM.spectral_theorem
  have hPMP : windowProj M lo hi * M * windowProj M lo hi =
      U * Matrix.diagonal (fun i => ((ind (hM.eigenvalues i) * hM.eigenvalues i *
        ind (hM.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    have hstep : windowProj M lo hi * M * windowProj M lo hi =
        (U * Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ)) * Uᴴ) :=
      congrArg₂ (· * ·) (congrArg₂ (· * ·) hPspec hMspec) hPspec
    rw [hstep]
    calc U * Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.mul_one, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((ind (hM.eigenvalues i) * hM.eigenvalues i *
            ind (hM.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
          simp [Matrix.diagonal_mul_diagonal]
  have h1 : (((hi : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
      U * Matrix.diagonal (fun _ : ι => ((hi : ℝ) : ℂ)) * Uᴴ := by
    have hd : Matrix.diagonal (fun _ : ι => ((hi : ℝ) : ℂ)) = ((hi : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hsub : (((hi : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) - windowProj M lo hi * M * windowProj M lo hi =
      U * Matrix.diagonal (fun i => ((hi - ind (hM.eigenvalues i) * hM.eigenvalues i *
        ind (hM.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    rw [h1, hPMP, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hsub]
  have hdiag : (Matrix.diagonal (fun i => ((hi - ind (hM.eigenvalues i) * hM.eigenvalues i *
      ind (hM.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hreal : 0 ≤ hi - ind (hM.eigenvalues i) * hM.eigenvalues i * ind (hM.eigenvalues i) := by
      by_cases hx : hM.eigenvalues i ∈ Set.Ioo lo hi
      · simp only [ind, Set.indicator_of_mem hx, one_mul, mul_one]
        linarith [hx.2]
      · simp only [ind, Set.indicator_of_notMem hx, zero_mul, sub_zero]
        exact hhi
    exact_mod_cast hreal
  exact hdiag.mul_mul_conjTranspose_same U

private lemma trace_window_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (lo hi : ℝ) (hlo : 0 < lo) :
    (windowProj M lo hi).trace.re ≤ M.trace.re * lo⁻¹ := by
  have hMh : M.IsHermitian := hM.isHermitian
  set ind : ℝ → ℝ := Set.indicator (Set.Ioo lo hi) (fun _ => (1 : ℝ))
  set U : Matrix ι ι ℂ := (hMh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
  have hPspec : windowProj M lo hi = U * Matrix.diagonal (fun i => (ind (hMh.eigenvalues i) : ℂ)) * Uᴴ :=
    cfc_isHermitian_eq hMh ind
  have hMspec : M = U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hMh.spectral_theorem
  have htrP : (windowProj M lo hi).trace.re = ∑ i, ind (hMh.eigenvalues i) := by
    rw [hPspec, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have htrM : M.trace.re = ∑ i, hMh.eigenvalues i := by
    conv_lhs => rw [hMspec]
    rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp
  rw [htrP, htrM]
  have hmul : lo * ∑ i, ind (hMh.eigenvalues i) ≤ ∑ i, hMh.eigenvalues i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hmem : hMh.eigenvalues i ∈ Set.Ioo lo hi
    · simp only [ind, Set.indicator_of_mem hmem, mul_one]
      exact hmem.1.le
    · simp only [ind, Set.indicator_of_notMem hmem, mul_zero]
      exact hM.eigenvalues_nonneg i
  calc ∑ i, ind (hMh.eigenvalues i)
      = (lo * ∑ i, ind (hMh.eigenvalues i)) * lo⁻¹ := by field_simp [hlo.ne']
    _ ≤ (∑ i, hMh.eigenvalues i) * lo⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hlo.le)

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D]
    [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (π : A → ℝ)
    (hπ : π ∈ stdSimplex ℝ A) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (∑ u : Fin n → A, ((wordProb π n u : ℝ) : ℂ) • wordState S n u =
        tensorPowMat (avgState S π) n) ∧
      ((((2 : ℝ) ^ (-((n : ℝ) * (vnEntropy (avgState S π) - δ))) : ℝ) : ℂ) • 1 -
          typProj S π n δ * tensorPowMat (avgState S π) n * typProj S π n δ).PosSemidef ∧
      ∀ u : Fin n → A, (condTypProj S π n δ u).trace.re ≤
        (wordState S n u).trace.re * (2 : ℝ) ^ ((n : ℝ) * (∑ i, π i * vnEntropy (S i) + δ)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wordProb, wordState,
      tensorPowMat, avgState, Matrix.of_apply, Complex.ofReal_prod]
    trans ∑ u : Fin n → A, ∏ l : Fin n, (((π (u l) : ℝ) : ℂ) * S (u l) (a l) (b l))
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.prod_mul_distrib]
    · exact (Fintype.prod_sum (fun (l : Fin n) (x : A) => ((π x : ℝ) : ℂ) * S x (a l) (b l))).symm
  · have havg : (avgState S π).PosSemidef :=
      posSemidef_avgState S (fun i => (hS i).1) π hπ.1
    have hpow : (tensorPowMat (avgState S π) n).PosSemidef := by
      rw [tensorPowMat_eq_wordState]
      exact posSemidef_wordState (fun _ : Unit => avgState S π) (fun _ => havg) n _
    exact posSemidef_window_upper (tensorPowMat (avgState S π) n) hpow.isHermitian _ _
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  · intro u
    have hu : (wordState S n u).PosSemidef :=
      posSemidef_wordState S (fun i => (hS i).1) n u
    have hlo : 0 < (2 : ℝ) ^ (-((n : ℝ) * (∑ i, π i * vnEntropy (S i) + δ))) :=
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
    have htr := trace_window_le (wordState S n u) hu
      ((2 : ℝ) ^ (-((n : ℝ) * (∑ i, π i * vnEntropy (S i) + δ))))
      ((2 : ℝ) ^ (-((n : ℝ) * (∑ i, π i * vnEntropy (S i) - δ)))) hlo
    have hinv : ((2 : ℝ) ^ (-((n : ℝ) * (∑ i, π i * vnEntropy (S i) + δ))))⁻¹ =
        (2 : ℝ) ^ ((n : ℝ) * (∑ i, π i * vnEntropy (S i) + δ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    simpa only [condTypProj, hinv] using htr
