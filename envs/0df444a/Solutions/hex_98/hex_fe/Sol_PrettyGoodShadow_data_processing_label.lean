-- Prove2me | solution 1 for PrettyGoodShadow.data_processing_label
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:22:35.756671+00:00
-- url     : https://prove2.me/submissions/e9ddc768-e932-4c0f-a44b-faf776ddbc9a

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_22.hex_da.Def_QAlgorithms_Papers_Independent_Dependency50_P21
import Definitions.hex_b5.hex_a7.Def_DimFreeShadow_recoveryEffect
import Definitions.hex_a0.hex_e6.Def_PrettyGoodShadow_labelRelEntropy
import Theorems.hex_34.hex_f6.Thm_QAlgorithms_Papers_Independent_Support50_P17_relativeEntropy_sum_le
import Definitions.hex_c0.hex_0e.Def_PrettyGoodShadow_pgmEffect

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder MatrixOrder

open PrettyGoodShadow
open DimFreeShadow (ensembleState)
open ShadowTomography.UpperBound (tensorPow)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)

namespace P31

/-- The scalar kernel `u ↦ (u + t)⁻¹` on `u ≠ 0`, `0 ↦ 0`. -/
noncomputable def fk (t u : ℝ) : ℝ := if u = 0 then 0 else (u + t)⁻¹

theorem integrableOn_inv_sq (m : ℝ) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => ((m + t) ^ 2)⁻¹) (Set.Ioi 0) := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -(m + t)⁻¹) (Set.Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.inv₀ (by fun_prop)
    simp; linarith
  refine integrableOn_Ioi_deriv_of_nonneg (l := 0) hcont (fun t ht => ?_) (fun t ht => by positivity) ?_
  · have hpos : m + t ≠ 0 := by have : (0:ℝ) < t := ht; linarith
    exact (((hasDerivAt_id t).const_add m).inv hpos).neg.congr_deriv
      (by simp only [id, neg_div, neg_neg, one_div])
  · have : Tendsto (fun t : ℝ => (m + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using this.neg

theorem fk_nonneg (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ fk t u := by
  unfold fk; split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (by linarith)

theorem integrableOn_fk_mul (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntegrableOn (fun t : ℝ => fk t u * fk t v) (Set.Ioi 0) := by
  by_cases hu0 : u = 0
  · simp [fk, hu0]
  by_cases hv0 : v = 0
  · simp [fk, hv0]
  have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  set m := min u v with hmdef
  have hm : 0 < m := lt_min hu' hv'
  refine (integrableOn_inv_sq m hm).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    simp only [fk, hu0, hv0, if_false]
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    have ht' : (0 : ℝ) < t := ht
    simp only [fk, hu0, hv0, if_false, Real.norm_eq_abs]
    have h1 : 0 < u + t := by linarith
    have h2 : 0 < v + t := by linarith
    have h3 : 0 < m + t := by linarith
    rw [abs_of_nonneg (by positivity)]
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    have hmu : m + t ≤ u + t := by linarith [min_le_left u v]
    have hmv : m + t ≤ v + t := by linarith [min_le_right u v]
    nlinarith

theorem integral_fk_sq (u : ℝ) (hu : 0 ≤ u) :
    ∫ t in Set.Ioi (0 : ℝ), u * (fk t u * fk t u) = if u = 0 then 0 else 1 := by
  by_cases hu0 : u = 0
  · simp [fk, hu0]
  have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  rw [if_neg hu0]
  have hcont : ContinuousWithinAt (fun t : ℝ => -(u * (u + t)⁻¹)) (Set.Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.inv₀ (by fun_prop)
    simp; linarith
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(u * (u + t)⁻¹)) (u * (fk t u * fk t u)) t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hpos : u + t ≠ 0 := by linarith
    refine ((((hasDerivAt_id t).const_add u).inv hpos).const_mul u).neg.congr_deriv ?_
    simp only [fk, hu0, if_false, id]
    field_simp
  have hint : IntegrableOn (fun t : ℝ => u * (fk t u * fk t u)) (Set.Ioi 0) :=
    (integrableOn_fk_mul u u hu hu).const_mul u
  have hlim : Tendsto (fun t : ℝ => -(u * (u + t)⁻¹)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (u + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using (this.const_mul u).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  field_simp
  ring


section Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cfc_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (f : ℝ → ℝ) :
    cfc f S = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => ((f (hS.eigenvalues k) : ℝ) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hS.cfc_eq f]
  rfl

theorem shiftInv_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (t : ℝ) :
    shiftInv S t = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => ((fk t (hS.eigenvalues k) : ℝ) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold shiftInv
  rw [cfc_spec S hS]
  rfl

theorem suppProj_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    suppProj S = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => (((if hS.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold suppProj
  rw [cfc_spec S hS]

theorem self_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => ((hS.eigenvalues k : ℝ) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hS.spectral_theorem]
  rfl

theorem U_star_mul (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_star_mul_self _

theorem U_mul_star (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix ι ι ℂ) * star (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_mul_star_self _

theorem conj_apply (U : Matrix ι ι ℂ) (g : ι → ℂ) (a b : ι) :
    (U * diagonal g * star U) a b = ∑ k, U a k * g k * star (U b k) := by
  simp only [mul_apply, diagonal_apply, Matrix.star_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem conj_apply' (U M : Matrix ι ι ℂ) (a b : ι) :
    (U * M * star U) a b = ∑ k, ∑ l, U a k * M k l * star (U b l) := by
  simp only [mul_apply, Matrix.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Entry formula for the integrand of `D_S`. -/
theorem integrand_apply (S X : Matrix ι ι ℂ) (hS : S.IsHermitian) (t : ℝ) (a b : ι) :
    (shiftInv S t * X * shiftInv S t) a b =
      ∑ k, ∑ l, ((hS.eigenvectorUnitary : Matrix ι ι ℂ) a k *
        (star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * X * (hS.eigenvectorUnitary : Matrix ι ι ℂ)) k l *
        star ((hS.eigenvectorUnitary : Matrix ι ι ℂ) b l)) *
        (((fk t (hS.eigenvalues k) * fk t (hS.eigenvalues l) : ℝ)) : ℂ) := by
  set U : Matrix ι ι ℂ := (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  set d : ι → ℂ := fun k => ((fk t (hS.eigenvalues k) : ℝ) : ℂ)
  set Y := star U * X * U
  rw [shiftInv_spec S hS t]
  have e : U * diagonal d * star U * X * (U * diagonal d * star U) =
      U * (diagonal d * Y * diagonal d) * star U := by
    simp only [Y, Matrix.mul_assoc]
  rw [e, conj_apply']
  have hD : ∀ k l, (diagonal d * Y * diagonal d) k l = d k * Y k l * d l := by
    intro k l; rw [mul_diagonal, diagonal_mul]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [hD]
  simp only [d, Complex.ofReal_mul]
  ring

theorem integrable_integrand (S X : Matrix ι ι ℂ) (hS : S.PosSemidef) (a b : ι) :
    IntegrableOn (fun t : ℝ => (shiftInv S t * X * shiftInv S t) a b) (Set.Ioi 0) := by
  simp_rw [integrand_apply S X hS.isHermitian]
  refine integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => ?_))
  refine Integrable.const_mul ?_ _
  exact (integrableOn_fk_mul _ _ (hS.eigenvalues_nonneg k) (hS.eigenvalues_nonneg l)).ofReal

theorem integral_integrand (S X : Matrix ι ι ℂ) (hS : S.PosSemidef) (a b : ι) :
    ∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * X * shiftInv S t) a b =
      ∑ k, ∑ l, ((hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) a k *
        (star (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) * X *
          (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) k l *
        star ((hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) b l)) *
        (((∫ t in Set.Ioi (0 : ℝ), fk t (hS.isHermitian.eigenvalues k) *
          fk t (hS.isHermitian.eigenvalues l) : ℝ)) : ℂ) := by
  simp_rw [integrand_apply S X hS.isHermitian]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ =>
    ((integrableOn_fk_mul _ _ (hS.eigenvalues_nonneg k) (hS.eigenvalues_nonneg l)).ofReal.const_mul _)))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_finset_sum _ (fun l _ =>
    ((integrableOn_fk_mul _ _ (hS.eigenvalues_nonneg k) (hS.eigenvalues_nonneg l)).ofReal.const_mul _))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [integral_const_mul, integral_complex_ofReal]

theorem divS_self (S : Matrix ι ι ℂ) (hS : S.PosSemidef) : divS S S = suppProj S := by
  set hH := hS.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set lam := hH.eigenvalues with hlam
  have hY : star U * S * U = diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [self_spec S hH]
    rw [show star U * (U * diagonal (fun k => ((lam k : ℝ) : ℂ)) * star U) * U =
      (star U * U) * diagonal (fun k => ((lam k : ℝ) : ℂ)) * (star U * U) by
        simp only [Matrix.mul_assoc]]
    rw [U_star_mul S hH, Matrix.one_mul, Matrix.mul_one]
  ext a b
  unfold divS
  rw [integral_integrand S S hS a b, suppProj_spec S hH, conj_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single k]
  · rw [show (star (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) * S *
        (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) = star U * S * U from rfl, hY,
      diagonal_apply_eq]
    have hi := integral_fk_sq (lam k) (hS.eigenvalues_nonneg k)
    rw [integral_const_mul] at hi
    have hc : ((lam k : ℝ) : ℂ) * (((∫ t in Set.Ioi (0 : ℝ), fk t (lam k) * fk t (lam k)) : ℝ) : ℂ) =
        (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_mul, hi]
    calc U a k * ((lam k : ℝ) : ℂ) * star (U b k) *
          (((∫ t in Set.Ioi (0 : ℝ), fk t (lam k) * fk t (lam k)) : ℝ) : ℂ)
        = U a k * (((lam k : ℝ) : ℂ) *
            (((∫ t in Set.Ioi (0 : ℝ), fk t (lam k) * fk t (lam k)) : ℝ) : ℂ)) * star (U b k) := by
          ring
      _ = U a k * (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ) * star (U b k) := by rw [hc]
  · intro l _ hl
    rw [show (star (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) * S *
        (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) = star U * S * U from rfl, hY,
      diagonal_apply_ne _ (Ne.symm hl)]
    simp
  · simp

theorem shiftInv_isHermitian (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (t : ℝ) :
    (shiftInv S t).IsHermitian := by
  rw [shiftInv_spec S hS t]
  apply isHermitian_mul_mul_conjTranspose
  simp [IsHermitian, diagonal_conjTranspose]

theorem integrand_posSemidef (S X : Matrix ι ι ℂ) (hS : S.IsHermitian) (hX : X.PosSemidef)
    (t : ℝ) : (shiftInv S t * X * shiftInv S t).PosSemidef := by
  have h := hX.conjTranspose_mul_mul_same (shiftInv S t)
  rwa [(shiftInv_isHermitian S hS t).eq] at h

theorem divS_isHermitian (S X : Matrix ι ι ℂ) (hS : S.IsHermitian) (hX : X.IsHermitian) :
    (divS S X).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, divS]
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext t
  have hQ : (shiftInv S t * X * shiftInv S t).IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul (shiftInv S t) hX
    rwa [(shiftInv_isHermitian S hS t).eq] at this
  have := congrFun (congrFun hQ a) b
  rw [conjTranspose_apply] at this
  simpa using this

theorem divS_posSemidef (S X : Matrix ι ι ℂ) (hS : S.PosSemidef) (hX : X.PosSemidef) :
    (divS S X).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨divS_isHermitian S X hS.isHermitian hX.isHermitian, fun v => ?_⟩
  have hq : star v ⬝ᵥ (divS S X *ᵥ v) = ∫ t in Set.Ioi (0 : ℝ),
      star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v) := by
    have hI : ∀ a b, IntegrableOn (fun t : ℝ => star (v a) *
        ((shiftInv S t * X * shiftInv S t) a b * v b)) (Set.Ioi 0) :=
      fun a b => ((integrable_integrand S X hS a b).mul_const _).const_mul _
    simp only [dotProduct, mulVec, divS, Pi.star_apply]
    calc ∑ a, star (v a) * ∑ b, (∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * X * shiftInv S t) a b) * v b
        = ∑ a, ∑ b, star (v a) * ((∫ t in Set.Ioi (0 : ℝ),
            (shiftInv S t * X * shiftInv S t) a b) * v b) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ a, ∑ b, ∫ t in Set.Ioi (0 : ℝ), star (v a) *
            ((shiftInv S t * X * shiftInv S t) a b * v b) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [integral_const_mul, integral_mul_const]
      _ = ∑ a, ∫ t in Set.Ioi (0 : ℝ), ∑ b, star (v a) *
            ((shiftInv S t * X * shiftInv S t) a b * v b) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [integral_finset_sum _ (fun b _ => hI a b)]
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ b, star (v a) *
            ((shiftInv S t * X * shiftInv S t) a b * v b) := by
          rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hI a b))]
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ a, star (v a) *
            ∑ b, (shiftInv S t * X * shiftInv S t) a b * v b := by
          simp_rw [Finset.mul_sum]
  rw [hq]
  have hnn : ∀ t, 0 ≤ star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v) := fun t =>
    ((posSemidef_iff_dotProduct_mulVec.mp (integrand_posSemidef S X hS.isHermitian hX t)).2 v)
  have hre : ∀ t, star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v) =
      (((star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v)).re : ℝ) : ℂ) := by
    intro t
    have h := Complex.nonneg_iff.mp (hnn t)
    apply Complex.ext
    · simp
    · simp [← h.2]
  have hfun : (fun t : ℝ => star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v)) =
      fun t : ℝ => (((star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v)).re : ℝ) : ℂ) :=
    funext hre
  rw [hfun, integral_complex_ofReal]
  apply Complex.zero_le_real.mpr
  apply integral_nonneg
  intro t
  exact (Complex.nonneg_iff.mp (hnn t)).1

theorem divS_sum {Y : Type} [Fintype Y] (S : Matrix ι ι ℂ) (hS : S.PosSemidef)
    (X : Y → Matrix ι ι ℂ) : divS S (∑ y, X y) = ∑ y, divS S (X y) := by
  ext a b
  rw [Matrix.sum_apply]
  unfold divS
  rw [← integral_finset_sum _ (fun y _ => integrable_integrand S (X y) hS a b)]
  congr 1
  funext t
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]

theorem trace_mul_posSemidef_nonneg (M P : Matrix ι ι ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem posSemidef_finset_sum' {Y : Type} (s : Finset Y) (A : Y → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- If `c R ≤ B` with `c > 0`, then `R` lives on the support of `B`: `Tr(Π_B R) = Tr R`. -/
theorem trace_suppProj_mul (B R : Matrix ι ι ℂ) (hB : B.PosSemidef) (hR : R.PosSemidef) (c : ℝ)
    (hc : 0 < c) (hle : (B - (c : ℂ) • R).PosSemidef) : (suppProj B * R).trace = R.trace := by
  set hH := hB.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set lam := hH.eigenvalues with hlam
  set G := star U * R * U with hG
  have hY : star U * B * U = diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [self_spec B hH]
    rw [show star U * (U * diagonal (fun k => ((lam k : ℝ) : ℂ)) * star U) * U =
      (star U * U) * diagonal (fun k => ((lam k : ℝ) : ℂ)) * (star U * U) by
        simp only [Matrix.mul_assoc]]
    rw [U_star_mul B hH, Matrix.one_mul, Matrix.mul_one]
  have hGpsd : G.PosSemidef := by
    have := hR.conjTranspose_mul_mul_same U
    simpa [hG, Matrix.star_eq_conjTranspose] using this
  have hDpsd : (star U * (B - (c : ℂ) • R) * U).PosSemidef := by
    have := hle.conjTranspose_mul_mul_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  have hzero : ∀ k, lam k = 0 → G k k = 0 := by
    intro k hk
    have h1 : 0 ≤ (star U * (B - (c : ℂ) • R) * U) k k := hDpsd.diag_nonneg
    have e : star U * (B - (c : ℂ) • R) * U = star U * B * U - (c : ℂ) • G := by
      rw [hG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, hY, Matrix.sub_apply, diagonal_apply_eq, hk, Matrix.smul_apply, smul_eq_mul] at h1
    have h2 : 0 ≤ G k k := hGpsd.diag_nonneg
    have h1' := Complex.nonneg_iff.mp h1
    have h2' := Complex.nonneg_iff.mp h2
    simp only [Complex.ofReal_zero, zero_sub, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_im, Complex.mul_im, add_zero] at h1'
    apply Complex.ext
    · have : c * (G k k).re ≤ 0 := by linarith [h1'.1]
      have : (G k k).re ≤ 0 := by
        by_contra hcon; push_neg at hcon; nlinarith
      simp only [Complex.zero_re]; linarith [h2'.1]
    · simp only [Complex.zero_im]; exact h2'.2.symm
  have htrR : R.trace = ∑ k, G k k := by
    have : G.trace = R.trace := by
      rw [hG, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U_mul_star B hH, Matrix.one_mul]
    rw [← this]; rfl
  have htrP : (suppProj B * R).trace = ∑ k, (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ) * G k k := by
    rw [suppProj_spec B hH]
    rw [show U * diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * star U * R =
        U * (diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * (star U * R)) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [show diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * star U * R * U =
        diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * G by
      rw [hG]; simp only [Matrix.mul_assoc]]
    simp [Matrix.trace, diagonal_mul]
  rw [htrP, htrR]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : lam k = 0
  · rw [hzero k hk]; simp
  · simp [hk]

end Spectral

section Tensor

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

def tprod (A : Fin T → Matrix d d ℂ) : Matrix (Fin T → d) (Fin T → d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprod_mul (A B : Fin T → Matrix d d ℂ) :
    tprod A * tprod B = tprod (fun i => A i * B i) := by
  ext x z
  simp only [tprod, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tprod_conjTranspose (A : Fin T → Matrix d d ℂ) :
    (tprod A)ᴴ = tprod (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprod, conjTranspose_apply, star_prod]

theorem tprod_posSemidef (A : Fin T → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprod A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprod A = (tprod B)ᴴ * tprod B := by
    rw [tprod_conjTranspose, tprod_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprod (A : Fin T → Matrix d d ℂ) : (tprod A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprod]
  exact (Fintype.prod_sum (fun i (a : d) => A i a a)).symm

theorem tensorPow_eq_tprod (ρ : Matrix d d ℂ) : tensorPow ρ T = tprod (fun _ => ρ) := rfl

end Tensor

theorem part_two {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (p : L → ℝ) (n : ℕ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (hp : ∀ x, 0 ≤ p x)
    (_hsum : ∑ x, p x = 1) :
    (∀ y, (pgmEffect p ρ n y).PosSemidef) ∧
    ∑ y, pgmEffect p ρ n y = suppProj (ensembleState p ρ n) ∧
    (∀ x, 0 < p x → (∀ y, 0 ≤ pgmLaw p ρ n x y) ∧ ∑ y, pgmLaw p ρ n x y = 1) := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : ∀ x, (tensorPow (ρ x) n).trace = 1 := fun x => by
    rw [tensorPow_eq_tprod, trace_tprod]; simp [(hρ x).2]
  have hpR : ∀ x, ((p x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (hR x).smul (Complex.zero_le_real.mpr (hp x))
  set B := ensembleState p ρ n with hBdef
  have hB : B.PosSemidef := by
    rw [hBdef]; unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  have hM : ∀ y, (pgmEffect p ρ n y).PosSemidef := fun y => divS_posSemidef B _ hB (hpR y)
  have hsumM : ∑ y, pgmEffect p ρ n y = suppProj B := by
    unfold pgmEffect
    rw [← divS_sum B hB, ← divS_self B hB]
    rfl
  refine ⟨hM, hsumM, fun x hx => ⟨fun y => ?_, ?_⟩⟩
  · unfold pgmLaw obs
    exact (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg _ _ (hM y) (hR x))).1
  · unfold pgmLaw obs
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsumM]
    have hle : (B - ((p x : ℝ) : ℂ) • tensorPow (ρ x) n).PosSemidef := by
      have e : B - ((p x : ℝ) : ℂ) • tensorPow (ρ x) n =
          ∑ y ∈ Finset.univ.erase x, (p y : ℂ) • tensorPow (ρ y) n := by
        rw [hBdef]; unfold ensembleState
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), add_sub_cancel_left]
      rw [e]
      exact posSemidef_finset_sum' _ _ (fun y _ => hpR y)
    rw [trace_suppProj_mul B _ hB (hR x) (p x) hx hle, hRtr x]
    simp

end P31

namespace DPL

theorem trace_conj {n : Type} [Fintype n] [DecidableEq n] (U D : Matrix n n ℂ) (hU : star U * U = 1) :
    (U * D * star U).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem supported_scale {ι : Type} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℂ) (a b : ℝ)
    (hab : b = 0 → a = 0) : IsSupported ((a : ℂ) • R) ((b : ℂ) • R) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  by_cases hb : b = 0
  · rw [hab hb]; simp
  · rw [Matrix.smul_mulVec] at hv ⊢
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have : R *ᵥ v = 0 := (smul_eq_zero.mp hv).resolve_left hb'
    rw [this, smul_zero]

theorem relEnt_scale {ι : Type} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℂ) (hR : R.PosSemidef)
    (htr : R.trace = 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    relativeEntropy ((a : ℂ) • R) ((b : ℂ) • R) = ((a * Real.log (a / b) : ℝ) : EReal) := by
  classical
  unfold relativeEntropy
  rw [if_pos (supported_scale R a b hab)]
  congr 1
  rcases eq_or_lt_of_le ha with h0 | hpos
  · subst h0
    simp only [Complex.ofReal_zero, zero_smul, zero_mul, sub_zero, zero_mul]
    rw [cfc_apply_zero]
    simp
  · have hbpos : 0 < b := by
      rcases eq_or_lt_of_le hb with h | h
      · exact absurd (hab h.symm) hpos.ne'
      · exact h
    have hRh := hR.isHermitian
    set U : Matrix ι ι ℂ := (hRh.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
    set lam := hRh.eigenvalues with hlam
    have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hRh.eigenvectorUnitary.2
    have hcfc : ∀ g : ℝ → ℝ, cfc g R = U * diagonal (fun i => ((g (lam i) : ℝ) : ℂ)) * star U := by
      intro g
      rw [hRh.cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
    have hReq : R = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hRh.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have hsa : IsSelfAdjoint R := hRh
    have hfin : (spectrum ℝ R).Finite := Matrix.finite_real_spectrum
    have hsc : ∀ (s : ℝ), ((s : ℂ) • R) = s • R := fun s => (RCLike.real_smul_eq_coe_smul (K := ℂ) s R).symm
    have e1 : cfc (fun x : ℝ => x * Real.log x) ((a : ℂ) • R) = cfc (fun x : ℝ => (a * x) * Real.log (a * x)) R := by
      rw [hsc]
      exact (cfc_comp_smul a (fun x : ℝ => x * Real.log x) R
        ((hfin.image _).continuousOn _) hsa).symm
    have e2 : cfc Real.log ((b : ℂ) • R) = cfc (fun x : ℝ => Real.log (b * x)) R := by
      rw [hsc]
      exact (cfc_comp_smul b Real.log R ((hfin.image _).continuousOn _) hsa).symm
    rw [e1, e2]
    have hT1 : (cfc (fun x : ℝ => (a * x) * Real.log (a * x)) R).trace.re =
        ∑ i, (a * lam i) * Real.log (a * lam i) := by
      rw [hcfc, trace_conj _ _ hUU, trace_diagonal, Complex.re_sum]
      simp
    have hT2 : ((a : ℂ) • R * cfc (fun x : ℝ => Real.log (b * x)) R).trace.re =
        ∑ i, (a * lam i) * Real.log (b * lam i) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, hcfc]
      conv_lhs => rw [hReq]
      have hprod : U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U *
          (U * diagonal (fun i => ((Real.log (b * lam i) : ℝ) : ℂ)) * star U) =
          U * (diagonal (fun i => ((lam i : ℝ) : ℂ)) * diagonal (fun i => ((Real.log (b * lam i) : ℝ) : ℂ))) *
            star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
      rw [hprod, trace_conj _ _ hUU, diagonal_mul_diagonal, trace_diagonal, smul_eq_mul, Finset.mul_sum,
        Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [Matrix.trace_sub, Complex.sub_re, hT1, hT2, ← Finset.sum_sub_distrib]
    have hlam0 : ∀ i, 0 ≤ lam i := hR.eigenvalues_nonneg
    have hsum : ∑ i, lam i = 1 := by
      have h1 := hRh.trace_eq_sum_eigenvalues
      rw [htr] at h1
      have := congrArg Complex.re h1
      simpa [Complex.re_sum] using this.symm
    have hterm : ∀ i, (a * lam i) * Real.log (a * lam i) - (a * lam i) * Real.log (b * lam i) =
        lam i * (a * Real.log (a / b)) := by
      intro i
      rcases eq_or_lt_of_le (hlam0 i) with h | h
      · rw [← h]; simp
      · rw [Real.log_mul hpos.ne' h.ne', Real.log_mul hbpos.ne' h.ne', Real.log_div hpos.ne' hbpos.ne']
        ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, hsum, one_mul]

theorem ereal_sum_coe {L : Type} (s : Finset L) (c : L → ℝ) :
    ∑ x ∈ s, ((c x : ℝ) : EReal) = ((∑ x ∈ s, c x : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

end DPL

open DPL P31 in
theorem solution {L d : Type} [Fintype L] [Fintype d] [DecidableEq d]
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (q p : L → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hsupp : ∀ x, p x = 0 → q x = 0) (n : ℕ) :
    relativeEntropy (ensembleState q ρ n) (ensembleState p ρ n) ≤ ((labelRelEntropy q p : ℝ) : EReal) := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : ∀ x, (tensorPow (ρ x) n).trace = 1 := fun x => by
    rw [tensorPow_eq_tprod, trace_tprod]; simp [(hρ x).2]
  unfold ensembleState
  calc relativeEntropy (∑ x, (q x : ℂ) • tensorPow (ρ x) n) (∑ x, (p x : ℂ) • tensorPow (ρ x) n)
      ≤ ∑ x ∈ Finset.univ, relativeEntropy ((q x : ℂ) • tensorPow (ρ x) n) ((p x : ℂ) • tensorPow (ρ x) n) :=
        QAlgorithms.Papers.Independent.Support50.P17.relativeEntropy_sum_le Finset.univ
          (fun x => (q x : ℂ) • tensorPow (ρ x) n) (fun x => (p x : ℂ) • tensorPow (ρ x) n)
          (fun x _ => (hR x).smul (Complex.zero_le_real.mpr (hq0 x)))
          (fun x _ => (hR x).smul (Complex.zero_le_real.mpr (hp0 x)))
          (fun x _ => supported_scale _ (q x) (p x) (hsupp x))
    _ = ∑ x, ((q x * Real.log (q x / p x) : ℝ) : EReal) :=
        Finset.sum_congr rfl (fun x _ => relEnt_scale _ (hR x) (hRtr x) (q x) (p x) (hq0 x) (hp0 x) (hsupp x))
    _ = ((labelRelEntropy q p : ℝ) : EReal) := by
        rw [ereal_sum_coe]; rfl
