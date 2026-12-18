-- Prove2me | solution 1 for PrettyGoodShadow.lemma_4_3_normalized
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:06:30.639605+00:00
-- url     : https://prove2.me/submissions/a6bcee0c-2d94-4151-99d0-bed7bbfd3b2e

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_c0.hex_0e.Def_PrettyGoodShadow_pgmEffect
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_7c.hex_d4.Def_PrettyGoodShadow_failureProb
import Theorems.hex_31.hex_08.Thm_PrettyGoodShadow_lemma_4_7
import Theorems.hex_dd.hex_d5.Thm_PrettyGoodShadow_lemma_4_8
import Theorems.hex_d0.hex_5b.Thm_PrettyGoodShadow_lemma_4_9
import Theorems.hex_dc.hex_e2.Thm_RobustOpt2009_RobustMDP_RobustDP_finite_pinsker

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open PrettyGoodShadow
open DimFreeShadow (ensembleState)
open ShadowTomography.UpperBound (tensorPow)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)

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

namespace CA

section Gen
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

def tprodG (A : ι → Matrix D D ℂ) : Matrix (ι → D) (ι → D) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprodG_mul (A B : ι → Matrix D D ℂ) :
    tprodG A * tprodG B = tprodG (fun i => A i * B i) := by
  ext x z
  simp only [tprodG, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : D) => A i (x i) b * B i b (z i))]

theorem tprodG_conjTranspose (A : ι → Matrix D D ℂ) :
    (tprodG A)ᴴ = tprodG (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprodG, conjTranspose_apply, star_prod]

theorem tprodG_posSemidef (A : ι → Matrix D D ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprodG A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix D D ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprodG A = (tprodG B)ᴴ * tprodG B := by
    rw [tprodG_conjTranspose, tprodG_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprodG (A : ι → Matrix D D ℂ) : (tprodG A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprodG]
  exact (Fintype.prod_sum (fun i (a : D) => A i a a)).symm

theorem sum_tprodG {O : Type} [Fintype O] (E : ι → O → Matrix D D ℂ) :
    ∑ z : ι → O, tprodG (fun i => E i (z i)) = tprodG (fun i => ∑ o, E i o) := by
  ext x y
  simp only [Matrix.sum_apply, tprodG]
  exact (Fintype.prod_sum (fun i (o : O) => E i o (x i) (y i))).symm

theorem tprodG_one : tprodG (fun _ : ι => (1 : Matrix D D ℂ)) = 1 := by
  ext x y
  simp only [tprodG, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push_neg at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Gen

section Block
variable {d : Type} [Fintype d] [DecidableEq d]

/-- `(ℂ^d)^{⊗RK}` as `R` blocks of `K` copies. -/
def blockEquiv (R K : ℕ) : (Fin (R * K) → d) ≃ (Fin R → (Fin K → d)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl d)).trans (Equiv.curry (Fin R) (Fin K) d)

theorem blockEquiv_apply (R K : ℕ) (x : Fin (R * K) → d) (r : Fin R) (j : Fin K) :
    blockEquiv R K x r j = x (finProdFinEquiv (r, j)) := by
  simp [blockEquiv, Equiv.arrowCongr, Equiv.curry]

theorem tensorPow_block (ρ : Matrix d d ℂ) (R K : ℕ) :
    tensorPow ρ (R * K) =
      (tprodG (fun _ : Fin R => tensorPow ρ K)).submatrix (blockEquiv R K) (blockEquiv R K) := by
  ext x y
  simp only [submatrix_apply, tprodG, blockEquiv_apply]
  show ∏ i, ρ (x i) (y i) = ∏ r, ∏ j, ρ (x (finProdFinEquiv (r, j))) (y (finProdFinEquiv (r, j)))
  rw [← Fintype.prod_prod_type' (fun r j => ρ (x (finProdFinEquiv (r, j))) (y (finProdFinEquiv (r, j))))]
  exact (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm

end Block

section Split
variable {d : Type} [Fintype d] [DecidableEq d]

def splitSigma (n r K : ℕ) (h : K = n + r) : Fin K ≃ Fin n ⊕ Fin r :=
  (finCongr h).trans finSumFinEquiv.symm

def splitEquiv (n r K : ℕ) (h : K = n + r) : (Fin K → d) ≃ (Fin n → d) × (Fin r → d) :=
  (Equiv.arrowCongr (splitSigma n r K h) (Equiv.refl d)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin r) d)

theorem splitEquiv_fst (n r K : ℕ) (h : K = n + r) (x : Fin K → d) (j : Fin n) :
    (splitEquiv n r K h x).1 j = x ((splitSigma n r K h).symm (Sum.inl j)) := by
  simp [splitEquiv, Equiv.arrowCongr]

theorem splitEquiv_snd (n r K : ℕ) (h : K = n + r) (x : Fin K → d) (j : Fin r) :
    (splitEquiv n r K h x).2 j = x ((splitSigma n r K h).symm (Sum.inr j)) := by
  simp [splitEquiv, Equiv.arrowCongr]

/-- `A ⊗ I` with `A` on the first `n` of `K = n + r` copies. -/
def emb (n r K : ℕ) (h : K = n + r) (A : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Matrix (Fin K → d) (Fin K → d) ℂ :=
  (kroneckerMap (· * ·) A (1 : Matrix (Fin r → d) (Fin r → d) ℂ)).submatrix
    (splitEquiv n r K h) (splitEquiv n r K h)

theorem tensorPow_split (ρ : Matrix d d ℂ) (n r K : ℕ) (h : K = n + r) :
    tensorPow ρ K = (kroneckerMap (· * ·) (tensorPow ρ n) (tensorPow ρ r)).submatrix
      (splitEquiv n r K h) (splitEquiv n r K h) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply]
  show ∏ j, ρ (x j) (y j) = (∏ j, ρ ((splitEquiv n r K h x).1 j) ((splitEquiv n r K h y).1 j)) *
    ∏ j, ρ ((splitEquiv n r K h x).2 j) ((splitEquiv n r K h y).2 j)
  simp only [splitEquiv_fst, splitEquiv_snd]
  rw [Fintype.prod_equiv (splitSigma n r K h) (fun j => ρ (x j) (y j))
    (fun s => ρ (x ((splitSigma n r K h).symm s)) (y ((splitSigma n r K h).symm s)))
    (fun j => by simp)]
  exact Fintype.prod_sum_type _

theorem emb_posSemidef (n r K : ℕ) (h : K = n + r) (A : Matrix (Fin n → d) (Fin n → d) ℂ)
    (hA : A.PosSemidef) : (emb n r K h A).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hB' : A = Bᴴ * B := hB
  have hk : kroneckerMap (· * ·) A (1 : Matrix (Fin r → d) (Fin r → d) ℂ) =
      (kroneckerMap (· * ·) B (1 : Matrix (Fin r → d) (Fin r → d) ℂ))ᴴ *
        kroneckerMap (· * ·) B (1 : Matrix (Fin r → d) (Fin r → d) ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, ← hB']
  unfold emb
  rw [hk]
  exact (posSemidef_conjTranspose_mul_self _).submatrix _

theorem emb_one (n r K : ℕ) (h : K = n + r) :
    emb n r K h (1 : Matrix (Fin n → d) (Fin n → d) ℂ) = 1 := by
  unfold emb
  rw [one_kronecker_one, submatrix_one_equiv]

theorem emb_add (n r K : ℕ) (h : K = n + r) (A B : Matrix (Fin n → d) (Fin n → d) ℂ) :
    emb n r K h (A + B) = emb n r K h A + emb n r K h B := by
  ext x y
  simp [emb, kroneckerMap_apply, submatrix_apply, add_mul]

theorem emb_smul (n r K : ℕ) (h : K = n + r) (c : ℂ) (A : Matrix (Fin n → d) (Fin n → d) ℂ) :
    emb n r K h (c • A) = c • emb n r K h A := by
  ext x y
  simp [emb, kroneckerMap_apply, submatrix_apply, mul_assoc]

theorem emb_sum {O : Type} [Fintype O] (n r K : ℕ) (h : K = n + r)
    (A : O → Matrix (Fin n → d) (Fin n → d) ℂ) :
    emb n r K h (∑ o, A o) = ∑ o, emb n r K h (A o) := by
  ext x y
  simp [emb, kroneckerMap_apply, submatrix_apply, Matrix.sum_apply, Finset.sum_mul]

theorem trace_emb_mul (ρ : Matrix d d ℂ) (n r K : ℕ) (h : K = n + r)
    (A : Matrix (Fin n → d) (Fin n → d) ℂ) :
    (emb n r K h A * tensorPow ρ K).trace = (A * tensorPow ρ n).trace * ρ.trace ^ r := by
  rw [tensorPow_split ρ n r K h]
  unfold emb
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  rw [show ((kroneckerMap (· * ·) (A * tensorPow ρ n) (tensorPow ρ r)).submatrix
      (splitEquiv n r K h) (splitEquiv n r K h)).trace =
      (kroneckerMap (· * ·) (A * tensorPow ρ n) (tensorPow ρ r)).trace from by
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp (splitEquiv n r K h) (fun i => (kroneckerMap (· * ·) (A * tensorPow ρ n) (tensorPow ρ r)) i i)]
  rw [trace_kronecker]
  congr 1
  simp only [Matrix.trace, diag_apply]
  exact (Fintype.prod_sum (fun (i : Fin r) (a : d) => ρ a a)).symm.trans (by simp [Matrix.trace])

end Split

end CA

namespace CA2

open P31 CA

variable {L d : Type} [Fintype L] [Fintype d] [DecidableEq d]

theorem pgmLaw_nonneg (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) (x y : L) : 0 ≤ pgmLaw q ρ n x y := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    P31.tprod_posSemidef _ (fun _ => (hρ x).1)
  have hpR : ∀ x, ((q x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (hR x).smul (Complex.zero_le_real.mpr (hq x))
  have hB : (ensembleState q ρ n).PosSemidef := by
    unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  have hM : (pgmEffect q ρ n y).PosSemidef := divS_posSemidef _ _ hB (hpR y)
  unfold pgmLaw obs
  exact (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg _ _ hM (hR x))).1

theorem prior_facts (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {m : ℕ} (O : Fin m → Matrix d d ℂ) (ε : ℝ) (k T : ℕ)
    (r : ℕ) :
    (∀ x, p x ≤ wt p ρ O ε k T r x) ∧ (∀ x, 0 ≤ prior p ρ O ε k T r x) ∧
      ∑ x, prior p ρ O ε k T r x = 1 ∧ (∀ x, 0 < p x → 0 < prior p ρ O ε k T r x) := by
  have hwt : ∀ r, ∀ x, p x ≤ wt p ρ O ε k T r x := by
    intro r
    induction r with
    | zero => intro x; exact le_rfl
    | succ r ih =>
      intro x
      have hsum : 1 ≤ ∑ z, wt p ρ O ε k T r z := by
        rw [← hp1]; exact Finset.sum_le_sum (fun z _ => ih z)
      have hq0 : ∀ y, 0 ≤ wt p ρ O ε k T r y / ∑ z, wt p ρ O ε k T r z := fun y =>
        div_nonneg ((hp0 y).trans (ih y)) (by linarith)
      have he : 0 ≤ maxErr (fun y => wt p ρ O ε k T r y / ∑ z, wt p ρ O ε k T r z) ρ O k T ε x := by
        unfold maxErr
        apply Real.iSup_nonneg
        intro i
        unfold errProb
        apply Finset.sum_nonneg
        intro y _
        unfold alg1Law
        apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
        exact Finset.sum_nonneg (fun t _ => pgmLaw_nonneg _ hq0 ρ hρ _ x y)
      show p x ≤ wt p ρ O ε k T r x *
        (1 + 2 * maxErr (fun y => wt p ρ O ε k T r y / ∑ z, wt p ρ O ε k T r z) ρ O k T ε x)
      have hw0 : 0 ≤ wt p ρ O ε k T r x := (hp0 x).trans (ih x)
      nlinarith [ih x]
  have hw := hwt r
  have hsum : 1 ≤ ∑ z, wt p ρ O ε k T r z := by
    rw [← hp1]; exact Finset.sum_le_sum (fun z _ => hw z)
  refine ⟨hw, fun x => ?_, ?_, fun x hx => ?_⟩
  · exact div_nonneg ((hp0 x).trans (hw x)) (by linarith)
  · unfold prior
    rw [← Finset.sum_div]
    exact div_self (by linarith)
  · exact div_pos (lt_of_lt_of_le hx (hw x)) (by linarith)

/-- The completed PGM on `n` copies. -/
noncomputable def Mt (q : L → ℝ) (ρ : L → Matrix d d ℂ) (n : ℕ) (y : L) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  pgmEffect q ρ n y + ((Fintype.card L : ℂ)⁻¹) • (1 - suppProj (ensembleState q ρ n))

theorem one_sub_suppProj_psd {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (hB : B.PosSemidef) : (1 - suppProj B).PosSemidef := by
  set hH := hB.isHermitian
  have hd : (diagonal (fun k => (1 : ℂ) - (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ))).PosSemidef :=
    PosSemidef.diagonal (fun k => by
      simp only [Pi.zero_apply]; split_ifs <;> simp)
  have e : 1 - suppProj B = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => (1 : ℂ) - (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [suppProj_spec B hH]
    have : diagonal (fun k => (1 : ℂ) - (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) =
        1 - diagonal (fun k => (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, U_mul_star B hH]
  rw [e]
  have := hd.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

theorem Mt_facts [Nonempty L] (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) :
    (∀ y, (Mt q ρ n y).PosSemidef) ∧ ∑ y, Mt q ρ n y = 1 ∧
      ∀ x, 0 < q x → ∀ y, (Mt q ρ n y * tensorPow (ρ x) n).trace = ((pgmLaw q ρ n x y : ℝ) : ℂ) := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    P31.tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : ∀ x, (tensorPow (ρ x) n).trace = 1 := fun x => by
    rw [P31.tensorPow_eq_tprod, P31.trace_tprod]; simp [(hρ x).2]
  have hpR : ∀ x, ((q x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (hR x).smul (Complex.zero_le_real.mpr (hq x))
  set B := ensembleState q ρ n with hBdef
  have hB : B.PosSemidef := by
    rw [hBdef]; unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  obtain ⟨hM, hsumM, _⟩ := part_two ρ q n hρ hq hq1
  have hcard : (Fintype.card L : ℂ) ≠ 0 := by
    have : 0 < Fintype.card L := Fintype.card_pos
    exact_mod_cast this.ne'
  have hc0 : (0 : ℂ) ≤ (Fintype.card L : ℂ)⁻¹ := by
    rw [show ((Fintype.card L : ℂ))⁻¹ = (((Fintype.card L : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨fun y => (hM y).add ((one_sub_suppProj_psd B hB).smul hc0), ?_, fun x hx y => ?_⟩
  · unfold Mt
    rw [Finset.sum_add_distrib, hsumM, Finset.sum_const, Finset.card_univ, ← smul_assoc,
      nsmul_eq_mul, mul_inv_cancel₀ hcard, one_smul, add_sub_cancel]
  · unfold Mt
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub]
    have hle : (B - ((q x : ℝ) : ℂ) • tensorPow (ρ x) n).PosSemidef := by
      have e : B - ((q x : ℝ) : ℂ) • tensorPow (ρ x) n =
          ∑ y ∈ Finset.univ.erase x, (q y : ℂ) • tensorPow (ρ y) n := by
        rw [hBdef]; unfold ensembleState
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), add_sub_cancel_left]
      rw [e]
      exact posSemidef_finset_sum' _ _ (fun y _ => hpR y)
    rw [trace_suppProj_mul B _ hB (hR x) (q x) hx hle, sub_self, smul_zero, add_zero]
    have h0 := trace_mul_posSemidef_nonneg _ _ (hM y) (hR x)
    have h0' := Complex.nonneg_iff.mp h0
    apply Complex.ext
    · simp [pgmLaw, obs]
    · simp [← h0'.2]

theorem kt_le (k T : ℕ) (t : ↥(Finset.Ico T (2 * T))) :
    k * (2 * T - 1) = k * (t : ℕ) + (k * (2 * T - 1) - k * (t : ℕ)) := by
  have ht := Finset.mem_Ico.mp t.2
  have : (t : ℕ) ≤ 2 * T - 1 := by omega
  have : k * (t : ℕ) ≤ k * (2 * T - 1) := Nat.mul_le_mul_left k this
  omega

/-- One round of Algorithm 1 on `k(2T − 1)` copies. -/
noncomputable def Er (q : L → ℝ) (ρ : L → Matrix d d ℂ) (k T : ℕ)
    (o : ↥(Finset.Ico T (2 * T)) × L) : Matrix (Fin (k * (2 * T - 1)) → d) (Fin (k * (2 * T - 1)) → d) ℂ :=
  ((T : ℂ)⁻¹) • emb (k * (o.1 : ℕ)) (k * (2 * T - 1) - k * (o.1 : ℕ)) (k * (2 * T - 1)) (kt_le k T o.1)
    (Mt q ρ (k * (o.1 : ℕ)) o.2)

theorem Er_facts [Nonempty L] (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (hT : 1 ≤ T) :
    (∀ o, (Er q ρ k T o).PosSemidef) ∧ ∑ o, Er q ρ k T o = 1 ∧
      ∀ x, 0 < q x → ∀ o, (Er q ρ k T o * tensorPow (ρ x) (k * (2 * T - 1))).trace =
        ((((T : ℝ)⁻¹ * pgmLaw q ρ (k * (o.1 : ℕ)) x o.2 : ℝ)) : ℂ) := by
  have hT0 : (0 : ℂ) ≤ (T : ℂ)⁻¹ := by
    rw [show ((T : ℂ))⁻¹ = (((T : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨fun o => ?_, ?_, fun x hx o => ?_⟩
  · exact (emb_posSemidef _ _ _ _ _ ((Mt_facts q hq hq1 ρ hρ _).1 o.2)).smul hT0
  · rw [Fintype.sum_prod_type]
    have hin : ∀ t : ↥(Finset.Ico T (2 * T)), ∑ y, Er q ρ k T (t, y) = ((T : ℂ)⁻¹) • 1 := by
      intro t
      unfold Er
      simp only
      rw [← Finset.smul_sum]
      rw [← emb_sum (k * (t : ℕ)) (k * (2 * T - 1) - k * (t : ℕ)) (k * (2 * T - 1)) (kt_le k T t)
        (fun y => Mt q ρ (k * (t : ℕ)) y)]
      rw [(Mt_facts q hq hq1 ρ hρ _).2.1, emb_one]
    rw [Finset.sum_congr rfl (fun t _ => hin t), Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card ↥(Finset.Ico T (2 * T)) = T := by
      rw [Fintype.card_coe, Nat.card_Ico]; omega
    rw [hcard, ← smul_assoc, nsmul_eq_mul]
    have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
    rw [mul_inv_cancel₀ hTne, one_smul]
  · unfold Er
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_emb_mul, (Mt_facts q hq hq1 ρ hρ _).2.2 x hx o.2,
      (hρ x).2, one_pow, mul_one, smul_eq_mul]
    push_cast
    ring


theorem pgmLaw_sum_le_one (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) (x : L) :
    ∑ y, pgmLaw q ρ n x y ≤ 1 := by
  classical
  obtain ⟨_, hsumM, _⟩ := part_two ρ q n hρ hq hq1
  have hR : (tensorPow (ρ x) n).PosSemidef := P31.tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : (tensorPow (ρ x) n).trace = 1 := by
    rw [P31.tensorPow_eq_tprod, P31.trace_tprod]; simp [(hρ x).2]
  have hpR : ∀ x, ((q x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (P31.tprod_posSemidef _ (fun _ => (hρ x).1)).smul (Complex.zero_le_real.mpr (hq x))
  have hB : (ensembleState q ρ n).PosSemidef := by
    unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  unfold pgmLaw obs
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsumM]
  have h := Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg _ _ (one_sub_suppProj_psd _ hB) hR)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hRtr] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith [h.1]

theorem alg1Law_nonneg (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (x y : L) : 0 ≤ alg1Law q ρ k T x y := by
  unfold alg1Law
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg (fun t _ => pgmLaw_nonneg q hq ρ hρ _ x y))

theorem alg1Law_sum_le_one (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (hT : 1 ≤ T)
    (x : L) : ∑ y, alg1Law q ρ k T x y ≤ 1 := by
  unfold alg1Law
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have : ∑ t ∈ Finset.Ico T (2 * T), ∑ y, pgmLaw q ρ (k * t) x y ≤ ∑ t ∈ Finset.Ico T (2 * T), (1 : ℝ) :=
    Finset.sum_le_sum (fun t _ => pgmLaw_sum_le_one q hq hq1 ρ hρ _ x)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    show 2 * T - T = T by omega] at this
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), ∑ y, pgmLaw q ρ (k * t) x y ≤ (T : ℝ)⁻¹ * T :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hT0.le)
    _ = 1 := inv_mul_cancel₀ hT0.ne'

theorem errProb_le_one (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (hT : 1 ≤ T)
    (A : Matrix d d ℂ) (ε : ℝ) (x : L) : errProb q ρ k T A ε x ≤ 1 := by
  classical
  unfold errProb
  refine le_trans ?_ (alg1Law_sum_le_one q hq hq1 ρ hρ k T hT x)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun y _ _ => alg1Law_nonneg q hq ρ hρ k T x y)

end CA2

namespace P47

theorem aeval_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (q : Polynomial ℝ) :
    Polynomial.aeval (diagonal d) q = diagonal (fun i => Polynomial.aeval (d i) q) := by
  have h1 : Polynomial.aeval (diagonal d) q = diagonalAlgHom ℝ (Polynomial.aeval d q) := by
    rw [← Polynomial.aeval_algHom_apply]; rfl
  rw [h1]
  show diagonal (Polynomial.aeval d q) = _
  congr 1
  funext i
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ι => ℂ) i) d q
  simpa using this.symm

theorem spectrum_diag_subset {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    spectrum ℝ (diagonal (fun i => (d i : ℂ))) ⊆ Set.range d := by
  intro r hr
  rw [spectrum.mem_iff] at hr
  by_contra hcon
  apply hr
  have e : algebraMap ℝ (Matrix ι ι ℂ) r - diagonal (fun i => (d i : ℂ)) =
      diagonal (fun i => ((r - d i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h, Matrix.one_apply_ne h]
  rw [e, isUnit_diagonal, Pi.isUnit_iff]
  intro i
  apply Ne.isUnit
  intro h
  apply hcon
  refine ⟨i, ?_⟩
  have := congrArg Complex.re h
  simp at this
  linarith

theorem cfc_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (f (d i) : ℂ)) := by
  classical
  set s : Finset ℝ := Finset.univ.image d
  set q : Polynomial ℝ := Lagrange.interpolate s id f
  have hq : ∀ i, q.eval (d i) = f (d i) := by
    intro i
    exact Lagrange.eval_interpolate_at_node (s := s) (v := id) f (Set.injOn_id _)
      (Finset.mem_image_of_mem d (Finset.mem_univ i))
  have hcongr : Set.EqOn f (fun x => q.eval x) (spectrum ℝ (diagonal (fun i => (d i : ℂ)))) := by
    intro r hr
    obtain ⟨i, rfl⟩ := spectrum_diag_subset d hr
    exact (hq i).symm
  have hsa : IsSelfAdjoint (diagonal (fun i => (d i : ℂ))) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp
  rw [cfc_congr hcongr, cfc_polynomial q _ hsa, aeval_diag]
  congr 1
  funext i
  rw [← hq i]
  rw [show (d i : ℂ) = algebraMap ℝ ℂ (d i) from rfl, Polynomial.aeval_algebraMap_apply]
  simp

section Diag
variable {V : Type} [Fintype V] [DecidableEq V]

theorem relEnt_diag (pv mv : V → ℝ) (hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ)))) :
    relativeEntropy (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ))) =
      ((∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) : ℝ) : EReal) := by
  unfold relativeEntropy
  rw [if_pos hsupp, cfc_diag, cfc_diag, diagonal_mul_diagonal, diagonal_sub, trace_diagonal]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp

theorem supp_diag (pv mv : V → ℝ) (hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ)))) :
    ∀ v, mv v = 0 → pv v = 0 := by
  intro v hv
  have hk : (Pi.single v (1 : ℂ)) ∈ LinearMap.ker (diagonal (fun v => (mv v : ℂ))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext w
    rw [mulVec_diagonal]
    by_cases h : w = v
    · subst h; simp [hv]
    · simp [h]
  have := hsupp hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  have h2 := congrFun this v
  rw [mulVec_diagonal] at h2
  simp at h2
  exact h2

/-- Pinsker's inequality for an event, from the finite Pinsker inequality on the support. -/
theorem pinsker_event (pv mv : V → ℝ) (hp0 : ∀ v, 0 ≤ pv v) (hm0 : ∀ v, 0 ≤ mv v)
    (hp1 : ∑ v, pv v = 1) (hm1 : ∑ v, mv v = 1) (hsupp : ∀ v, mv v = 0 → pv v = 0)
    (T : Finset V) :
    ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤
      Real.sqrt ((1 / 2) * ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v))) := by
  classical
  set S := Finset.univ.filter (fun v => mv v ≠ 0) with hS
  set n := S.card
  let e : Fin n ≃ S := S.equivFin.symm
  set p' : Fin n → ℝ := fun j => pv (e j)
  set q' : Fin n → ℝ := fun j => mv (e j)
  have hsumS : ∀ g : V → ℝ, (∀ v, mv v = 0 → g v = 0) → ∑ j, g (e j) = ∑ v, g v := by
    intro g hg
    rw [show ∑ j, g (e j) = ∑ v : S, g v from Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Finset.sum_coe_sort S g]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h
    · rfl
    · push_neg at h; exact (hg v h).symm
  have hq'pos : ∀ j, 0 < q' j := by
    intro j
    have hj : mv (e j) ≠ 0 := (Finset.mem_filter.mp (e j).2).2
    exact lt_of_le_of_ne (hm0 _) (Ne.symm hj)
  have hp'simp : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => hp0 _, ?_⟩
    rw [hsumS pv hsupp, hp1]
  have hq'simp : q' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => hm0 _, ?_⟩
    rw [hsumS mv (fun v h => h), hm1]
  have hpin := RobustOpt2009.RobustMDP.RobustDP.finite_pinsker p' q' hp'simp hq'simp hq'pos
  have hL1 : ∑ j, |p' j - q' j| = ∑ v, |pv v - mv v| :=
    hsumS (fun v => |pv v - mv v|) (fun v h => by simp [h, hsupp v h])
  have hKL : ∑ j, p' j * Real.log (p' j / q' j) =
      ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) := by
    have : ∀ j, p' j * Real.log (p' j / q' j) =
        pv (e j) * Real.log (pv (e j)) - pv (e j) * Real.log (mv (e j)) := by
      intro j
      by_cases hp : pv (e j) = 0
      · simp [p', hp]
      · simp only [p', q']
        rw [Real.log_div hp (hq'pos j).ne', mul_sub]
    simp_rw [this]
    exact hsumS (fun v => pv v * Real.log (pv v) - pv v * Real.log (mv v))
      (fun v h => by simp [h, hsupp v h])
  rw [hL1, hKL] at hpin
  -- event bound by half the L1 distance
  have hev : ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤ (1 / 2) * ∑ v, |pv v - mv v| := by
    have h1 : ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤ ∑ v, max (pv v - mv v) 0 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ v ∈ T, (pv v - mv v) ≤ ∑ v ∈ T, max (pv v - mv v) 0 :=
            Finset.sum_le_sum (fun v _ => le_max_left _ _)
        _ ≤ ∑ v, max (pv v - mv v) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun v _ _ => le_max_right _ _)
    have h2 : ∑ v, max (pv v - mv v) 0 = (1 / 2) * ∑ v, |pv v - mv v| := by
      have hzero : ∑ v, (pv v - mv v) = 0 := by rw [Finset.sum_sub_distrib, hp1, hm1, sub_self]
      have : ∀ v, max (pv v - mv v) 0 = (1 / 2) * (|pv v - mv v| + (pv v - mv v)) := by
        intro v
        rcases le_or_gt 0 (pv v - mv v) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h.le, abs_of_neg h]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hzero, add_zero]
    linarith
  have hnn : 0 ≤ (1 / 2) * ∑ v, |pv v - mv v| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun v _ => abs_nonneg _))
  refine hev.trans ?_
  apply Real.le_sqrt_of_sq_le
  nlinarith [hpin]

end Diag



section Bern
variable {k : ℕ}

/-- The Bernoulli weights on `Fin 2` (`1` = success). -/
def bw (θ : ℝ) (j : Fin 2) : ℝ := if j = 1 then θ else 1 - θ

def pw (θ : ℝ) (v : Fin k → Fin 2) : ℝ := ∏ i, bw θ (v i)

noncomputable def mean (v : Fin k → Fin 2) : ℝ := (k : ℝ)⁻¹ * ∑ i, (if v i = 1 then (1 : ℝ) else 0)

theorem bern_eq (θ : ℝ) : bern θ = diagonal (fun j => ((bw θ j : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bern, bw]

theorem tensorPow_diagonal {D : Type} [Fintype D] [DecidableEq D] (g : D → ℝ) (n : ℕ) :
    tensorPow (diagonal (fun j => ((g j : ℝ) : ℂ))) n =
      diagonal (fun v : Fin n → D => ((∏ i, g (v i) : ℝ) : ℂ)) := by
  ext x y
  simp only [tensorPow, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push_neg at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem pw_nonneg (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (v : Fin k → Fin 2) : 0 ≤ pw θ v :=
  Finset.prod_nonneg (fun i _ => by unfold bw; split_ifs <;> linarith)

theorem sum_pw (θ : ℝ) : ∑ v : Fin k → Fin 2, pw θ v = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin 2) => bw θ j)]
  simp [bw, Fin.sum_univ_two]

/-- Transfer to the `Bool`-indexed tail bounds. -/
def σB : (Fin k → Fin 2) ≃ (Fin k → Bool) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv

theorem fte0 : finTwoEquiv (0 : Fin 2) = false := rfl
theorem fte1 : finTwoEquiv (1 : Fin 2) = true := rfl

theorem bw_eq (θ : ℝ) (j : Fin 2) : bw θ j = if finTwoEquiv j then θ else 1 - θ := by
  fin_cases j <;> simp [bw, fte0, fte1]

theorem ind_eq (j : Fin 2) : (if j = 1 then (1 : ℝ) else 0) = if finTwoEquiv j then (1 : ℝ) else 0 := by
  fin_cases j <;> simp [fte0, fte1]

end Bern

theorem trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (M P : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem obs_mem {d : Type} [Fintype d] [DecidableEq d] (A ρ : Matrix d d ℂ) (hA : QAlgorithms.IsEffect A)
    (hρ : WildeQIT.IsDensityOperator ρ) : 0 ≤ obs A ρ ∧ obs A ρ ≤ 1 := by
  unfold obs
  have h1 := Complex.nonneg_iff.mp (trace_mul_psd_nonneg A ρ hA.1 hρ.1)
  have h2 := Complex.nonneg_iff.mp (trace_mul_psd_nonneg (1 - A) ρ hA.2 hρ.1)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2] at h2
  simp only [Complex.sub_re, Complex.one_re] at h2
  exact ⟨h1.1, by linarith [h2.1]⟩

theorem kl_nonneg {V : Type} [Fintype V] [DecidableEq V] (pv mv : V → ℝ) (hp0 : ∀ v, 0 ≤ pv v)
    (hm0 : ∀ v, 0 ≤ mv v) (hp1 : ∑ v, pv v = 1) (hm1 : ∑ v, mv v = 1)
    (hsupp : ∀ v, mv v = 0 → pv v = 0) :
    0 ≤ ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) := by
  classical
  set S := Finset.univ.filter (fun v => mv v ≠ 0) with hS
  set n := S.card
  let e : Fin n ≃ S := S.equivFin.symm
  set p' : Fin n → ℝ := fun j => pv (e j)
  set q' : Fin n → ℝ := fun j => mv (e j)
  have hsumS : ∀ g : V → ℝ, (∀ v, mv v = 0 → g v = 0) → ∑ j, g (e j) = ∑ v, g v := by
    intro g hg
    rw [show ∑ j, g (e j) = ∑ v : S, g v from Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Finset.sum_coe_sort S g]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h
    · rfl
    · push_neg at h; exact (hg v h).symm
  have hq'pos : ∀ j, 0 < q' j := by
    intro j
    have hj : mv (e j) ≠ 0 := (Finset.mem_filter.mp (e j).2).2
    exact lt_of_le_of_ne (hm0 _) (Ne.symm hj)
  have hp'simp : p' ∈ stdSimplex ℝ (Fin n) := ⟨fun j => hp0 _, by rw [hsumS pv hsupp, hp1]⟩
  have hq'simp : q' ∈ stdSimplex ℝ (Fin n) := ⟨fun j => hm0 _, by rw [hsumS mv (fun v h => h), hm1]⟩
  have hpin := RobustOpt2009.RobustMDP.RobustDP.finite_pinsker p' q' hp'simp hq'simp hq'pos
  have hKL : ∑ j, p' j * Real.log (p' j / q' j) =
      ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) := by
    have : ∀ j, p' j * Real.log (p' j / q' j) =
        pv (e j) * Real.log (pv (e j)) - pv (e j) * Real.log (mv (e j)) := by
      intro j
      by_cases hp : pv (e j) = 0
      · simp [p', hp]
      · simp only [p', q']
        rw [Real.log_div hp (hq'pos j).ne', mul_sub]
    simp_rw [this]
    exact hsumS (fun v => pv v * Real.log (pv v) - pv v * Real.log (mv v))
      (fun v h => by simp [h, hsupp v h])
  rw [hKL] at hpin
  nlinarith [sq_nonneg (∑ j, |p' j - q' j|)]

/-- The relative entropy of the Bernoulli auxiliary states is nonnegative. -/
theorem relEnt_bern_nonneg {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (A : Matrix d d ℂ) (hA : QAlgorithms.IsEffect A)
    (lam : L → ℝ) (hlam0 : ∀ y, 0 ≤ lam y) (hlam1 : ∑ y, lam y = 1) (x : L) (k : ℕ)
    (hD : relativeEntropy (tensorPow (bern (obs A (ρ x))) k) (bernMix A ρ lam k) ≠ ⊤) :
    0 ≤ (relativeEntropy (tensorPow (bern (obs A (ρ x))) k) (bernMix A ρ lam k)).toReal := by
  classical
  set θ : L → ℝ := fun y => obs A (ρ y) with hθdef
  have hθ : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => obs_mem A (ρ y) hA (hρ y)
  set pv : (Fin k → Fin 2) → ℝ := pw (θ x) with hpv
  set mv : (Fin k → Fin 2) → ℝ := fun v => ∑ y, lam y * pw (θ y) v with hmv
  have hP : tensorPow (bern (obs A (ρ x))) k = diagonal (fun v => (pv v : ℂ)) := by
    rw [bern_eq, tensorPow_diagonal]; rfl
  have hM : bernMix A ρ lam k = diagonal (fun v => (mv v : ℂ)) := by
    unfold bernMix
    simp_rw [bern_eq, tensorPow_diagonal]
    ext v w
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases h : v = w
    · subst h
      simp only [if_true, hmv]
      push_cast
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [pw, Complex.ofReal_prod, hθdef]
    · simp [h]
  rw [hP, hM] at hD ⊢
  have hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ))) := by
    by_contra hcon
    apply hD
    unfold relativeEntropy
    rw [if_neg hcon]
  rw [relEnt_diag pv mv hsupp, EReal.toReal_coe]
  apply kl_nonneg pv mv (fun v => pw_nonneg _ (hθ x).1 (hθ x).2 v)
    (fun v => Finset.sum_nonneg (fun y _ => mul_nonneg (hlam0 y) (pw_nonneg _ (hθ y).1 (hθ y).2 v)))
    (sum_pw _) _ (supp_diag pv mv hsupp)
  simp only [hmv]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pw, mul_one, hlam1]

end P47

open P31 CA CA2 P47 in
theorem part1 {L d : Type} [Fintype L] [Fintype d] [DecidableEq d]
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (A : Matrix d d ℂ) (ε : ℝ) (hε : 0 < ε) (k T : ℕ)
    (hT : 1 ≤ T) (hA : QAlgorithms.IsEffect A) (hk : 12 / ε ^ 2 ≤ (k : ℝ)) :
    ∑ x with 1 / 8 < errProb p ρ k T A ε x, p x ≤ 2 * Real.exp (-(T : ℝ) / 128) := by
  classical
  have hε2 : 0 < ε ^ 2 := by positivity
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast this
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set Bad := Finset.univ.filter (fun x => 1 / 8 < errProb p ρ k T A ε x) with hBad
  set P := ∑ x ∈ Bad, p x with hPdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun x _ => hp0 x)
  by_cases hPz : P = 0
  · show P ≤ _
    rw [hPz]; positivity
  have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hPz)
  -- the conditioned prior
  set q : L → ℝ := fun x => if x ∈ Bad then p x / P else 0 with hqdef
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    simp only [hqdef]; split_ifs
    · exact div_nonneg (hp0 x) hP0
    · exact le_rfl
  have hq1 : ∑ x, q x = 1 := by
    simp only [hqdef]
    rw [← Finset.sum_filter, ← Finset.sum_div, Finset.filter_mem_eq_inter, Finset.univ_inter, ← hPdef]
    exact div_self hPz
  have hsupp : ∀ x, p x = 0 → q x = 0 := fun x hx => by simp [hqdef, hx]
  -- per-label bound from Lemmas 4.7 and 4.8
  set e := 4 * Real.exp (-((k : ℝ) * ε ^ 2) / 2) with he
  set Δ : L → ℕ → ℝ := fun x t => Delta p ρ A (k * t) k x with hΔ
  have hlabel : ∀ x, 0 < p x →
      errProb p ρ k T A ε x ≤ e + (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), Real.sqrt ((1 / 2) * Δ x t) ∧
      ∀ t ∈ Finset.Ico T (2 * T), 0 ≤ Δ x t := by
    intro x hx
    have hper : ∀ t ∈ Finset.Ico T (2 * T),
        ∑ y with ε < |obs A (ρ y) - obs A (ρ x)|, pgmLaw p ρ (k * t) x y ≤
          e + Real.sqrt ((1 / 2) * Δ x t) ∧ 0 ≤ Δ x t := by
      intro t ht
      have ht' : T ≤ t := (Finset.mem_Ico.mp ht).1
      have hn : 1 ≤ k * t := Nat.one_le_iff_ne_zero.mpr (by
        intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega)
      have hlam0 : ∀ y, 0 ≤ pgmLaw p ρ (k * t) x y := fun y => pgmLaw_nonneg p hp0 ρ hρ _ x y
      have hlam1 : ∑ y, pgmLaw p ρ (k * t) x y = 1 :=
        ((part_two ρ p (k * t) hρ hp0 hp1).2.2 x hx).2
      have h48 := PrettyGoodShadow.lemma_4_8 ρ hρ A hA p hp0 hp1 x hx (k * t) k hn hk1
      have hne : relativeEntropy (tensorPow (bern (obs A (ρ x))) k)
          (bernMix A ρ (pgmLaw p ρ (k * t) x) k) ≠ ⊤ := by
        intro h; rw [h] at h48; exact absurd h48 (by simp)
      have hD0 := relEnt_bern_nonneg ρ hρ A hA _ hlam0 hlam1 x k hne
      have hDle : (relativeEntropy (tensorPow (bern (obs A (ρ x))) k)
          (bernMix A ρ (pgmLaw p ρ (k * t) x) k)).toReal ≤ Δ x t := by
        have hbot : relativeEntropy (tensorPow (bern (obs A (ρ x))) k)
            (bernMix A ρ (pgmLaw p ρ (k * t) x) k) ≠ ⊥ := by
          unfold relativeEntropy; split_ifs
          · exact EReal.coe_ne_bot _
          · simp
        have := EReal.toReal_le_toReal h48 hbot (EReal.coe_ne_top _)
        rwa [EReal.toReal_coe] at this
      have h47 := PrettyGoodShadow.lemma_4_7 ρ hρ A hA _ hlam0 hlam1 x ε hε k hk1 hne
      refine ⟨h47.trans ?_, hD0.trans hDle⟩
      have : Real.sqrt ((1 / 2) * (relativeEntropy (tensorPow (bern (obs A (ρ x))) k)
          (bernMix A ρ (pgmLaw p ρ (k * t) x) k)).toReal) ≤ Real.sqrt ((1 / 2) * Δ x t) :=
        Real.sqrt_le_sqrt (by linarith)
      simp only [he]
      linarith
    refine ⟨?_, fun t ht => (hper t ht).2⟩
    have hexp : errProb p ρ k T A ε x = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T),
        ∑ y with ε < |obs A (ρ y) - obs A (ρ x)|, pgmLaw p ρ (k * t) x y := by
      unfold errProb alg1Law
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hexp]
    have hcard : (Finset.Ico T (2 * T)).card = T := by rw [Nat.card_Ico]; omega
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), ∑ y with ε < |obs A (ρ y) - obs A (ρ x)|,
          pgmLaw p ρ (k * t) x y
        ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), (e + Real.sqrt ((1 / 2) * Δ x t)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t ht => (hper t ht).1))
            (inv_nonneg.mpr hTpos.le)
      _ = e + (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), Real.sqrt ((1 / 2) * Δ x t) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_add]
          field_simp
  -- weighted lower bound
  have hlower : 1 / 8 < ∑ x, q x * errProb p ρ k T A ε x := by
    have h1 : ∑ x, q x * errProb p ρ k T A ε x = (∑ x ∈ Bad, p x * errProb p ρ k T A ε x) / P := by
      rw [Finset.sum_div]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Bad)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ Bad), q x * errProb p ρ k T A ε x = 0 :=
        Finset.sum_eq_zero (fun x hx => by
          rw [Finset.mem_filter] at hx; simp [hqdef, hx.2])
      rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [hqdef, if_pos hx]
      ring
    rw [h1, lt_div_iff₀ hPpos]
    obtain ⟨x0, hx0, hpx0⟩ : ∃ x ∈ Bad, 0 < p x := by
      by_contra hcon
      push_neg at hcon
      apply hPz
      exact le_antisymm (Finset.sum_nonpos (fun x hx => hcon x hx)) hP0
    calc 1 / 8 * P = ∑ x ∈ Bad, p x * (1 / 8) := by
          rw [hPdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      _ < ∑ x ∈ Bad, p x * errProb p ρ k T A ε x := by
          apply Finset.sum_lt_sum
          · intro x hx
            rw [hBad, Finset.mem_filter] at hx
            exact mul_le_mul_of_nonneg_left hx.2.le (hp0 x)
          · refine ⟨x0, hx0, ?_⟩
            have := (Finset.mem_filter.mp hx0).2
            exact mul_lt_mul_of_pos_left this hpx0
  -- weighted upper bound with Cauchy–Schwarz
  set S := ∑ x, q x * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), (1 / 2) * Δ x t) with hSdef
  have hupper : ∑ x, q x * errProb p ρ k T A ε x ≤ e + Real.sqrt S := by
    have h1 : ∑ x, q x * errProb p ρ k T A ε x ≤
        ∑ x, q x * (e + (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), Real.sqrt ((1 / 2) * Δ x t)) := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      by_cases hqx : q x = 0
      · rw [hqx, zero_mul, zero_mul]
      · have hpx : 0 < p x := by
          rcases lt_or_eq_of_le (hp0 x) with h | h
          · exact h
          · exact absurd (hsupp x h.symm) hqx
        exact mul_le_mul_of_nonneg_left (hlabel x hpx).1 (hq0 x)
    have h2 : ∑ x, q x * (e + (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), Real.sqrt ((1 / 2) * Δ x t)) =
        e + ∑ x, ∑ t ∈ Finset.Ico T (2 * T), (q x * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ x t) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun t _ => ?_))
      ring
    -- Cauchy–Schwarz
    have hcs : ∑ x, ∑ t ∈ Finset.Ico T (2 * T), (q x * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ x t) ≤
        Real.sqrt S := by
      have hw0 : ∀ x, 0 ≤ q x * (T : ℝ)⁻¹ := fun x => mul_nonneg (hq0 x) (inv_nonneg.mpr hTpos.le)
      have hgsq : ∀ x, ∀ t ∈ Finset.Ico T (2 * T),
          (Real.sqrt (q x * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ x t)) ^ 2 =
            (q x * (T : ℝ)⁻¹) * ((1 / 2) * Δ x t) := by
        intro x t ht
        rw [mul_pow, Real.sq_sqrt (hw0 x)]
        by_cases hqx : q x = 0
        · simp [hqx]
        · have hpx : 0 < p x := by
            rcases lt_or_eq_of_le (hp0 x) with h | h
            · exact h
            · exact absurd (hsupp x h.symm) hqx
          rw [Real.sq_sqrt (by linarith [(hlabel x hpx).2 t ht])]
      have hsum_w : ∑ x, ∑ t ∈ Finset.Ico T (2 * T), (q x * (T : ℝ)⁻¹) = 1 := by
        have hcard : (Finset.Ico T (2 * T)).card = T := by rw [Nat.card_Ico]; omega
        simp_rw [Finset.sum_const, hcard, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.sum_mul, hq1]
        field_simp
      set F := (Finset.univ : Finset L) ×ˢ Finset.Ico T (2 * T) with hF
      have hflat : ∀ g : L → ℕ → ℝ, ∑ x, ∑ t ∈ Finset.Ico T (2 * T), g x t = ∑ z ∈ F, g z.1 z.2 := by
        intro g; rw [hF, Finset.sum_product]
      have hS' : S = ∑ z ∈ F, (q z.1 * (T : ℝ)⁻¹) * ((1 / 2) * Δ z.1 z.2) := by
        rw [hSdef, ← hflat (fun x t => (q x * (T : ℝ)⁻¹) * ((1 / 2) * Δ x t))]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        ring
      rw [hflat (fun x t => (q x * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ x t)), hS']
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq F (fun z => Real.sqrt (q z.1 * (T : ℝ)⁻¹))
        (fun z => Real.sqrt (q z.1 * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ z.1 z.2))
      have hl : ∑ z ∈ F, Real.sqrt (q z.1 * (T : ℝ)⁻¹) *
          (Real.sqrt (q z.1 * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ z.1 z.2)) =
          ∑ z ∈ F, (q z.1 * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ z.1 z.2) := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hw0 z.1)]
      have hr1 : ∑ z ∈ F, Real.sqrt (q z.1 * (T : ℝ)⁻¹) ^ 2 = 1 := by
        rw [← hsum_w, hflat]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Real.sq_sqrt (hw0 z.1)]
      have hr2 : ∑ z ∈ F, (Real.sqrt (q z.1 * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ z.1 z.2)) ^ 2 =
          ∑ z ∈ F, (q z.1 * (T : ℝ)⁻¹) * ((1 / 2) * Δ z.1 z.2) := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        rw [hF, Finset.mem_product] at hz
        exact hgsq z.1 z.2 hz.2
      rw [hl, hr1, hr2, one_mul] at hCS
      have hnn : 0 ≤ ∑ z ∈ F, (q z.1 * (T : ℝ)⁻¹) * Real.sqrt ((1 / 2) * Δ z.1 z.2) :=
        Finset.sum_nonneg (fun z _ => mul_nonneg (hw0 z.1) (Real.sqrt_nonneg _))
      exact Real.le_sqrt_of_sq_le hCS
    linarith
  -- Lemma 4.9 bounds `S`
  have h49 := PrettyGoodShadow.lemma_4_9 ρ hρ A hA q p hq0 hq1 hp0 hp1 hsupp k T hk1 hT
  have hlabelRel : labelRelEntropy q p = -Real.log P := by
    unfold labelRelEntropy
    have : ∀ x, q x * Real.log (q x / p x) = (if x ∈ Bad then p x else 0) * (-Real.log P) / P := by
      intro x
      simp only [hqdef]
      split_ifs with hx
      · by_cases hpx : p x = 0
        · simp [hpx]
        · have h1 : p x / P / p x = P⁻¹ := by field_simp
          rw [h1, Real.log_inv]
          ring
      · simp
    simp_rw [this]
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← hPdef]
    field_simp
  have hSle : S ≤ (1 / 2) * ((-Real.log P + Real.log 2) / T) := by
    have e1 : S = (1 / 2) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), ∑ x, q x * Delta p ρ A (k * t) k x) := by
      have hx : ∀ x, q x * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), (1 / 2) * Δ x t) =
          ∑ t ∈ Finset.Ico T (2 * T), (1 / 2) * ((T : ℝ)⁻¹ * (q x * Delta p ρ A (k * t) k x)) := by
        intro x
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp only [hΔ]
        ring
      rw [hSdef, Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [e1, ← hlabelRel]
    linarith
  -- numerics
  have he16 : e ≤ 1 / 16 := by
    have hkε : (12 : ℝ) ≤ k * ε ^ 2 := by rw [div_le_iff₀ hε2] at hk; linarith
    have h1 : Real.exp (-((k : ℝ) * ε ^ 2) / 2) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-6 : ℝ) ≤ 1 / 64 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have : (2 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
        pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) 6
      rw [← Real.exp_nat_mul] at this
      norm_num at this ⊢
      linarith
    simp only [he]; linarith
  have hsq : 1 / 16 < Real.sqrt S := by linarith
  have hS1 : (1 / 16) ^ 2 < S := (Real.lt_sqrt (by norm_num)).mp hsq
  have hL : (T : ℝ) / 128 < -Real.log P + Real.log 2 := by
    have h3 : (1 / 16 : ℝ) ^ 2 < 1 / 2 * ((-Real.log P + Real.log 2) / T) := lt_of_lt_of_le hS1 hSle
    have h4 : (1 : ℝ) / 128 < (-Real.log P + Real.log 2) / T := by nlinarith
    rw [lt_div_iff₀ hTpos] at h4
    linarith
  have hlogP : Real.log P < Real.log 2 - T / 128 := by linarith
  show P ≤ _
  calc P = Real.exp (Real.log P) := (Real.exp_log hPpos).symm
    _ ≤ Real.exp (Real.log 2 - T / 128) := Real.exp_le_exp.mpr hlogP.le
    _ = 2 * Real.exp (-(T : ℝ) / 128) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num), neg_div]

open P31 CA CA2 P47 in
theorem solution {L d : Type} [Fintype L] [Fintype d] [DecidableEq d]
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (A : Matrix d d ℂ) (ε : ℝ) (hε : 0 < ε) (k T : ℕ)
    (hT : 1 ≤ T) :
    (QAlgorithms.IsEffect A → 12 / ε ^ 2 ≤ (k : ℝ) →
      ∑ x with 1 / 8 < errProb p ρ k T A ε x, p x ≤ 2 * Real.exp (-(T : ℝ) / 128)) ∧
    (A.IsHermitian → ‖A‖ ≤ 1 → 48 / ε ^ 2 ≤ (k : ℝ) →
      ∑ x with 1 / 8 < errProb p ρ k T A ε x, p x ≤ 2 * Real.exp (-(T : ℝ) / 128)) := by
  classical
  refine ⟨fun hA hk => part1 ρ hρ p hp0 hp1 A ε hε k T hT hA hk, fun hAh hAn hk => ?_⟩
  -- rescale to the effect `(I + A)/2` at accuracy `ε/2`
  set A' : Matrix d d ℂ := (1 / 2 : ℂ) • (1 + A) with hA'
  have hsa : IsSelfAdjoint A := hAh
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self (a := A) hsa
  have h1' := IsSelfAdjoint.neg_algebraMap_norm_le_self (a := A) hsa
  have h2 : algebraMap ℝ (Matrix d d ℂ) ‖A‖ ≤ 1 := by
    rw [← map_one (algebraMap ℝ (Matrix d d ℂ))]
    exact algebraMap_mono (β := Matrix d d ℂ) hAn
  have hle : (1 - A).PosSemidef := Matrix.le_iff.mp (h1.trans h2)
  have hge : (1 + A).PosSemidef := by
    have := Matrix.le_iff.mp (le_trans (neg_le_neg h2) h1')
    rwa [sub_neg_eq_add, add_comm] at this
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.zero_le_real.mpr (by norm_num)
  have hA'eff : QAlgorithms.IsEffect A' := by
    refine ⟨hge.smul hhalf, ?_⟩
    have : 1 - A' = (1 / 2 : ℂ) • (1 - A) := by
      rw [hA', smul_add, smul_sub]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [this]
    exact hle.smul hhalf
  have hobs : ∀ y, obs A' (ρ y) = (1 + obs A (ρ y)) / 2 := by
    intro y
    unfold obs
    rw [hA', Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
      (hρ y).2]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    norm_num
    ring
  have herr : ∀ x, errProb p ρ k T A' (ε / 2) x = errProb p ρ k T A ε x := by
    intro x
    unfold errProb
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hobs]
    rw [show (1 + obs A (ρ y)) / 2 - (1 + obs A (ρ x)) / 2 = (obs A (ρ y) - obs A (ρ x)) / 2 by ring,
      abs_div, abs_two]
    constructor <;> intro h <;> linarith
  have hk' : 12 / (ε / 2) ^ 2 ≤ (k : ℝ) := by
    have : 12 / (ε / 2) ^ 2 = 48 / ε ^ 2 := by field_simp; ring
    rw [this]; exact hk
  have := part1 ρ hρ p hp0 hp1 A' (ε / 2) (by positivity) k T hT hA'eff hk'
  simp_rw [herr] at this
  exact this
