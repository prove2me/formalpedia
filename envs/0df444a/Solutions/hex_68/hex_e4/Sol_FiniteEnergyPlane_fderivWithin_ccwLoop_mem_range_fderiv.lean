-- Prove2me | solution 1 for FiniteEnergyPlane.fderivWithin_ccwLoop_mem_range_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:54:11.633037+00:00
-- url     : https://prove2.me/submissions/b0b58b95-3eb6-4d4f-9eda-882ae09cae8e

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology Asymptotics
open scoped ContDiff Real

theorem hasDerivAt_ccwLoop_one (t : ℝ) :
    HasDerivAt (ccwLoop 1) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (((2 * π * s : ℝ) : ℂ) * Complex.I))
      (((2 * π : ℝ) : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := (h1.cexp).const_mul ((1 : ℝ) : ℂ)
  have hfun : ccwLoop 1 = fun s : ℝ => ((1 : ℝ) : ℂ) *
      Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) := by
    funext s; rfl
  rw [hfun]
  refine h2.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

theorem norm_ccwLoop_one (s : ℝ) : ‖ccwLoop 1 s‖ = 1 := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [Complex.norm_exp_ofReal_mul_I]

theorem fderivWithin_ccwLoop_mem_range_fderiv_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ 1 e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t))) (u : ℂ → F)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (huc : ∀ t, u (ccwLoop 1 t) = e (c t)) (t : ℝ) :
    fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∈
      Set.range (fderiv ℝ e (c t)) := by
  classical
  set L := fderiv ℝ e (c t) with hL
  set S : Submodule ℝ F := LinearMap.range (L : ℂ →ₗ[ℝ] F) with hS
  obtain ⟨q, hq⟩ := S.exists_isCompl
  set P : F →L[ℝ] q :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto q S hq.symm) with hP
  have hker : ∀ x, P x = 0 ↔ x ∈ S := by
    intro x
    have h := Submodule.ker_projectionOnto (p := q) (q := S) hq.symm
    rw [← h, LinearMap.mem_ker]
    rfl
  -- the derivative of `u ∘ γ`
  set Du := fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t) with hDu
  have hmem : ∀ s, ccwLoop 1 s ∈ closedBall (0 : ℂ) 1 := by
    intro s; simp [norm_ccwLoop_one]
  have hDuw : HasFDerivWithinAt u Du (closedBall 0 1) (ccwLoop 1 t) :=
    ((hu.differentiableOn (by simp)) _ (hmem t)).hasFDerivWithinAt
  set v : F := Du ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) with hv
  have hdv : HasDerivAt (fun s => u (ccwLoop 1 s)) v t :=
    hDuw.comp_hasDerivAt t (hasDerivAt_ccwLoop_one t) (Eventually.of_forall hmem)
  -- `P ∘ u ∘ γ` has derivative `0` at `t`
  have hL0 : HasFDerivAt e L (c t) := (he.differentiable (by simp) _).hasFDerivAt
  obtain ⟨K, hKpos, hK⟩ := (L : ℂ →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (hinj t))
  have hKb : ∀ x : ℂ, ‖x‖ ≤ K * ‖L x‖ := by
    intro x
    have := hK.le_mul_dist x 0
    simpa [dist_eq_norm] using this
  set g : ℝ → ℂ := fun s => c s - c t with hg
  have hgt : Tendsto g (𝓝 t) (𝓝 0) := by
    have := (hc.tendsto t).sub_const (c t)
    simpa [hg] using this
  have hlo : (fun h : ℂ => e (c t + h) - e (c t) - L h) =o[𝓝 0] fun h => h :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hL0
  have hA : (fun s => e (c s) - e (c t) - L (g s)) =o[𝓝 t] g := by
    have := hlo.comp_tendsto hgt
    refine this.congr_left (fun s => ?_)
    simp [hg, Function.comp]
  -- `g = O(s - t)`
  have hΔ : (fun s => u (ccwLoop 1 s) - u (ccwLoop 1 t)) =O[𝓝 t] fun s => s - t :=
    hdv.isBigO_sub
  have hgO : g =O[𝓝 t] fun s => s - t := by
    have hε : (0 : ℝ) < (2 * K)⁻¹ := by positivity
    have hev : ∀ᶠ s in 𝓝 t, ‖e (c s) - e (c t) - L (g s)‖ ≤ (2 * (K : ℝ))⁻¹ * ‖g s‖ :=
      hA.def hε
    have hg2 : g =O[𝓝 t] fun s => u (ccwLoop 1 s) - u (ccwLoop 1 t) := by
      refine IsBigO.of_bound (2 * K) ?_
      filter_upwards [hev] with s hs
      have h1 := hKb (g s)
      have h2 : ‖L (g s)‖ ≤ ‖e (c s) - e (c t)‖ + ‖e (c s) - e (c t) - L (g s)‖ := by
        calc ‖L (g s)‖ = ‖(e (c s) - e (c t)) - (e (c s) - e (c t) - L (g s))‖ := by
              rw [sub_sub_cancel]
          _ ≤ ‖e (c s) - e (c t)‖ + ‖e (c s) - e (c t) - L (g s)‖ := norm_sub_le _ _
      rw [huc s, huc t]
      have hKK : (K : ℝ) * (2 * (K : ℝ))⁻¹ = 1 / 2 := by
        have : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
        field_simp
      have h3 : (K : ℝ) * ‖e (c s) - e (c t) - L (g s)‖ ≤ 1 / 2 * ‖g s‖ := by
        calc (K : ℝ) * ‖e (c s) - e (c t) - L (g s)‖ ≤ K * ((2 * (K : ℝ))⁻¹ * ‖g s‖) :=
              mul_le_mul_of_nonneg_left hs (NNReal.coe_nonneg K)
          _ = 1 / 2 * ‖g s‖ := by rw [← mul_assoc, hKK]
      have h4 : (K : ℝ) * ‖L (g s)‖ ≤ K * ‖e (c s) - e (c t)‖ + K * ‖e (c s) - e (c t) - L (g s)‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg K)
      linarith
    exact hg2.trans hΔ
  have hPo : (fun s => P (u (ccwLoop 1 s)) - P (u (ccwLoop 1 t))) =o[𝓝 t] fun s => s - t := by
    have h1 : (fun s => P (e (c s) - e (c t) - L (g s))) =o[𝓝 t] fun s => s - t :=
      (P.isBigO_comp _ _).trans_isLittleO (hA.trans_isBigO hgO)
    refine h1.congr_left (fun s => ?_)
    have hLS : P (L (g s)) = 0 := (hker _).mpr ⟨g s, rfl⟩
    rw [map_sub, map_sub, hLS, sub_zero, huc s, huc t]
  have hd0 : HasDerivAt (fun s => P (u (ccwLoop 1 s))) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hPo
  have hdP : HasDerivAt (fun s => P (u (ccwLoop 1 s))) (P v) t :=
    P.hasFDerivAt.comp_hasDerivAt t hdv
  have hPv : P v = 0 := hdP.unique hd0
  have hvS : v ∈ S := (hker v).mp hPv
  -- rescale
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hw : Du (Complex.I * ccwLoop 1 t) = (2 * π : ℝ)⁻¹ • v := by
    rw [hv, map_smul, smul_smul, inv_mul_cancel₀ hπ, one_smul]
  rw [hw]
  obtain ⟨y, hy⟩ := S.smul_mem (2 * π : ℝ)⁻¹ hvS
  exact ⟨y, hy⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ 1 e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t))) (u : ℂ → F)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (huc : ∀ t, u (ccwLoop 1 t) = e (c t)) (t : ℝ) :
    fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∈
      Set.range (fderiv ℝ e (c t)) :=
  fderivWithin_ccwLoop_mem_range_fderiv_aux e he c hc hinj u hu huc t
