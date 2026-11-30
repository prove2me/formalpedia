-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bounded_iteratedFDerivWithin_two_halfDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T14:43:32.250356+00:00
-- url     : https://prove2.me/submissions/2a227ce0-fcf5-4cab-881b-faf379c7057f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_fe.hex_0a.Thm_FiniteEnergyPlane_exists_eLpNorm_fderiv_fderiv_halfDisk_le
import Theorems.hex_8a.hex_43.Thm_FiniteEnergyPlane_exists_norm_le_halfDisk_of_eLpNorm_fderiv_le
import Theorems.hex_49.hex_7c.Thm_FiniteEnergyPlane_isCompl_prod_map_tangent
import Theorems.hex_86.hex_2c.Thm_JHolomorphic_isAlmostComplexOn_tangent
import Theorems.hex_8f.hex_45.Thm_JHolomorphic_isJHolomorphicOn_tangent
import Theorems.hex_51.hex_84.Thm_JHolomorphic_tendstoCInftyLocOn_tangent
import Theorems.hex_26.hex_66.Thm_JHolomorphic_norm_fderiv_lift_le
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem halfDiskTwo_eLpNorm_le_of_norm_le_aux {G : Type*} [NormedAddCommGroup G] (q : ℝ≥0∞)
    (S : Set ℂ) (hS : volume S ≠ ⊤) (B : ℝ) :
    ∃ K : ℝ≥0, ∀ g : ℂ → G, MeasurableSet S → (∀ z ∈ S, ‖g z‖ ≤ B) →
      eLpNorm g q (volume.restrict S) ≤ K := by
  refine ⟨((volume S) ^ q.toReal⁻¹ * ENNReal.ofReal B).toNNReal, fun g hSm hg => ?_⟩
  have h := eLpNorm_le_of_ae_bound (p := q) (μ := volume.restrict S)
    (ae_restrict_of_forall_mem hSm hg)
  rw [Measure.restrict_apply_univ] at h
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.2 ENNReal.toReal_nonneg) hS) ENNReal.ofReal_ne_top)]
  exact h

set_option maxHeartbeats 2000000 in
theorem halfDiskTwo_core_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ)
    (hu : ∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ))
    (hhol : ∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) (u ν))
    (hmaps : ∀ ν ≥ N₀, Set.MapsTo (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) K₀)
    (hbd : ∀ ν ≥ N₀, ∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ), z.im = 0 → u ν z ∈ L)
    (hC : ∃ C : ℝ, ∀ ν ≥ N₀, ∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ), ‖fderiv ℝ (u ν) z‖ ≤ C) :
    ∀ r < ρ, ∃ N : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ), ‖z‖ ≤ r →
      ‖iteratedFDerivWithin ℝ (1 + 1) (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z‖ ≤ M := by
  -- geometry of the half-disks
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k => by exact_mod_cast le_top
  have hinf : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq (by norm_cast)
  have hDo : ∀ ρ : ℝ, IsOpen ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) := fun ρ =>
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hDsub : ∀ ρ : ℝ, ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) ⊆ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) := fun ρ z hz => ⟨hz.1, hz.2.le⟩
  have hnhds : ∀ ρ : ℝ, ∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ), ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) ∈ 𝓝 z := fun ρ z hz =>
    mem_of_superset ((hDo ρ).mem_nhds hz) (hDsub ρ)
  have hmono : ∀ ρ ρ' : ℝ, ρ' ≤ ρ → ({z : ℂ | ‖z‖ < ρ' ∧ 0 ≤ z.im} : Set ℂ) ⊆ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) := fun ρ ρ' h z hz =>
    ⟨hz.1.trans_le h, hz.2⟩
  have hmono₀ : ∀ ρ ρ' : ℝ, ρ' ≤ ρ → ({z : ℂ | ‖z‖ < ρ' ∧ 0 < z.im} : Set ℂ) ⊆ ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) := fun ρ ρ' h z hz =>
    ⟨hz.1.trans_le h, hz.2⟩
  have hinter : ∀ ρ ρ' : ℝ, ρ' ≤ ρ → ({z : ℂ | ‖z‖ < ρ' ∧ 0 ≤ z.im} : Set ℂ) = ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) ∩ ball 0 ρ' := by
    intro ρ ρ' h
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans_le h, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hUD : ∀ ρ : ℝ, UniqueDiffOn ℝ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) := by
    intro ρ
    rcases le_or_gt ρ 0 with hρ | hρ
    · have : ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) = ∅ := by
        ext z
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro h
        exact absurd (h.trans_le hρ) (not_lt.2 (norm_nonneg z))
      rw [this]; exact uniqueDiffOn_empty
    · apply uniqueDiffOn_convex
      · have : ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) = ball (0 : ℂ) ρ ∩ {z | 0 ≤ Complex.imLm z} := by
          ext z; simp [mem_ball_zero_iff]
        rw [this]
        exact (convex_ball 0 ρ).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)
      · refine ⟨((ρ / 2 : ℝ) : ℂ) * Complex.I, interior_maximal (hDsub ρ) (hDo ρ) ⟨?_, ?_⟩⟩
        · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos hρ)]
          linarith
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
            Complex.I_re, mul_one, mul_zero, add_zero]
          linarith
  have hcl : ∀ ρ : ℝ, ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) ⊆ closure ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) := by
    intro ρ z hz
    have ht : Tendsto (fun ε : ℝ => z + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun ε : ℝ => z + (ε : ℂ) * Complex.I) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    apply mem_closure_of_tendsto ht
    have hb : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), z + (ε : ℂ) * Complex.I ∈ ball (0 : ℂ) ρ :=
      ht (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz.1))
    filter_upwards [hb, self_mem_nhdsWithin] with ε hε hε0
    refine ⟨mem_ball_zero_iff.1 hε, ?_⟩
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    linarith [hz.2, mem_Ioi.1 hε0]
  have hclosed : ∀ (F : Type _) [NormedAddCommGroup F] (ρ : ℝ) (g : ℂ → F) (S : Set F),
      IsClosed S → ContinuousOn g ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) → (∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ), g z ∈ S) → ∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ), g z ∈ S := by
    intro F _ ρ g S hS hg hin z hz
    have h1 := ((hg z hz).mono (hDsub ρ)).mem_closure_image (hcl ρ hz)
    exact hS.closure_subset_iff.2 (image_subset_iff.2 hin) h1
  intro r hr
  obtain ⟨C, hC⟩ := hC
  set p : ℝ := 3 with hpdef
  have hp : (2 : ℝ) < p := by norm_num [hpdef]
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [ENNReal.one_le_ofReal]; linarith
  set r' : ℝ := r + 2 * (ρ - r) / 3 with hr'
  set r'' : ℝ := r + (ρ - r) / 3 with hr''
  have hrr'' : r < r'' := by rw [hr'']; linarith
  have hr''r' : r'' < r' := by rw [hr'', hr']; linarith
  have hrr' : r < r' := hrr''.trans hr''r'
  have hr'ρ : r' < ρ := by rw [hr']; linarith
  have hsub : ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) ⊆ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) := hmono ρ r' hr'ρ.le
  have hsub₀ : ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ) ⊆ ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) := hmono₀ ρ r' hr'ρ.le
  -- uniform bound of the first derivative up to the boundary
  have hC' : ∀ ν ≥ N₀, ∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ), ‖fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z‖ ≤ C := by
    intro ν hν z hz
    have h := hclosed (ℂ →L[ℝ] E) ρ (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ)) (closedBall 0 C)
      isClosed_closedBall ((hu ν hν).continuousOn_fderivWithin (hUD ρ) (hle 1)) (by
        intro z hz
        rw [mem_closedBall_zero_iff, fderivWithin_of_mem_nhds (hnhds ρ z hz)]
        exact hC ν hν z hz) z hz
    simpa using h
  have hvol : ∀ s : ℝ, volume ({z : ℂ | ‖z‖ < s ∧ 0 < z.im} : Set ℂ) ≠ ⊤ := fun s =>
    ((measure_mono (fun z (hz : z ∈ ({z : ℂ | ‖z‖ < s ∧ 0 < z.im} : Set ℂ)) => mem_ball_zero_iff.2 hz.1)).trans_lt
      measure_ball_lt_top).ne
  -- `L^p` bound of the first derivative, then of the second
  obtain ⟨C₁, hC₁⟩ := halfDiskTwo_eLpNorm_le_of_norm_le_aux (G := ℂ →L[ℝ] E)
    (ENNReal.ofReal p) ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) (hvol ρ) C
  have hDuLp : ∀ ν ≥ N₀, eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
      (volume.restrict ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ)) ≤ C₁ :=
    fun ν hν => hC₁ _ (hDo ρ).measurableSet (hC ν hν)
  obtain ⟨N₁, C₂, hP1⟩ := exists_eLpNorm_fderiv_fderiv_halfDisk_le p hp J Jν O K₀ hJ hJν hconv
    L hL hK₀ hK₀O ρ u N₀ hu hhol hmaps hbd ⟨C₁, hDuLp⟩ r' hr'ρ
  set N₂ := max N₀ N₁ with hN₂
  -- the `s`-direction tangent lift
  set v : ℕ → ℂ → E × E := fun ν z => (u ν z, fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z 1) with hv
  have hJinj : ∀ x ∈ O, Function.Injective (J x) := by
    intro x hx a b hab
    have h2 := hJ.2.2 x hx
    have ha := congrArg (fun T : E →L[ℝ] E => T a) h2
    have hb := congrArg (fun T : E →L[ℝ] E => T b) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha
    exact neg_injective (ha.symm.trans hb)
  have hLT : ∀ x ∈ O ×ˢ (univ : Set E), x ∈ L.prod L →
      IsCompl (L.prod L) ((L.prod L).map
        ((((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
          ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
            (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)) :
              E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) := by
    rintro x ⟨hxO, -⟩ hxL
    exact isCompl_prod_map_tangent (J x.1) (fderiv ℝ J x.1 x.2) (hJinj x.1 hxO) L
      (hL x.1 hxO hxL.1)
  have hveq : ∀ ν, ∀ z ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ), (fun w => (u ν w, fderiv ℝ (u ν) w 1)) =ᶠ[𝓝 z] v ν := by
    intro ν z hz
    filter_upwards [(hDo ρ).mem_nhds hz] with w hw
    simp only [hv]
    rw [fderivWithin_of_mem_nhds (hnhds ρ w hw)]
  have hv_cd : ∀ ν ≥ N₂, ContDiffOn ℝ ∞ (v ν) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) := by
    intro ν hν
    have hν0 : N₀ ≤ ν := le_of_max_le_left hν
    exact ((hu ν hν0).prodMk
      (((hu ν hν0).fderivWithin (hUD ρ) hinf).clm_apply contDiffOn_const)).mono hsub
  have hv_hol : ∀ ν ≥ N₂, JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((Jν ν x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((Jν ν x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ (Jν ν) x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E))) ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ) (v ν) := by
    intro ν hν
    have hν0 : N₀ ≤ ν := le_of_max_le_left hν
    have hH := JHolomorphic.isJHolomorphicOn_tangent (Jν ν) O (hJν ν) ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ) (hDo r') (u ν)
      (((hu ν hν0).of_le (hle 2)).mono (hsub₀.trans (hDsub ρ)))
      (fun z hz => hhol ν hν0 z (hsub₀ hz))
      (fun z hz => hK₀O (hmaps ν hν0 (hDsub ρ (hsub₀ hz)))) 1
    intro z hz
    have heq := hveq ν z (hsub₀ hz)
    obtain ⟨hd, hdb⟩ := hH z hz
    refine ⟨hd.congr_of_eventuallyEq heq.symm, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    rw [← heq.fderiv_eq, ← heq.eq_of_nhds]
    exact hdb
  have hv_maps : ∀ ν ≥ N₂, Set.MapsTo (v ν) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) (K₀ ×ˢ closedBall 0 C) := by
    intro ν hν z hz
    have hν0 : N₀ ≤ ν := le_of_max_le_left hν
    refine ⟨hmaps ν hν0 (hsub hz), mem_closedBall_zero_iff.2 ?_⟩
    calc ‖fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z 1‖ ≤ ‖fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z‖ * ‖(1 : ℂ)‖ :=
          (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z).le_opNorm 1
      _ ≤ C := by rw [norm_one, mul_one]; exact hC' ν hν0 z (hsub hz)
  have hv_bd : ∀ ν ≥ N₂, ∀ z ∈ ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ), z.im = 0 → v ν z ∈ L.prod L := by
    intro ν hν z hz h0
    have hν0 : N₀ ≤ ν := le_of_max_le_left hν
    refine ⟨hbd ν hν0 z (hsub hz) h0, ?_⟩
    show fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z 1 ∈ L
    have hzρ : ‖z‖ < ρ := (hsub hz).1
    have hdiff : HasFDerivWithinAt (u ν) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z :=
      ((hu ν hν0).differentiableOn (by simp) z (hsub hz)).hasFDerivWithinAt
    have hc : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      have : Continuous (fun t : ℝ => z + (t : ℂ)) := by fun_prop
      simpa using this.tendsto 0
    have hT : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z + (t : ℂ) ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) ∧ (z + (t : ℂ)).im = 0 := by
      filter_upwards [hc (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzρ))] with t ht
      have him : (z + (t : ℂ)).im = 0 := by simp [h0]
      exact ⟨⟨mem_ball_zero_iff.1 ht, him.symm ▸ le_refl 0⟩, him⟩
    have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
        simpa using HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))
      simpa using h0.const_add z
    have hg : HasDerivAt (fun t : ℝ => u ν (z + (t : ℂ))) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) z 1) 0 := by
      have h2 := hdiff.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ))
        (s := {t : ℝ | z + (t : ℂ) ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ)}) h1.hasDerivWithinAt (fun t ht => ht) (by simp)
      exact h2.hasDerivAt (hT.mono fun t ht => ht.1)
    have hs := hasDerivAt_iff_tendsto_slope.1 hg
    refine L.closed_of_finiteDimensional.mem_of_tendsto hs ?_
    filter_upwards [nhdsWithin_le_nhds hT] with t ht
    rw [slope_def_module]
    refine L.smul_mem _ (L.sub_mem (hbd ν hν0 _ ht.1 ht.2) ?_)
    simpa using hbd ν hν0 z (hsub hz) h0
  -- `L^p` bound of the derivative of the lift
  have hv_Lp : ∀ ν ≥ N₂, eLpNorm (fderiv ℝ (v ν)) (ENNReal.ofReal p)
      (volume.restrict ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ)) ≤ (C₁ : ℝ≥0∞) + C₂ := by
    intro ν hν
    have hν0 : N₀ ≤ ν := le_of_max_le_left hν
    have hpt : ∀ z ∈ ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ), ‖fderiv ℝ (v ν) z‖ ≤
        ‖fderiv ℝ (u ν) z‖ + ‖fderiv ℝ (fderiv ℝ (u ν)) z‖ := by
      intro z hz
      have hzD := hsub₀ hz
      have hcd : ContDiffAt ℝ ∞ (u ν) z := (hu ν hν0).contDiffAt (hnhds ρ z hzD)
      rw [← (hveq ν z hzD).fderiv_eq]
      exact JHolomorphic.norm_fderiv_lift_le (u ν) z 1 (by simp)
        (hcd.differentiableAt (by simp))
        ((hcd.fderiv_right (m := 1) (hle (1 + 1))).differentiableAt (by simp))
    calc eLpNorm (fderiv ℝ (v ν)) (ENNReal.ofReal p) (volume.restrict ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ))
        ≤ eLpNorm ((fun z => ‖fderiv ℝ (u ν) z‖) + (fun z => ‖fderiv ℝ (fderiv ℝ (u ν)) z‖))
            (ENNReal.ofReal p) (volume.restrict ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ)) := by
          refine eLpNorm_mono_ae (ae_restrict_of_forall_mem (hDo r').measurableSet
            fun z hz => ?_)
          refine (hpt z hz).trans (le_of_eq ?_)
          simp only [Pi.add_apply, Real.norm_eq_abs]
          rw [abs_of_nonneg (by positivity)]
      _ ≤ eLpNorm (fun z => ‖fderiv ℝ (u ν) z‖) (ENNReal.ofReal p) (volume.restrict ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ)) +
          eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ (u ν)) z‖) (ENNReal.ofReal p)
            (volume.restrict ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ)) :=
          eLpNorm_add_le (measurable_fderiv ℝ (u ν)).norm.aestronglyMeasurable
            (measurable_fderiv ℝ (fderiv ℝ (u ν))).norm.aestronglyMeasurable hq1
      _ = eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p) (volume.restrict ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ)) +
          eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p) (volume.restrict ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ)) := by
          rw [eLpNorm_norm (fderiv ℝ (u ν)), eLpNorm_norm (fderiv ℝ (fderiv ℝ (u ν)))]
      _ ≤ (C₁ : ℝ≥0∞) + C₂ := add_le_add
          ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub₀ le_rfl)).trans (hDuLp ν hν0))
          (hP1 ν (le_of_max_le_right hν))
  -- second derivatives of the lift
  obtain ⟨N₃, C₃, hP2⟩ := exists_eLpNorm_fderiv_fderiv_halfDisk_le p hp _ _ (O ×ˢ univ)
    (K₀ ×ˢ closedBall 0 C)
    (JHolomorphic.isAlmostComplexOn_tangent J O hJ)
    (fun ν => JHolomorphic.isAlmostComplexOn_tangent (Jν ν) O (hJν ν))
    (JHolomorphic.tendstoCInftyLocOn_tangent J Jν O hJ hJν hconv) (L.prod L) hLT
    (hK₀.prod (isCompact_closedBall 0 C)) (prod_mono hK₀O (subset_univ _)) r' v N₂
    hv_cd hv_hol hv_maps hv_bd ⟨C₁ + C₂, fun ν hν => by rw [ENNReal.coe_add]; exact hv_Lp ν hν⟩
    r'' hr''r'
  -- pointwise bound of the derivative of the lift
  have hsub₂ : ({z : ℂ | ‖z‖ < r'' ∧ 0 ≤ z.im} : Set ℂ) ⊆ ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) := hmono r' r'' hr''r'.le
  have hsub₂₀ : ({z : ℂ | ‖z‖ < r'' ∧ 0 < z.im} : Set ℂ) ⊆ ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ) := hmono₀ r' r'' hr''r'.le
  have hgeq : ∀ ν, ∀ z ∈ ({z : ℂ | ‖z‖ < r' ∧ 0 < z.im} : Set ℂ), fderivWithin ℝ (v ν) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) =ᶠ[𝓝 z] fderiv ℝ (v ν) := by
    intro ν z hz
    filter_upwards [(hDo r').mem_nhds hz] with w hw
    exact fderivWithin_of_mem_nhds (hnhds r' w hw)
  obtain ⟨M₁, hM₁⟩ := exists_norm_le_halfDisk_of_eLpNorm_fderiv_le p hp r''
    (fun ν => fderivWithin ℝ (v ν) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ)) (max N₂ N₃)
    (fun ν hν => (((hv_cd ν (le_of_max_le_left hν)).fderivWithin (hUD r') hinf).of_le
      (hle 1)).mono hsub₂)
    ⟨max (C₁ + C₂) C₃, fun ν hν => by
      have hν2 : N₂ ≤ ν := le_of_max_le_left hν
      have hν3 : N₃ ≤ ν := le_of_max_le_right hν
      refine ⟨?_, ?_⟩
      · rw [eLpNorm_congr_ae (g := fderiv ℝ (v ν)) (ae_restrict_of_forall_mem
          (hDo r'').measurableSet fun z hz => (hgeq ν z (hsub₂₀ hz)).eq_of_nhds)]
        refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub₂₀ le_rfl)).trans
          ((hv_Lp ν hν2).trans ?_)
        rw [← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 (le_max_left _ _)
      · rw [eLpNorm_congr_ae (g := fderiv ℝ (fderiv ℝ (v ν))) (ae_restrict_of_forall_mem
          (hDo r'').measurableSet fun z hz => (hgeq ν z (hsub₂₀ hz)).fderiv_eq)]
        exact (hP2 ν hν3).trans (ENNReal.coe_le_coe.2 (le_max_right _ _))⟩
    r hrr''
  obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall 0
  set Dk : ℝ := 1 + |R| + |C| + |M₁| with hDk
  have hDk1 : 1 ≤ Dk := by
    rw [hDk]; linarith [abs_nonneg R, abs_nonneg C, abs_nonneg M₁]
  have hDk0 : 0 ≤ Dk := zero_le_one.trans hDk1
  have hvb : ∀ ν ≥ max N₂ N₃, ∀ z ∈ ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ), ‖z‖ ≤ r → ∀ k ≤ 1,
      ‖iteratedFDerivWithin ℝ k (v ν) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) z‖ ≤ Dk := by
    intro ν hν z hz hzr k hk
    have hν2 : N₂ ≤ ν := le_of_max_le_left hν
    interval_cases k
    · rw [norm_iteratedFDerivWithin_zero]
      obtain ⟨h1, h2⟩ := hv_maps ν hν2 hz
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · have := mem_closedBall_zero_iff.1 (hR h1)
        rw [hDk]; linarith [le_abs_self R, abs_nonneg C, abs_nonneg M₁]
      · have := mem_closedBall_zero_iff.1 h2
        rw [hDk]; linarith [le_abs_self C, abs_nonneg R, abs_nonneg M₁]
    · rw [norm_iteratedFDerivWithin_one _ (hUD r' z hz)]
      have := hM₁ ν hν z ⟨lt_of_le_of_lt hzr hrr'', hz.2⟩ hzr
      rw [hDk]; linarith [le_abs_self M₁, abs_nonneg R, abs_nonneg C]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 1 := ⟨1, rfl⟩
  have hvb' : ∀ ν ≥ max N₂ N₃, ∀ z ∈ ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ), ‖z‖ ≤ r → ∀ k ≤ n,
      ‖iteratedFDerivWithin ℝ k (v ν) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) z‖ ≤ Dk := by subst hn; exact hvb
  rw [show (1 + 1 : ℕ) = n + 1 by rw [hn]]
  -- bounds on the derivatives of the structures `Jν` on `K₀`
  have hJb : ∃ N₄ : ℕ, ∃ CJ : ℝ, 0 ≤ CJ ∧ ∀ ν ≥ N₄, ∀ x ∈ K₀, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (Jν ν) x‖ ≤ CJ := by
    have hcont : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ i J x‖ ≤ B := fun i =>
      hK₀.exists_bound_of_continuousOn
        (((hJ.2.1.continuousOn_iteratedFDerivWithin (hle i) hJ.1.uniqueDiffOn).congr
          fun x hx => (iteratedFDerivWithin_of_isOpen i hJ.1 hx).symm).mono hK₀O)
    choose B hB using hcont
    have hev : ∀ᶠ ν in atTop, ∀ i ∈ Finset.range (n + 1), ∀ x ∈ K₀,
        ‖iteratedFDeriv ℝ i (Jν ν) x‖ ≤ B i + 1 := by
      rw [Filter.eventually_all_finset]
      intro i _
      have h := Metric.tendstoUniformlyOn_iff.1 (hconv K₀ hK₀O hK₀ i) 1 one_pos
      filter_upwards [h] with ν hν x hx
      have h1 := hν x hx
      rw [dist_eq_norm] at h1
      calc ‖iteratedFDeriv ℝ i (Jν ν) x‖
          ≤ ‖iteratedFDeriv ℝ i J x‖ + ‖iteratedFDeriv ℝ i J x - iteratedFDeriv ℝ i (Jν ν) x‖ := by
            have := norm_sub_norm_le (iteratedFDeriv ℝ i (Jν ν) x) (iteratedFDeriv ℝ i J x)
            rw [norm_sub_rev (iteratedFDeriv ℝ i (Jν ν) x)] at this
            linarith
        _ ≤ B i + 1 := add_le_add (hB i x hx) h1.le
    obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 hev
    refine ⟨N₄, 1 + ∑ i ∈ Finset.range (n + 1), |B i|,
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      fun ν hν x hx i hi => ?_⟩
    have him : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    refine (hN₄ ν hν i him x hx).trans ?_
    have := (le_abs_self (B i)).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) him)
    linarith
  obtain ⟨N₄, CJ, hCJ, hJb⟩ := hJb
  -- the final constant
  set A := ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM with hA
  set B := ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM with hB
  refine ⟨max (max N₂ N₃) N₄, ‖A‖ * Dk + ‖B‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((i.factorial : ℝ) * CJ * Dk ^ i) * Dk, fun ν hν z hz hzr => ?_⟩
  have hν23 : max N₂ N₃ ≤ ν := le_of_max_le_left hν
  have hν2 : N₂ ≤ ν := le_of_max_le_left hν23
  have hν0 : N₀ ≤ ν := le_of_max_le_left hν2
  have hν4 : N₄ ≤ ν := le_of_max_le_right hν
  have hzr' : z ∈ ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) := ⟨lt_of_le_of_lt hzr hrr', hz.2⟩
  have hzball : z ∈ ball (0 : ℂ) r' := mem_ball_zero_iff.2 hzr'.1
  -- `Du = A(∂ₛu) + B(Jν(u) ∂ₛu)` on `({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ)`
  have hfd : ContinuousOn (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ)) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) :=
    (hu ν hν0).continuousOn_fderivWithin (hUD ρ) (hle 1)
  have hv2cd : ContDiffOn ℝ ∞ (fun w => fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) :=
    (((hu ν hν0).fderivWithin (hUD ρ) hinf).clm_apply contDiffOn_const).mono hsub
  have hJucd : ContDiffOn ℝ ∞ (fun w => Jν ν (u ν w)) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) :=
    ((hJν ν).2.1.comp (hu ν hν0) (fun w hw => hK₀O (hmaps ν hν0 hw))).mono hsub
  have hEq : EqOn (fun w => A (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1) +
      B (Jν ν (u ν w) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1))) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ)) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) := by
    intro w hw
    have hcont : ContinuousOn (fun w => (A (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1) +
        B (Jν ν (u ν w) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1))) - fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w)
        ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) := by
      have h2 : ContinuousOn (fun w => fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) :=
        hv2cd.continuousOn
      have h3 : ContinuousOn (fun w => Jν ν (u ν w) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1)) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) :=
        hJucd.continuousOn.clm_apply h2
      exact ((A.continuous.comp_continuousOn h2).add (B.continuous.comp_continuousOn h3)).sub
        (hfd.mono hsub)
    have h := hclosed (ℂ →L[ℝ] E) r' _ {0} isClosed_singleton hcont (by
      intro w hw
      have hwρ : w ∈ ({z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} : Set ℂ) := hsub₀ hw
      simp only [mem_singleton_iff, sub_eq_zero]
      rw [fderivWithin_of_mem_nhds (hnhds ρ w hwρ)]
      have hcr := (hhol ν hν0 w hwρ).2
      unfold JHolomorphic.dbarJ at hcr
      have hJJ := (hJν ν).2.2 (u ν w) (hK₀O (hmaps ν hν0 (hDsub ρ hwρ)))
      have hI : Jν ν (u ν w) (fderiv ℝ (u ν) w 1) = fderiv ℝ (u ν) w Complex.I := by
        have h1 : fderiv ℝ (u ν) w 1 = -Jν ν (u ν w) (fderiv ℝ (u ν) w Complex.I) :=
          eq_neg_of_add_eq_zero_left hcr
        rw [h1, map_neg]
        have := congrArg (fun T : E →L[ℝ] E => T (fderiv ℝ (u ν) w Complex.I)) hJJ
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
          ContinuousLinearMap.id_apply] at this
        rw [this, neg_neg]
      rw [hI]
      refine ContinuousLinearMap.ext fun a => ?_
      have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_rhs => rw [ha, map_add, map_smul, map_smul]
      simp [A, B]) w hw
    exact sub_eq_zero.1 h
  rw [← norm_iteratedFDerivWithin_fderivWithin (hUD ρ) hz,
    ← iteratedFDerivWithin_inter_open isOpen_ball hzball, ← hinter ρ r' hr'ρ.le,
    ← iteratedFDerivWithin_congr hEq hzr' n]
  -- bounds on the pieces
  have hv2b : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun w => fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1)
      ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) z‖ ≤ Dk := by
    intro k hk
    have h := (ContinuousLinearMap.snd ℝ E E).iteratedFDerivWithin_comp_left
      ((hv_cd ν hν2).contDiffWithinAt hzr') (hUD r') hzr' (i := k) (hle k)
    have hfun : ((ContinuousLinearMap.snd ℝ E E) ∘ v ν) =
        fun w => fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1 := rfl
    rw [hfun] at h
    rw [h]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ E E)).trans
      (hvb' ν hν23 z hzr' hzr k hk)
  have hub : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (u ν) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) z‖ ≤ Dk := by
    intro k hk
    have h := (ContinuousLinearMap.fst ℝ E E).iteratedFDerivWithin_comp_left
      ((hv_cd ν hν2).contDiffWithinAt hzr') (hUD r') hzr' (i := k) (hle k)
    have hfun : ((ContinuousLinearMap.fst ℝ E E) ∘ v ν) = u ν := rfl
    rw [hfun] at h
    rw [h]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E E)).trans
      (hvb' ν hν23 z hzr' hzr k hk)
  have hJub : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun w => Jν ν (u ν w)) ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ) z‖ ≤
      (i.factorial : ℝ) * CJ * Dk ^ i := by
    intro i hi
    have h := norm_iteratedFDerivWithin_comp_le (g := Jν ν) (f := u ν) (s := ({z : ℂ | ‖z‖ < r' ∧ 0 ≤ z.im} : Set ℂ)) (t := O)
      (x := z) (n := i) (N := ∞) (hJν ν).2.1 ((hu ν hν0).mono hsub) (hle i)
      (hJν ν).1.uniqueDiffOn (hUD r') (fun w hw => hK₀O (hmaps ν hν0 (hsub hw))) hzr'
      (C := CJ) (D := Dk) (by
        intro j hj
        rw [iteratedFDerivWithin_of_isOpen j (hJν ν).1 (hK₀O (hmaps ν hν0 (hsub hzr')))]
        exact hJb ν hν4 _ (hmaps ν hν0 (hsub hzr')) j (hj.trans hi)) (by
        intro j hj1 hj
        exact (hub j (hj.trans hi)).trans (le_self_pow₀ hDk1 (by omega)))
    exact h
  have hsplit := iteratedFDerivWithin_add_apply (f := fun w => A (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1))
    (g := fun w => B (Jν ν (u ν w) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1)))
    ((A.contDiff.comp_contDiffOn (hv2cd.of_le (hle n))).contDiffWithinAt hzr')
    ((B.contDiff.comp_contDiffOn ((hJucd.clm_apply hv2cd).of_le (hle n))).contDiffWithinAt hzr')
    (hUD r') hzr' (i := n)
  have hfadd : ((fun w => A (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1)) +
      fun w => B (Jν ν (u ν w) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1))) =
      fun w => A (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1) +
        B (Jν ν (u ν w) (fderivWithin ℝ (u ν) ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} : Set ℂ) w 1)) := rfl
  rw [hfadd] at hsplit
  rw [hsplit]
  have h1 := A.iteratedFDerivWithin_comp_left (hv2cd.contDiffWithinAt hzr') (hUD r') hzr'
    (i := n) (hle n)
  have h2 := B.iteratedFDerivWithin_comp_left ((hJucd.clm_apply hv2cd).contDiffWithinAt hzr')
    (hUD r') hzr' (i := n) (hle n)
  simp only [Function.comp_def] at h1 h2
  rw [h1, h2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (A.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hv2b n le_rfl) (norm_nonneg _))
  · refine (B.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_iteratedFDerivWithin_clm_apply hJucd hv2cd (hUD r') hzr' (hle n)).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hJub i hin) (Nat.cast_nonneg _))
      (hv2b (n - i) (Nat.sub_le n i)) (norm_nonneg _) ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCJ) (pow_nonneg hDk0 _))

theorem exists_bounded_iteratedFDerivWithin_two_halfDisk_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    (∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν ≥ N₀, Set.MapsTo (u ν) D K₀) → (∀ ν ≥ N₀, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν ≥ N₀, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∀ r < ρ, ∃ N : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ D, ‖z‖ ≤ r →
      ‖iteratedFDerivWithin ℝ 2 (u ν) D z‖ ≤ M := by
  intro D D₀ hu hhol hmaps hbd hC
  exact halfDiskTwo_core_aux J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O ρ u N₀ hu hhol hmaps hbd hC

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    (∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν ≥ N₀, Set.MapsTo (u ν) D K₀) → (∀ ν ≥ N₀, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν ≥ N₀, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∀ r < ρ, ∃ N : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ D, ‖z‖ ≤ r →
      ‖iteratedFDerivWithin ℝ 2 (u ν) D z‖ ≤ M :=
  exists_bounded_iteratedFDerivWithin_two_halfDisk_aux J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O ρ u N₀
