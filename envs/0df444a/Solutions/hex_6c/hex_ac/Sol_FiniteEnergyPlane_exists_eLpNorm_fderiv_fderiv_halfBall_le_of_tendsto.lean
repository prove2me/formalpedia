-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T12:18:28.588434+00:00
-- url     : https://prove2.me/submissions/a6e39c80-2dec-4135-8998-e4c156e7f388

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_86.hex_ec.Thm_FiniteEnergyPlane_exists_eLpNorm_partials_le_halfPlane_of_isCompact
import Theorems.hex_3f.hex_e9.Thm_FiniteEnergyPlane_enorm_sub_le_halfBall_of_contDiffOn
import Theorems.hex_18.hex_71.Thm_FiniteEnergyPlane_eLpNorm_fderiv_fderiv_halfBall_le
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.UniformSpace.HeineCantor
import Theorems.hex_3e.hex_b7.Thm_JHolomorphic_enorm_le_halfPlane_of_tsupport_subset_ball



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

set_option maxHeartbeats 4000000 in
theorem exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ)
    (hu : ∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hhol : ∀ ν ≥ N₀,
      JHolomorphic.IsJHolomorphicOn (Jν ν) {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} (u ν))
    (hmaps : ∀ ν ≥ N₀, Set.MapsTo (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} K₀)
    (huL : ∀ ν ≥ N₀, ∀ z ∈ {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im}, z.im = 0 → u ν z ∈ L)
    (hbd : ∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) ≤ C)
    (r : ℝ) (hrρ : r < ρ) :
    ∃ N₁ : ℕ, ∃ rr : ℝ, 0 < rr ∧ ∃ Cl : ℝ, ∀ ν, N₁ ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal Cl := by
  classical
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hHdef
  set D : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} with hDdef
  set D₀ : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} with hD₀def
  obtain ⟨M₀, hM₀⟩ := hbd
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have ha : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hHm : MeasurableSet H := measurableSet_lt measurable_const Complex.measurable_im
  have hD₀open : IsOpen D₀ :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hD₀D : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  -- the constants
  have hLc : IsClosed (L : Set E) := L.closed_of_finiteDimensional
  set S : Set (E →L[ℝ] E) := J '' (K₀ ∩ L) with hSdef
  have hJcK : ContinuousOn J K₀ := hJ.2.1.continuousOn.mono hK₀O
  have hS : IsCompact S :=
    (hK₀.inter_right hLc).image_of_continuousOn (hJcK.mono inter_subset_left)
  have hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧
      IsCompl L (L.map (J₀ : E →ₗ[ℝ] E)) := by
    rintro _ ⟨x, ⟨hx, hxL⟩, rfl⟩
    exact ⟨hJ.2.2 x (hK₀O hx), hL x (hK₀O hx) hxL⟩
  obtain ⟨CF0, hF0⟩ := exists_eLpNorm_partials_le_halfPlane_of_isCompact p hp1 L S hS hSJ
  set CF := max CF0 0 with hCFdef
  have hCF : 0 ≤ CF := le_max_right _ _
  obtain ⟨CK0, hK0⟩ := JHolomorphic.enorm_le_halfPlane_of_tsupport_subset_ball (E := E) p hp
  set CK := max CK0 0 with hCKdef
  have hCK : 0 ≤ CK := le_max_right _ _
  obtain ⟨CO0, hO0⟩ := enorm_sub_le_halfBall_of_contDiffOn (E := E) p hp
  set CO := max CO0 0 with hCOdef
  have hCO : 0 ≤ CO := le_max_right _ _
  set M : ℝ := (M₀ : ℝ) with hMdef
  have hM0 : 0 ≤ M := M₀.2
  obtain ⟨A0, hA0⟩ := hK₀.exists_bound_of_continuousOn hJcK
  set A : ℝ := max A0 0 with hAdef
  have hA : 0 ≤ A := le_max_right _ _
  have hJc1 : ContinuousOn (iteratedFDeriv ℝ 1 J) O := by
    have h := hJ.2.1.continuousOn_iteratedFDerivWithin (m := 1)
      (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤)) hJ.1.uniqueDiffOn
    exact h.congr fun x hx => (iteratedFDerivWithin_of_isOpen 1 hJ.1 hx).symm
  obtain ⟨B₁, hB₁⟩ := hK₀.exists_bound_of_continuousOn (hJc1.mono hK₀O)
  set Λ := |B₁| + 1 with hΛdef
  have hΛ0 : 0 ≤ Λ := by positivity
  have hN₁ : ∀ᶠ ν in atTop, ∀ x ∈ K₀, ‖fderiv ℝ (Jν ν) x‖ ≤ Λ := by
    have h1 := Metric.tendstoUniformlyOn_iff.1 (hconv K₀ hK₀O hK₀ 1) 1 one_pos
    filter_upwards [h1] with ν hν x hx
    have e : ‖fderiv ℝ (Jν ν) x‖ = ‖iteratedFDeriv ℝ 1 (Jν ν) x‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (Jν ν)), norm_iteratedFDeriv_fderiv]
    rw [e]
    have h2 := norm_le_norm_add_norm_sub' (iteratedFDeriv ℝ 1 (Jν ν) x) (iteratedFDeriv ℝ 1 J x)
    have h3 := hν x hx
    rw [dist_comm, dist_eq_norm] at h3
    linarith [hB₁ x hx, le_abs_self B₁]
  set η' : ℝ := 1 / (8 * (CF + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨δ, hδ, hδJ⟩ := Metric.uniformContinuousOn_iff.1
    (hK₀.uniformContinuousOn_of_continuous hJcK) η' hη'
  have hN₂ : ∀ᶠ ν in atTop, ∀ x ∈ K₀, ‖J x - Jν ν x‖ < η' := by
    have h0 := Metric.tendstoUniformlyOn_iff.1 (hconv K₀ hK₀O hK₀ 0) η' hη'
    filter_upwards [h0] with ν hν x hx
    have h := hν x hx
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.dist_map, dist_eq_norm] at h
    exact h
  obtain ⟨N, hN⟩ := (hN₁.and hN₂).exists_forall_of_atTop
  -- the radius
  set r₀ : ℝ := (ρ - r) / 4 with hr₀def
  have hr₀ : 0 < r₀ := by rw [hr₀def]; linarith
  set X : ℝ := CF * Λ * CK * M with hXdef
  have hX : 0 ≤ X := by positivity
  set t : ℝ := min (1 / (4 * (X + 1))) (δ / (2 * (CO * M + 1))) with htdef
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  set rr : ℝ := min r₀ (t ^ (1 / (1 - 2 / p))) with hrrdef
  have hrr : 0 < rr := lt_min hr₀ (Real.rpow_pos_of_pos ht _)
  have hrrt : rr ^ (1 - 2 / p) ≤ t := by
    calc rr ^ (1 - 2 / p) ≤ (t ^ (1 / (1 - 2 / p))) ^ (1 - 2 / p) :=
          Real.rpow_le_rpow hrr.le (min_le_right _ _) ha.le
      _ = t := by
          rw [← Real.rpow_mul ht.le, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hra : 0 ≤ rr ^ (1 - 2 / p) := Real.rpow_nonneg hrr.le _
  have hs2 : CF * Λ * (CK * rr ^ (1 - 2 / p)) * M ≤ 1 / 4 := by
    have h1 : X * rr ^ (1 - 2 / p) ≤ (X + 1) * (1 / (4 * (X + 1))) :=
      mul_le_mul (by linarith) (hrrt.trans (min_le_left _ _)) hra (by linarith)
    have h2 : (X + 1) * (1 / (4 * (X + 1))) = 1 / 4 := by field_simp
    calc CF * Λ * (CK * rr ^ (1 - 2 / p)) * M = X * rr ^ (1 - 2 / p) := by rw [hXdef]; ring
      _ ≤ 1 / 4 := h1.trans h2.le
  have hosc : CO * rr ^ (1 - 2 / p) * M < δ := by
    have h1 : (CO * M) * rr ^ (1 - 2 / p) ≤ (CO * M + 1) * (δ / (2 * (CO * M + 1))) :=
      mul_le_mul (by linarith) (hrrt.trans (min_le_right _ _)) hra (by positivity)
    have h2 : (CO * M + 1) * (δ / (2 * (CO * M + 1))) = δ / 2 := by
      field_simp
    calc CO * rr ^ (1 - 2 / p) * M = (CO * M) * rr ^ (1 - 2 / p) := by ring
      _ ≤ δ / 2 := h1.trans h2.le
      _ < δ := by linarith
  have hs1 : CF * (2 * η') ≤ 1 / 4 := by
    rw [hη'def]
    have : CF * (2 * (1 / (8 * (CF + 1)))) = (CF / (CF + 1)) / 4 := by field_simp; ring
    rw [this]
    have : CF / (CF + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  -- the cutoff
  let β₀ : ContDiffBump (0 : ℂ) := ⟨rr / 2, 3 * rr / 4, by positivity, by linarith⟩
  have hβc : Continuous (fderiv ℝ β₀) := (β₀.contDiff (n := 1)).continuous_fderiv (by norm_num)
  obtain ⟨Bβ, hBβ⟩ := hβc.bounded_above_of_compact_support (β₀.hasCompactSupport.fderiv (𝕜 := ℝ))
  set Cl : ℝ := 4 * (CF * (Bβ * (1 + A + 2 * η') * M)) *
    (1 + A + 2 * η' + Λ * (CK * rr ^ (1 - 2 / p)) * M) with hCldef
  -- the local estimate at boundary points
  have hloc : ∀ ν, max N N₀ ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ H)) ≤ ENNReal.ofReal Cl := by
    intro ν hν x₀ hx₀
    have hνN : N ≤ ν := (le_max_left _ _).trans hν
    have hν0 : N₀ ≤ ν := (le_max_right _ _).trans hν
    obtain ⟨hΛν, hJν'⟩ := hN ν hνN
    have hball4 : ball (x₀ : ℂ) (4 * rr) ∩ {z : ℂ | 0 ≤ z.im} ⊆ D := by
      rintro z ⟨hz, hz'⟩
      refine ⟨?_, hz'⟩
      have h1 : ‖z‖ ≤ ‖z - x₀‖ + ‖(x₀ : ℂ)‖ := norm_le_norm_sub_add z x₀
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 : ‖z - x₀‖ < 4 * rr := by rw [← dist_eq_norm]; exact hz
      have h3 : 4 * rr ≤ ρ - r := by
        have := min_le_left r₀ (t ^ (1 / (1 - 2 / p))); rw [hr₀def] at this; linarith
      linarith
    have hball4' : ball (x₀ : ℂ) (4 * rr) ∩ H ⊆ D₀ := fun z hz =>
      ⟨(hball4 ⟨hz.1, (show (0:ℝ) < z.im from hz.2).le⟩).1, hz.2⟩
    have hballr : ball (x₀ : ℂ) rr ∩ {z : ℂ | 0 ≤ z.im} ⊆ D := fun z hz =>
      hball4 ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    have hballr' : ball (x₀ : ℂ) rr ∩ H ⊆ D₀ := fun z hz =>
      hball4' ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    have hx₀D : (x₀ : ℂ) ∈ D := hballr ⟨mem_ball_self hrr, by simp⟩
    have hux₀K : u ν x₀ ∈ K₀ := hmaps ν hν0 hx₀D
    have hux₀L : u ν x₀ ∈ L := huL ν hν0 _ hx₀D (by simp)
    have hMb4 : eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (4 * rr) ∩ H)) ≤ ENNReal.ofReal M := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hball4' le_rfl)).trans ?_
      rw [hMdef, ENNReal.ofReal_coe_nnreal]; exact hM₀ ν hν0
    have hMb : eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) rr ∩ H)) ≤ ENNReal.ofReal M := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hballr' le_rfl)).trans ?_
      rw [hMdef, ENNReal.ofReal_coe_nnreal]; exact hM₀ ν hν0
    have hη : ∀ z ∈ ball (x₀ : ℂ) rr ∩ H, ‖J (u ν x₀) - Jν ν (u ν z)‖ ≤ 2 * η' := by
      intro z hz
      have hosc' := hO0 x₀ rr hrr (u ν) ((hu ν hν0).continuousOn.mono hball4)
        (((hu ν hν0).mono (hD₀D.trans' hball4')).of_le (by exact_mod_cast le_top)) z hz
      have h1 : ‖u ν z - u ν x₀‖ ≤ CO * rr ^ (1 - 2 / p) * M := by
        have : ‖u ν z - u ν x₀‖ₑ ≤ ENNReal.ofReal (CO * rr ^ (1 - 2 / p) * M) := by
          calc ‖u ν z - u ν x₀‖ₑ ≤ ENNReal.ofReal (CO0 * rr ^ (1 - 2 / p)) *
                eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
                  (volume.restrict (ball (x₀ : ℂ) (4 * rr) ∩ H)) := hosc'
            _ ≤ ENNReal.ofReal (CO * rr ^ (1 - 2 / p)) * ENNReal.ofReal M :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) hra)) hMb4
            _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
        rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
      have hy : u ν z ∈ K₀ := hmaps ν hν0 (hD₀D (hballr' hz))
      have h2 := hδJ _ hux₀K _ hy (by rw [dist_eq_norm, norm_sub_rev]; linarith)
      rw [dist_eq_norm] at h2
      have h3 := hJν' _ hy
      calc ‖J (u ν x₀) - Jν ν (u ν z)‖
          = ‖(J (u ν x₀) - J (u ν z)) + (J (u ν z) - Jν ν (u ν z))‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ 2 * η' := by linarith
    set β : ℂ → ℝ := fun z => β₀ (z - x₀) with hβdef
    have hβ : ContDiff ℝ ∞ β := β₀.contDiff.comp (contDiff_id.sub contDiff_const)
    have hβs : tsupport β ⊆ ball (x₀ : ℂ) rr := by
      refine (closure_minimal ?_ isClosed_closedBall).trans
        (closedBall_subset_ball (by linarith : 3 * rr / 4 < rr))
      intro z hz
      have h : z - x₀ ∈ Function.support β₀ := hz
      rw [β₀.support_eq, mem_ball, dist_zero_right] at h
      rw [mem_closedBall, dist_eq_norm]
      exact h.le
    have hβ1 : ∀ z ∈ ball (x₀ : ℂ) (rr / 2), β z = 1 := by
      intro z hz
      refine β₀.one_of_mem_closedBall ?_
      rw [mem_closedBall, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hz
      exact hz.le
    have hBβ' : ∀ z, ‖fderiv ℝ β z‖ ≤ Bβ := fun z => by
      rw [hβdef, fderiv_comp_sub]; exact hBβ _
    have hJS : J (u ν x₀) ∈ S := mem_image_of_mem J ⟨hux₀K, hux₀L⟩
    have hFJ : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
        ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
        MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
        MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
          (volume.restrict {z : ℂ | 0 < z.im}) →
        eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
            eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
              (volume.restrict {z : ℂ | 0 < z.im}) ≤
          ENNReal.ofReal CF * eLpNorm (fun z => fderiv ℝ ξ z 1 + J (u ν x₀) (fderiv ℝ ξ z Complex.I))
            (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) :=
      fun ξ h1 h2 h3 h4 h5 h6 => (hF0 (J (u ν x₀)) hJS ξ h1 h2 h3 h4 h5 h6).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left CF0 0)) le_rfl)
    have hKK : ∀ (c ρ' : ℝ), 0 < ρ' → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
        ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ' →
        MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
        MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
          (volume.restrict {z : ℂ | 0 < z.im}) →
        ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (CK * ρ' ^ (1 - 2 / p)) *
          (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
              (volume.restrict {z : ℂ | 0 < z.im}) +
            eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
              (volume.restrict {z : ℂ | 0 < z.im})) :=
      fun c ρ' hρ' ξ h1 h2 h3 h4 h5 z hz => (hK0 c ρ' hρ' ξ h1 h2 h3 h4 h5 z hz).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left CK0 0) (Real.rpow_nonneg hρ'.le _))) le_rfl)
    have h := eLpNorm_fderiv_fderiv_halfBall_le p hp CF CK hCF hCK L (J (u ν x₀)) hFJ hKK x₀ rr
      hrr (u ν) ((hu ν hν0).mono hballr)
      (fun x hx => huL ν hν0 _ (hballr ⟨hx, by simp⟩) (by simp)) (Jν ν)
      O (hJν ν) (fun z hz => hK₀O (hmaps ν hν0 (hD₀D (hballr' hz))))
      (fun z hz => hhol ν hν0 z (hballr' hz))
      β hβ hβs hβ1 Bβ hBβ' (2 * η') Λ A M (by positivity) hΛ0 hA hM0 hη
      (fun z hz => hΛν _ (hmaps ν hν0 (hD₀D (hballr' hz))))
      ((hA0 _ hux₀K).trans (le_max_left _ _)) hMb hs1 hs2
    exact h
  exact ⟨max N N₀, rr, hrr, Cl, hloc⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ)
    (hu : ∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hhol : ∀ ν ≥ N₀,
      JHolomorphic.IsJHolomorphicOn (Jν ν) {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} (u ν))
    (hmaps : ∀ ν ≥ N₀, Set.MapsTo (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} K₀)
    (huL : ∀ ν ≥ N₀, ∀ z ∈ {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im}, z.im = 0 → u ν z ∈ L)
    (hbd : ∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) ≤ C)
    (r : ℝ) (hrρ : r < ρ) :
    ∃ N₁ : ℕ, ∃ rr : ℝ, 0 < rr ∧ ∃ Cl : ℝ, ∀ ν, N₁ ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal Cl :=
  exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto_aux p hp J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O ρ u N₀ hu hhol hmaps huL hbd r hrρ
