-- Prove2me | solution 1 for JHolomorphic.eLpNorm_partials_le_halfPlane_of_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T16:14:36.108552+00:00
-- url     : https://prove2.me/submissions/e09cd7d9-e45a-4225-b783-7d43a531754d

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_d3.hex_8b.Thm_JHolomorphic_eLpNorm_weakPartials_le_of_hasCompactSupport
import Theorems.hex_77.hex_db.Thm_JHolomorphic_exists_clm_anticommute_of_isCompl_map
import Theorems.hex_37.hex_ea.Thm_JHolomorphic_HasWeakPartialsOn_univ_of_contDiffOn_im_ne_zero
import Theorems.hex_4f.hex_81.Thm_JHolomorphic_eLpNorm_le_of_eq_clm_comp_conj
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable



namespace JHolomorphic

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

theorem eLpNorm_partials_le_halfPlane_of_hasCompactSupport_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  borelize E
  obtain ⟨C, hC⟩ := eLpNorm_weakPartials_le_of_hasCompactSupport p hp J₀ hJ₀
  obtain ⟨R, hRL, hRJ⟩ := exists_clm_anticommute_of_isCompl_map J₀ hJ₀ L hL
  refine ⟨max C 0 * (1 + ‖R‖), ?_⟩
  intro ξ hcs hcont hC1 hbd hms hmt
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hHdef
  set q : ℝ≥0∞ := ENNReal.ofReal p with hqdef
  have hq1 : 1 ≤ q := by rw [hqdef]; exact ENNReal.one_le_ofReal.2 hp.le
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHm : MeasurableSet H := hHo.measurableSet
  have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hc : ∀ z, c z = (starRingEnd ℂ) z := fun z => rfl
  -- the reflected map
  set ξr : ℂ → E := fun z => if (0 : ℝ) ≤ z.im then ξ z else R (ξ (starRingEnd ℂ z)) with hξr
  have hξr_up : ∀ z : ℂ, 0 ≤ z.im → ξr z = ξ z := fun z hz => by simp [hξr, hz]
  have hξr_lo : ∀ z : ℂ, z.im < 0 → ξr z = R (ξ (starRingEnd ℂ z)) := fun z hz => by
    simp [hξr, not_le.2 hz]
  have hcont_r : Continuous ξr := by
    refine continuous_if_le continuous_const Complex.continuous_im hcont ?_ ?_
    · refine R.continuous.comp_continuousOn (hcont.comp Complex.continuous_conj.continuousOn ?_)
      intro z hz
      simp only [mem_setOf_eq, Complex.conj_im] at hz ⊢
      linarith
    · intro z hz
      have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
      rw [hz', Complex.conj_ofReal, hRL _ (hbd _)]
  have hcs_r : HasCompactSupport ξr := by
    refine HasCompactSupport.intro ((hcs.isCompact).union
      (hcs.isCompact.image Complex.continuous_conj)) fun z hz => ?_
    rw [mem_union, not_or] at hz
    by_cases h0 : 0 ≤ z.im
    · rw [hξr_up z h0]; exact image_eq_zero_of_notMem_tsupport hz.1
    · rw [hξr_lo z (not_le.1 h0)]
      have : starRingEnd ℂ z ∉ tsupport ξ := fun h =>
        hz.2 ⟨_, h, by simp⟩
      rw [image_eq_zero_of_notMem_tsupport this, map_zero]
  -- derivatives
  have hd_up : ∀ z : ℂ, 0 < z.im → fderiv ℝ ξr z = fderiv ℝ ξ z := fun z hz => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hHo.mem_nhds hz] with w hw using hξr_up w (le_of_lt hw)
  have hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ ξ z := fun z hz =>
    ((hC1.contDiffAt (hHo.mem_nhds hz)).differentiableAt (by norm_num))
  have hd_lo : ∀ z : ℂ, z.im < 0 →
      fderiv ℝ ξr z = R.comp ((fderiv ℝ ξ (starRingEnd ℂ z)).comp c) := fun z hz => by
    have hz' : 0 < (starRingEnd ℂ z).im := by simp; linarith
    have h1 : HasFDerivAt (fun w => R (ξ (c w))) (R.comp ((fderiv ℝ ξ (c z)).comp c)) z :=
      R.hasFDerivAt.comp z ((hdiff _ hz').hasFDerivAt.comp z c.hasFDerivAt)
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans h1.fderiv
    filter_upwards [hLo.mem_nhds hz] with w hw using hξr_lo w hw
  have hcd : ContDiffOn ℝ 1 ξr {z : ℂ | z.im ≠ 0} := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with h | h
    · have hz' : 0 < (starRingEnd ℂ z).im := by simp; linarith
      have h1 : ContDiffAt ℝ 1 (fun w => R (ξ (c w))) z :=
        R.contDiff.contDiffAt.comp z ((hC1.contDiffAt (hHo.mem_nhds hz')).comp z
          c.contDiff.contDiffAt)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hLo.mem_nhds h] with w hw using hξr_lo w hw
    · refine (hC1.contDiffAt (hHo.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds h] with w hw using hξr_up w (le_of_lt hw)
  -- the three functions on ℂ
  set Ss : ℂ → E := fun z => fderiv ℝ ξr z 1 with hSs
  set St : ℂ → E := fun z => fderiv ℝ ξr z Complex.I with hSt
  have hSsm : Measurable Ss := measurable_fderiv_apply_const ℝ ξr 1
  have hStm : Measurable St := measurable_fderiv_apply_const ℝ ξr Complex.I
  have hgs : Measurable fun z => fderiv ℝ ξ z 1 := measurable_fderiv_apply_const ℝ ξ 1
  have hgt : Measurable fun z => fderiv ℝ ξ z Complex.I :=
    measurable_fderiv_apply_const ℝ ξ Complex.I
  have bS := eLpNorm_le_of_eq_clm_comp_conj (f := Ss) (g := fun z => fderiv ℝ ξ z 1) R hq1
    hSsm.aestronglyMeasurable hgs.aestronglyMeasurable
    (fun z hz => by simp only [hSs, hd_up z hz])
    (fun z hz => by simp [hSs, hd_lo z hz, c])
  have bT := eLpNorm_le_of_eq_clm_comp_conj (f := St) (g := fun z => fderiv ℝ ξ z Complex.I) (-R)
    hq1 hStm.aestronglyMeasurable hgt.aestronglyMeasurable
    (fun z hz => by simp only [hSt, hd_up z hz])
    (fun z hz => by simp [hSt, hd_lo z hz, c])
  have bD := eLpNorm_le_of_eq_clm_comp_conj (f := fun z => Ss z + J₀ (St z))
    (g := fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I)) R hq1
    (hSsm.add (J₀.measurable.comp hStm)).aestronglyMeasurable
    (hgs.add (J₀.measurable.comp hgt)).aestronglyMeasurable
    (fun z hz => by simp only [hSs, hSt, hd_up z hz])
    (fun z hz => by
      have hRJv : ∀ v, R (J₀ v) = -J₀ (R v) := fun v => by
        simpa using congrArg (fun T : E →L[ℝ] E => T v) hRJ
      simp [hSs, hSt, hd_lo z hz, c, hRJv, map_add, map_neg])
  have mS : MemLp Ss q volume :=
    ⟨hSsm.aestronglyMeasurable, lt_of_le_of_lt bS (ENNReal.mul_lt_top (by simp) hms.2)⟩
  have mT : MemLp St q volume :=
    ⟨hStm.aestronglyMeasurable, lt_of_le_of_lt bT (ENNReal.mul_lt_top (by simp) hmt.2)⟩
  have iS : Integrable Ss := by
    have hK := (hcs_r.fderiv (𝕜 := ℝ)).isCompact
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (fderiv ℝ ξr)) ?_).1 ?_
    · intro z hz
      refine subset_tsupport _ fun h => hz ?_
      simp [hSs, h]
    · haveI : IsFiniteMeasure (volume.restrict (tsupport (fderiv ℝ ξr))) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      exact (mS.restrict _).integrable hq1
  have iT : Integrable St := by
    have hK := (hcs_r.fderiv (𝕜 := ℝ)).isCompact
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (fderiv ℝ ξr)) ?_).1 ?_
    · intro z hz
      refine subset_tsupport _ fun h => hz ?_
      simp [hSt, h]
    · haveI : IsFiniteMeasure (volume.restrict (tsupport (fderiv ℝ ξr))) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      exact (mT.restrict _).integrable hq1
  have hW := HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero hcont_r hcs_r hcd iS iT
  have key := hC univ isOpen_univ ξr Ss St hcont_r hcs_r (subset_univ _) hW
    (by rw [Measure.restrict_univ]; exact mS) (by rw [Measure.restrict_univ]; exact mT)
  simp only [Measure.restrict_univ] at key
  -- compare the half-plane norms with the whole-plane norms
  have lS : eLpNorm (fun z => fderiv ℝ ξ z 1) q (volume.restrict H) ≤ eLpNorm Ss q volume := by
    calc eLpNorm (fun z => fderiv ℝ ξ z 1) q (volume.restrict H)
        = eLpNorm Ss q (volume.restrict H) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem hHm] with z hz
          simp only [hSs, hd_up z hz]
      _ ≤ eLpNorm Ss q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
  have lT : eLpNorm (fun z => fderiv ℝ ξ z Complex.I) q (volume.restrict H) ≤
      eLpNorm St q volume := by
    calc eLpNorm (fun z => fderiv ℝ ξ z Complex.I) q (volume.restrict H)
        = eLpNorm St q (volume.restrict H) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem hHm] with z hz
          simp only [hSt, hd_up z hz]
      _ ≤ eLpNorm St q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfac : ENNReal.ofReal C * (1 + ‖R‖ₑ) ≤ ENNReal.ofReal (max C 0 * (1 + ‖R‖)) := by
    calc ENNReal.ofReal C * (1 + ‖R‖ₑ) ≤ ENNReal.ofReal (max C 0) * (1 + ‖R‖ₑ) := by
          gcongr; exact le_max_left _ _
      _ = _ := by
          rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_add zero_le_one (norm_nonneg _),
            ENNReal.ofReal_one, ofReal_norm]
  calc _ ≤ eLpNorm Ss q volume + eLpNorm St q volume := add_le_add lS lT
    _ ≤ ENNReal.ofReal C * eLpNorm (fun z => Ss z + J₀ (St z)) q volume := key
    _ ≤ ENNReal.ofReal C * ((1 + ‖R‖ₑ) * eLpNorm (fun z => fderiv ℝ ξ z 1 +
          J₀ (fderiv ℝ ξ z Complex.I)) q (volume.restrict H)) := by gcongr
    _ = ENNReal.ofReal C * (1 + ‖R‖ₑ) * eLpNorm (fun z => fderiv ℝ ξ z 1 +
          J₀ (fderiv ℝ ξ z Complex.I)) q (volume.restrict H) := (mul_assoc _ _ _).symm
    _ ≤ _ := by gcongr

end JHolomorphic

open JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) :=
  eLpNorm_partials_le_halfPlane_of_hasCompactSupport_aux p hp J₀ hJ₀ L hL
