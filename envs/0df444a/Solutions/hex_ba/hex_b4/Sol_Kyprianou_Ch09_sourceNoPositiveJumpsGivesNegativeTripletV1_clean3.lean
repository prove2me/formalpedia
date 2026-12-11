-- Prove2me | solution 1 for Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:50:58.115481+00:00
-- url     : https://prove2.me/submissions/442569db-108d-43fd-b0f4-5f979ce21421

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean2
-- Original card          : Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean
-- Original proof         : submission 15a2dd4b-25c0-494b-99a8-45bac9db542e by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_22.hex_d5.Thm_originalLevyGlobalIntrinsicJumpCountMeanV1_clean3
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_fc.hex_4b.Thm_Kyprianou_Ch08_StageB_cadlagCylinderJumpJointMeasurableV1
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory ProbabilityTheory Kyprianou.Ch04 LevyStochCalc.Poisson Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- No positive jumps of an actual path force its genuine Lévy measure
to vanish on the nonnegative half-line. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℝ≥0 → Ω → ℝ)
    (b : ℝ) (v : ℝ≥0) (ν : Measure ℝ)
    (hU : Kyprianou.Ch06.IsRealLevyProcess P U)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P U b v ν)
    (hc : ∀ w, ProbabilityTheory.IsCadlag (fun t => U t w))
    (hm : Measurable (fun z : ℝ≥0 × Ω => U z.1 z.2))
    (hJump : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t →
      ∀ l : ℝ, Tendsto (fun s => U s w) (𝓝[<] t) (𝓝 l) → U t w ≤ l) :
    ν (Ici (0 : ℝ)) = 0 := by
  have hν : IsLevyMeasure ν := ⟨hT.1,hT.2.1⟩
  letI : SigmaFinite ν := hν.sigmaFinite
  let L : ℝ≥0 → Ω → ℝ := fun t w => Function.leftLim (fun s => U s w) t
  have hR w t : ContinuousWithinAt (fun s => U s w) (Ici t) t := (hc w t).1
  have hL w (t : ℝ≥0) (ht : 0 < t) : Tendsto (fun s => U s w) (𝓝[<] t) (𝓝 (L t w)) := by
    obtain ⟨l,hl⟩ := (hc w t).2
    letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    simpa only [L,leftLim_eq_of_tendsto hl] using hl
  have hL0 w : L 0 w = U 0 w := leftLim_eq_of_isBot (fun t : ℝ≥0 => zero_le)
  have hmR w : Measurable (fun s => U s w) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hmJ w : Measurable (fun s => U s w - L s w) := by
    let f : {g : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag g} := ⟨fun t => U t w,hc w⟩
    exact Kyprianou.Ch08.StageB.cadlagCylinderJumpJointMeasurableV1.comp
      (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ≥0 => f)))
  have hmL w : Measurable (fun s => L s w) := by
    convert (hmR w).sub (hmJ w) using 1
    funext t
    change L t w = U t w - (U t w - L t w)
    ring
  let C : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioi 0
  have hC : MeasurableSet C := measurableSet_Ioc.prod measurableSet_Ioi
  have hI := originalLevyGlobalIntrinsicJumpCountMeanV1_clean3 P U b v ν hU hT hR hL hL0 hmR hmL C hC
  have hEmpty : ∀ᵐ w ∂P, pathJumpMeasure U L w C = 0 := by
    filter_upwards [hJump] with w hneg
    let k : ℝ≥0 → ℝ × ℝ := fun t => ((t : ℝ),U t w - L t w)
    have hk : Measurable k := measurable_coe_nnreal_real.prodMk (hmJ w)
    have he : k ⁻¹' C = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro t ht
      have htime : 0 < t := ht.1.1
      have hmark : 0 < U t w - L t w := ht.2
      exact (not_lt_of_ge (sub_nonpos.mpr (hneg t htime _ (hL w t htime)))) hmark
    change ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ U t w ≠ L t w}).map k) C = _
    rw [Measure.map_apply hk hC,he,measure_empty]
  have hZ : referenceIntensity ν C = 0 := by
    rw [←hI,lintegral_congr_ae hEmpty]
    simp
  have hh : Ioc (0 : ℝ) 1 ⊆ Ici (0 : ℝ) := fun _ ht => ht.1.le
  have hmass : ν (Ioi (0 : ℝ)) = 0 := by
    simpa [C,referenceIntensity,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hh,Real.volume_Ioc] using hZ
  have hhalf : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by
    ext x
    simp only [mem_Ici,mem_Ioi,mem_union,mem_singleton_iff]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [hhalf]
  exact measure_union_null hT.1 hmass
