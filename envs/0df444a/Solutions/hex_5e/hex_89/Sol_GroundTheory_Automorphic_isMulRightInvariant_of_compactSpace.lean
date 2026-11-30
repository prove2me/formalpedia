-- Prove2me | solution 1 for GroundTheory.Automorphic.isMulRightInvariant_of_compactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:05.732135+00:00
-- url     : https://prove2.me/submissions/2c07b6d9-07ff-4e0e-9825-d06d9810df88

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
namespace GroundTheory.Automorphic
theorem _root_.solution [CompactSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  have hfin : IsFiniteMeasureOnCompacts (map (· * g) μ) :=
    IsFiniteMeasureOnCompacts.map μ (Homeomorph.mulRight g)
  have h := isMulLeftInvariant_eq_smul (map (· * g) μ) μ
  set c := haarScalarFactor (map (· * g) μ) μ
  have hu := congrArg (fun ν : Measure G => ν univ) h
  simp only [map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hu
  have hpos : μ univ ≠ 0 := IsOpenPosMeasure.open_pos univ isOpen_univ univ_nonempty
  have htop : μ univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  have hc : (c : ℝ≥0∞) = 1 := by
    have := (ENNReal.mul_left_inj hpos htop).1 (hu.symm.trans (one_mul _).symm)
    exact this
  rw [h, ENNReal.smul_def, hc, one_smul]
end GroundTheory.Automorphic
