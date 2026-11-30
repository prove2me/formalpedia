-- Prove2me | solution 1 for GlobalTheory.Grow.IsQuotIntL1.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:26:36.732626+00:00
-- url     : https://prove2.me/submissions/176a5fde-cc5c-48a8-8927-04cd11c00c93

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {G : Type} [Group G] [MeasurableSpace G] {R : Subgroup G}
variable {μR : Measure R} {μG : Measure G} {f f' : G → ℂ} {z z' : ℂ}
namespace GlobalTheory.Grow
namespace IsQuotIntL1
theorem _root_.solution (h : IsQuotIntL1 μR μG f z) (h' : IsQuotIntL1 μR μG f' z') :
    IsQuotIntL1 μR μG (f + f') (z + z') := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  obtain ⟨F', h1', h2', h3', h4'⟩ := h'
  exact ⟨F + F', h1.add h1', fun x => (h2 x).add (h2' x),
    fun x => by rw [Pi.add_apply, h3, h3', ← integral_add (h2 x) (h2' x)]; rfl,
    by rw [h4, h4', ← integral_add h1 h1']; rfl⟩
end IsQuotIntL1
end GlobalTheory.Grow
