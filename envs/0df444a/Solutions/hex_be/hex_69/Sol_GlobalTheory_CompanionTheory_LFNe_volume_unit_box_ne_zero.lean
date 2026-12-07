-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFNe.volume_unit_box_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:52.585483+00:00
-- url     : https://prove2.me/submissions/494bfbd8-2083-45b4-9a2e-bbf891c6c626

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Theorems.hex_6b.hex_99.Thm_GroundTheory_Automorphic_GodementSectionLocal_isClopen_box
import Theorems.hex_1b.hex_07.Thm_GroundTheory_Automorphic_GodementSectionLocal_isCompact_box
import Theorems.hex_65.hex_5c.Thm_GroundTheory_Automorphic_Measures_isCompact_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFNe
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFNe
theorem _root_.solution (ψ : AddChar F Circle) :
    (vol2 ψ).real (GodementSectionLocal.box F 0 : Set (Fin 2 → F)) ≠ 0 := by
  have : (vol2 ψ).IsAddHaarMeasure := by unfold vol2; infer_instance
  refine (ENNReal.toReal_ne_zero).2 ⟨?_, (GodementSectionLocal.isCompact_box 0).measure_lt_top.ne⟩
  exact (GodementSectionLocal.isClopen_box 0).isOpen.measure_ne_zero _ ⟨0, zero_mem _⟩
end GlobalTheory.CompanionTheory.LFNe
