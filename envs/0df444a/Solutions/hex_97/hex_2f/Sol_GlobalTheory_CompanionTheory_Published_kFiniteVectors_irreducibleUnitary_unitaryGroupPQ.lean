-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.kFiniteVectors_irreducibleUnitary_unitaryGroupPQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:06.103293+00:00
-- url     : https://prove2.me/submissions/580b74a0-9b02-4434-bc5d-f341484b5ff0

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_35.hex_af.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
import Definitions.hex_c2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KFiniteVectorsIrreducibleUnitaryUnitaryGroupPQ
import Theorems.hex_4d.hex_29.Thm_GlobalTheory_CompanionTheory_KFinLink_isAdmissible_of
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_CompanionTheory_KFinLink_isLieStable_of
import Theorems.hex_3f.hex_97.Thm_GlobalTheory_CompanionTheory_KFinLink_lieIrr_of
import Theorems.hex_cc.hex_64.Thm_CompanionTheory_D_gk_HC_kFiniteVectors_analytic_indefiniteUnitary
import Theorems.hex_dd.hex_b9.Thm_CompanionTheory_D_gk_HC_kfinDense_UJC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution : GlobalTheory.Published.KFiniteVectorsUnitary := by
  intro n ε H _ _ _ _ σ hσ hirr
  exact ⟨GlobalTheory.CompanionTheory.KFinLink.isAdmissible_of hσ hirr,
    CompanionTheory.D.gk.HC.kFiniteVectors_analytic_indefiniteUnitary n ε H σ hσ hirr,
    CompanionTheory.D.gk.HC.kfinDense_UJC hσ,
    GlobalTheory.CompanionTheory.KFinLink.isLieStable_of hσ hirr,
    fun S hS hL => GlobalTheory.CompanionTheory.KFinLink.lieIrr_of hσ hirr S hS hL⟩
end GlobalTheory.CompanionTheory.Published
