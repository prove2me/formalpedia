-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeightRegular.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:24.328662+00:00
-- url     : https://prove2.me/submissions/357992a8-04e3-4d9a-9806-d7b134787201

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightRegularity
import Theorems.hex_37.hex_61.Thm_GlobalTheory_CompanionTheory_WeightRegular_main_analytic
import Theorems.hex_c6.hex_8c.Thm_GroundTheory_LocalField_IsTameSubextension_of_le
import Theorems.hex_85.hex_bd.Thm_GroundTheory_LocalField_IsUnramified_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightRegular
namespace GlobalTheory.CompanionTheory.WeightRegular
theorem _root_.solution : Ad3.LR.DTr.WeightVanishesNegDetSmoothPosDet := fun k hk =>
  ⟨(main_analytic k hk).1, (main_analytic k hk).2.of_le le_top⟩
end GlobalTheory.CompanionTheory.WeightRegular
