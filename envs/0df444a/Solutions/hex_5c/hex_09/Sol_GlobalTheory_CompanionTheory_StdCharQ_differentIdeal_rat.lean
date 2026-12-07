-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdCharQ.differentIdeal_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:16.443646+00:00
-- url     : https://prove2.me/submissions/97c3b764-27d3-4f41-9585-b54f4fc6cc22

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdCharQ
namespace GlobalTheory.CompanionTheory.StdCharQ
theorem _root_.solution : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
  rw [← Ideal.absNorm_eq_one_iff, NumberField.absNorm_differentIdeal (K := ℚ), NumberField.discr_rat]
  rfl
end GlobalTheory.CompanionTheory.StdCharQ
