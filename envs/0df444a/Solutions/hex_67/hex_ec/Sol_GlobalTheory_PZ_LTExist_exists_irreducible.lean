-- Prove2me | solution 1 for GlobalTheory.PZ.LTExist.exists_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:08:43.743128+00:00
-- url     : https://prove2.me/submissions/8934b98c-b378-48b3-9ba7-8270089a1843

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist
variable (l : ℕ) [Fact l.Prime]
attribute [local instance] omRel
attribute [local instance] om_isValuativeTopology
attribute [local instance] om_valuativeExtension
variable {l}
attribute [local instance] finExt_finiteDimensional
namespace GlobalTheory.PZ.LTExist
theorem _root_.solution (K : FinExt l) : ∃ π : ↥(OL K), Irreducible π := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[↥K.1]
  exact ⟨intEquiv K π, (MulEquiv.irreducible_iff (intEquiv K)).mpr hπ⟩
end GlobalTheory.PZ.LTExist
