-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.signFrame_stdSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:40:20.46157+00:00
-- url     : https://prove2.me/submissions/6b578f2a-fb4a-4007-af3d-95d4916eddbb

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x))
namespace GlobalTheory.Mem.HostFrames
theorem _root_.solution (N : ℕ) (neg : Fin N → Bool) (p q : ℕ) : SignFrame (Examples₂.stdSpace hstar N neg p q) :=
  ⟨⟨neg, Examples₂.stdSpace_gram_apply hstar N neg p q⟩, rfl⟩
end GlobalTheory.Mem.HostFrames
