-- Prove2me | solution 1 for GlobalTheory.Orb.starFn_mem_ccArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:51:02.93548+00:00
-- url     : https://prove2.me/submissions/a7bf859d-f572-499b-9e2b-63452b1ac967

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_a4.hex_64.Thm_GlobalTheory_Orb_IsGroupCoord_starFn_mem
import Theorems.hex_41.hex_7f.Thm_GlobalTheory_Orb_isGroupCoord_archCoord
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
variable {w : InfinitePlace F} {f f' : GArch σ J w → ℂ}
namespace GlobalTheory.Orb
theorem _root_.solution (hf : f ∈ CcArch σ J w) : starFn f ∈ CcArch σ J w :=
  (isGroupCoord_archCoord σ J w).starFn_mem hf
end GlobalTheory.Orb
