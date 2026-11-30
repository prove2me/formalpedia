-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.unprojected_bound_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:26.429215+00:00
-- url     : https://prove2.me/submissions/c7f49940-edbf-43b8-991e-59b569a270a6

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_e6.hex_d4.Thm_Formalism_MainNotions_BridgeLemma_unprojected_bound_of_K2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cg cb Cu cT CT C0 : ℝ) : FrobeniusProjectedBounds.ConditionalFamilyUnprojectedFrobenius Fm Cg cb Cu cT CT C0 := by
  intro h3 h2
  obtain ⟨x1, h1⟩ := h3
  obtain ⟨x2, h2'⟩ := h2
  refine ⟨max x1 x2, fun x hx i => ?_⟩
  exact unprojected_bound_of_K2 (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 (h1 x (le_of_max_le_left hx) i)
    (h2' x (le_of_max_le_right hx) i)
end Formalism.MainNotions.BridgeLemma
