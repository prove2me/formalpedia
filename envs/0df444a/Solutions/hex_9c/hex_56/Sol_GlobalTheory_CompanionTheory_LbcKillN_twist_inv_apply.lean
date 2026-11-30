-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbcKillN.twist_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:13:12.900757+00:00
-- url     : https://prove2.me/submissions/e1db5a7d-0ae0-4f5d-9147-ff192e22eda8

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
variable {G : Type} [Group G]
namespace GlobalTheory.CompanionTheory.LbcKillN
theorem _root_.solution (θ : MulAut G) (t x : G) :
    (θ * MulAut.conj t)⁻¹ x = t⁻¹ * θ⁻¹ x * t := by
  rw [mul_inv_rev, MulAut.mul_apply, ← map_inv, MulAut.conj_apply, inv_inv]
end GlobalTheory.CompanionTheory.LbcKillN
