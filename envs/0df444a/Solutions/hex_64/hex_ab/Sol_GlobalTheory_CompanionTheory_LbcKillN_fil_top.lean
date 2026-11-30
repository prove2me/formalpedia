-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbcKillN.fil_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:21.561893+00:00
-- url     : https://prove2.me/submissions/b8988e19-61a6-4a31-aa3e-fc110096ad3d

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab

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
variable {J Jm Jt Jp Nl T Nu : Subgroup G} {ψ : MulAut G}
namespace GlobalTheory.CompanionTheory.LbcKillN
theorem _root_.solution (hmJ : Jm ≤ J) (htJ : Jt ≤ J) (hpJ : Jp ≤ J)
    (hfact : ∀ x ∈ J, ∃ a ∈ Jm, ∃ b ∈ Jt, ∃ c ∈ Jp, x = a * b * c) : Fil Jm Jt Jp Jp :=
  ⟨le_rfl, J, hmJ, htJ, hpJ, hfact⟩
end GlobalTheory.CompanionTheory.LbcKillN
