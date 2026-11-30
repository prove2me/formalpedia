-- Prove2me | solution 1 for GlobalTheory.T.average_over_maximal_compact_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:26.336905+00:00
-- url     : https://prove2.me/submissions/e06898db-5243-4353-8237-78a3e1cb7ce9

import Mathlib
import Definitions.hex_e6.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidue
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_6f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidueStatement
import Theorems.hex_6d.hex_0c.Thm_GlobalTheory_CompanionTheory_Jp_AvgRes_avgK_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Fintype (IsLocalRing.ResidueField O)]
    (n : ℕ) (ϖ : O), Irreducible ϖ → ∀ f : GL (Ix n) (IsLocalRing.ResidueField O) → ℂ,
      avgK ϖ (fun κ => f (resK κ)) = sumG f / (Nat.card (GL (Ix n) (IsLocalRing.ResidueField O)) : ℂ) := by
  first | exact @GlobalTheory.CompanionTheory.Jp.AvgRes.avgK_res | exact GlobalTheory.CompanionTheory.Jp.AvgRes.avgK_res | (intros; apply GlobalTheory.CompanionTheory.Jp.AvgRes.avgK_res <;> assumption)
end _root_.GlobalTheory.T
