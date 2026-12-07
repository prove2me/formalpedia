-- Prove2me | solution 2 for UpperTheory.Lit.greenbergWiles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:33:43.923392+00:00
-- url     : https://prove2.me/submissions/76dec39f-d5b1-49db-b826-5410d81350a7

import Definitions.hex_72.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesOfPoitouTate
import Definitions.hex_3e.hex_e3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GaloisRepresentations_GreenbergWiles
import Theorems.hex_b3.hex_7f.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_Assembly_greenbergWiles_of_poitouTate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Lit
theorem _root_.solution (hPT : GlobalTheory.Published.PoitouTateNormalised) (hGE : ReciprocityTheory.Gal.GlobalEulerChar)
    (hLT : ReciprocityTheory.Gal.LocalTateDuality) (hLE : ReciprocityTheory.Gal.LocalEulerChar) (hLF : ReciprocityTheory.Gal.LocalFiniteness) :
    ReciprocityTheory.Gal.GreenbergWiles :=
  GlobalTheory.CompanionTheory.GreenbergWiles.Assembly.greenbergWiles_of_poitouTate hPT hGE hLT hLE hLF
end UpperTheory.Lit
