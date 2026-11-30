-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.adL_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:43.493268+00:00
-- url     : https://prove2.me/submissions/37f31e40-7923-4479-a02a-5a98271f42d0

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdeal
import Theorems.hex_a4.hex_ba.Thm_GroundTheory_Automorphic_HarishChandra_e_mul_sub_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho
theorem _root_.solution (i j c d : Fin n) :
    adL (e (j, i)) (e (c, d)) =
      (if i = c then e (j, d) else 0) - (if d = j then e (c, i) else 0) :=
  e_mul_sub_mul (j, i) (c, d)
end GlobalTheory.CompanionTheory.PresRho
