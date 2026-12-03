-- Prove2me | solution 1 for GlobalTheory.MemLoc.zeta_coeff_root_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:33:06.273329+00:00
-- url     : https://prove2.me/submissions/140c5bf0-0e08-4650-a53d-5feeb8a77dda

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
namespace GlobalTheory.MemLoc
theorem _root_.solution (x : PreTilt O p) (n m : ℕ) :
    PreTilt.coeff m ((frobeniusEquiv (PreTilt O p) p).symm^[n] x) = PreTilt.coeff (m + n) x := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', PreTilt.coeff_frobeniusEquiv_symm, ih]
    congr 2
    omega
end GlobalTheory.MemLoc
