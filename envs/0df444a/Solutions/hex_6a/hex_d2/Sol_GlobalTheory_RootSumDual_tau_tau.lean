-- Prove2me | solution 1 for GlobalTheory.RootSumDual.tau_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:01:16.328049+00:00
-- url     : https://prove2.me/submissions/3e4b20f0-64c2-4eb3-a74d-acd6dbe26d99

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RootSumDual
namespace GlobalTheory.RootSumDual
theorem _root_.solution {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) (i : Fin n) : tau hn (tau hn i) = i :=
  Fin.ext (dualIdx_invol hn i.val i.2)
end GlobalTheory.RootSumDual
