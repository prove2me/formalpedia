-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:20:44.121802+00:00
-- url     : https://prove2.me/submissions/f1a19854-b354-427c-9316-7b1794406242

import Definitions.hex_41.hex_c5.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SumThreeComm
import Definitions.hex_92.hex_78.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemLattice
import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_ExistsNOne
import Theorems.hex_ca.hex_b1.Thm_UpperTheory_Reformulated_B_ExistsIntegerSmulMemOfSpanEqTop_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq
variable {D : D7}
namespace Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
theorem _root_.solution {N : ℕ} {L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    (hsp : Submodule.span D.host.E (L₁ : Set (Fin N → D.host.E)) = ⊤) (x : Fin N → D.host.E) :
    ∃ n : 𝓞 D.host.E, n ≠ 0 ∧ (n : D.host.E) • x ∈ L₁ :=
  _root_.UpperTheory.Reformulated.B.ExistsIntegerSmulMemOfSpanEqTop.exists_smul_mem hsp x
end Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
