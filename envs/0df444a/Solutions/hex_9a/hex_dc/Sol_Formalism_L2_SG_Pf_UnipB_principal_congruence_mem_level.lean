-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.principal_congruence_mem_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:46:19.168011+00:00
-- url     : https://prove2.me/submissions/86fe2291-c569-486a-814b-bde8321d6588

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {a : X.B.I.Gf} (ha : a ∈ X.B.I.Kg X.B.g) : a ∈ X.K2 := by
  have hin : ∀ w ∈ X.B.I.Lf, ∀ S : Set (VA X.B.I), InMod X.B.I X.B.g S ((X.B.I.fmat a - 1) *ᵥ w) := by
    intro w hw S
    obtain ⟨z, hz, e⟩ := ha.2 w hw
    rw [e]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨z, hz, rfl⟩)
  exact ⟨ha.1, fun b => hin _ (X.vectorsInLattice.1 b).1 _, hin _ X.vectorsInLattice.2.1 _, fun i => hin _ (X.vectorsInLattice.2.2 i).1 _⟩
end Formalism.L2.SG.Pf.UnipB
