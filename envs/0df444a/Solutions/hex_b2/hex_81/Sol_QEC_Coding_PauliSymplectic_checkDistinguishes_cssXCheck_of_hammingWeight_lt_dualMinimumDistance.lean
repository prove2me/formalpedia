-- Prove2me | solution 1 for QEC.Coding.PauliSymplectic.checkDistinguishes_cssXCheck_of_hammingWeight_lt_dualMinimumDistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:27:12.033294+00:00
-- url     : https://prove2.me/submissions/49308ea6-3e35-4cb1-bf44-1bfa40050c99

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Theorems.hex_50.hex_da.Thm_QEC_Coding_PauliSymplectic_exists_z_check_not_commutes_cssXCheck_of_hammingWeight_lt_dualMinimumDistance

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]
omit [DecidableEq ι]
namespace QEC.Coding.PauliSymplectic
theorem _root_.solution
    (xCode zCode : LinearCode (ZMod 2) ι) {dX : Nat}
    (hminX : MinimumDistance zCode.dual dX)
    {x : Word (ZMod 2) ι} (hx0 : x ≠ 0) (hxlt : HammingWeight x < dX) :
    checkDistinguishes (binaryCSSCheckSet xCode zCode) (cssXCheck x) := by
  rcases
      exists_z_check_not_commutes_cssXCheck_of_hammingWeight_lt_dualMinimumDistance
        zCode hminX hx0 hxlt with
    ⟨z, hz, hnotCommutes⟩
  exact ⟨cssZCheck z, Or.inr ⟨z, hz, rfl⟩, hnotCommutes⟩
end QEC.Coding.PauliSymplectic
