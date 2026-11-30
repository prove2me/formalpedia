-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.interpret_inv
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-30T13:10:51.711426+00:00
-- url     : https://prove2.me/submissions/995813a5-cf92-4faa-a887-63c689d4a633

import Mathlib
import Definitions.hex_50.hex_59.Def_OAIQ019N048
import Theorems.hex_86.hex_bf.Thm_OAI_NuclearUltrapower_SOS_interpret_coe
import Theorems.hex_ca.hex_c5.Thm_OAI_NuclearUltrapower_SOS_toMatrix_inv

section
-- module Solutions.OAIQ019_Nuc.NuclearUltrapower_SOSSemantics
attribute [-instance] _root_.OAI.NuclearUltrapower.CuntzWords.instDecidableEqWord _root_.OAI.NuclearUltrapower.CuntzWords.instFintypeWord _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instInvolutiveStarMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instSeminormedRingMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instStarAddMonoidMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instStarMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.UniversalCompletion.completionInvolutiveStar _root_.OAI.NuclearUltrapower.UniversalCompletion.completionNormedAlgebra _root_.OAI.NuclearUltrapower.UniversalCompletion.completionStar _root_.OAI.NuclearUltrapower.UniversalCompletion.completionStarRing _root_.OAI.NuclearUltrapower.lp_finiteDimensional _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS

theorem interpret_inv_oai (a : Mat3) (ha : (toMatrix a).det = 1) :
    interpret (matInv a) = (interpret a)⁻¹ := by
  apply Subtype.ext
  rw [interpret_coe _ (by rw [toMatrix_inv, Matrix.det_adjugate, ha, one_pow]),
    Matrix.SpecialLinearGroup.coe_inv, interpret_coe _ ha, toMatrix_inv]

end NuclearUltrapower.SOS

end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.interpret_inv_oai := @OAI.NuclearUltrapower.SOS.interpret_inv_oai
