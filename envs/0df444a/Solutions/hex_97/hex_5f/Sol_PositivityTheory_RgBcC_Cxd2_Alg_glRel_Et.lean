-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.Alg.glRel_Et
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:29:53.648155+00:00
-- url     : https://prove2.me/submissions/ba654d33-e6cb-430a-8ae1-d01b24c97fbd

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_7a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStable
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Theorems.hex_47.hex_b7.Thm_PositivityTheory_RgBcC_Cxd2_Alg_glRel_shift
import Theorems.hex_eb.hex_6e.Thm_PositivityTheory_RgBcC_Cxd2_Alg_Et_eq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5f.hex_6b.Thm_GlobalTheory_Mem_GelfCheck_glRel_rowE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
namespace PositivityTheory.RgBcC.Cxd2.Alg
end PositivityTheory.RgBcC.Cxd2.Alg
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2 PositivityTheory.RgBcC.Cxd2.Alg
open GlobalTheory.Mem.Gelf (rowE GlRel gelfC)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxd2.Alg
theorem _root_.solution (lam : Fin n → ℤ) : GlRel (Et lam) := by
  rw [Et_eq]
  refine glRel_shift _ _ (fun F => ?_) (GlobalTheory.Mem.GelfCheck.glRel_rowE ℂ n n)
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
end PositivityTheory.RgBcC.Cxd2.Alg
