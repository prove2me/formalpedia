-- Prove2me | solution 1 for GlobalTheory.CuspRep.JointCont.continuous_finPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:28:56.808287+00:00
-- url     : https://prove2.me/submissions/f6a82390-beba-4661-a7df-3bf857ca579f

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Theorems.hex_1a.hex_38.Thm_GlobalTheory_CuspRep_JointCont_continuous_unip
import Theorems.hex_3a.hex_50.Thm_GlobalTheory_CuspRep_JointCont_continuous_pFin
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CuspRep.JointCont
theorem _root_.solution (g : GA E a) : Continuous (fun x : BlockIx a r → Ad E => finPart g x) := by
  have h1 : Continuous (fun x : BlockIx a r → Ad E => fun p => pFin E (x p)) :=
    continuous_pi fun p => continuous_pFin.comp (continuous_apply p)
  exact (continuous_unip.comp h1).mul continuous_const
end GlobalTheory.CuspRep.JointCont
