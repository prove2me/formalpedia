-- Prove2me | solution 1 for CompanionTheory.Rg.BcB.G3.ClsEqP.A_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:19.814463+00:00
-- url     : https://prove2.me/submissions/9ce34826-8e72-4b99-b1d4-9526fcaab438

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_d2.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsNorm
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_00.hex_0b.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsEq
import Theorems.hex_30.hex_bf.Thm_CompanionTheory_Rg_BcB_G3_ClsEqP_psi_C
import Theorems.hex_06.hex_6a.Thm_CompanionTheory_Rg_BcB_G3_ClsEqP_psi_Q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.ClsEqP
variable {k : Type} [Field k] {n : ℕ} {B : Type} [CommRing B]
namespace CompanionTheory.Rg.BcB.G3.ClsEqP
theorem _root_.solution (ρ : B →+* Matrix (Fin n) (Fin n) k) (s : k) (u v a : B) :
    (ρ u - s • ρ v) * ρ a = ρ a * (ρ u - s • ρ v) := by
  rw [← psi_Q, ← psi_C ρ s a, ← map_mul, ← map_mul, mul_comm]
end CompanionTheory.Rg.BcB.G3.ClsEqP
