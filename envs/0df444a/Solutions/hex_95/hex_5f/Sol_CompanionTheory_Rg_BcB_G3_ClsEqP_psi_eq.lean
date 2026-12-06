-- Prove2me | solution 1 for CompanionTheory.Rg.BcB.G3.ClsEqP.psi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:55.636649+00:00
-- url     : https://prove2.me/submissions/0a07c952-5243-46e0-8630-04b88c21cda9

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_d2.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsNorm
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_00.hex_0b.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsEq
import Theorems.hex_2d.hex_62.Thm_CompanionTheory_Rg_BcB_G3_ClsEqP_psi_rel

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
theorem _root_.solution {d : B} {ρ : B →+* Matrix (Fin n) (Fin n) k} {s : k} (hd : ρ d = (s ^ 2) • (1 : Matrix (Fin n) (Fin n) k))
    (F G H : B[X]) (h : F = G + (X ^ 2 - C d) * H) : psi ρ s F = psi ρ s G := by
  rw [h, map_add, map_mul, psi_rel hd, zero_mul, add_zero]
end CompanionTheory.Rg.BcB.G3.ClsEqP
