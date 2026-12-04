-- Prove2me | solution 1 for GlobalTheory.FunObj.isFunForm_iff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:51:55.90552+00:00
-- url     : https://prove2.me/submissions/702b8b46-0d1e-4736-965e-c65c1e15b6d3

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_FunObj_isFunForm_iff_rel
import Theorems.hex_cd.hex_6d.Thm_GlobalTheory_FunObj_funEquiv_rel
import Theorems.hex_51.hex_df.Thm_GlobalTheory_FunObj_isFunForm_funEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
namespace GlobalTheory.FunObj
theorem _root_.solution (F : VV K σ) (f : VV K fun τ => (σ τ).dual) : IsFunForm σ F f ↔ f = funEquiv σ F :=
  ⟨fun h => Subtype.ext (funRel_unique ((isFunForm_iff_rel σ F f).1 h) (funEquiv_rel σ F)),
    fun h => h ▸ isFunForm_funEquiv σ F⟩
end GlobalTheory.FunObj
