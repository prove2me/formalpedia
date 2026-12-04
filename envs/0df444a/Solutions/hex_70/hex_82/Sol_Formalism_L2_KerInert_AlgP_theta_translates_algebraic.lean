-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.theta_translates_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:37.224133+00:00
-- url     : https://prove2.me/submissions/9c0200b2-04b5-4f18-935d-93b5790be22c

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_61.hex_e2.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_algebraic
import Theorems.hex_d3.hex_8a.Thm_Formalism_L2_KerInert_AlgP_algMv_smul
import Theorems.hex_1d.hex_45.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_theta_eq_kernel
import Theorems.hex_24.hex_3b.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_translate
import Theorems.hex_81.hex_20.Thm_Formalism_L2_KerInert_AlgP_opU_smul
import Theorems.hex_27.hex_7a.Thm_Formalism_L2_KerInert_AlgP_kerB_analytic
import Theorems.hex_50.hex_ab.Thm_Formalism_L2_KerInert_AlgP_trM_analytic
import Theorems.hex_45.hex_d5.Thm_Formalism_L2_KerInert_AlgP_trM_ne_zero
import Theorems.hex_da.hex_42.Thm_Formalism_L2_Th1_H_heisenbergAnalytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 matH stdH)
open Formalism.L2.KerInert.AlgP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution : ThMMTransAlg := by
  intro D cc δ B hS hK hKT x hx
  refine fourth_tensor_algebraic _ _ (trM_analytic B hS x) (trM_ne_zero B hS x) ?_
  unfold trM
  rw [fourth_tensor_translate, fourth_tensor_theta_eq_kernel B hS, opU_smul]
  exact algMv_smul _ hK _ (Formalism.L2.Th1.H.heisenbergAnalytic _ _ _ _ (kerB_analytic B hS) 0 (Set.mem_univ _))
    (hKT x hx)
end Formalism.L2.KerInert.AlgP
