-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.module_cpow_det_inverse_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:09.238612+00:00
-- url     : https://prove2.me/submissions/0cff69a2-afba-4cba-a861-6f6cfe0ee2be

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_CompanionTheory_RSZeta_Dt_pos
import Theorems.hex_ef.hex_e5.Thm_GlobalTheory_CompanionTheory_RSZeta_module_det_inverse_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution (s : ℂ) (g : G2) : ((Dt (inv2 g) : ℝ) : ℂ) ^ s = ((Dt g : ℝ) : ℂ) ^ (-s) := by
  rw [module_det_inverse_twist, Complex.ofReal_inv, Complex.cpow_neg,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (Dt_pos g).le]; exact Real.pi_pos.ne)]
end GlobalTheory.CompanionTheory.RSZeta
