-- Prove2me | solution 1 for GlobalTheory.T.dualWeylModule_tensor_coefficient_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:01:56.616357+00:00
-- url     : https://prove2.me/submissions/4730ac9e-6f14-4fc1-9219-85621ef613d8

import Mathlib
import Definitions.hex_40.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleTensorCoefficientUniversal
import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleTensorCoefficientUniversalStatement
import Theorems.hex_71.hex_42.Thm_GlobalTheory_CoefIrred_vv_universal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (V : Type) [AddCommGroup V] [Module ℂ V] (F : MultilinearMap ℂ (fun v => nablaSq ℂ n (lam v)) V), ∃! f : Formalism.L2.DIV.VV ℂ lam →ₗ[ℂ] V, ∀ u, f (GlobalTheory.CoefIrred.tenMul (K := ℂ) lam u) = F u := by
  first | exact @GlobalTheory.CoefIrred.vv_universal | exact GlobalTheory.CoefIrred.vv_universal | (intros; apply GlobalTheory.CoefIrred.vv_universal <;> assumption)
end _root_.GlobalTheory.T
