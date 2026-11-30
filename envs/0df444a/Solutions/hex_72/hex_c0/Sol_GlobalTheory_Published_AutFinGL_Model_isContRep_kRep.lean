-- Prove2me | solution 1 for GlobalTheory.Published.AutFinGL.Model.isContRep_kRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:19:13.46872+00:00
-- url     : https://prove2.me/submissions/51dcb2f9-24d1-4912-bc16-5882fef618f6

import Mathlib
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_53.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteRankZero_3e3ee63b7f423cb8
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f3.hex_ee.Thm_GlobalTheory_CuspRep_det_infGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AutFinGL GlobalTheory.Published.AutFinGL.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.Published.AutFinGL.Model
theorem _root_.solution (χ : HChar E) : AutFin.IsContRep (kRep a χ) := by
  intro ℓ w
  have h1 : Continuous fun k : Kinf E a => (Unitary.toUnits k : GL (Fin a) (Cinf E)) :=
    Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.star⟩
  have h2 : Continuous fun k : Kinf E a =>
      ((chiInf χ (Matrix.GeneralLinearGroup.det (Unitary.toUnits k : GL (Fin a) (Cinf E))) : ℂˣ) : ℂ) :=
    Units.continuous_val.comp ((continuous_chiInf χ).comp (Matrix.GeneralLinearGroup.continuous_det.comp h1))
  have e : (fun k : Kinf E a => ℓ (kRep a χ k w)) = fun k =>
      ((chiInf χ (Matrix.GeneralLinearGroup.det (Unitary.toUnits k : GL (Fin a) (Cinf E))) : ℂˣ) : ℂ) * ℓ w := by
    funext k
    rw [← show chiDet a χ (infGL E a (Unitary.toUnits k)) =
      chiInf χ (Matrix.GeneralLinearGroup.det (Unitary.toUnits k)) from congrArg χ.1 (det_infGL _), ← smul_eq_mul,
      ← map_smul]
    rfl
  rw [e]
  exact h2.mul continuous_const
end GlobalTheory.Published.AutFinGL.Model
