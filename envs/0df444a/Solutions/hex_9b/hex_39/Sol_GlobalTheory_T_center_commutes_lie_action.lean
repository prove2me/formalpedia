-- Prove2me | solution 1 for GlobalTheory.T.center_commutes_lie_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:49:17.115817+00:00
-- url     : https://prove2.me/submissions/bfe599b2-b08f-44da-b0f9-5f9e215fe1b9

import Mathlib
import Definitions.hex_92.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesLieAction
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_e3.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesLieActionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d3.hex_b1.Thm_GlobalTheory_CompanionTheory_ZalgCentral_Zalg_mul_lie
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (z : Module.End ℂ (Sm E a)), z ∈ Zalg E a → ∀ X, z * lie E a X = lie E a X * z := by
  first | exact @GlobalTheory.CompanionTheory.ZalgCentral.Zalg_mul_lie | exact GlobalTheory.CompanionTheory.ZalgCentral.Zalg_mul_lie | (intros; apply GlobalTheory.CompanionTheory.ZalgCentral.Zalg_mul_lie <;> assumption)
end _root_.GlobalTheory.T
