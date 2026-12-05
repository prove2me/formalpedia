-- Prove2me | solution 1 for GlobalTheory.T.subgroup_one_parameter_closed_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:08.220998+00:00
-- url     : https://prove2.me/submissions/bfaf69e8-f21c-4153-8bf4-7c469d82de45

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubgroupOneParameterClosedEqTop
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_9f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubgroupOneParameterClosedEqTopStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_aa.hex_6d.Thm_GlobalTheory_CompanionTheory_GenOneParam_eq_top_of_oneParam_Cinf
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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (S : Subgroup (GL (Fin a) (Cinf E))), (∀ (c : ℝ → GL (Fin a) (Cinf E)) (X : GlobalTheory.CuspRep.Lie E a), Continuous c → c 0 = 1 → (∀ s t, c (s + t) = c s * c t) → HasDerivAt (fun t => toL (c t).val) X 0 → ∀ t, c t ∈ S) → S = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.GenOneParam.eq_top_of_oneParam_Cinf | exact GlobalTheory.CompanionTheory.GenOneParam.eq_top_of_oneParam_Cinf | (intros; apply GlobalTheory.CompanionTheory.GenOneParam.eq_top_of_oneParam_Cinf <;> assumption)
end _root_.GlobalTheory.T
