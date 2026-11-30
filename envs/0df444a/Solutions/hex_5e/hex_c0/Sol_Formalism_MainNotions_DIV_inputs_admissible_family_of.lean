-- Prove2me | solution 1 for Formalism.MainNotions.DIV.inputs_admissible_family_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:59:43.194132+00:00
-- url     : https://prove2.me/submissions/4d2398e0-a418-466a-9e03-d0f44b96b6dc

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Theorems.hex_f1.hex_00.Thm_Formalism_MainNotions_DIV_inputs_admissible_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
variable (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
namespace Formalism.MainNotions.DIV
theorem _root_.solution (H : WeightAlgebra.KHyp) (C2h A2 CR CRd : ℝ)
    (hM : WeightFamilies.familyUnitInput Fm (fun x hx i => (XF x hx i).B)) (hB : WeightFamilies.TransferenceTheoremCond)
    (lv : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      ThetaNormLinkHypotheses (Fm.D x i) (Fm.L x i) (XF x hx i) (ZF x hx i) H C2h A2 CR (Fm.Ct + 1) CRd) :
    ThetaNormsAndLinks.AdmF Fm XF ZF H C2h A2 CR CRd := by
  obtain ⟨x0, lv⟩ := lv
  refine ⟨x0, fun x hx h0 i => ?_⟩
  have h1 : WeightFamilies.adm1 (XF x hx i).B := hM x hx i
  exact inputs_admissible_of _ _ _ _ H C2h A2 CR _ CRd h1 hB (lv x hx h0 i)
end Formalism.MainNotions.DIV
