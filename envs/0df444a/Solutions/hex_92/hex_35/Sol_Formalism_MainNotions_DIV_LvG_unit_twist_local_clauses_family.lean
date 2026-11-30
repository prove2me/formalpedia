-- Prove2me | solution 1 for Formalism.MainNotions.DIV.LvG.unit_twist_local_clauses_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:40.033398+00:00
-- url     : https://prove2.me/submissions/3d904cfc-e84c-45d4-9395-fff437fabbd2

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
import Theorems.hex_99.hex_1a.Thm_Formalism_MainNotions_DIV_unit_clause_admissible_of_parts
import Theorems.hex_90.hex_a2.Thm_P2M_Formalism_MainNotions_DIV_twist_admissible_of_good_twists__2a72a179781e
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
variable (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
  (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
  (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P6))
namespace Formalism.MainNotions.DIV
namespace LvG
theorem _root_.solution {Ob : WeightFamilies.ObjClass} {O8 : WeightAlgebra.ObjClass} {O18 : LiftErrorLocal.ObjClass} {K : WeightAlgebra.KAdm} {H : WeightAlgebra.KHyp} {C2h A2 CR CRd : ℝ}
    (lv : LvG Fm XF ZF YF Ob O8 O18 K H C2h A2 CR CRd) :
    ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      LiftErrorLocal.adm7 (Fm.D x i) (XF x hx i) ∧ LiftErrorLocal.adm8 (Fm.D x i) (XF x hx i) ∧ LiftErrorLocal.adm9 (Fm.D x i) (XF x hx i) ∧
        LiftErrorLocal.adm12 (Fm.D x i) := by
  obtain ⟨a, h1⟩ := lv.a79
  obtain ⟨b, h2⟩ := lv.aU
  obtain ⟨c, h3⟩ := lv.aTG
  obtain ⟨d, h4⟩ := lv.a12
  refine ⟨max (max a b) (max c d), fun x hx h0 i => ?_⟩
  have ha : a ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h0
  have hb : b ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h0
  have hc : c ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h0
  have hd : d ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h0
  obtain ⟨b7, j7, h9⟩ := h1 x hx ha i
  exact ⟨unit_clause_admissible_of_parts _ b7 (h2 x hx hb i) j7, twist_admissible_of_good_twists' _ (h3 x hx hc i), h9, h4 x hx hd i⟩
end LvG
end Formalism.MainNotions.DIV
