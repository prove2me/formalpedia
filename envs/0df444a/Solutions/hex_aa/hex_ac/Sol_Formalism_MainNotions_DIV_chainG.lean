-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chainG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:21:25.201138+00:00
-- url     : https://prove2.me/submissions/70bcf75b-11b0-476b-b971-c1dd4845f561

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
import Theorems.hex_49.hex_92.Thm_Formalism_MainNotions_DIV_chainGF
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
namespace Formalism.MainNotions.DIV
theorem _root_.solution (𝒞 : FamClass) (Ob : WeightFamilies.ObjClass) (O8 : WeightAlgebra.ObjClass) (O18 : LiftErrorLocal.ObjClass) (ka : ℝ)
    (h08b : WeightFamilies.ClosedAbsoluteShare Ob 𝒞) (h08 : WeightAlgebra.ClosedSupNormFirstForm O8 𝒞) (h66 : BoundaryLocalData.ClosedFamilyKeyFormula 𝒞 ka)
    (hIn : ThetaNormsAndLinks.ClosedAbsoluteShare 𝒞)
    (h18 : LiftErrorLocal.ClosedAbsoluteShare O18 𝒞) :
    ∃ (sb : WeightFamilies.Sel) (s8 : WeightAlgebra.Sel) (C1 C2 C3 CA CD : ℝ), Closed 𝒞 fun Fm _ =>
      ∀ (K0 : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) (CRd : ℝ), 2 ≤ K0.CRm → 2 ≤ CRd →
      ∀ (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
        (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
        (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P6)),
        LvG Fm XF ZF YF Ob O8 O18 (gK sb K0) H (rankConstantOfSelection sb s8 K0 H) (rankExponentOfSelection sb s8 K0 H) (gCR sb s8 K0 H) CRd →
        WeightAlgebra.ConclusionF1 Fm (fun x hx i => (XF x hx i).B) (fun x hx i => (XF x hx i).P6)
                      (fun x hx i => (XF x hx i).W) H (rankConstantOfSelection sb s8 K0 H) (rankExponentOfSelection sb s8 K0 H) (gCR sb s8 K0 H) ∧
          ThetaNormsAndLinks.ConclusionOnFamily Fm XF H (rankConstantOfSelection sb s8 K0 H) (rankExponentOfSelection sb s8 K0 H) (gCR sb s8 K0 H) CRd ∧
          LiftErrorLocal.OrbitValuationBound Fm XF CRd C1 C2 C3 CA CD := by
  obtain ⟨sb, h08b⟩ := h08b
  obtain ⟨s8, h08⟩ := h08
  obtain ⟨C1, C2, C3, CA, CD, h18⟩ := h18
  refine ⟨sb, s8, C1, C2, C3, CA, CD, (h08b.and (h08.and (h66.and (hIn.and h18)))).imp
    fun Fm CH _ h K0 H CRd hCRm hCRd XF ZF YF lv => ?_⟩
  obtain ⟨a, b, e, c, d⟩ := h
  exact chainGF Fm XF ZF YF Ob O8 O18 (gK sb K0) H (s8.Ch (gK sb K0) H) (s8.Ah (gK sb K0).deg H.deg) (gCq sb s8 K0 H)
    (gAq sb s8 K0 H) (rankConstantOfSelection sb s8 K0 H) (rankExponentOfSelection sb s8 K0 H) (gCR sb s8 K0 H) ka CRd C1 C2 C3 CA CD CH
    (a K0.CG K0.AG K0.CRm H.CK (s8.Ch (gK sb K0) H) (s8.Ah (gK sb K0).deg H.deg))
    (b (gK sb K0) H (gCq sb s8 K0 H) (gAq sb s8 K0 H) hCRm) (e _ YF) (c H _ _ _ CRd hCRd XF ZF) (d H _ _ _ CRd hCRd) lv
end Formalism.MainNotions.DIV
