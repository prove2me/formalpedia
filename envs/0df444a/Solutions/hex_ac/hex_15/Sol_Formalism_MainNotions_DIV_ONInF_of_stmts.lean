-- Prove2me | solution 1 for Formalism.MainNotions.DIV.ONInF_of_stmts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:56.660158+00:00
-- url     : https://prove2.me/submissions/97458e53-f83b-41c3-9e45-f325643ed0f4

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
import Theorems.hex_f5.hex_4e.Thm_Formalism_MainNotions_DIV_thr_and
import Theorems.hex_c9.hex_b1.Thm_Formalism_MainNotions_DIV_ONInF_of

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
variable {eps : ℝ} (Fm : FamP eps) (OF : PDVN.ONObjF Fm)
namespace Formalism.MainNotions.DIV
theorem _root_.solution
    (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (OF x hx i).X)
    (ZF' : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (OF x hx i).X')
    (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (OF x hx i).X.P6)) (YF' : BoundaryLocalData.ProvF Fm (fun x hx i => (OF x hx i).X'.P6))
    (Ob : WeightFamilies.ObjClass) (O8 : WeightAlgebra.ObjClass) (O18 : LiftErrorLocal.ObjClass) (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp)
    (Ch Ah Cq Aq C2h A2 CR ka ka' CRd C1 C2 C3 CA CD CH C6 : ℝ)
    (s08b : WeightFamilies.PacketAlongFamilyInClass Ob K.CG K.AG K.CL K.AL K.CRm H.CK Ch Ah Cq Aq Fm CH)
    (s08 : WeightAlgebra.PeriodFamilyStatement O8 K H Ch Ah Cq Aq C2h A2 CR Fm CH)
    (s66b : BoundaryLocalData.FamilyKeyFormulaOfAdmissible Fm (fun x hx i => (OF x hx i).X.P6) YF ka)
    (s66b' : BoundaryLocalData.FamilyKeyFormulaOfAdmissible Fm (fun x hx i => (OF x hx i).X'.P6) YF' ka')
    (sIn : ThetaNormsAndLinks.AdmF Fm (fun x hx i => (OF x hx i).X) ZF H C2h A2 CR CRd → ThetaNormsAndLinks.ConclusionOnFamily Fm (fun x hx i => (OF x hx i).X) H C2h A2 CR CRd)
    (sIn' : ThetaNormsAndLinks.AdmF Fm (fun x hx i => (OF x hx i).X') ZF' H C2h A2 CR CRd → ThetaNormsAndLinks.ConclusionOnFamily Fm (fun x hx i => (OF x hx i).X') H C2h A2 CR CRd)
    (s18 : LiftErrorLocal.KudlaFamilyStatement O18 H C2h A2 CR CRd C1 C2 C3 CA CD Fm CH)
    (lv : LvG Fm (fun x hx i => (OF x hx i).X) ZF YF Ob O8 O18 K H C2h A2 CR CRd)
    (lv' : LvG Fm (fun x hx i => (OF x hx i).X') ZF' YF' Ob O8 O18 K H C2h A2 CR CRd)
    (s02 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      CartierLocalBounds.Stmt (Fm.D x i) (Fm.X x i) (OF x hx i).X.P6 (OF x hx i).c6 C6 ∧ CartierLocalBounds.Stmt (Fm.D x i) (Fm.X x i) (OF x hx i).X'.P6 (OF x hx i).c6' C6)
    (a02 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      CartierLocalBounds.admitted (Fm.D x i) (Fm.X x i) (OF x hx i).X.P6 (OF x hx i).c6 ∧ CartierLocalBounds.admitted (Fm.D x i) (Fm.X x i) (OF x hx i).X'.P6 (OF x hx i).c6') :
    ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      ONIn (Fm.L x i) (OF x hx i) H C2h A2 CR (Fm.Ct + 1) CRd C6 CA := by
  obtain ⟨p08, pIn, p18⟩ := chainGF Fm (fun x hx i => (OF x hx i).X) ZF YF Ob O8 O18 K H Ch Ah Cq Aq C2h A2 CR ka CRd C1 C2 C3 CA CD CH
    s08b s08 s66b sIn s18 lv
  obtain ⟨p08', pIn', p18'⟩ := chainGF Fm (fun x hx i => (OF x hx i).X') ZF' YF' Ob O8 O18 K H Ch Ah Cq Aq C2h A2 CR ka' CRd C1 C2 C3 CA
    CD CH s08b s08 s66b' sIn' s18 lv'
  have q' : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      LiftErrorLocal.LemmaBWeightBound (Fm.D x i) (OF x hx i).X' CRd ∧ ThetaNormsAndLinks.WeightGeneratorsInLattice (Fm.D x i) (OF x hx i).X' ∧
        ThetaNormsAndLinks.RunConditions (Fm.D x i) (Fm.L x i) (OF x hx i).X' H C2h A2 CR (Fm.Ct + 1) CRd ∧ ThetaNormsAndLinks.LinkLatticesEveryPlace (Fm.D x i) (OF x hx i).X' := by
    obtain ⟨x0, h⟩ := thr_and Fm p18' (thr_and Fm pIn' lv'.lv)
    refine ⟨x0, fun x hx h0 i => ?_⟩
    obtain ⟨a, b, c⟩ := h x hx h0 i
    obtain ⟨-, -, -, aLB, -⟩ := a
    obtain ⟨-, -, -, -, -, -, -, -, b11, -, -, -, bLK⟩ := b
    obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, -, cWB⟩, -⟩ := c
    exact ⟨aLB, cWB, b11, bLK⟩
  have q02 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      CartierLocalBounds.Conclusion5 (Fm.D x i) (Fm.X x i) (OF x hx i).X.P6 (OF x hx i).c6 C6 ∧
        CartierLocalBounds.Conclusion5 (Fm.D x i) (Fm.X x i) (OF x hx i).X'.P6 (OF x hx i).c6' C6 := by
    obtain ⟨x0, h⟩ := thr_and Fm s02 a02
    exact ⟨x0, fun x hx h0 i => ⟨((h x hx h0 i).1.1 (h x hx h0 i).2.1).2.2.2.2, ((h x hx h0 i).1.2 (h x hx h0 i).2.2).2.2.2.2⟩⟩
  exact ONInF_of Fm OF H C2h A2 CR CRd C6 C1 C2 C3 CA CD p08 p08' pIn q' p18 q02
end Formalism.MainNotions.DIV
