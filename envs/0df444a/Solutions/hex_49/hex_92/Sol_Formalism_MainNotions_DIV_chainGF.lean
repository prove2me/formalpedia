-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chainGF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:14.131515+00:00
-- url     : https://prove2.me/submissions/31b27edc-6798-4903-a6b7-e52f58b342f9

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
import Theorems.hex_34.hex_f1.Thm_Formalism_MainNotions_DIV_division_admissible_family_of
import Theorems.hex_5e.hex_c0.Thm_Formalism_MainNotions_DIV_inputs_admissible_family_of
import Theorems.hex_de.hex_98.Thm_Formalism_MainNotions_DIV_chain_sup_lattice_family
import Theorems.hex_92.hex_35.Thm_Formalism_MainNotions_DIV_LvG_unit_twist_local_clauses_family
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
variable {eps : ℝ} (Fm : FamP eps)
variable (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
  (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
  (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P6))
namespace Formalism.MainNotions.DIV
theorem _root_.solution (Ob : WeightFamilies.ObjClass) (O8 : WeightAlgebra.ObjClass) (O18 : LiftErrorLocal.ObjClass) (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp)
    (Ch Ah Cq Aq C2h A2 CR ka CRd C1 C2 C3 CA CD CH : ℝ)
    (s08b : WeightFamilies.PacketAlongFamilyInClass Ob K.CG K.AG K.CL K.AL K.CRm H.CK Ch Ah Cq Aq Fm CH)
    (s08 : WeightAlgebra.PeriodFamilyStatement O8 K H Ch Ah Cq Aq C2h A2 CR Fm CH)
    (s66b : BoundaryLocalData.FamilyKeyFormulaOfAdmissible Fm (fun x hx i => (XF x hx i).P6) YF ka)
    (sIn : ThetaNormsAndLinks.AdmF Fm XF ZF H C2h A2 CR CRd → ThetaNormsAndLinks.ConclusionOnFamily Fm XF H C2h A2 CR CRd)
    (s18 : LiftErrorLocal.KudlaFamilyStatement O18 H C2h A2 CR CRd C1 C2 C3 CA CD Fm CH)
    (lv : LvG Fm XF ZF YF Ob O8 O18 K H C2h A2 CR CRd) :
    WeightAlgebra.ConclusionF1 Fm (fun x hx i => (XF x hx i).B) (fun x hx i => (XF x hx i).P6)
                  (fun x hx i => (XF x hx i).W) H C2h A2 CR ∧
      ThetaNormsAndLinks.ConclusionOnFamily Fm XF H C2h A2 CR CRd ∧ LiftErrorLocal.OrbitValuationBound Fm XF CRd C1 C2 C3 CA CD := by
  have p08 := chain_sup_lattice_family Fm (fun x hx i => tripOf (XF x hx i)) Ob O8 K H Ch Ah Cq Aq C2h A2 CR CH s08b s08 lv.ob lv.o8 (lv.a14.imp fun _ h x hx h0 i => ⟨lv.b1 x hx i, h x hx h0 i⟩) lv.b1
    lv.b3 lv.bB lv.bC
  have p66 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ModuliIntegralCharts.LinkConditions (Fm.D x i) (XF x hx i).P6 :=
    fun x hx i => (s66b lv.a66 x hx i).2.2.2.2
  have pIn := sIn (inputs_admissible_family_of Fm XF ZF H C2h A2 CR CRd lv.b1 lv.bB lv.lv)
  exact ⟨p08, pIn, s18 XF lv.o18 (division_admissible_family_of Fm XF H C2h A2 CR CRd pIn p66 p08 lv.unit_twist_local_clauses_family)⟩
end Formalism.MainNotions.DIV
