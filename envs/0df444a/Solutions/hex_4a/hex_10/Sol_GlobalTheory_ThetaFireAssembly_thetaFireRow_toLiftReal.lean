-- Prove2me | solution 1 for GlobalTheory.ThetaFireAssembly.thetaFireRow_toLiftReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:07:06.328876+00:00
-- url     : https://prove2.me/submissions/695c8c71-dfd5-4855-9b1f-dffd30c36bb0

import Mathlib
import Definitions.hex_4d.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_ThetaFireRow
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPToLiftReal
import Definitions.hex_36.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjLToLiftReal
import Definitions.hex_a0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAdjointAtLiftEqLowestKTypeRestrictionStatement
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFiringRowAtConcreteLifts
import Theorems.hex_5f.hex_f3.Thm_Formalism_IndefR_Links_RealDat_thP_of_weak
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_cd.hex_0e.Thm_GlobalTheory_LiftResInj_resInjL_toLiftReal
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_e3.hex_3f.Thm_GlobalTheory_T_thetaAdjoint_at_lift_eq_lowestKType_restriction
import Theorems.hex_00.hex_c5.Thm_GlobalTheory_ThetaPRead_isThetaP_toLiftReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaFireAssembly
namespace GlobalTheory.ThetaFireAssembly
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), ∀ (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : RecTie.TopMultH R) (hinj : ∀ i t, Function.Injective (R.extV i t)), R.BaseW F → R.ExAt → A.v0 = InfinitePlace.mk D.what₂.embLL → ∀ IL : RecTie.LiftIds (RecTie.toLiftReal R F tupT hm hTop hinj), RecTie.ThetaFireRow (RecTie.toLiftReal R F tupT hm hTop hinj) IL := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F tupT hm hTop hinj h e hv IL
  have hP : R.IsThP := RealDat.thP_of_weak h.thP e
  refine ⟨fun μ _ i => GlobalTheory.ThetaPRead.isThetaP_toLiftReal R F tupT hm hTop hinj hP.thF μ i, ?_, ?_⟩
  · exact GlobalTheory.T.thetaAdjoint_at_lift_eq_lowestKType_restriction R F tupT hm hTop hinj h.lev h.grp h.models hP hv IL
  · exact GlobalTheory.LiftResInj.resInjL_toLiftReal R F tupT hm hTop hinj h.models.inf
end GlobalTheory.ThetaFireAssembly
