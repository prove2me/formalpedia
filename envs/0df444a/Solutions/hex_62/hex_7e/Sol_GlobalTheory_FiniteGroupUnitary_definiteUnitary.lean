-- Prove2me | solution 1 for GlobalTheory.FiniteGroupUnitary.definiteUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:14.475584+00:00
-- url     : https://prove2.me/submissions/43210929-592b-442e-b603-24902629f5b9

import Mathlib
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitaryAtAllRows
import Definitions.hex_24.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormGoodRowsFiniteGroupActionStatement
import Definitions.hex_35.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupActionStatement
import Definitions.hex_6a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateUnitaryLifts
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
import Theorems.hex_e5.hex_3a.Thm_GlobalTheory_FiniteGroupUnitary_isUnitaryAtAll_of_tie
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_FiniteGroupUnitary_levEnv_ch_pow
import Theorems.hex_73.hex_a2.Thm_GlobalTheory_ClassSumTranslate_levEnv_normal
import Theorems.hex_23.hex_80.Thm_GlobalTheory_HeckeRational_action_rational
import Theorems.hex_9c.hex_a9.Thm_GlobalTheory_HeckeRational_labLL_mem_cmMax
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_coefAction_repr_mem_subfield


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Bridge Formalism.L2.Theta
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FiniteGroupUnitary
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.FiniteGroupUnitary
theorem _root_.solution (R : RealDat D A Ks) (h : R.fam_tie) (hX : R.models_cX) (hV : R.models_cV) : DefiniteUnitary A := by
  obtain ⟨gramR, c0R, c0L, hT⟩ := h
  refine ⟨fun t => ?_, fun i t => ?_⟩
  ·
    exact isUnitaryAtAll_of_tie (levEnv D.sp.X' R.βX (R.datXt t)) (R.B.R t).pres (A.leftGroupActionRight t) (R.B.R t).act_tie
      D.starLL_cx (fun γ x x' => hX.2.1 _ x x') (GlobalTheory.ClassSumTranslate.levEnv_normal _ _ _) (levEnv_ch_pow _ _ _)
      (fun γ j => GlobalTheory.HeckeRational.action_rational _ _ (R.B.R t).pres (hT.coefR t) hT.mapR
        (fun g a b => (GlobalTheory.coefAction_repr_mem_subfield _ (cmMax D.what₂.LL) _
          (fun τ x => GlobalTheory.HeckeRational.labLL_mem_cmMax τ x) g a b).1) γ j)
  ·
    exact isUnitaryAtAll_of_tie (levEnv (Vc D i) (R.βV i) (R.datVt i t)) (R.B.L i t).pres (A.leftGroupActionLift i t) (R.B.L i t).act_tie
      D.starLL_cx (fun γ x x' => (hV i).2.1 _ x x') (GlobalTheory.ClassSumTranslate.levEnv_normal _ _ _) (levEnv_ch_pow _ _ _)
      (fun γ j => GlobalTheory.HeckeRational.action_rational _ _ (R.B.L i t).pres (hT.coefL i t) (hT.mapL i)
        (fun g a b => (GlobalTheory.coefAction_repr_mem_subfield _ (cmMax D.what₂.LL) _
          (fun τ x => GlobalTheory.HeckeRational.labLL_mem_cmMax τ x) g a b).2) γ j)
end GlobalTheory.FiniteGroupUnitary
