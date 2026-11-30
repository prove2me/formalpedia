-- Prove2me | solution 1 for GlobalTheory.FlagMeas.measurableSet_hasFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:21:40.439658+00:00
-- url     : https://prove2.me/submissions/0fce27b9-8cef-49fd-9472-fa0cb5c6ade8

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_40.hex_fb.Thm_GlobalTheory_FlagMeas_measurableSet_stepLe
import Theorems.hex_ca.hex_26.Thm_GlobalTheory_FlagMeas_measurableSet_stepLt
import Theorems.hex_95.hex_49.Thm_GlobalTheory_FlagMeas_measurableSet_steps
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) {a : ℕ} (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E))
    (hS : ∀ i : Fin a, Measurable fun x : I.GA => sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc)) :
    MeasurableSet {x : I.GA |
      HasFlag I x S fun i => sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc)} := by
  have hs : ∀ i : Fin a, Measurable fun x : I.GA => sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) := hS
  by_cases h0 : S 0 = ⊥
  swap
  · have e : {x : I.GA | HasFlag I x S fun i => sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc)} = ∅ := by
      ext x
      exact ⟨fun hx => (h0 hx.1).elim, fun hx => hx.elim⟩
    rw [e]
    exact MeasurableSet.empty
  have hst : Measurable fun x : I.GA => ∀ t : ℝ, t < 1 / 2 → stepLe I x t ∈ Set.range S := by
    have e : (fun x : I.GA => ∀ t : ℝ, t < 1 / 2 → stepLe I x t ∈ Set.range S) =
        fun x => S 0 = ⊥ → ∀ t : ℝ, t < 1 / 2 → stepLe I x t ∈ Set.range S :=
      funext fun x => propext ⟨fun h _ => h, fun h => h h0⟩
    rw [e]
    exact measurableSet_setOfPred.1 (measurableSet_steps I S)
  have hmono : Measurable fun x : I.GA =>
      StrictMono fun i : Fin a => sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) := by
    unfold StrictMono
    exact Measurable.forall fun i => Measurable.forall fun k => Measurable.imp measurable_const
      (measurableSet_setOfPred.1 (measurableSet_lt (hs i) (hs k)))
  have hall : Measurable fun x : I.GA => ∀ i : Fin a,
      0 < sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) ∧
      sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) < 1 / 2 ∧
      S i.succ = stepLe I x (sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc)) ∧
      sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) = sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) := by
    refine Measurable.forall fun i => ?_
    exact (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hs i))).and
      ((measurableSet_setOfPred.1 (measurableSet_lt (hs i) measurable_const)).and
        ((measurableSet_setOfPred.1 (measurableSet_stepLe I _ (hs i) (S i.succ))).and
          (measurableSet_setOfPred.1 (measurableSet_eq_fun (hs i) (hs i)))))
  have hlast : Measurable fun x : I.GA => S (Fin.last a) = stepLt I x (1 / 2) :=
    measurableSet_setOfPred.1 (measurableSet_stepLt I (1 / 2) (S (Fin.last a)))
  exact measurableSet_setOfPred.2 (measurable_const.and (measurable_const.and
    (hlast.and (hmono.and (hall.and hst)))))
end GlobalTheory.FlagMeas
