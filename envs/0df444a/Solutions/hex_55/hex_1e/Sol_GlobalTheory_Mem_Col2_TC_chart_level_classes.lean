-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.chart_level_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:27.162617+00:00
-- url     : https://prove2.me/submissions/aa3ca9ab-9040-4c47-a707-f7104742f538

import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLevelOfStepZeroFormsLevelTrueColumnsStatement
import Definitions.hex_03.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianStepLevelOfChartFormsLevelStatement
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianClassConditionOfChartClassesStatement
import Definitions.hex_18.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldEquivRealSubfieldQuotientTrueColumnsStatement
import Definitions.hex_88.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianColumnChoicesOfFormsLevelsClasses
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_T_hermitianClassCondition_of_chartClasses
import Theorems.hex_2b.hex_9b.Thm_GlobalTheory_T_hermitianStepLevel_of_chartFormsLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
set_option maxHeartbeats 8000000
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) {Ch : ℕ → Type} {chOf : ∀ i, ((I.rec7 l Z).mem u).C.cls i → Ch i} (F : FormsTiedSym (I.rec7 l Z) u Ch chOf), I.StdF l Z u F → ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ (I.rec7 l Z).R.m) (β : Ch i),
  ∃ P : (L : Formalism.L2.Herm.StepLevel (I.rec7 l Z).sp.cm ((I.rec7 l Z).sp.X i) (I.rec7 l Z).host.g ((I.rec7 l Z).mem u).A.T (I.rec7 l Z).R.f) ×'
      Formalism.L2.Herm.ClassTie (I.rec7 l Z).sp.cm ((I.rec7 l Z).sp.X i) L.Lb L.U (fun c : {c // chOf i c = β} => ((I.rec7 l Z).mem u).C.stab i c.1) (fun c => (I.rec7 l Z).clsLat u i c.1),
    SameCar (rankN (I.rec7 l Z) i (le_of_succ_m h2)) P.1.Lb (F.ch i h1 h2 β).lev.Lb P.1.Uloc (F.ch i h1 h2 β).lev.Uloc
      P.1.U (F.ch i h1 h2 β).lev.U (fun c => (P.2.y c).1) (fun c => ((F.ch i h1 h2 β).y c).1)
      (fun c s => (P.2.stabI c s).1) (fun c s => ((F.ch i h1 h2 β).stabI c s).1) := by
  intro B X I hOk hP l Z u Ch chOf F hS i h1 h2 β
  obtain ⟨k, hk⟩ := hS.mid i h1 h2
  obtain ⟨L, hLb, hUl, hU⟩ := GlobalTheory.T.hermitianStepLevel_of_chartFormsLevel I hOk hP l Z u F hS i (le_of_succ_m h2) (F.ch i h1 h2 β) (F.glevC i h1 h2 β) (hk.lb β)
  obtain ⟨C, hy, hst⟩ := GlobalTheory.T.hermitianClassCondition_of_chartClasses (I.rec7 l Z) i (le_of_succ_m h2) (Equiv.refl _) (fun c : {c // chOf i c = β} => (I.rec7 l Z).clsLat u i c.1)
    (F.ch i h1 h2 β) L hLb hU
  exact ⟨⟨L, C⟩, { Lb_eq := hLb, Uloc_eq := hUl, U_eq := hU, y_eq := hy, st_eq := hst }⟩
end GlobalTheory.Mem.Col2.TC
