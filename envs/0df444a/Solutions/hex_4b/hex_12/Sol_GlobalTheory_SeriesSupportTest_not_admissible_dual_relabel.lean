-- Prove2me | solution 1 for GlobalTheory.SeriesSupportTest.not_admissible_dual_relabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:27:28.289155+00:00
-- url     : https://prove2.me/submissions/709178bc-84ec-4ca3-b7c5-0509de10c4e5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
import Theorems.hex_11.hex_89.Thm_GlobalTheory_SeriesSupportTest_not_admissible_relabel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial
namespace GlobalTheory.SeriesSupportTest
theorem _root_.solution (D : D7) (h : adm3 D) (μ j) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (σ : D.ntypes.Par) (F) (hF : F ∈ D.ntypes.MtPar μ j σ) (h0 : F ≠ 0) (k : Fin 2) (v : D.nd.PlG k)
    (hl : IsLabel D k (D.ntypes.labPar k σ v))
    (hm : dualLab D k (D.ntypes.labPar k σ v) ≠ D.ntypes.labPar k σ v) :
    (rel D (dualRel D)).what₂ = D.what₂ ∧ (rel D (dualRel D)).ntypes.e0 = D.ntypes.e0 ∧
      ¬ adm3 (rel D (dualRel D)) := by
  refine not_admissible_relabel D (dualRel D) h μ j h1 h2 σ F hF h0 k v ?_
  show dualFun D k (D.ntypes.labPar k σ v) ≠ D.ntypes.labPar k σ v
  unfold dualFun
  rw [if_pos hl]
  exact hm
end GlobalTheory.SeriesSupportTest
