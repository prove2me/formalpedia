-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.adelEqOf_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:40.750164+00:00
-- url     : https://prove2.me/submissions/d5cf8027-b662-4f2d-9af0-507b18b37e10

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_62.hex_ef.Thm_P2M_PositivityTheory_Rg_BcB_G8_adeleqof_cpt__9fc8b19776d3
import Theorems.hex_b0.hex_83.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_cV_ratGL
import Theorems.hex_7d.hex_a7.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_cV_thetaA
import Theorems.hex_48.hex_8c.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_cpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution : AdelEqOf := by
  intro hT E _ _ _ a b S u₁ u₂ hu₁ hu₂ ψ φ₁ φ₂ d₁ d₂ x
  simp only [adel, orbFn, finFn, atW, comps, adeleqof_cpt hT hu₁, adeleqof_cpt hT hu₂, adeleqof_cpt' hT hu₁,
    adeleqof_cpt' hT hu₂]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp only [twConj, map_mul, map_inv, adeleqof_cV_thetaA, adeleqof_cV_ratGL]
