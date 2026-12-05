-- Prove2me | solution 1 for GlobalTheory.Survey.NumericBoundConstants.shareRho_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:30:24.686174+00:00
-- url     : https://prove2.me/submissions/f722a1a4-e6c8-40b1-8ba9-e7696248ec7a

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
import Theorems.hex_98.hex_03.Thm_GlobalTheory_Survey_NumericBoundConstants_rhoP_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
theorem solution (hj : D.R.m ≤ j) {large₂ : SizeData₂ D} {S : Scal B} {G : GlobalFamilyData X ka wL wF} {CRm c Ch Ah : ℝ} {T d : ℕ}
    (hQ : G.TiedQ large₂ S CRm T c Ch Ah) (h : ShareRhoT (D := D) (j := j) T G.rz G.rq d) :
    ShareRho (D := D) (j := j) T G.rz d := by
  have : G.rq = 0 := hQ.1.trans (rhoP_top hj _ _ _ _)
  unfold ShareRhoT at h
  rw [this] at h
  simpa [ShareRho] using h
