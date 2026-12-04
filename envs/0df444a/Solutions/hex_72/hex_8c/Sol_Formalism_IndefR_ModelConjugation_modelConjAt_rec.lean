-- Prove2me | solution 1 for Formalism.IndefR.ModelConjugation.modelConjAt_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:56.28694+00:00
-- url     : https://prove2.me/submissions/ec3668f3-0da7-47c7-85b1-390b7a171695

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
import Theorems.hex_59.hex_89.Thm_Formalism_IndefR_ModelConjugation_rank_zeroth_component_eq
import Theorems.hex_71.hex_36.Thm_Formalism_IndefR_ModelConjugation_match_X
import Theorems.hex_1d.hex_5e.Thm_Formalism_IndefR_ModelConjugation_hc_gap_transfer
import Theorems.hex_75.hex_31.Thm_Formalism_IndefR_ModelConjugation_model_hc_gap
import Theorems.hex_ab.hex_39.Thm_Formalism_IndefR_ModelConjugation_Afr_mul
import Theorems.hex_c2.hex_74.Thm_P2M_Formalism_IndefR_ModelConjugation_Afr__mul_4579e5b4283c
import Theorems.hex_c3.hex_41.Thm_Formalism_IndefR_ModelConjugation_Afr_J
import Theorems.hex_8b.hex_21.Thm_Formalism_IndefR_DiscreteSeriesPlaces_big_rec
import Theorems.hex_0b.hex_a1.Thm_Formalism_IndefR_ModelConjugation_modelConjAt_of
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.ModelConjugation
theorem _root_.solution (D : D7) (hN : D.NodeGap (4 * (D.R.N D.R.m : ℝ) ^ 3 + 2 * D.R.t + 6))
    (M : DSModel (D.sp.Y 0) (parB (tparRec D) 0)) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) :
    ∀ v, ModelConjAt X M v (X.pl v) (Afr X M v) (Afr' X M v) := by
  intro v
  have hr : (D.sp.Y 0).rank = X.B.I.n := (rank_zeroth_component_eq D).trans X.n_eq.symm
  obtain ⟨hcM, hgM⟩ := model_hc_gap D _ hN M (X.pl v)
  obtain ⟨hε, hl⟩ := match_X D M X v hr
  obtain ⟨hcX, hgX⟩ := hc_gap_transfer hr _ _ _ _ hε hl _ hcM hgM
  have hbig : 2 * ((D.sp.Y 0).rank : ℝ) < 4 * (D.R.N D.R.m : ℝ) ^ 3 + 2 * D.R.t + 6 :=
    lt_of_le_of_lt (le_max_left _ _) (DiscreteSeriesPlaces.big_rec D _ (rank_zeroth_component_eq D) (M.ε (X.pl v)))
  have hrR : (X.B.I.n : ℝ) = ((D.sp.Y 0).rank : ℝ) := by exact_mod_cast hr.symm
  have hbigX : 2 * (X.B.I.n : ℝ) < 4 * (D.R.N D.R.m : ℝ) ^ 3 + 2 * D.R.t + 6 := by rw [hrR]; exact hbig
  exact modelConjAt_of X M v (X.pl v) hr hcX _ hgX hbigX hcM _ hgM hbig hε hl _ _ (Afr_mul X M v)
    (Afr'_mul X M v) (Afr_J X M v)
end Formalism.IndefR.ModelConjugation
