-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.term_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:44.079936+00:00
-- url     : https://prove2.me/submissions/43fd6330-1b38-4086-988a-5f1dc6e5cebc

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Theorems.hex_69.hex_75.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_term_bound
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_term_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
theorem _root_.solution (b : E → ℂ) (hb : ContDiff ℝ ∞ b) (A : ℕ → ℝ) (hA : ∀ n x, ‖iteratedFDeriv ℝ n b x‖ ≤ A n)
    (hs : ∀ n x, 2 < ‖x‖ → iteratedFDeriv ℝ n b x = 0) (z : ℂ) (k n p : ℕ) (u : E) :
    ‖u‖ ^ p * ‖iteratedFDeriv ℝ n (fun v => z * b (sc E k v)) u‖ ≤ ((2 : ℝ) ^ (k + 1)) ^ p * (‖z‖ * A n) := by
  by_cases hu : (2 : ℝ) ^ (k + 1) < ‖u‖
  · rw [term_zero b hb hs z k n u hu, norm_zero, mul_zero]
    have : 0 ≤ A n := (norm_nonneg _).trans (hA n 0)
    positivity
  · have h1 := term_bound b hb A hA z k n u
    have h2 : ‖u‖ ^ p ≤ ((2 : ℝ) ^ (k + 1)) ^ p := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hu) p
    exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
