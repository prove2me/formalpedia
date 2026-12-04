-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.round_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:07:44.11732+00:00
-- url     : https://prove2.me/submissions/da387814-a3d2-45ad-bfb3-389599c865b6

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
theorem _root_.solution (L : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
    round ((L : ℝ) * u) ∈ Finset.Icc (-(L : ℤ)) L ∧ |(L : ℝ) * u - round ((L : ℝ) * u)| ≤ 1 := by
  have h := abs_sub_round ((L : ℝ) * u)
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h1 := abs_le.1 hu
  have h2 := abs_le.1 h
  have hb1 : (L : ℝ) * u ≤ L := by nlinarith [h1.2]
  have hb2 : -(L : ℝ) ≤ (L : ℝ) * u := by nlinarith [h1.1]
  refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, h.trans (by norm_num)⟩
  · have : (-(L : ℝ) - 1) < (round ((L : ℝ) * u) : ℝ) := by linarith [h2.1, h2.2]
    have h3 : (-(L : ℤ) - 1) < round ((L : ℝ) * u) := by exact_mod_cast this
    omega
  · have : (round ((L : ℝ) * u) : ℝ) < (L : ℝ) + 1 := by linarith [h2.1, h2.2]
    have h3 : round ((L : ℝ) * u) < (L : ℤ) + 1 := by exact_mod_cast this
    omega
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
