-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.FZNH.nb_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:37:16.971408+00:00
-- url     : https://prove2.me/submissions/bde4c8dd-0c3f-4f04-af17-e9de999ea393

import Mathlib
import Definitions.hex_77.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HermFourierZero
import Definitions.hex_fd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_UnipotentBlockMulAdd
import Theorems.hex_66.hex_50.Thm_PositivityTheory_Rg_Sw_Glob_FZNH_block_matrix_one
import Theorems.hex_87.hex_a1.Thm_PositivityTheory_Rg_Sw_Glob_FZNH_mat_injective
import Theorems.hex_9a.hex_0c.Thm_PositivityTheory_Rg_Sw_Glob_FZNH_mat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {n : ℕ}
open PositivityTheory.Rg.Sw.Glob.FZNH
namespace PositivityTheory.Rg.Sw.Glob.FZNH
theorem _root_.solution {nb : hermA D n → G D n} (h : PositivityTheory.PfSWUS.IsNMap nb) : nb 0 = 1 := by
  apply mat_injective
  rw [h, mat_one]
  exact block_matrix_one
end PositivityTheory.Rg.Sw.Glob.FZNH
