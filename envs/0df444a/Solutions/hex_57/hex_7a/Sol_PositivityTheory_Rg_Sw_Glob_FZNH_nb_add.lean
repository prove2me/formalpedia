-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.FZNH.nb_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:37:06.842671+00:00
-- url     : https://prove2.me/submissions/c19dd5ce-a6dd-42d6-a35d-7755effbad5f

import Mathlib
import Definitions.hex_77.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HermFourierZero
import Definitions.hex_fd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_UnipotentBlockMulAdd
import Theorems.hex_8c.hex_4e.Thm_PositivityTheory_Rg_Sw_Glob_FZNH_unipotent_block_mul_add
import Theorems.hex_87.hex_a1.Thm_PositivityTheory_Rg_Sw_Glob_FZNH_mat_injective
import Theorems.hex_09.hex_a1.Thm_PositivityTheory_Rg_Sw_Glob_FZNH_mat_mul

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
theorem _root_.solution {nb : hermA D n → G D n} (h : PositivityTheory.PfSWUS.IsNMap nb) (b c : hermA D n) :
    nb (b + c) = nb b * nb c := by
  apply mat_injective
  rw [mat_mul, h, h, h, unipotent_block_mul_add]
  rfl
end PositivityTheory.Rg.Sw.Glob.FZNH
