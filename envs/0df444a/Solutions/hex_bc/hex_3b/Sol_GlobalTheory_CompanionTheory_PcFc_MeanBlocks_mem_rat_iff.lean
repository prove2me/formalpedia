-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcFc.MeanBlocks.mem_rat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:39:06.402001+00:00
-- url     : https://prove2.me/submissions/6a687efe-64d8-4f90-a42d-b5378e5bbb2a

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariablePreservesSqNormOrthogonal
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_BoxIntegrals_MeanBlocks
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc GlobalTheory.CompanionTheory.PcFc.MeanBlocks
variable {D : D7} {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.PcFc.MeanBlocks
theorem _root_.solution {a b : ℕ} (x : Mx D a b) : x ∈ ratMx D a b ↔ ∀ i j, ∃ c, incA D c = x i j := by
  constructor
  · rintro ⟨η, rfl⟩ i j
    exact ⟨η i j, rfl⟩
  · intro h
    choose η hη using h
    exact ⟨Matrix.of η, by ext i j; exact hη i j⟩
end GlobalTheory.CompanionTheory.PcFc.MeanBlocks
