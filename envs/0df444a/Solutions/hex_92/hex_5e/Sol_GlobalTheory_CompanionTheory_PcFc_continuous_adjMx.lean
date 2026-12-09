-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcFc.continuous_adjMx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:01:31.13663+00:00
-- url     : https://prove2.me/submissions/dba07617-9bae-416e-966c-84b7fb13895c

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_fb.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPartialFourierMean
import Theorems.hex_fb.hex_ca.Thm_GlobalTheory_CompanionTheory_PcB_chz_norm
import Theorems.hex_96.hex_7c.Thm_GlobalTheory_CompanionTheory_PcB_continuous_chz
import Theorems.hex_21.hex_e1.Thm_P2M_GlobalTheory_AnnihBox_continuous_cA__4e817bd22c40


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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc
open GlobalTheory.CompanionTheory.PcB (chz_norm continuous_chz)
variable {D : D7} {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.PcFc
theorem _root_.solution : Continuous (adj : Mx D ρ p → Mx D p ρ) :=
  Continuous.matrix_transpose (Continuous.matrix_map continuous_id GlobalTheory.AnnihBox.continuous_cA')
end GlobalTheory.CompanionTheory.PcFc
