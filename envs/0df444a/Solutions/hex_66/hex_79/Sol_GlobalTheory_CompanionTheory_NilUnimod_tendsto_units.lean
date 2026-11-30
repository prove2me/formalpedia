-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NilUnimod.tendsto_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:47:59.802811+00:00
-- url     : https://prove2.me/submissions/cc475fd9-aeb6-4710-85c7-4d6e90386f95

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.NilUnimod
theorem _root_.solution {f : ℕ → G n} (a : Tendsto (fun k => (f k).val) atTop (𝓝 1))
    (b : Tendsto (fun k => ((f k)⁻¹).val) atTop (𝓝 1)) : Tendsto f atTop (𝓝 1) := by
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  have := a.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp b)
  exact this
end GlobalTheory.CompanionTheory.NilUnimod
