-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Read.lowMat_lowerUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T03:56:33.45515+00:00
-- url     : https://prove2.me/submissions/0e930902-6abc-4aea-ae02-54243b2f36c1

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_4a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartThirdStatement
import Definitions.hex_9e.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourth
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
variable {N : ℕ}
variable {j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
theorem _root_.solution {Ψ : Type} (c : LowIdx Ψ N j → ℂ) (τ : Ψ) : IsLowerUni (lowMat c τ) :=
  ⟨fun _ => (dif_neg fun e => lt_irrefl _ e.1).trans (if_pos rfl),
    fun _ _ h => (dif_neg fun e => lt_asymm h e.1).trans (if_neg h.ne)⟩
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
