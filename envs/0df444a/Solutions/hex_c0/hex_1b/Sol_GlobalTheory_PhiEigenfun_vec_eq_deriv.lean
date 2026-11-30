-- Prove2me | solution 1 for GlobalTheory.PhiEigenfun.vec_eq_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:22:40.116567+00:00
-- url     : https://prove2.me/submissions/73964e50-7112-4b21-8093-1c586aeb9349

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
import Theorems.hex_18.hex_42.Thm_GlobalTheory_PhiEigenfun_vec_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
noncomputable section
open GlobalTheory GlobalTheory.PhiEigenfun
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℂ E]
namespace GlobalTheory.PhiEigenfun
theorem _root_.solution {U : Set E} (hU : IsOpen U) (T : E →ₗ[ℂ] E) (F : holSpace U) {f : E → ℂ}
    (h : ∀ z ∈ U, F.1 z = f z) {z : E} (hz : z ∈ U) {γ : ℂ → E} (h0 : γ 0 = z) (hγ : HasDerivAt γ (T z) 0) :
    (vec hU T F).1 z = deriv (fun t => f (γ t)) 0 := by
  rw [vec_apply hU T F hz]
  have hF : AnalyticAt ℂ F.1 z := F.2.1 z hz
  have heq : f =ᶠ[𝓝 z] F.1 := by
    filter_upwards [hU.mem_nhds hz] with y hy using (h y hy).symm
  have hf : HasFDerivAt f (fderiv ℂ F.1 z) z :=
    hF.differentiableAt.hasFDerivAt.congr_of_eventuallyEq heq
  have hf0 : HasFDerivAt f (fderiv ℂ F.1 z) (γ 0) := by rw [h0]; exact hf
  exact ((hf0.comp_hasDerivAt 0 hγ).deriv).symm
end GlobalTheory.PhiEigenfun
