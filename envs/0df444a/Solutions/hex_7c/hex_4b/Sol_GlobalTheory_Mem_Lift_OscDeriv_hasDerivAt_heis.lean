-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscDeriv.hasDerivAt_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:20.410651+00:00
-- url     : https://prove2.me/submissions/5b7f5dcd-e2e4-4929-a4bd-c89a204b266f

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtLineDH
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivEqQuadComm
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedVacuumDeriv
import Definitions.hex_00.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPath
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscDeriv
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B}
set_option linter.unusedSectionVars false
namespace GlobalTheory.Mem.Lift.OscDeriv
theorem _root_.solution (h : IsHeis (omJ J) ρ) {b : ℝ → V} {Y : ℝ → B} {b' : V} {Y' : B} (hb : HasDerivAt b b' 0)
    (hY : HasDerivAt Y Y' 0) (hs : Sm ρ (Y 0)) :
    HasDerivAt (fun t => ρ (b t) (Y t)) (ρ (b 0) Y' + fderiv ℝ (fun u => ρ u (Y 0)) (b 0) b') 0 := by
  have h1 : HasDerivAt (fun t => ρ (b t) (Y 0)) (fderiv ℝ (fun u => ρ u (Y 0)) (b 0) b') 0 :=
    (ContDiff.differentiable hs (by simp) (b 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
  have h2 : HasDerivAt (fun t => ρ (b t) (Y t - Y 0)) (ρ (b 0) Y') 0 := by
    rw [hasDerivAt_iff_tendsto_slope] at hY ⊢
    have hc : Continuous fun p : V × B => ρ p.1 p.2 := h.continuous continuous_fst continuous_snd
    have := (hc.tendsto (b 0, Y')).comp ((hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hY)
    refine this.congr fun t => ?_
    simp [slope]
  simpa using h2.fun_add h1
end GlobalTheory.Mem.Lift.OscDeriv
