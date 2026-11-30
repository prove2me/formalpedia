-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UsCost.zSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:32:51.399137+00:00
-- url     : https://prove2.me/submissions/728f9172-64ee-4a21-97fe-fc729719477d

import Definitions.hex_2e.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCost_LetterSize
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_ad.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCost_Smooth
import Theorems.hex_24.hex_5e.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_det
import Theorems.hex_5d.hex_b2.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_of
import Theorems.hex_33.hex_09.Thm_PI_UnitaryGroupMassFormula_UsCost_gaXi_mem
import Theorems.hex_d1.hex_bc.Thm_PI_UnitaryGroupMassFormula_UsCost_gaXi_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UsCost
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PI.UnitaryGroupMassFormula.UsCost
theorem _root_.solution : ZSmooth := by
  intro hSM hRP k p s ρ σ d hd E _ _ H m hH ξ Z γ hZ hγ
  have hmem := gaXi_mem hSM hRP hd ξ γ hZ hγ
  have hsm : ContDiffAt ℝ m (fun Z' => gaXi k ρ σ d ξ Z' γ) Z := gaXi_sm hd ξ γ hZ
  refine ⟨hmem, hsm.continuousAt, ?_⟩
  obtain ⟨U, f', hU, hgU, hf', hfe⟩ := hH _ hmem
  have hcomp : ContDiffAt ℝ m (fun Z' => f' (gaXi k ρ σ d ξ Z' γ)) Z :=
    (hf'.contDiffAt (hU.mem_nhds hgU)).comp Z hsm
  refine hcomp.congr_of_eventuallyEq ?_
  have hdet : ∀ᶠ Z' in 𝓝 Z, G.detM Z' ≠ 0 := by
    have hc : ContinuousAt (fun Z' : G.Mat s => G.detM Z') Z := by
      simp only [G.detM]
      exact (sm_det (n := 0) (sm_of Z)).continuousAt
    exact hc.eventually_ne hZ
  have hU' : ∀ᶠ Z' in 𝓝 Z, gaXi k ρ σ d ξ Z' γ ∈ U :=
    hsm.continuousAt.preimage_mem_nhds (hU.mem_nhds hgU)
  filter_upwards [hdet, hU'] with Z' h1 h2
  exact hfe _ h2 (gaXi_mem hSM hRP hd ξ γ h1 hγ)
end PI.UnitaryGroupMassFormula.UsCost
