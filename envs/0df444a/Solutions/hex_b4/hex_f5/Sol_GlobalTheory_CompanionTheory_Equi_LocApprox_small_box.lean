-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.LocApprox.small_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:17:31.222913+00:00
-- url     : https://prove2.me/submissions/bd434f06-ef54-4e5a-960c-1fbcf2b3b89a

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
import Definitions.hex_89.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorSandwichApprox
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_74.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherSide
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
import Theorems.hex_c9.hex_59.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_isClosed_ball
import Theorems.hex_b5.hex_04.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_isCompact_ball
import Theorems.hex_fa.hex_2c.Thm_GlobalTheory_CompanionTheory_Mass_MeanV_Sandwich_antitone_ballV
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_CompanionTheory_Mass_MeanV_Sandwich_iInter_ballV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi GlobalTheory.CompanionTheory.Equi.LocApprox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Equi.LocApprox
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (ι : Type) [Fintype ι] {U : Set (ι → Fv F v)}
    (hU : U ∈ 𝓝 (0 : ι → Fv F v)) : ∃ k, box0 v ι k ⊆ U := by
  refine exists_subset_nhds_of_isCompact' (V := box0 v ι) ?_ ?_ ?_ ?_
  · intro a b
    refine ⟨max a b, fun y hy i hi => ?_, fun y hy i hi => ?_⟩
    · exact GlobalTheory.CompanionTheory.Mass.MeanV.Sandwich.antitone_ballV v (le_max_left a b) (hy i hi)
    · exact GlobalTheory.CompanionTheory.Mass.MeanV.Sandwich.antitone_ballV v (le_max_right a b) (hy i hi)
  · intro k
    exact isCompact_univ_pi fun _ => isCompact_ball v k
  · intro k
    exact isClosed_set_pi fun _ _ => isClosed_ball v k
  · intro y hy
    have : y = 0 := by
      funext i
      have h : y i ∈ ⋂ n, GlobalTheory.CompanionTheory.Mass.MeanV.Sandwich.ballV (F := F) v n :=
        Set.mem_iInter.2 fun n => (Set.mem_iInter.1 hy n) i (Set.mem_univ i)
      rw [GlobalTheory.CompanionTheory.Mass.MeanV.Sandwich.iInter_ballV] at h
      exact h
    rw [this]; exact hU
end GlobalTheory.CompanionTheory.Equi.LocApprox
