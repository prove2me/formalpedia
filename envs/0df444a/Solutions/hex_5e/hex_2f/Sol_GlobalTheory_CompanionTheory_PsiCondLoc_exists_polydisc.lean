-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiCondLoc.exists_polydisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:27:42.695643+00:00
-- url     : https://prove2.me/submissions/30851b0f-c19a-4d00-88b7-d7925e525a4b

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PsiCondLoc
theorem _root_.solution {U : Set (Ainf F)} (hU : U ∈ 𝓝 (0 : Ainf F)) :
    ∃ δ > 0, ∀ x : Ainf F, (∀ w, ‖x w‖ < δ) → x ∈ U := by
  have hU' : U ∈ 𝓝 (0 : ∀ w : InfinitePlace F, w.Completion) := hU
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hU'
  refine ⟨δ, hδ, fun x hx => hb ?_⟩
  have hx' : ∀ w, dist ((x : ∀ w : InfinitePlace F, w.Completion) w) ((0 : ∀ w : InfinitePlace F, w.Completion) w) < δ := fun w => by
    rw [Pi.zero_apply, dist_zero_right]; exact hx w
  exact mem_ball.2 ((dist_pi_lt_iff hδ).2 hx')
end GlobalTheory.CompanionTheory.PsiCondLoc
