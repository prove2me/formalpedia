-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_tendsto_of_gaussNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:19.14613+00:00
-- url     : https://prove2.me/submissions/1cf45e19-d249-4fde-87d2-a8956220a0f0

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : Set.Ioo (0 : ℝ) 1} (s : ℕ → T.Econ σ)
    (h : ∀ ρ : Set.Ioc (0 : ℝ) σ, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      gaussNorm (T.coeffB ((s m : T.B) - s n)) ρ < ε) :
    ∃ l : T.RobbaExt σ, Tendsto (fun n => (s n : T.RobbaExt σ)) atTop (𝓝 l) := by
  have hs : CauchySeq s := by
    unfold CauchySeq
    change Cauchy (uniformSpace := ⨅ ρ, T.uniformAt σ ρ) _
    have : Nonempty (Set.Ioc (0 : ℝ) σ) := ⟨topRad σ⟩
    rw [cauchy_iInf_uniformSpace]
    intro ρ
    let psm : PseudoMetricSpace (T.Econ σ) := (T.gaussSeminorm σ ρ).toSeminormedRing.toPseudoMetricSpace
    have key : @CauchySeq _ _ psm.toUniformSpace _ s := by
      refine (@Metric.cauchySeq_iff _ _ psm _ _ s).2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := h ρ ε hε
      exact ⟨N, fun m hm n hn => by rw [T.dist_uniformAt']; exact hN m hm n hn⟩
    exact key
  exact cauchySeq_tendsto_of_complete ((Completion.uniformContinuous_coe _).comp_cauchySeq hs)
end GroundTheory.PAdicHodge.TeichLift
