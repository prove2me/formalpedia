-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_proof_85b6ec11f0f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:51:55.672368+00:00
-- url     : https://prove2.me/submissions/6725caa9-d839-4242-84a8-c975c1a27ab8

import Mathlib
import Definitions.hex_54.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Theorems.hex_24.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_exists_limit_70e448cd799a
import Theorems.hex_ff.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_surj_all_c78412ce1c9b
import Theorems.hex_52.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_mem_resAbove_4fbe1e4a2e18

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Topology Filter ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets
namespace ResAboveCover
theorem _root_.solution (hND : HilbertSamuel.NonvanishingDense.Statement) :
    ResAboveCover.Statement := by
  intro K _ ι _ P J n R Ψ hP y z hz hzy V' hV'
  by_contra hcon
  let T : Set ((Σ k, ι k) → ℂ) := {v | v ∈ mcPts P ∧ ¬ ∃ x ∈ resAbove R Ψ y (segre z),
    ∃ y₁ ∈ V' x ∩ R.U x, SameOrbit v (R.lift x y₁)}
  have : (𝓝[T] z).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
    intro N hN
    by_contra hN'
    refine hcon ⟨N, hN, fun v hv => ?_⟩
    by_contra hbad
    exact hN' ⟨v, hv.2, hv.1, hbad⟩
  obtain ⟨F, x, x₀, hFl, hx, hz₀, hev⟩ := ResAboveCover.exists_limit R (l := 𝓝[T] z)
    (v := fun w => w) (tendsto_id.mono_left nhdsWithin_le_nhds) hz.1
    (eventually_nhdsWithin_of_forall fun w hw => ResAboveCover.surj_all hND P J R hP w hw.1)
  have hx₀ : x₀ ∈ resAbove R Ψ y (segre z) := ResAboveCover.mem_resAbove R Ψ hzy hz₀
  have hV : ∀ᶠ a in (F : Filter _), x a ∈ V' x₀ := hx (hV' x₀ hx₀)
  have hT : ∀ᶠ a in (F : Filter _), a ∈ T := hFl self_mem_nhdsWithin
  obtain ⟨a, ⟨hU₁, hso⟩, hVa, haT⟩ := (hev.and (hV.and hT)).exists
  exact haT.2 ⟨x₀, hx₀, x a, ⟨hVa, hU₁⟩, hso⟩
end ResAboveCover
end GroundTheory.Heights₂.Heights.Targets
