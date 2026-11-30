-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_joinRing_le_5ae79d3b663f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:42.577509+00:00
-- url     : https://prove2.me/submissions/d9149919-b0c1-4ba4-a2bc-49c84018c92e

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
  {y₁ : (Σ k, ι₁ k) → Ω} {y₀ : (Σ k, ι₀ k) → Ω} {k₀ : K₀} {N N' : ℕ} {e : ι₀ k₀ ≃ Fin (N + 1)}
  {x' : Fin (N' + 1) → Ω}
omit [Fintype K₁] [∀ k, Fintype (ι₁ k)] [Fintype K₀] [DecidableEq K₀] [∀ k, Fintype (ι₀ k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
theorem _root_.solution (c₁ : ∀ k, ι₁ k) (c₀ : ∀ k, ι₀ k) (T : Subalgebra S Ω) (h₁ : chartRingOver S y₁ c₁ ≤ T)
    (h₀ : chartRingOver S y₀ c₀ ≤ T) : joinRing S y₁ y₀ c₁ c₀ ≤ T := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨k | k, a⟩, rfl⟩
  · exact h₁ (Algebra.subset_adjoin ⟨⟨k, a⟩, rfl⟩)
  · exact h₀ (Algebra.subset_adjoin ⟨⟨k, a⟩, rfl⟩)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
