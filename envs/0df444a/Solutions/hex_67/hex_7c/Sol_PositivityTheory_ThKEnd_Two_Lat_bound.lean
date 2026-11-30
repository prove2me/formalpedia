-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Lat.bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:27:53.363161+00:00
-- url     : https://prove2.me/submissions/ec77edce-b7a7-4253-ab7b-9c1b327351df

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}
namespace PositivityTheory.ThKEnd.Two
namespace Lat
theorem _root_.solution [TopologicalSpace H] [IsTopologicalGroup H] (L : Lat Γ) (hι : Continuous ι) (hc : Continuous f)
    (hf : ∀ γ ∈ Γ, ∀ x, f (ι γ * x) = f x) {K : Set H} (hK : IsCompact K) : ∃ M, ∀ u, ∀ x ∈ K, ‖f (ι u * x)‖ ≤ M := by
  obtain ⟨C, hC, hcov⟩ := L.cov
  obtain ⟨M, hM⟩ := ((hC.image hι).mul hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun u x hx => ?_⟩
  obtain ⟨γ, h1, h2⟩ := hcov u
  rw [← hf γ h1, ← mul_assoc, ← map_mul]
  exact hM _ (Set.mul_mem_mul ⟨_, h2, rfl⟩ hx)
end Lat
end PositivityTheory.ThKEnd.Two
