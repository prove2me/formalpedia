-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.optU_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:04:50.717008+00:00
-- url     : https://prove2.me/submissions/d5c25ab9-869e-45eb-8322-d6e9e7c55780

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {K : Type} [CommRing K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z}
    {π : Y ⟶ Z} {D : E.LineData Y} {d : ℕ} (B : Blow q i π D d) : (⨆ o, optU B o) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [TopologicalSpace.Opens.mem_iSup]
  by_cases hx : x ∈ Set.range i
  · obtain ⟨w, rfl⟩ := hx
    have hw := B.cover (show w ∈ (⊤ : W.Opens) from trivial)
    obtain ⟨α, hα⟩ := (TopologicalSpace.Opens.mem_iSup).1 hw
    exact ⟨some α, hα⟩
  · refine ⟨none, ?_⟩
    show x ∈ (B.U : Set Z)
    rw [B.U_eq]
    exact hx
end CrystallineSemistableComparison.Onto
