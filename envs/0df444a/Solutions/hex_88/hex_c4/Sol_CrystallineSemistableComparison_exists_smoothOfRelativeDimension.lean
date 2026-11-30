-- Prove2me | solution 1 for CrystallineSemistableComparison.exists_smoothOfRelativeDimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:52.890834+00:00
-- url     : https://prove2.me/submissions/e8c97e92-856b-40d8-beb2-cf214eec037e

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
import Theorems.hex_27.hex_af.Thm_CrystallineSemistableComparison_RelDim_chart_uniq
import Theorems.hex_13.hex_5e.Thm_CrystallineSemistableComparison_RelDim_exists_chart
import Theorems.hex_a7.hex_81.Thm_CrystallineSemistableComparison_RelDim_isOpen_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open RelDim
namespace CrystallineSemistableComparison
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
    [Smooth f] [ConnectedSpace X] : ∃ d, SmoothOfRelativeDimension d f := by
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  obtain ⟨n, hn⟩ := exists_chart f x0
  have hclopen : IsClopen {x | Chart f n x} := by
    refine ⟨?_, isOpen_chart f n⟩
    rw [← isOpen_compl_iff]
    have : {x | Chart f n x}ᶜ = ⋃ m ∈ {m | m ≠ n}, {x | Chart f m x} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨m, hm⟩ := exists_chart f x
        exact ⟨m, fun h => hx (h ▸ hm), hm⟩
      · rintro ⟨m, hmn, hm⟩ hx
        exact hmn (chart_uniq f hm hx)
    rw [this]
    exact isOpen_biUnion fun m _ => isOpen_chart f m
  have huniv := (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x0, hn⟩)
  refine ⟨n, ⟨fun x => ?_⟩⟩
  have hx : x ∈ {x | Chart f n x} := huniv ▸ Set.mem_univ x
  exact hx
end CrystallineSemistableComparison
