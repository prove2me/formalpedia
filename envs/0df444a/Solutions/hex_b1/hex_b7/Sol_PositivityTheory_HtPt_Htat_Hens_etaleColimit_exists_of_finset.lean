-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_of_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:29.044214+00:00
-- url     : https://prove2.me/submissions/0814697c-3d72-4a50-8aa3-501a1b8f7528

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution (s : Finset (etaleColimit R K)) :
    ∃ X : PointedEtale R K, ∀ y ∈ s, y ∈ Set.range (of X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨base, by simp⟩
  | insert a s _ ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨Y, y, rfl⟩ := exists_of a
    refine ⟨IsFiltered.max X Y, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨(IsFiltered.rightToMax X Y).alg y, of_map _ _⟩
    · obtain ⟨x, rfl⟩ := hX z hz
      exact ⟨(IsFiltered.leftToMax X Y).alg x, of_map _ _⟩
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
