-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_elementary_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:41.077156+00:00
-- url     : https://prove2.me/submissions/b06b3b33-d684-4205-8795-65c965a14334

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_0b.hex_cd.Thm_SplitDeliveryVRPTW_Known_exists_merge_repeated_visit

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

/-- Every feasible solution is dominated by a feasible solution with elementary routes. -/
theorem exists_elementary_le (hTri : I.TriangleInequality) (S : Solution I) (hS : S.Feasible) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧ ∀ f, (S'.routes f).visits.Nodup := by
  induction h : (∑ f, (S.routes f).visits.length) using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hall : ∀ f, (S.routes f).visits.Nodup
    · exact ⟨S, hS, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      obtain ⟨S1, hS1, hc1, hl1⟩ := exists_merge_repeated_visit hTri S hS a ha
      obtain ⟨S2, hS2, hc2, hn2⟩ := ih _ (h ▸ hl1) S1 hS1 rfl
      exact ⟨S2, hS2, hc2.trans hc1, hn2⟩

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (S : Solution I) (hS : S.Feasible) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧ ∀ f, (S'.routes f).visits.Nodup :=
  exists_elementary_le hTri S hS
