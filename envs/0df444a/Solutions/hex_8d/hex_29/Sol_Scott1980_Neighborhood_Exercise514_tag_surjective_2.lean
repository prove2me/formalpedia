-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise514.tag_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:32:35.33272+00:00
-- url     : https://prove2.me/submissions/a188a2e1-c86f-449c-8699-361a48906954

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Theorems.hex_80.hex_e1.Thm_Scott1980_Neighborhood_Exercise514_num_succ_left_gt
import Theorems.hex_ae.hex_e2.Thm_Scott1980_Neighborhood_Exercise514_tag_cons
import Theorems.hex_78.hex_cb.Thm_Scott1980_Neighborhood_Exercise513_numEquiv_apply
attribute [local simp] Scott1980.Neighborhood.Exercise513.numEquiv_apply


attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_cons

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513
namespace Scott1980.Neighborhood.Exercise514
theorem _root_.solution (c : ℕ) : ∃ ns m, tag ns m = c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
      obtain ⟨a, b, hab⟩ : ∃ a b, num a b = c :=
        ⟨(unnum c).1, (unnum c).2, numP_unnum c⟩
      cases a with
      | zero => exact ⟨[], b, hab⟩
      | succ k =>
          have hlt : b < c := by rw [← hab]; exact num_succ_left_gt k b
          obtain ⟨ns, m, hns⟩ := ih b hlt
          exact ⟨k :: ns, m, by rw [tag_cons, hns]; exact hab⟩
end Scott1980.Neighborhood.Exercise514
