-- Prove2me | solution 2 for Scott1980.Neighborhood.PeanoModel.peano_models_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:50.96127+00:00
-- url     : https://prove2.me/submissions/753330e1-20e6-41ed-9595-45a7ce3731c1

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Theorems.hex_c0.hex_83.Thm_Scott1980_Neighborhood_PeanoModel_exists_unique_right
import Theorems.hex_4e.hex_c0.Thm_Scott1980_Neighborhood_PeanoModel_exists_unique_left

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}
namespace Scott1980.Neighborhood.PeanoModel
theorem _root_.solution (P : PeanoModel M) (Q : PeanoModel N) :
    ∃ e : M ≃ N, e P.zero = Q.zero ∧ ∀ m, e (P.succ m) = Q.succ (e m) := by
  classical
  refine ⟨⟨fun m => (exists_unique_right P Q m).choose,
          fun n => (exists_unique_left P Q n).choose, ?_, ?_⟩, ?_, ?_⟩
  · -- left inverse `g ∘ f = id`
    intro m
    have hf : Graph P Q m (exists_unique_right P Q m).choose :=
      (exists_unique_right P Q m).choose_spec.1
    exact ((exists_unique_left P Q _).choose_spec.2 m hf).symm
  · -- right inverse `f ∘ g = id`
    intro n
    have hg : Graph P Q (exists_unique_left P Q n).choose n :=
      (exists_unique_left P Q n).choose_spec.1
    exact ((exists_unique_right P Q _).choose_spec.2 n hg).symm
  · -- `f 0 = □`
    exact ((exists_unique_right P Q P.zero).choose_spec.2 Q.zero Graph.base).symm
  · -- `f (n⁺) = (f n)#`
    intro m
    have hf : Graph P Q m (exists_unique_right P Q m).choose :=
      (exists_unique_right P Q m).choose_spec.1
    exact ((exists_unique_right P Q (P.succ m)).choose_spec.2 _ (Graph.step hf)).symm
end Scott1980.Neighborhood.PeanoModel
