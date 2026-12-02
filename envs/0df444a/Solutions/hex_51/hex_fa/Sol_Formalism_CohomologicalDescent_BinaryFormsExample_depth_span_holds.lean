-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_span_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:19:57.725161+00:00
-- url     : https://prove2.me/submissions/df48e76b-9001-4e8f-949c-a5d03d1a9e07

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_fb.hex_5c.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_diagFirst_intertwines
import Theorems.hex_bc.hex_c6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_diagSecond_intertwines
import Theorems.hex_4c.hex_5d.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_symMap_eq_one_level_down
import Theorems.hex_1a.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_zero_eq_default
import Theorems.hex_fb.hex_bf.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_lowering_symMap_eq_symMap_succ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem solution : DepthSpan := by
  intro k V P R _ _ _ _ _ _ _ S
  have h1 : LinearMap.range (S.mu 0) = S.W := by
    ext x; constructor
    · rintro ⟨z, rfl⟩; rw [symMap_zero_eq_default]; exact (z default).2
    · intro hx; exact ⟨fun _ => ⟨x, hx⟩, by rw [symMap_zero_eq_default]⟩
  have h2 : ∀ (n : ℕ) (v : R × P) (z : Tens R P S.W n), S.f v (S.mu n z) ∈ LinearMap.range (S.mu (n + 1)) :=
    fun n v z => ⟨_, (lowering_symMap_eq_symMap_succ S n v z).symm⟩
  have h3 : ∀ (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)), S.e v (S.mu (n + 1) z) ∈ LinearMap.range (S.mu n) :=
    fun n v z => ⟨_, (raising_symMap_eq_one_level_down S n v z).symm⟩
  have h4 : ∀ (v : R × P) (z : Tens R P S.W 0), S.e v (S.mu 0 z) = 0 := fun v z => by
    rw [symMap_zero_eq_default]; exact S.kill _ _ _ (z default).2
  have h5 : ∀ (n : ℕ) (z : Tens R P S.W n), (∀ c d : R, S.E (Sum.inr c) (Sum.inr d) (S.mu n z) ∈ LinearMap.range (S.mu n)) ∧
      ∀ α β : P, S.E (Sum.inl α) (Sum.inl β) (S.mu n z) ∈ LinearMap.range (S.mu n) :=
    fun n z => ⟨fun c d => ⟨_, (symMap_diagSecond_intertwines S n c d z).symm⟩,
      fun α β => ⟨_, (symMap_diagFirst_intertwines S n α β z).symm⟩⟩
  have hE : ∀ (n : ℕ) (a b : P ⊕ R) (z : Tens R P S.W n), S.E a b (S.mu n z) ∈ ⨆ n, LinearMap.range (S.mu n) := by
    intro n a b z
    rcases a with α | c <;> rcases b with β | d
    · exact Submodule.mem_iSup_of_mem n ((h5 n z).2 α β)
    · show S.e (d, α) (S.mu n z) ∈ _
      cases n with
      | zero => rw [h4]; exact zero_mem _
      | succ m => exact Submodule.mem_iSup_of_mem m (h3 m _ z)
    · exact Submodule.mem_iSup_of_mem (n + 1) (h2 n (c, β) z)
    · exact Submodule.mem_iSup_of_mem n ((h5 n z).1 c d)
  have h6 : ∀ a b, ∀ x ∈ ⨆ n, LinearMap.range (S.mu n), S.E a b x ∈ ⨆ n, LinearMap.range (S.mu n) := by
    intro a b x hx
    refine Submodule.iSup_induction (fun n => LinearMap.range (S.mu n))
      (motive := fun x => S.E a b x ∈ ⨆ n, LinearMap.range (S.mu n)) hx (fun n x hx => ?_)
      (by rw [map_zero]; exact zero_mem _)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    obtain ⟨z, rfl⟩ := hx; exact hE n a b z
  refine ⟨h1, h2, h3, h4, h5, h6, fun hG => hG _ ?_ h6⟩
  intro x hx
  have hx' : x ∈ LinearMap.range (S.mu 0) := by rw [h1]; exact hx
  exact Submodule.mem_iSup_of_mem 0 hx'

