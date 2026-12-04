-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_span_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:54:28.394872+00:00
-- url     : https://prove2.me/submissions/12816054-d4d4-449f-b072-b853039b58fb

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_fb.hex_bf.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_lowering_symMap_eq_symMap_succ
import Theorems.hex_4c.hex_5d.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_symMap_eq_one_level_down
import Theorems.hex_b6.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_equivariant_holds
import Theorems.hex_1a.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_zero_eq_default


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
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : DepthSpan := by
  intro k V P R _ _ _ _ _ _ _ S
  have h1 : LinearMap.range (S.mu 0) = S.W := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [symMap_zero_eq_default]; exact (z default).2
    · intro u hu
      exact ⟨fun _ => ⟨u, hu⟩, by rw [symMap_zero_eq_default]⟩
  have h2 : ∀ (n : ℕ) (v : R × P) (z : Tens R P S.W n), S.f v (S.mu n z) ∈ LinearMap.range (S.mu (n + 1)) :=
    fun n v z => ⟨_, (lowering_symMap_eq_symMap_succ S n v z).symm⟩
  have h3 : ∀ (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)), S.e v (S.mu (n + 1) z) ∈ LinearMap.range (S.mu n) :=
    fun n v z => ⟨_, (raising_symMap_eq_one_level_down S n v z).symm⟩
  have h4 : ∀ (v : R × P) (z : Tens R P S.W 0), S.e v (S.mu 0 z) = 0 := by
    intro v z
    rw [symMap_zero_eq_default]; exact S.kill _ _ _ (z default).2
  have h5 : ∀ (n : ℕ) (z : Tens R P S.W n),
      (∀ c d : R, S.E (Sum.inr c) (Sum.inr d) (S.mu n z) ∈ LinearMap.range (S.mu n)) ∧
      ∀ α β : P, S.E (Sum.inl α) (Sum.inl β) (S.mu n z) ∈ LinearMap.range (S.mu n) := by
    intro n z
    obtain ⟨ha, hb, -⟩ := symMap_equivariant_holds k V P R S n z
    exact ⟨fun c d => ⟨_, (ha c d).symm⟩, fun α β => ⟨_, (hb α β).symm⟩⟩
  have h6 : ∀ a b, ∀ x ∈ ⨆ n, LinearMap.range (S.mu n), S.E a b x ∈ ⨆ n, LinearMap.range (S.mu n) := by
    intro a b x hx
    refine Submodule.iSup_induction (fun n => LinearMap.range (S.mu n))
      (motive := fun x => S.E a b x ∈ ⨆ n, LinearMap.range (S.mu n)) hx ?_ ?_ ?_
    · rintro n _ ⟨z, rfl⟩
      rcases a with α | c <;> rcases b with β | d
      · exact Submodule.mem_iSup_of_mem n ((h5 n z).2 α β)
      · rcases n with _ | n
        · have := h4 (d, α) z
          rw [show S.E (Sum.inl α) (Sum.inr d) = S.e (d, α) from rfl, this]; exact Submodule.zero_mem _
        · exact Submodule.mem_iSup_of_mem n (h3 n (d, α) z)
      · exact Submodule.mem_iSup_of_mem (n + 1) (h2 n (c, β) z)
      · exact Submodule.mem_iSup_of_mem n ((h5 n z).1 c d)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  refine ⟨h1, h2, h3, h4, h5, h6, fun hgen => hgen _ ?_ h6⟩
  exact h1.symm.le.trans (le_iSup (fun n => LinearMap.range (S.mu n)) 0)
end Formalism.CohomologicalDescent.BinaryFormsExample
