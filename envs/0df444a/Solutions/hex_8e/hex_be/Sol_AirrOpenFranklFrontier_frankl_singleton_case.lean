-- Prove2me | solution 1 for AirrOpenFranklFrontier.frankl_singleton_case
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:22:27.132825+00:00
-- url     : https://prove2.me/submissions/dc0f9c10-9c06-4bf8-8eb3-3f0473c08b10

import Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier
import Theorems.hex_6e.hex_b6.Thm_AirrOpenFranklFrontier_list_inj_card_le

open AirrOpenFranklFrontier

theorem solution {n : Nat} (F : UCFamily n) (i : Fin n)
    (hsing : ∃ S ∈ F.sets, isSingleton i S) :
    F.sets.length ≤ 2 * freq F i := by
  rcases hsing with ⟨S, hS_mem, hSi, hSother⟩
  let l0 := F.sets.filter fun A => !(A i)
  let l1 := F.sets.filter fun A => A i
  have hpart : l0.length + l1.length = F.sets.length := by
    have hgen : ∀ (xs : List (Subset n)),
        (xs.filter fun A => !(A i)).length + (xs.filter fun A => A i).length = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a t ih =>
        cases ha : a i <;> simp [List.filter, ha] <;> omega
    exact hgen F.sets
  have hl0_nd : l0.Nodup := F.nodup.filter _
  have hmem : ∀ A ∈ l0, subsetUnion A S ∈ l1 := by
    intro A hA
    have ⟨hA_in, _⟩ := List.mem_filter.mp hA
    apply List.mem_filter.mpr
    refine ⟨F.union_closed A hA_in S hS_mem, ?_⟩
    simp [subsetUnion, hSi]
  have hinj : ∀ A ∈ l0, ∀ B ∈ l0, subsetUnion A S = subsetUnion B S → A = B := by
    intro A hA B hB hEq
    have hAi : A i = false := by
      have h := (List.mem_filter.mp hA).2
      cases ha : A i <;> simp [ha] at h ⊢
    have hBi : B i = false := by
      have h := (List.mem_filter.mp hB).2
      cases hb : B i <;> simp [hb] at h ⊢
    funext j
    by_cases hji : j = i
    · subst hji; rw [hAi, hBi]
    · have hval := congrFun hEq j
      simp [subsetUnion, hSother j hji] at hval
      exact hval
  have hle : l0.length ≤ l1.length := list_inj_card_le (fun A => subsetUnion A S) hl0_nd hmem hinj
  change F.sets.length ≤ 2 * l1.length
  omega
