-- Prove2me | solution 1 for EFXMenus.leaf
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:19:01.891379+00:00
-- url     : https://prove2.me/submissions/8d6138c0-9335-43ff-b4ce-da34866c41b5

import Definitions.hex_c7.hex_cb.Def_EFXMenusModel
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

open EFXMenus

theorem _root_.solution {m : ℕ} (S : Finset (Allocation m)) (R : Fin 3 → Finset (Row m))
    (hc : Closed S) (hp : ∀ A ∈ S, Partition A)
    (ht : ∀ A ∈ S, ∀ i : Fin 3, ∀ r ∈ R i, Test A i.castSucc (Add r))
    (u : Bundle m → ℝ) (hu : Monotone u) :
    ∃ A ∈ S, ∀ w : Profile m, (∀ i, Generated (R i) (w i)) → Works A w u := by
  obtain ⟨A, hAS, hAmax⟩ := Finset.exists_max_image S (fun B => u (B 3)) hc.1
  refine ⟨A, hAS, fun w hw => ⟨hp A hAS, ?_, ?_⟩⟩
  · intro i j g hg
    obtain ⟨c, hc0, hwc⟩ := hw i
    have hadd : ∀ B : Bundle m, Add (w i) B = ∑ r ∈ R i, c r * Add r B := by
      intro B
      unfold EFXMenus.Add
      simp_rw [hwc, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hadd, hadd]
    refine Finset.sum_le_sum (fun r hr => ?_)
    exact mul_le_mul_of_nonneg_left (ht A hAS i r hr j g hg) (hc0 r hr)
  · intro j g hg
    by_cases hj : j = 3
    · subst hj
      exact hu (Finset.erase_subset g (A 3))
    · have hjlt : j.val < 3 := by omega
      let i : Fin 3 := ⟨j.val, hjlt⟩
      have hjeq : j = i.castSucc := Fin.ext rfl
      rw [hjeq] at hg ⊢
      obtain ⟨B, hBS, hsub⟩ := hc.2 A hAS i g hg
      exact le_trans (hu hsub) (hAmax B hBS)
