-- Prove2me | solution 1 for SpeedScaling.AVR.exists_optimal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:13:27.905518+00:00
-- url     : https://prove2.me/submissions/3324fd6f-677f-484d-aa3e-f09c7b7b83ee
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_06.hex_07.Def_SpeedScaling_AVR_Model
import Theorems.hex_97.hex_9e.Thm_SpeedScaling_AVR_realize_allocation
import Theorems.hex_0e.hex_f0.Thm_SpeedScaling_AVR_allocation_lower_bound
import Theorems.hex_a3.hex_2a.Thm_SpeedScaling_AVR_exists_min_allocation
set_option autoImplicit false
open SpeedScaling.AVR

theorem solution {n : ℕ} (J : Instance n) :
    ∃ S : Schedule n, IsOptimal (fun x : ℝ => x ^ 2) J S := by
  classical
  set T : Finset ℝ := insert J.t0 (insert J.t1
    (Finset.univ.image J.a ∪ Finset.univ.image J.b)) with hT
  have hne : T.Nonempty := ⟨J.t0, by simp [hT]⟩
  have hc : 0 < T.card := Finset.card_pos.mpr hne
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := ⟨T.card - 1, by omega⟩
  let τ : Fin (m + 1) → ℝ := fun i => T.orderEmbOfFin hm i
  have hτ : StrictMono τ := (T.orderEmbOfFin hm).strictMono
  have hmem : ∀ i, τ i ∈ T := fun i => Finset.orderEmbOfFin_mem T hm i
  have hmemT : ∀ x ∈ T, ∃ i, τ i = x := by
    intro x hx
    have : x ∈ Set.range (T.orderEmbOfFin hm) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have hge : ∀ i, J.t0 ≤ τ i := by
    intro i
    have := hmem i
    simp only [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at this
    rcases this with h | h | ⟨j, h⟩ | ⟨j, h⟩
    · rw [h]
    · rw [h]; exact J.ht.le
    · rw [← h]; exact J.ha j
    · rw [← h]; exact le_trans (J.ha j) (J.hab j).le
  have hle : ∀ i, τ i ≤ J.t1 := by
    intro i
    have := hmem i
    simp only [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at this
    rcases this with h | h | ⟨j, h⟩ | ⟨j, h⟩
    · rw [h]; exact J.ht.le
    · rw [h]
    · rw [← h]; exact le_trans (J.hab j).le (J.hb j)
    · rw [← h]; exact J.hb j
  obtain ⟨i0, hi0⟩ := hmemT J.t0 (by simp [hT])
  obtain ⟨i1, hi1⟩ := hmemT J.t1 (by simp [hT])
  have h0 : τ 0 = J.t0 := by
    apply le_antisymm _ (hge 0)
    rw [← hi0]; exact hτ.monotone (Fin.zero_le _)
  have h1 : τ (Fin.last m) = J.t1 := by
    apply le_antisymm (hle _)
    rw [← hi1]; exact hτ.monotone (Fin.le_last _)
  have hrefa : ∀ j, ∃ i, τ i = J.a j := fun j => hmemT _ (by simp [hT])
  have hrefb : ∀ j, ∃ i, τ i = J.b j := fun j => hmemT _ (by simp [hT])
  obtain ⟨w, hw0, hwin, hsum, hmin⟩ :=
    SpeedScaling.AVR.exists_min_allocation J τ hτ h0 h1 hrefa hrefb
  obtain ⟨S, hS, hF, hE⟩ :=
    SpeedScaling.AVR.realize_allocation J τ hτ h0 h1 hrefa hrefb w hw0 hwin hsum
  refine ⟨S, hS, hF, ?_⟩
  intro S' hS' hF'
  obtain ⟨w', hw0', hwin', hsum', hle'⟩ :=
    SpeedScaling.AVR.allocation_lower_bound J τ hτ h0 h1 hrefa hrefb S' hS' hF'
  rw [hE]
  exact le_trans (hmin w' hw0' hwin' hsum') hle'
