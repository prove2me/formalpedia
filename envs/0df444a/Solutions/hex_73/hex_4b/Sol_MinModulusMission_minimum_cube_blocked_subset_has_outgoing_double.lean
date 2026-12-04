-- Prove2me | solution 1 for MinModulusMission.minimum_cube_blocked_subset_has_outgoing_double
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T23:18:25.080012+00:00
-- url     : https://prove2.me/submissions/76f78bed-97c8-474b-927d-061fb2801e74

import Mathlib

namespace DoublingEscape
open Finset
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

def ind (S : Finset ι) (i : ι) : ℕ := if i ∈ S then 1 else 0

theorem sum_ind (S : Finset ι) : ∑ i, ind S i = S.card := by
  simp [ind]

theorem sum_ind_smul (S : Finset ι) (b : ι → G) :
    ∑ i, ind S i • b i = ∑ i ∈ S, b i := by
  simp [ind]

end DoublingEscape

section

/-! Escape from a minimum-weight-rigid cube. A completely blocked nonempty
subset forces a doubled atom to be zero or an atom outside that subset.
This supplies singleton Hall inequalities for complementary pairs, not Hall
inequalities for arbitrary families. -/
set_option autoImplicit false
open Finset DoublingEscape
namespace MinimumCubeEscape
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
variable (z : ι → G)

theorem rigidity_of_full_sum
    (hfull : ∀ k : ι → ℕ, (∑ i, k i) ≤ Fintype.card ι →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (T : Finset ι) (k : ι → ℕ) (hk : (∑ i, k i) ≤ T.card)
    (hs : (∑ i, k i • z i) = ∑ i ∈ T, z i) : ∀ i, k i = ind T i := by
  let k' := fun i => k i + ind Tᶜ i
  have hc : T.card + Tᶜ.card = Fintype.card ι := by simp
  have hw : (∑ i, k' i) ≤ Fintype.card ι := by
    simp only [k', sum_add_distrib, sum_ind]
    omega
  have he : (∑ i, k' i • z i) = ∑ i, z i := by
    simp only [k', add_smul, sum_add_distrib, sum_ind_smul, hs]
    exact sum_add_sum_compl T z
  intro i
  have hh := hfull k' hw he i
  by_cases hi : i ∈ T <;> simp_all [k', ind]

variable (hr : ∀ (T : Finset ι) (k : ι → ℕ), (∑ i, k i) ≤ T.card →
  (∑ i, k i • z i) = ∑ i ∈ T, z i → ∀ i, k i = ind T i)
include hr

theorem cube_injective : Function.Injective (fun S : Finset ι => ∑ i ∈ S, z i) := by
  suffices aux : ∀ S T : Finset ι, S.card ≤ T.card →
      (∑ i ∈ S, z i) = (∑ i ∈ T, z i) → S = T by
    intro S T he
    rcases le_total S.card T.card with hl | hl
    · exact aux S T hl he
    · exact (aux T S hl he.symm).symm
  intro S T hl he
  have hh := hr T (ind S) (by simpa [sum_ind] using hl) (by
    simpa [sum_ind_smul] using he)
  ext i
  have hi := hh i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [ind]

theorem blocked_shape (S T : Finset ι) (i : ι) (hi : i ∈ S)
    (he : (∑ j ∈ S, z j) + z i = ∑ j ∈ T, z j) :
    i ∉ T ∧ T.card ≤ S.card := by
  have hn : i ∉ T := by
    intro hit
    have hs : (∑ j ∈ S, z j) = ∑ j ∈ T.erase i, z j :=
      add_right_cancel (he.trans (sum_erase_add T z hit).symm)
    have heq := cube_injective z hr hs
    have : i ∈ T.erase i := heq ▸ hi
    simp at this
  refine ⟨hn, ?_⟩
  by_contra hcard
  let k := fun j => ind S j + ind {i} j
  have hw : (∑ j, k j) ≤ T.card := by
    simp only [k, sum_add_distrib, sum_ind, card_singleton]
    omega
  have hs : (∑ j, k j • z j) = ∑ j ∈ T, z j := by
    simpa [k, add_smul, sum_add_distrib, sum_ind_smul] using he
  have hh := hr T k hw hs i
  simp [k, ind, hi, hn] at hh

theorem blocked_subset_has_outgoing_double (S : Finset ι) (hS : S.Nonempty)
    (hblock : ∀ i ∈ S, ∃ T : Finset ι, (∑ j ∈ S, z j) + z i = ∑ j ∈ T, z j) :
    ∃ i ∈ S, 2 • z i = 0 ∨ ∃ b ∉ S, 2 • z i = z b := by
  classical
  choose T hT using hblock
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image
    (fun i => if hi : i ∈ S then (T i hi).card else 0) hS
  let U := T i hi
  have he : (∑ j ∈ S, z j) + z i = ∑ j ∈ U, z j := hT i hi
  obtain ⟨hiU, hcard⟩ := blocked_shape z hr S U i hi he
  have hsub : S.erase i ⊆ U := by
    intro j hj
    obtain ⟨hji, hjS⟩ := mem_erase.mp hj
    by_contra hjU
    let V := T j hjS
    have hV : (∑ t ∈ S, z t) + z j = ∑ t ∈ V, z t := hT j hjS
    have hVU : V.card ≤ U.card := by simpa [hi, hjS, V, U] using hmax j hjS
    let k := fun t => ind V t + ind {i} t
    have hk : (∑ t, k t) ≤ (insert j U).card := by
      simp only [k, sum_add_distrib, sum_ind, card_singleton, card_insert_of_notMem hjU]
      omega
    have hs : (∑ t, k t • z t) = ∑ t ∈ insert j U, z t := by
      simp only [k, add_smul, sum_add_distrib, sum_ind_smul, sum_singleton, sum_insert hjU]
      rw [← he, ← hV]
      abel
    have hh := hr (insert j U) k hk hs i
    simp [k, ind, hiU, Ne.symm hji] at hh
  let R := U \ S.erase i
  have hRcard : R.card ≤ 1 := by
    have hh := card_sdiff_add_card_eq_card hsub
    rw [card_erase_of_mem hi] at hh
    dsimp only [R]
    omega
  have hRout : ∀ b ∈ R, b ∉ S := by
    intro b hb hbS
    obtain ⟨hbU, hbnot⟩ := mem_sdiff.mp hb
    apply hbnot
    exact mem_erase.mpr ⟨fun h => hiU (h ▸ hbU), hbS⟩
  have hdouble : 2 • z i = ∑ b ∈ R, z b := by
    have hu : (∑ b ∈ R, z b) + (∑ b ∈ S.erase i, z b) = ∑ b ∈ U, z b :=
      sum_sdiff hsub
    have hs := sum_erase_add S z hi
    apply add_left_cancel (a := ∑ b ∈ S.erase i, z b)
    calc
      _ = (∑ j ∈ S, z j) + z i := by rw [← hs, two_nsmul]; abel
      _ = (∑ b ∈ S.erase i, z b) + ∑ b ∈ R, z b := by rw [he, ← hu]; abel
  refine ⟨i, hi, ?_⟩
  obtain hR | ⟨b, hb⟩ := R.eq_empty_or_nonempty
  · left; simpa [hR] using hdouble
  · right
    have heq : R = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
      (by simpa using hRcard)).symm
    exact ⟨b, hRout b hb, by simpa [heq] using hdouble⟩

theorem all_top_subset_escape
    (htop : ∀ i, 2 • z i ≠ 0 ∧ ∀ b, 2 • z i ≠ z b)
    (S : Finset ι) (hS : S.Nonempty) :
    ∃ i ∈ S, ∀ T : Finset ι, (∑ j ∈ S, z j) + z i ≠ ∑ j ∈ T, z j := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨i, hi, he⟩ := blocked_subset_has_outgoing_double z hr S hS hn
  rcases he with hz | ⟨b, hb, he⟩
  · exact (htop i).1 hz
  · exact (htop i).2 b he

#print axioms blocked_subset_has_outgoing_double
#print axioms all_top_subset_escape
#print axioms rigidity_of_full_sum
end MinimumCubeEscape

end

open Finset
theorem solution (G : Type*) [AddCommGroup G] (K : ℕ) (z : Fin K → G)
    (hfull : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (S : Finset (Fin K)) (hS : S.Nonempty)
    (hblock : ∀ i ∈ S, ∃ T : Finset (Fin K),
      (∑ j ∈ S, z j) + z i = ∑ j ∈ T, z j) :
    ∃ i ∈ S, 2 • z i = 0 ∨ ∃ b ∉ S, 2 • z i = z b := by
  exact MinimumCubeEscape.blocked_subset_has_outgoing_double z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa only [Fintype.card_fin] using hfull))
    S hS hblock

#print axioms solution
