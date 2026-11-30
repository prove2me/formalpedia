-- Prove2me | solution 1 for Nikodym.Scaffold.exists_trace_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:56.253691+00:00
-- url     : https://prove2.me/submissions/efd4b4bb-cbc7-4270-ba77-b7407b8dc616

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_ce.hex_0e.Thm_Nikodym_Scaffold_floor_trace_mem_Icc
import Theorems.hex_67.hex_3a.Thm_Nikodym_Scaffold_le_card_boxFinset
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
attribute [local simp] Nikodym.Scaffold.mem_boxFinset



set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (s : ℤ) (A : Finset R), A ⊆ h.boxFinset T ∧ (∀ a ∈ A, trace σ a = s) ∧
      (T / (Fintype.card ι * K₀)) ^ Fintype.card ι / ((2 * Fintype.card ι + 1) * T) ≤
        (A.card : ℝ) := by
  classical
  set n := Fintype.card ι with hn
  set N : ℤ := ⌊(n : ℝ) * T⌋ with hN
  set t : Finset ℤ := Finset.Icc (-N) N with ht
  set s : Finset R := h.boxFinset T with hs
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  -- the size of the target set
  have ht_card : (t.card : ℝ) = 2 * (N : ℝ) + 1 := by
    have := Int.card_Icc_of_le (a := -N) (b := N) (by omega)
    have h' : ((t.card : ℤ) : ℝ) = ((N + 1 - -N : ℤ) : ℝ) := by rw [ht, this]
    push_cast at h'
    linarith
  have ht_pos : (0 : ℝ) < t.card := by rw [ht_card]; positivity
  have ht_le : (t.card : ℝ) ≤ (2 * n + 1) * T := by
    rw [ht_card]
    have := Int.floor_le ((n : ℝ) * T)
    rw [← hN] at this
    nlinarith
  have ht_ne : t.Nonempty := ⟨0, by rw [ht, Finset.mem_Icc]; omega⟩
  -- the floor of the trace maps the box into `t`
  have hmaps : ∀ a ∈ s, ⌊trace σ a⌋ ∈ t := fun a ha ↦
    h.floor_trace_mem_Icc ((h.mem_boxFinset).mp ha)
  -- pigeonhole
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (s.card : ℝ) / t.card) hmaps ht_ne
    (by rw [nsmul_eq_mul, mul_div_cancel₀ _ ht_pos.ne'])
  refine ⟨y, s.filter (fun a ↦ ⌊trace σ a⌋ = y), Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨z, hz⟩ := h.trace_int a
    have hz' : trace σ a = z := hz
    rw [hz', Int.floor_intCast] at ha
    rw [hz', ha.2]
  · refine le_trans ?_ hy
    have hbox := h.le_card_boxFinset hK₀ hT0
    rw [← hn, ← hs] at hbox
    exact div_le_div₀ (Nat.cast_nonneg _) hbox (by positivity) ht_le
end Nikodym.Scaffold
