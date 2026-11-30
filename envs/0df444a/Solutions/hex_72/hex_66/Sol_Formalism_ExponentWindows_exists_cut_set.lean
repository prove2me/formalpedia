-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_cut_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:25:35.050115+00:00
-- url     : https://prove2.me/submissions/d3eaf98d-eacd-49e2-903d-31724a75d065

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_1b.hex_ee.Thm_Formalism_ExponentWindows_greedy_seq_props
import Theorems.hex_49.hex_03.Thm_Formalism_ExponentWindows_pred_of_seq
import Theorems.hex_98.hex_dc.Thm_Formalism_ExponentWindows_exists_end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop} [DecidablePred thick]
namespace Formalism.ExponentWindows
theorem _root_.solution (hj : 1 ≤ j) (hn : j + 1 ≤ n)
    (H : ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k')) :
    ∃ S : Finset (ZMod n), S.Nonempty ∧
      (∀ c ∈ S, ∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (c + k)) ∧
      (∀ e, thick e → (∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (e + k)) → e ∈ S) ∧
      (∀ c ∈ S, ∃ d : ℕ, j ≤ d ∧ d ≤ 3 * j + 1 ∧ c - (d : ZMod n) ∈ S ∧
        ∀ k : ℕ, 1 ≤ k → k < d → c - (k : ZMod n) ∉ S) := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hex : ∃ t, thick t
  · obtain ⟨t, ht⟩ := hex
    obtain ⟨k0, -, hb1, hb2⟩ := exists_end H t ht
    set b := t + (k0 : ZMod n) with hb
    let A : ℕ → Prop := fun y => ∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (b + (y : ZMod n) + k)
    let F : ℕ → Prop := fun y => thick (b + (y : ZMod n)) ∧ A y
    have hcast : ∀ y : ℕ, ((y + n : ℕ) : ZMod n) = (y : ZMod n) := by intro y; simp
    have hAper : ∀ y, A (y + n) ↔ A y := by intro y; simp only [A, hcast]
    have hFper : ∀ y, F (y + n) ↔ F y := by intro y; simp only [F, A, hcast]
    have hF0 : F 0 := ⟨by simpa using hb1, fun k h1 h2 => by simpa using hb2 k h1 h2⟩
    have hFA : ∀ y, F y → A y := fun y h => h.2
    have hsp : ∀ y, F y → ∀ i, 1 ≤ i → i < j → ¬ F (y + i) := by
      intro y hy i h1 h2 hyi
      have := hyi.1
      push_cast at this
      exact hy.2 i h1 h2.le (by rwa [add_assoc])
    have hup : ∀ x, A x → (∀ i, 1 ≤ i → i < j → ¬ F (x + i)) →
        ¬ (A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)) →
        ∃ y, x < y ∧ y ≤ x + 3 * j + 1 ∧ F y := by
      intro x _ _ hC
      by_cases hA : A (x + j)
      · have : ¬ ∀ i, j < i → i < 2 * j → ¬ F (x + i) := fun h => hC ⟨hA, h⟩
        push Not at this
        obtain ⟨i, h1, h2, h3⟩ := this
        exact ⟨x + i, by omega, by omega, h3⟩
      · simp only [A, not_forall, not_not] at hA
        obtain ⟨k, hk1, hk2, hk⟩ := hA
        obtain ⟨k'', hk''1, hk''2, hk''3⟩ := exists_end H _ hk
        have e : b + ((x + j + k + k'' : ℕ) : ZMod n) =
            b + ((x + j : ℕ) : ZMod n) + k + k'' := by push_cast; ring
        refine ⟨x + j + k + k'', by omega, by omega, ?_, ?_⟩
        · rw [e]; exact hk''2
        · intro k' h1 h2; rw [e]; exact hk''3 k' h1 h2
    obtain ⟨hx0, hstep, hAx, hhit, M, hM⟩ :=
      greedy_seq_props (n := n) hj hnpos hFA hF0 hFper hAper hsp hup
    refine ⟨Finset.univ.filter (fun c => ∃ m, c = b + (greedySeq j A F m : ZMod n)),
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp [hx0]⟩⟩, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hc).2
      exact hAx m
    · intro e he hg
      have hval : b + ((e - b).val : ZMod n) = e := by rw [ZMod.natCast_zmod_val]; ring
      obtain ⟨m, hm⟩ := hhit (e - b).val ⟨by rw [hval]; exact he, by
        intro k h1 h2; rw [hval]; exact hg k h1 h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, by rw [hm, hval]⟩
    · intro c hc
      exact pred_of_seq hj b _ hx0 hstep M hM _ (fun c => by simp) c hc
  · push Not at hex
    let A : ℕ → Prop := fun _ => True
    let F : ℕ → Prop := fun y => n ∣ y
    have hFA : ∀ y, F y → A y := fun _ _ => trivial
    have hF0 : F 0 := dvd_zero n
    have hFper : ∀ y, F (y + n) ↔ F y := fun y => Nat.dvd_add_self_right
    have hAper : ∀ y, A (y + n) ↔ A y := fun _ => Iff.rfl
    have hsp : ∀ y, F y → ∀ i, 1 ≤ i → i < j → ¬ F (y + i) := by
      intro y hy i h1 h2 hyi
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hy).mp hyi)
      omega
    have hup : ∀ x, A x → (∀ i, 1 ≤ i → i < j → ¬ F (x + i)) →
        ¬ (A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)) →
        ∃ y, x < y ∧ y ≤ x + 3 * j + 1 ∧ F y := by
      intro x _ _ hC
      have : ¬ ∀ i, j < i → i < 2 * j → ¬ F (x + i) := fun h => hC ⟨trivial, h⟩
      push Not at this
      obtain ⟨i, h1, h2, h3⟩ := this
      exact ⟨x + i, by omega, by omega, h3⟩
    obtain ⟨hx0, hstep, -, -, M, hM⟩ :=
      greedy_seq_props (n := n) hj hnpos hFA hF0 hFper hAper hsp hup
    refine ⟨Finset.univ.filter (fun c => ∃ m, c = (0 : ZMod n) + (greedySeq j A F m : ZMod n)),
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp [hx0]⟩⟩, ?_, ?_, ?_⟩
    · intro c _ k _ _; exact hex _
    · intro e he; exact absurd he (hex e)
    · intro c hc
      exact pred_of_seq hj 0 _ hx0 hstep M hM _ (fun c => by simp) c hc
end Formalism.ExponentWindows
