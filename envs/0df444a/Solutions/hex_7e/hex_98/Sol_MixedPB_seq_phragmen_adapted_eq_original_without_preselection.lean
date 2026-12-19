-- Prove2me | solution 1 for MixedPB.seq_phragmen_adapted_eq_original_without_preselection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:20:58.98416+00:00
-- url     : https://prove2.me/submissions/48150680-5fc5-4a16-aa9d-c201fd36c6ba

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
set_option autoImplicit false
open MixedPB

namespace PhragOrigEqAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma orig_le (I : Instance n P) (ℓ : Fin n → ℝ) (q : P) (s : ℝ) :
    phragmenEarnedOrig I ℓ q s ≤ phragmenEarned I ℓ q s :=
  Finset.sum_le_sum fun _ _ => le_max_right _ _

lemma orig_eq (I : Instance n P) (ℓ : Fin n → ℝ) (q : P) (s : ℝ) (h : ∀ i, ℓ i ≤ s) :
    phragmenEarnedOrig I ℓ q s = phragmenEarned I ℓ q s :=
  Finset.sum_congr rfl fun i _ => (max_eq_right (by linarith [h i])).symm

lemma upd_eq (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) (h : ∀ i, ℓ i ≤ t) :
    phragmenUpdate I ℓ p t = phragmenUpdateOrig I ℓ p t := by
  funext i; unfold phragmenUpdate phragmenUpdateOrig
  split_ifs
  · exact max_eq_right (h i)
  · rfl

lemma upd_le (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) (h : ∀ i, ℓ i ≤ t) :
    ∀ i, phragmenUpdate I ℓ p t i ≤ t := by
  intro i; unfold phragmenUpdate; split_ifs
  · exact max_le (h i) le_rfl
  · exact h i

lemma upd_ge (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    ∀ i, ℓ i ≤ phragmenUpdate I ℓ p t i := by
  intro i; unfold phragmenUpdate; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma earned_anti (I : Instance n P) (ℓ ℓ' : Fin n → ℝ) (h : ∀ i, ℓ i ≤ ℓ' i) (q : P) (s : ℝ) :
    phragmenEarned I ℓ' q s ≤ phragmenEarned I ℓ q s :=
  Finset.sum_le_sum fun i _ => max_le_max le_rfl (by linarith [h i])

lemma aff_mono (I : Instance n P) (B : ℝ) (S : Finset P) (p q : P)
    (hp : p ∉ S) (h : AffordableAt I B (insert p S) q) : AffordableAt I B S q := by
  obtain ⟨hq, hfit⟩ := h
  refine ⟨fun h' => hq (Finset.mem_insert_of_mem h'), ?_⟩
  unfold costSet at hfit ⊢
  rw [Finset.sum_insert hp] at hfit
  linarith [I.cost_pos p]

/-- Invariant: all loads are at most `τ` (the last purchase time), and no affordable project
was fully earned strictly before `τ`. -/
def Inv (I : Instance n P) (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (τ : ℝ) : Prop :=
  (∀ i, ℓ i ≤ τ) ∧ ∀ q, AffordableAt I B S q → ∀ s < τ, phragmenEarned I ℓ q s < I.cost q

lemma inv_step (I : Instance n P) (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (τ : ℝ) (p : P) (t : ℝ)
    (hinv : Inv I B ℓ S τ) (hpS : p ∉ S) (hτt : τ ≤ t)
    (hmin : ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I ℓ q s < I.cost q) :
    Inv I B (phragmenUpdate I ℓ p t) (insert p S) t := by
  refine ⟨upd_le I ℓ p t fun i => le_trans (hinv.1 i) hτt, ?_⟩
  intro q hq s hs
  exact lt_of_le_of_lt (earned_anti I ℓ _ (upd_ge I ℓ p t) q s) (hmin q (aff_mono I B S p q hpS hq) s hs)

lemma to_orig (I : Instance n P) (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) : ∀ τ, Inv I B ℓ S τ → SeqPhragmenOrigRun I B ℓ S ℓf T := by
  induction h with
  | stop ℓ S hstop => intro _ _; exact SeqPhragmenOrigRun.stop ℓ S hstop
  | step ℓ S ℓf T p t haff ht hmin hrest ih =>
    intro τ hinv
    have hτt : τ ≤ t := by
      by_contra hlt; push_neg at hlt
      have := hinv.2 p haff t hlt; linarith
    have hle : ∀ i, ℓ i ≤ t := fun i => le_trans (hinv.1 i) hτt
    have hrest' := ih t (inv_step I B ℓ S τ p t hinv haff.1 hτt hmin)
    rw [upd_eq I ℓ p t hle] at hrest'
    refine SeqPhragmenOrigRun.step ℓ S ℓf T p t haff ?_ ?_ hrest'
    · rw [orig_eq I ℓ p t hle]; exact ht
    · intro q hq s hs
      exact lt_of_le_of_lt (orig_le I ℓ q s) (hmin q hq s hs)

lemma of_orig (I : Instance n P) (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenOrigRun I B ℓ S ℓf T) : ∀ τ, Inv I B ℓ S τ → SeqPhragmenRun I B ℓ S ℓf T := by
  induction h with
  | stop ℓ S hstop => intro _ _; exact SeqPhragmenRun.stop ℓ S hstop
  | step ℓ S ℓf T p t haff ht hmin hrest ih =>
    intro τ hinv
    have hτt : τ ≤ t := by
      by_contra hlt; push_neg at hlt
      have := hinv.2 p haff t hlt
      have := orig_le I ℓ p t
      linarith
    have hle : ∀ i, ℓ i ≤ t := fun i => le_trans (hinv.1 i) hτt
    have hmin' : ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I ℓ q s < I.cost q := by
      intro q hq s hs
      by_cases hsτ : s < τ
      · exact hinv.2 q hq s hsτ
      · push_neg at hsτ
        rw [← orig_eq I ℓ q s fun i => le_trans (hinv.1 i) hsτ]
        exact hmin q hq s hs
    have hrest' : SeqPhragmenRun I B (phragmenUpdate I ℓ p t) (insert p S) ℓf T := by
      rw [upd_eq I ℓ p t hle]
      apply ih t
      rw [← upd_eq I ℓ p t hle]
      exact inv_step I B ℓ S τ p t hinv haff.1 hτt hmin'
    refine SeqPhragmenRun.step ℓ S ℓf T p t haff ?_ hmin' hrest'
    rw [← orig_eq I ℓ p t hle]; exact ht

end PhragOrigEqAux

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (ℓf : Fin n → ℝ) (T : Finset P) :
    SeqPhragmenRun I B (fun _ => 0) ∅ ℓf T ↔ SeqPhragmenOrigRun I B (fun _ => 0) ∅ ℓf T := by
  have hinv : PhragOrigEqAux.Inv I B (fun _ => 0) ∅ 0 := by
    refine ⟨fun _ => le_rfl, ?_⟩
    intro q _ s hs
    unfold phragmenEarned
    have : ∑ i ∈ supporters I q, max 0 (s - (fun _ : Fin n => (0 : ℝ)) i) = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_left (by simp; linarith)
    rw [this]; exact I.cost_pos q
  exact ⟨fun h => PhragOrigEqAux.to_orig I B _ _ ℓf T h 0 hinv,
    fun h => PhragOrigEqAux.of_orig I B _ _ ℓf T h 0 hinv⟩
