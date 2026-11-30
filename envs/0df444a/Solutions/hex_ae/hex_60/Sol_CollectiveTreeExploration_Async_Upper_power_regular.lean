-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Upper.power_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:59.066659+00:00
-- url     : https://prove2.me/submissions/7985d4ed-a40a-4185-9b61-87cf289f10c6

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

open CollectiveTreeExploration.Async

namespace REGAux
open Classical

lemma phase_succ (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (j : ℕ) (b : ℝ) (y : ℕ → ℕ)
    (h : T.elongPhase k l x (j + 1) = some (b, y)) :
    ∃ a xa, T.elongPhase k l x j = some (a, xa) ∧ a ≤ b := by
  simp only [WTree.elongPhase] at h
  rcases hj : T.elongPhase k l x j with _ | ⟨a, xa⟩
  · rw [hj] at h; simp at h
  · rw [hj] at h
    simp only at h
    split_ifs at h with hex
    · refine ⟨a, xa, rfl, ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      obtain ⟨u, hu⟩ := hex
      exact le_csInf ⟨u, hu⟩ (fun v hv => le_of_lt hv.1)

lemma phase_mono (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (j d : ℕ) (b : ℝ) (y : ℕ → ℕ)
    (h : T.elongPhase k l x (j + d) = some (b, y)) :
    ∃ a xa, T.elongPhase k l x j = some (a, xa) ∧ a ≤ b := by
  induction d generalizing b y with
  | zero => exact ⟨b, y, h, le_rfl⟩
  | succ d ih =>
    obtain ⟨c, yc, hc, hcb⟩ := phase_succ T k l x (j + d) b y (by simpa [Nat.add_assoc] using h)
    obtain ⟨a, xa, ha, hac⟩ := ih c yc hc
    exact ⟨a, xa, ha, hac.trans hcb⟩

lemma inForce_unique (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (s : ℝ) (j j' : ℕ)
    (h1 : T.PhaseInForce k l x s j) (h2 : T.PhaseInForce k l x s j') : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨sj, xj, hj, -, hnext⟩ := h1
    obtain ⟨sj', xj', hj', hle', -⟩ := h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨a, xa, ha, hab⟩ := phase_mono T k l x (j + 1) d sj' xj' (by simpa [Nat.add_assoc, Nat.add_comm d 1] using hj')
    have := hnext a xa ha
    linarith
  · obtain ⟨sj, xj, hj, hle, -⟩ := h1
    obtain ⟨sj', xj', hj', -, hnext⟩ := h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨a, xa, ha, hab⟩ := phase_mono T k l x (j' + 1) d sj xj (by simpa [Nat.add_assoc, Nat.add_comm d 1] using hj)
    have := hnext a xa ha
    linarith

lemma traj_eq (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (s : ℝ) (j : ℕ) (sj : ℝ) (xj : ℕ → ℕ)
    (hj : T.elongPhase k l x j = some (sj, xj)) (hf : T.PhaseInForce k l x s j) :
    T.elongTrajectory k l x s = xj := by
  unfold WTree.elongTrajectory
  have hex : ∃ j, T.PhaseInForce k l x s j := ⟨j, hf⟩
  rw [dif_pos hex]
  have : Nat.find hex = j := inForce_unique T k l x s _ _ (Nat.find_spec hex) hf
  rw [this, hj]

/-- Right persistence: if phase `j` is in force at `s₀`, it is in force at every `s ≥ s₀`
before the next phase starts. -/
lemma inForce_right (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (s₀ s : ℝ) (j : ℕ)
    (hf : T.PhaseInForce k l x s₀ j) (hs : s₀ ≤ s)
    (hnext : ∀ s' x', T.elongPhase k l x (j + 1) = some (s', x') → s < s') :
    T.PhaseInForce k l x s j := by
  obtain ⟨sj, xj, hj, hle, -⟩ := hf
  exact ⟨sj, xj, hj, hle.trans hs, hnext⟩

theorem main (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (s₁ : ℝ) (hs₁ : 0 ≤ s₁)
    (hb : T.elongTrajectory k l x s₁ l < 2) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ T.elongTrajectory k l x s₀ l < 2 ∧
      ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ T.elongTrajectory k l x s l := by
  set B : Set ℝ := {s | 0 ≤ s ∧ s ≤ s₁ ∧ T.elongTrajectory k l x s l < 2} with hB
  have hne : B.Nonempty := ⟨s₁, hs₁, le_rfl, hb⟩
  have hbdd : BddBelow B := ⟨0, fun s hs => hs.1⟩
  set s₀ := sInf B with hs₀
  have h0 : 0 ≤ s₀ := le_csInf hne (fun s hs => hs.1)
  have h1 : s₀ ≤ s₁ := csInf_le hbdd ⟨hs₁, le_rfl, hb⟩
  have hbelow : ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ T.elongTrajectory k l x s l := by
    intro s hs hss
    by_contra hc
    push_neg at hc
    have : s₀ ≤ s := csInf_le hbdd ⟨hs, (hss.le.trans h1), hc⟩
    linarith
  refine ⟨s₀, h0, h1, ?_, hbelow⟩
  by_contra hc
  push_neg at hc
  -- a phase is in force at s₀ (otherwise the trajectory is 0)
  have hex : ∃ j, T.PhaseInForce k l x s₀ j := by
    by_contra hn
    unfold WTree.elongTrajectory at hc
    rw [dif_neg hn] at hc
    simp at hc
  obtain ⟨j, hf⟩ := hex
  obtain ⟨sj, xj, hj, hle, hnext⟩ := hf
  have hf : T.PhaseInForce k l x s₀ j := ⟨sj, xj, hj, hle, hnext⟩
  have hv0 : T.elongTrajectory k l x s₀ = xj := traj_eq T k l x s₀ j sj xj hj hf
  -- upper end U of the phase interval
  have key : ∀ s, s₀ ≤ s → (∀ s' x', T.elongPhase k l x (j + 1) = some (s', x') → s < s') →
      T.elongTrajectory k l x s = xj :=
    fun s hs hn => traj_eq T k l x s j sj xj hj (inForce_right T k l x s₀ s j hf hs hn)
  rcases hn1 : T.elongPhase k l x (j + 1) with _ | ⟨U, xU⟩
  · -- last phase: every b ∈ B is ≥ s₀, hence in this phase
    obtain ⟨b, hbB⟩ := hne
    have hb0 : s₀ ≤ b := csInf_le hbdd hbB
    have := key b hb0 (by intro s' x' h; rw [hn1] at h; simp at h)
    have h3 := hbB.2.2
    rw [this] at h3
    rw [hv0] at hc
    omega
  · have hU : s₀ < U := hnext U xU hn1
    obtain ⟨b, hbB, hbU⟩ := exists_lt_of_csInf_lt hne hU
    have hb0 : s₀ ≤ b := csInf_le hbdd hbB
    have := key b hb0 (by
      intro s' x' h; rw [hn1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hbU)
    have h3 := hbB.2.2
    rw [this] at h3
    rw [hv0] at hc
    omega

end REGAux

theorem solution (k : ℕ) : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
    ∀ s₁ : ℝ, 0 ≤ s₁ → (powerStrategy k).elongPlan past st l s₁ l < 2 →
      ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ (powerStrategy k).elongPlan past st l s₀ l < 2 ∧
        ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ (powerStrategy k).elongPlan past st l s l := by
  intro past st l _ s₁ hs₁ hb
  exact REGAux.main st.tree k l st.x s₁ hs₁ hb
