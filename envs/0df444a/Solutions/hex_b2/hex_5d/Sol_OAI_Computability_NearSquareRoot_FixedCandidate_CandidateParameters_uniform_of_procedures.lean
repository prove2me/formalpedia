-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T17:21:02.641944+00:00
-- url     : https://prove2.me/submissions/e04cd179-5fe0-42bd-83b8-815731f3a09e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_08.hex_ea.Def_OAI_HighLevelBridge
import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_63.hex_05.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_uniform_of_profiles

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters
open Filter
open scoped Topology

set_option maxHeartbeats 0

private theorem reservesAnd {j : ℕ} {P Q : Guess → Prop}
    (hP : EventuallyReserves j P) (hQ : EventuallyReserves j Q) :
    EventuallyReserves j (fun p => P p ∧ Q p) := by
  dsimp [EventuallyReserves] at hP hQ ⊢
  filter_upwards [hP, hQ] with a hPa hQa
  filter_upwards [hPa, hQa] with b hPb hQb
  filter_upwards [hPb, hQb] with D hPD hQD
  exact ⟨hPD, hQD⟩

private theorem reservesMono {j : ℕ} {P Q : Guess → Prop}
    (hP : EventuallyReserves j P) (h : ∀ p, P p → Q p) :
    EventuallyReserves j Q := by
  dsimp [EventuallyReserves] at hP ⊢
  filter_upwards [hP] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with D hD
  exact h (j, a, b, D) hD

private theorem allReserves {L : Type} {j : ℕ} (l : List L) (P : L → Guess → Prop)
    (h : ∀ k ∈ l, EventuallyReserves j (P k)) :
    EventuallyReserves j (fun p => ∀ k ∈ l, P k p) := by
  induction l with
  | nil => simp [EventuallyReserves]
  | cons k tail ih =>
      have hk : EventuallyReserves j (P k) := h k (by simp)
      have htail : EventuallyReserves j (fun p => ∀ b ∈ tail, P b p) :=
        ih (fun b hb => h b (by simp [hb]))
      exact reservesMono (reservesAnd hk htail) (fun p hp b hb => by
        simp at hb
        rcases hb with rfl | hb
        · exact hp.1
        · exact hp.2 b hb)

private theorem midExponent_lt_target (j : ℕ) :
    TransportKind.midExponent j < TransportKind.targetExponent j := by
  unfold TransportKind.midExponent TransportKind.targetExponent
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hden : 0 < 2 * ((j : ℝ) + 2) := by positivity
  have hfrac : (1 : ℝ) / (2 * ((j : ℝ) + 2)) < 1 / ((j : ℝ) + 2) := by
    rw [div_lt_div_iff₀ hden hj]
    nlinarith
  linarith

theorem solution
    (degree : ℕ)
    (procedures : ∀ kind : TransportKind, Nonempty (Procedure degree kind)) :
    UniformMultiplicationSpec := by
  classical
  let f k := (procedures k).some
  apply uniform_of_profiles degree (fun k => (f k).arena) (fun k => (f k).clock)
    (fun k => (f k).run)
  intro j
  let P (k : TransportKind) (p : Guess) :=
    LinearArena ((f k).arena p) ∧ GoodClock k j ((f k).clock p)
  obtain ⟨p, _, hs⟩ :=
    (allReserves TransportKind.all P (fun k _ => (f k).good j)).choose
  have hk (k : TransportKind) := hs k (TransportKind.mem_all k)
  refine ⟨p, TransportKind.midExponent j, ?_, ?_, ?_, ?_⟩
  · unfold TransportKind.midExponent
    positivity
  · exact midExponent_lt_target j
  · intro k
    exact (hk k).1
  · intro k
    exact (hk k).2
