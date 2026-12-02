-- Prove2me | solution 1 for MindUploadTheory.theoretical_program
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:25:37.076155+00:00
-- url     : https://prove2.me/submissions/fbc61f5a-a15e-4265-a7ce-537dfe5f7e99

import Theorems.hex_10.hex_6e.Thm_MindUploadTheory_finite_test_certifies_emulation
import Theorems.hex_2c.hex_cc.Thm_EmulationFiniteTests_bounded_distinguishing_word
import Theorems.hex_31.hex_3c.Thm_EmulationFiniteTests_agreement_after_plateau
import Theorems.hex_4e.hex_e5.Thm_MindUploadTheory_parity_observations_identify_iff
import Theorems.hex_bb.hex_35.Thm_MindUploadTheory_upload_needs_distinguishable_states
import Theorems.hex_ab.hex_c9.Thm_MindUploadTheory_preserved_record_suffices_iff
import Theorems.hex_ab.hex_e9.Thm_MindUploadTheory_network_one_step_deviation
import Theorems.hex_16.hex_a7.Thm_EmulationFeedback_finite_horizon_bound
import Theorems.hex_06.hex_e3.Thm_MindUploadTheory_linear_learning_rule_identifiable_iff
import Theorems.hex_cc.hex_b0.Thm_EmulationAssociativeRecall_robust_local_field_iff
import Theorems.hex_2f.hex_fe.Thm_EmulationAssociativeRecall_recall_after_covering_schedule
import Theorems.hex_ec.hex_46.Thm_EmulationFeedback_invariant_budget_iff
import Theorems.hex_80.hex_f3.Thm_EmulationTaskReadout_mixed_error_overlap
import Theorems.hex_0d.hex_da.Thm_EmulationTaskReadout_mixed_errors_task_decoder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic

open scoped BigOperators

theorem solution :
  (∀ {I O : Type} (n m : Nat) (step₁ : Fin n → I → Fin n) (out₁ : Fin n → O) (step₂ : Fin m → I → Fin m) (out₂ : Fin m → O) (p : Fin n) (q : Fin m) (h : ∀ w : List I, w.length ≤ n + m - 2 → out₁ (w.foldl step₁ p) = out₂ (w.foldl step₂ q)), ∀ w : List I, out₁ (w.foldl step₁ p) = out₂ (w.foldl step₂ q)) ∧
  (∀ {I O : Type} (n : Nat) (step : Fin n → I → Fin n) (out : Fin n → O) (p q : Fin n), (∃ w : List I, out (w.foldl step p) ≠ out (w.foldl step q)) ↔ (∃ w : List I, w.length ≤ n - 2 ∧ out (w.foldl step p) ≠ out (w.foldl step q))) ∧
  (∀ {S I O : Type} (step : S → I → S) (out : S → O) (k : Nat) (h : ∀ p q : S, (∀ w : List I, w.length ≤ k → out (w.foldl step p) = out (w.foldl step q)) → ∀ w : List I, w.length ≤ k + 1 → out (w.foldl step p) = out (w.foldl step q)), ∀ p q : S, (∀ w : List I, w.length ≤ k → out (w.foldl step p) = out (w.foldl step q)) → ∀ w : List I, out (w.foldl step p) = out (w.foldl step q)) ∧
  (∀ (k r : Nat) (m : Fin r → Fin k → ZMod 2), Function.Injective (fun s : Fin k → ZMod 2 => fun j : Fin r => ∑ i, m j i * s i) ↔ Submodule.span (ZMod 2) (Set.range m) = ⊤) ∧
  (∀ {S S' I O : Type} [Fintype S'] (step : S → I → S) (out : S → O) (s₀ : S) (step' : S' → I → S') (out' : S' → O) (s₀' : S') (hemul : ∀ w : List I, out' (w.foldl step' s₀') = out (w.foldl step s₀)) (D : Finset (List I)) (hdist : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∃ w : List I, out ((u ++ w).foldl step s₀) ≠ out ((v ++ w).foldl step s₀)), D.card ≤ Fintype.card S') ∧
  (∀ {S P I O : Type} [Nonempty O] (step : S → I → S) (out : S → O) (preserve : S → P), (∃ restore : P → List I → O, ∀ (s : S) (w : List I), restore (preserve s) w = out (w.foldl step s)) ↔ (∀ s t : S, preserve s = preserve t → ∀ w : List I, out (w.foldl step s) = out (w.foldl step t))) ∧
  (∀ (n : Nat) (σ : ℝ → ℝ) (hσ : ∀ a c : ℝ, |σ a - σ c| ≤ |a - c|) (W W' : Fin n → Fin n → ℝ) (bias x x' : Fin n → ℝ) (ε B d L : ℝ) (hW : ∀ i j, |W' i j - W i j| ≤ ε) (hx : ∀ j, |x j| ≤ B) (hd : ∀ j, |x' j - x j| ≤ d) (hL : ∀ i, ∑ j, |W' i j| ≤ L) (i : Fin n), |σ (∑ j, W' i j * x' j + bias i) - σ (∑ j, W i j * x j + bias i)| ≤ L * d + (n : ℝ) * ε * B) ∧
  (∀ (a b c δ η : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (x u : Nat → ℝ) (hx : ∀ t, 0 ≤ x t) (hu : ∀ t, 0 ≤ u t) (hinput : ∀ t, u t ≤ c * x t + η) (hstep : ∀ t, x (t+1) ≤ a * x t + b * u t + δ), ∀ t : Nat, x t ≤ (a + b * c)^t * x 0 + (δ + b * η) * ∑ k ∈ Finset.range t, (a + b * c)^k) ∧
  (∀ (N p : Nat) (Φ : Fin N → Fin p → ℝ), Function.Injective (fun θ : Fin p → ℝ => fun t : Fin N => ∑ k, Φ t k * θ k) ↔ LinearIndependent ℝ (fun k : Fin p => fun t : Fin N => Φ t k)) ∧
  (∀ (n r : Nat) (bias : ℝ) (weight error : Fin n → ℝ) (herr : ∀ j, 0 ≤ error j), (∀ (bad : Finset (Fin n)) (actual : Fin n → ℝ), bad.card ≤ r → (∀ j, |actual j - weight j| ≤ error j) → 0 < bias + ∑ j, if j ∈ bad then -(actual j) else actual j) ↔ (∀ bad : Finset (Fin n), bad.card ≤ r → 2 * (∑ j ∈ bad, weight j) + (∑ j, error j) < bias + ∑ j, weight j)) ∧
  (∀ (n r : Nat) (bias : Fin n → ℝ) (weight error actual : Fin n → Fin n → ℝ) (hactual : ∀ i j, |actual i j - weight i j| ≤ error i j) (hmargin : ∀ (i : Fin n) (bad : Finset (Fin n)), bad.card ≤ r → 2 * (∑ j ∈ bad, weight i j) + (∑ j, error i j) < bias i + ∑ j, weight i j) (start : Finset (Fin n)) (hstart : start.card ≤ r) (schedule : List (Fin n)) (hcover : ∀ i : Fin n, i ∈ schedule), schedule.foldl (fun (bad : Finset (Fin n)) (i : Fin n) => if 0 < bias i + (∑ j, if j ∈ bad then -(actual i j) else actual i j) then bad.erase i else insert i bad) start = ∅) ∧
  (∀ (a b c δ η R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hR : 0 ≤ R), (∀ x u : Nat → ℝ, (∀ t, 0 ≤ x t) → (∀ t, 0 ≤ u t) → x 0 ≤ R → (∀ t, u t ≤ c * x t + η) → (∀ t, x (t+1) ≤ a * x t + b * u t + δ) → ∀ t, x t ≤ R) ↔ (a + b * c) * R + (δ + b * η) ≤ R) ∧
  (∀ (n e s : Nat) (u v : Fin n → Bool), (∃ (mask : Finset (Fin n)) (y : Fin n → Bool), mask.card ≤ s ∧ ((Finset.univ \ mask).filter (fun i => u i ≠ y i)).card ≤ e ∧ ((Finset.univ \ mask).filter (fun i => v i ≠ y i)).card ≤ e) ↔ hammingDist u v ≤ 2 * e + s) ∧
  (∀ {X L : Type} (n e s : Nat) (record : X → Fin n → Bool) (label : X → L), (∃ decode : Finset (Fin n) → (Fin n → Bool) → Option L, ∀ (x : X) (mask : Finset (Fin n)) (y : Fin n → Bool), mask.card ≤ s → ((Finset.univ \ mask).filter (fun i => record x i ≠ y i)).card ≤ e → decode mask y = some (label x)) ↔ (∀ x z : X, label x ≠ label z → 2 * e + s < hammingDist (record x) (record z))) :=
  ⟨@MindUploadTheory.finite_test_certifies_emulation, @EmulationFiniteTests.bounded_distinguishing_word, @EmulationFiniteTests.agreement_after_plateau, @MindUploadTheory.parity_observations_identify_iff, @MindUploadTheory.upload_needs_distinguishable_states, @MindUploadTheory.preserved_record_suffices_iff, @MindUploadTheory.network_one_step_deviation, @EmulationFeedback.finite_horizon_bound, @MindUploadTheory.linear_learning_rule_identifiable_iff, @EmulationAssociativeRecall.robust_local_field_iff, @EmulationAssociativeRecall.recall_after_covering_schedule, @EmulationFeedback.invariant_budget_iff, @EmulationTaskReadout.mixed_error_overlap, @EmulationTaskReadout.mixed_errors_task_decoder⟩
