-- Prove2me | solution 1 for EthierKurtz.compact_containment_of_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:01:18.461259+00:00
-- url     : https://prove2.me/submissions/08dbbe63-391a-464a-930a-a231b4011581

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

lemma chain_bound {E : Type*} [NormedAddCommGroup E] (y : ℝ≥0 → E) (T : ℝ≥0) (δ : ℝ)
    (hy : ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ δ → ‖y s - y t‖ < 1)
    (m : ℕ) (hm : 0 < m) (hTm : (T : ℝ) / m ≤ δ) (t : ℝ≥0) (ht : t ≤ T) :
    ‖y t - y 0‖ ≤ m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set p : ℕ → ℝ≥0 := fun j => (j : ℝ≥0) * t / m with hp
  have hpj : ∀ j, (p j : ℝ) = j * t / m := fun j => by simp [hp]
  have hstep : ∀ j, j < m → ‖y (p (j + 1)) - y (p j)‖ < 1 := by
    intro j hj
    apply hy
    · rw [← NNReal.coe_le_coe, hpj]
      rw [div_le_iff₀ hmR]
      have : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj
      have ht' : (t : ℝ) ≤ T := ht
      nlinarith [t.2]
    · rw [← NNReal.coe_le_coe, hpj]
      rw [div_le_iff₀ hmR]
      have : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast hj.le
      have ht' : (t : ℝ) ≤ T := ht
      nlinarith [t.2]
    · rw [NNReal.dist_eq, hpj, hpj]
      push_cast
      rw [show ((j : ℝ) + 1) * t / m - j * t / m = t / m by ring]
      rw [abs_of_nonneg (by positivity)]
      calc (t : ℝ) / m ≤ T / m := by gcongr
        _ ≤ δ := hTm
  have hind : ∀ j, j ≤ m → ‖y (p j) - y 0‖ ≤ j := by
    intro j
    induction j with
    | zero => intro _; simp [hp]
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := hstep j hj
      calc ‖y (p (j + 1)) - y 0‖ = ‖(y (p (j + 1)) - y (p j)) + (y (p j) - y 0)‖ := by
            congr 1; abel
        _ ≤ ‖y (p (j + 1)) - y (p j)‖ + ‖y (p j) - y 0‖ := norm_add_le _ _
        _ ≤ 1 + j := by linarith
        _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  have hpm : p m = t := by
    rw [← NNReal.coe_inj, hpj]; field_simp
  have := hind m le_rfl
  rwa [hpm] at this

theorem solution {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (h0 : ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop, P n {w | R < ‖X n 0 w‖} ≤ ENNReal.ofReal η)
    (hmod : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖X n s w - X n t w‖} ≤ ENNReal.ofReal η)
    (T : ℝ≥0) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ n in atTop, P n {w | ∃ t : ℝ≥0, t ≤ T ∧ R < ‖X n t w‖} ≤ ENNReal.ofReal η := by
  obtain ⟨R0, hR0⟩ := h0 (η / 2) (by linarith)
  obtain ⟨δ, hδ, hδ'⟩ := hmod T 1 (η / 2) one_pos (by linarith)
  set m : ℕ := ⌈(T : ℝ) / δ⌉₊ + 1 with hm
  have hm0 : 0 < m := Nat.succ_pos _
  have hTm : (T : ℝ) / m ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast hm0)]
    have h1 : (T : ℝ) / δ ≤ ⌈(T : ℝ) / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(T : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ m := by rw [hm]; push_cast; linarith
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  refine ⟨R0 + m, ?_⟩
  filter_upwards [hR0, hδ'] with n h1 h2
  calc P n {w | ∃ t : ℝ≥0, t ≤ T ∧ R0 + m < ‖X n t w‖}
      ≤ P n ({w | R0 < ‖X n 0 w‖} ∪ {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          1 ≤ ‖X n s w - X n t w‖}) := by
        apply measure_mono
        rintro w ⟨t, ht, hR⟩
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hcon
        obtain ⟨hc1, hc2⟩ := hcon
        have hy : ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ δ → ‖X n s w - X n t w‖ < 1 :=
          fun s t hs ht hd => lt_of_not_ge (hc2 s t hs ht hd)
        have hb := chain_bound (fun u => X n u w) T δ hy m hm0 hTm t ht
        have : ‖X n t w‖ ≤ ‖X n t w - X n 0 w‖ + ‖X n 0 w‖ := by
          have := norm_add_le (X n t w - X n 0 w) (X n 0 w); simpa using this
        linarith
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
