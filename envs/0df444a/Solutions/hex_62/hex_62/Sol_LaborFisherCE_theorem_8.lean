-- Prove2me | solution 1 for LaborFisherCE.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T09:19:05.909224+00:00
-- url     : https://prove2.me/submissions/3e780f64-9e76-459e-b940-ce16a7df9dcb

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

open LaborFisherCE Finset in
theorem solution {n m k : ℕ} (M : Market n m k) (hM : M.Standing)
    (hB : ∀ i i', M.B i = M.B i') (hE : ∀ j j', M.E j = M.E j') :
    (∀ p x y, M.IsCE p x y →
        (∀ i i', M.u i (x i') ≤ M.u i (x i)) ∧ ∀ j j', M.d j (y j) ≤ M.d j (y j')) ∧
    ((∀ i, ConcaveOn ℝ (orthant k) (M.u i)) → (∀ j, ConvexOn ℝ (orthant k) (M.d j)) →
      (∀ i, M.u i 0 = 0) → (∀ j, M.d j 0 = 0) →
      ∀ p x y, M.IsCE p x y →
        (∀ i, (1 / (n : ℝ)) * M.u i (∑ j, y j) ≤ M.u i (x i)) ∧
          ∀ j, M.d j (y j) ≤ (1 / (m : ℝ)) * M.d j (∑ i, x i)) := by
  obtain ⟨hn, hm, -, hBpos, hEpos, -⟩ := hM
  have unf : ∀ p x y, M.IsCE p x y → (∀ ℓ, 0 ≤ p ℓ) ∧
      (∀ i, x i ∈ demandSet (M.u i) p (M.B i)) ∧ (∀ j, y j ∈ supplySet (M.d j) p (M.E j)) ∧
      ∀ ℓ, ∑ i, x i ℓ = ∑ j, y j ℓ := fun p x y h => h
  have cost_sum : ∀ (p : Fin k → ℝ) {ι : Type} (s : Finset ι) (f : ι → Fin k → ℝ),
      cost p (∑ i ∈ s, f i) = ∑ i ∈ s, cost p (f i) := by
    intro p ι s f
    simp only [cost, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have cost_smul : ∀ (p : Fin k → ℝ) (c : ℝ) (z : Fin k → ℝ), cost p (c • z) = c * cost p z := by
    intro p c z
    simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have orth_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin k → ℝ),
      (∀ i, f i ∈ orthant k) → (∑ i ∈ s, f i) ∈ orthant k := by
    intro ι s f hf ℓ
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => hf i ℓ
  have orth_smul : ∀ {c : ℝ} {z : Fin k → ℝ}, 0 ≤ c → z ∈ orthant k → c • z ∈ orthant k := by
    intro c z hc hz ℓ
    simpa using mul_nonneg hc (hz ℓ)
  have zero_orth : (0 : Fin k → ℝ) ∈ orthant k := fun ℓ => le_refl _
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun p x y h => ?_, fun hu hd hu0 hd0 p x y h => ?_⟩
  · obtain ⟨hp, hx, hy, hcl⟩ := unf p x y h
    refine ⟨fun i i' => ?_, fun j j' => ?_⟩
    · exact (hx i).2 (x i') ⟨(hx i').1.1, by rw [hB i i']; exact (hx i').1.2⟩
    · exact (hy j).2 (y j') ⟨(hy j').1.1, by rw [hE j j']; exact (hy j').1.2⟩
  · obtain ⟨hp, hx, hy, hcl⟩ := unf p x y h
    have hX : ∑ j, y j = ∑ i, x i := funext fun ℓ => by
      simp only [Finset.sum_apply]; exact (hcl ℓ).symm
    rw [hX]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hXo : (∑ i, x i) ∈ orthant k := orth_sum _ _ fun i => (hx i).1.1
      have hz : (1 / (n : ℝ)) • (∑ i, x i) ∈ budgetSet p (M.B i) := by
        refine ⟨orth_smul (by positivity) hXo, ?_⟩
        rw [cost_smul, cost_sum]
        have h1 : ∑ i', cost p (x i') ≤ ∑ i' : Fin n, M.B i := Finset.sum_le_sum fun i' _ => by
          rw [hB i i']; exact (hx i').1.2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        calc 1 / (n : ℝ) * ∑ i', cost p (x i') ≤ 1 / (n : ℝ) * (n * M.B i) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M.B i := by field_simp
      have h1 := (hx i).2 _ hz
      have h2 := (hu i).2 hXo zero_orth (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        (by rw [sub_nonneg, div_le_one hn']; exact hn1 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ))
        (by ring : 1 / (n : ℝ) + (1 - 1 / (n : ℝ)) = 1)
      simp only [smul_eq_mul, hu0 i, mul_zero, add_zero, smul_zero] at h2
      linarith
    · have hXo : (∑ i, x i) ∈ orthant k := orth_sum _ _ fun i => (hx i).1.1
      have hYo : ∀ j, y j ∈ orthant k := fun j => (hy j).1.1
      have hz : (1 / (m : ℝ)) • (∑ i, x i) ∈ earningSet p (M.E j) := by
        refine ⟨orth_smul (by positivity) hXo, ?_⟩
        rw [cost_smul, ← hX, cost_sum]
        have h1 : ∑ j' : Fin m, M.E j ≤ ∑ j', cost p (y j') := Finset.sum_le_sum fun j' _ => by
          rw [hE j j']; exact (hy j').1.2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        calc M.E j = 1 / (m : ℝ) * (m * M.E j) := by field_simp
          _ ≤ 1 / (m : ℝ) * ∑ j', cost p (y j') :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have h1 := (hy j).2 _ hz
      have h2 := (hd j).2 hXo zero_orth (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
        (by rw [sub_nonneg, div_le_one hm']; exact hm1 : (0 : ℝ) ≤ 1 - 1 / (m : ℝ))
        (by ring : 1 / (m : ℝ) + (1 - 1 / (m : ℝ)) = 1)
      simp only [smul_eq_mul, hd0 j, mul_zero, add_zero, smul_zero] at h2
      linarith
