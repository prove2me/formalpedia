-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.doubleBoundSplitGeometric
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:00:12.473163+00:00
-- url     : https://prove2.me/submissions/2601d132-567a-4433-b6dd-5b1c2560bbd0

import Mathlib
set_option autoImplicit false

theorem solution (α β : Real) (hβ_nonneg : 0 ≤ β)
    (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1) (hβ_lt_one : β < 1) :
    ∀ N, ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (if i ≤ k then (β ^ i) * (α ^ (k - i)) else (β ^ k) * (α ^ (i - k)))
      ≤ (1 + α) / ((1 - α) * (1 - β)) := by
  intro N
  have h1α_pos : 0 < 1 - α := by linarith
  have hsα : ∀ M, ∑ k ∈ Finset.range M, α ^ k ≤ (1 - α)⁻¹ := by
    intro M
    have hsum : Summable (fun k : Nat => α ^ k) :=
      summable_geometric_of_lt_one hα_nonneg hα_lt_one
    have hle := hsum.sum_le_tsum (Finset.range M)
      (fun i _ => pow_nonneg hα_nonneg i)
    rwa [tsum_geometric_of_lt_one hα_nonneg hα_lt_one] at hle
  have hsβ : ∀ M, ∑ i ∈ Finset.range M, β ^ i ≤ (1 - β)⁻¹ := by
    intro M
    have hsum : Summable (fun k : Nat => β ^ k) :=
      summable_geometric_of_lt_one hβ_nonneg hβ_lt_one
    have hle := hsum.sum_le_tsum (Finset.range M)
      (fun i _ => pow_nonneg hβ_nonneg i)
    rwa [tsum_geometric_of_lt_one hβ_nonneg hβ_lt_one] at hle
  have hImgA : ∀ i, Finset.filter (fun k => i ≤ k) (Finset.range N)
      = (Finset.range (N - i)).image (fun d => i + d) := by
    intro i
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hkN, hik⟩
      exact ⟨k - i, ⟨by omega, by omega⟩⟩
    · rintro ⟨d, ⟨hd, rfl⟩⟩
      exact ⟨by omega, by omega⟩
  have hInjA : ∀ i, ∀ x ∈ Finset.range (N - i), ∀ y ∈ Finset.range (N - i),
      (fun d => i + d) x = (fun d => i + d) y → x = y := by
    intro i x _ y _ h
    simp only at h
    exact Nat.add_left_cancel h
  have hUp : ∀ i, ∑ k ∈ Finset.filter (fun k => i ≤ k) (Finset.range N),
      (β ^ i) * (α ^ (k - i)) ≤ (β ^ i) * (1 - α)⁻¹ := by
    intro i
    rw [hImgA i, Finset.sum_image (hInjA i)]
    have heq : ∀ d ∈ Finset.range (N - i), (β ^ i) * (α ^ ((i + d) - i))
        = (β ^ i) * (α ^ d) := by
      intro d _
      rw [Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left (hsα (N - i)) (pow_nonneg hβ_nonneg i)
  have hImgB : ∀ k, Finset.filter (fun i => k < i) (Finset.range N)
      = (Finset.range (N - (k + 1))).image (fun d => (k + 1) + d) := by
    intro k
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjN, hkj⟩
      exact ⟨j - (k + 1), ⟨by omega, by omega⟩⟩
    · rintro ⟨d, ⟨hd, rfl⟩⟩
      exact ⟨by omega, by omega⟩
  have hInjB : ∀ k, ∀ x ∈ Finset.range (N - (k + 1)),
      ∀ y ∈ Finset.range (N - (k + 1)),
      (fun d => (k + 1) + d) x = (fun d => (k + 1) + d) y → x = y := by
    intro k x _ y _ h
    simp only at h
    exact Nat.add_left_cancel h
  have hLowInner : ∀ k, ∑ j ∈ Finset.filter (fun i => k < i) (Finset.range N),
      (β ^ k) * (α ^ (j - k)) ≤ (β ^ k) * (α * (1 - α)⁻¹) := by
    intro k
    rw [hImgB k, Finset.sum_image (hInjB k)]
    have heq : ∀ d ∈ Finset.range (N - (k + 1)),
        (β ^ k) * (α ^ (((k + 1) + d) - k)) = (β ^ k) * (α * (α ^ d)) := by
      intro d _
      have hsub : ((k + 1) + d) - k = d + 1 := by omega
      rw [hsub, pow_succ']
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have htail : ∑ d ∈ Finset.range (N - (k + 1)), α * (α ^ d)
        ≤ α * (1 - α)⁻¹ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left (hsα _) hα_nonneg
    calc (β ^ k) * (∑ d ∈ Finset.range (N - (k + 1)), α * (α ^ d))
        ≤ (β ^ k) * (α * (1 - α)⁻¹) :=
          mul_le_mul_of_nonneg_left htail (pow_nonneg hβ_nonneg k)
      _ = (β ^ k) * (α * (1 - α)⁻¹) := rfl
  have hSplit : ∀ i ∈ Finset.range N,
      ∑ k ∈ Finset.range N,
        (if i ≤ k then (β ^ i) * (α ^ (k - i)) else (β ^ k) * (α ^ (i - k)))
      = (∑ k ∈ Finset.filter (fun k => i ≤ k) (Finset.range N),
          (β ^ i) * (α ^ (k - i)))
        + (∑ k ∈ Finset.filter (fun k => ¬ i ≤ k) (Finset.range N),
          (β ^ k) * (α ^ (i - k))) := by
    intro i _
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => i ≤ k)]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hik : i ≤ k := (Finset.mem_filter.mp hk).2
      simp [hik]
    · apply Finset.sum_congr rfl
      intro k hk
      have hnik : ¬ i ≤ k := (Finset.mem_filter.mp hk).2
      simp [hnik]
  have hUpTot : ∑ i ∈ Finset.range N,
      (∑ k ∈ Finset.filter (fun k => i ≤ k) (Finset.range N),
        (β ^ i) * (α ^ (k - i)))
      ≤ (1 - β)⁻¹ * (1 - α)⁻¹ := by
    calc ∑ i ∈ Finset.range N,
          (∑ k ∈ Finset.filter (fun k => i ≤ k) (Finset.range N),
            (β ^ i) * (α ^ (k - i)))
        ≤ ∑ i ∈ Finset.range N, (β ^ i) * (1 - α)⁻¹ :=
          Finset.sum_le_sum (fun i _ => hUp i)
      _ = (∑ i ∈ Finset.range N, β ^ i) * (1 - α)⁻¹ := by
          rw [Finset.sum_mul]
      _ ≤ (1 - β)⁻¹ * (1 - α)⁻¹ := by
          apply mul_le_mul_of_nonneg_right (hsβ N)
          exact le_of_lt (inv_pos.mpr h1α_pos)
  have hLowTot : ∑ i ∈ Finset.range N,
      (∑ k ∈ Finset.filter (fun k => ¬ i ≤ k) (Finset.range N),
        (β ^ k) * (α ^ (i - k)))
      ≤ α * ((1 - β)⁻¹ * (1 - α)⁻¹) := by
    have h1 : ∀ i ∈ Finset.range N,
        (∑ k ∈ Finset.filter (fun k => ¬ i ≤ k) (Finset.range N),
          (β ^ k) * (α ^ (i - k)))
        = ∑ k ∈ Finset.range N,
          (if k < i then (β ^ k) * (α ^ (i - k)) else 0) := by
      intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k < i
      · have h' : ¬ i ≤ k := not_le.mpr h
        simp [h, h']
      · have h' : i ≤ k := Nat.le_of_not_lt h
        have h'' : ¬ ¬ i ≤ k := not_not.mpr h'
        simp [h, h'']
    have h2 : ∀ k ∈ Finset.range N,
        (∑ j ∈ Finset.filter (fun i => k < i) (Finset.range N),
          (β ^ k) * (α ^ (j - k)))
        = ∑ j ∈ Finset.range N,
          (if k < j then (β ^ k) * (α ^ (j - k)) else 0) := by
      intro k _
      rw [Finset.sum_filter]
    have hEq : ∑ i ∈ Finset.range N,
          (∑ k ∈ Finset.filter (fun k => ¬ i ≤ k) (Finset.range N),
            (β ^ k) * (α ^ (i - k)))
        = ∑ k ∈ Finset.range N,
          (∑ j ∈ Finset.filter (fun i => k < i) (Finset.range N),
            (β ^ k) * (α ^ (j - k))) := by
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
      exact Finset.sum_comm
    rw [hEq]
    calc ∑ k ∈ Finset.range N,
            (∑ j ∈ Finset.filter (fun i => k < i) (Finset.range N),
              (β ^ k) * (α ^ (j - k)))
        ≤ ∑ k ∈ Finset.range N, (β ^ k) * (α * (1 - α)⁻¹) :=
          Finset.sum_le_sum (fun k _ => hLowInner k)
      _ = (∑ k ∈ Finset.range N, β ^ k) * (α * (1 - α)⁻¹) := by
          rw [Finset.sum_mul]
      _ ≤ (1 - β)⁻¹ * (α * (1 - α)⁻¹) := by
          apply mul_le_mul_of_nonneg_right (hsβ N)
          apply mul_nonneg hα_nonneg
          exact le_of_lt (inv_pos.mpr h1α_pos)
      _ = α * ((1 - β)⁻¹ * (1 - α)⁻¹) := by ring
  have hTot : ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (if i ≤ k then (β ^ i) * (α ^ (k - i)) else (β ^ k) * (α ^ (i - k)))
      ≤ (1 - β)⁻¹ * (1 - α)⁻¹ + α * ((1 - β)⁻¹ * (1 - α)⁻¹) := by
    rw [Finset.sum_congr rfl (fun i hi => hSplit i hi)]
    rw [Finset.sum_add_distrib]
    exact add_le_add hUpTot hLowTot
  calc ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (if i ≤ k then (β ^ i) * (α ^ (k - i)) else (β ^ k) * (α ^ (i - k)))
      ≤ (1 - β)⁻¹ * (1 - α)⁻¹ + α * ((1 - β)⁻¹ * (1 - α)⁻¹) := hTot
    _ = (1 + α) / ((1 - α) * (1 - β)) := by
        field_simp
