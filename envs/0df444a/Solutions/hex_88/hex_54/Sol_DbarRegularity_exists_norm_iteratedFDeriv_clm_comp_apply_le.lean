-- Prove2me | solution 1 for DbarRegularity.exists_norm_iteratedFDeriv_clm_comp_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T11:05:31.384949+00:00
-- url     : https://prove2.me/submissions/e8298089-3795-45a3-8de0-64ec8ab5f260

import Mathlib.Analysis.Calculus.ContDiff.Bounds



namespace DbarRegularity

open scoped Nat

theorem exists_norm_iteratedFDeriv_clm_comp_apply_le_aux {E F G K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] (U : Set E) (hU : IsOpen U) (n : ℕ)
    (ψ : E → F) (u : E → G) (hψ : ContDiffOn ℝ n ψ U) (hu : ContDiffOn ℝ n u U) (A B : ℝ)
    (hψb : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i ψ x‖ ≤ A)
    (hub : ∀ x ∈ U, ∀ i ≤ n, ‖iteratedFDeriv ℝ i u x‖ ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L : F → G →L[ℝ] K, ContDiff ℝ n L → ∀ ε : ℝ, ∀ x ∈ U,
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i L (ψ x)‖ ≤ ε) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun y => L (ψ y) (u y)) x‖ ≤ c * ε := by
  set D : ℝ := max 1 A with hDdef
  set B' : ℝ := max B 0 with hB'def
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hB'0 : 0 ≤ B' := le_max_right _ _
  refine ⟨2 ^ n * n ! * D ^ n * B', by positivity, ?_⟩
  intro L hL ε x hx hLb m hm
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hLb 0 (Nat.zero_le _))
  have hUd : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hmN : ((m : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hm
  have hLψ : ContDiffOn ℝ n (fun y => L (ψ y)) U := hL.comp_contDiffOn hψ
  -- Leibniz
  have hleib := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
    (ContinuousLinearMap.id ℝ (G →L[ℝ] K)) hLψ hu hUd hx hmN
  have hfun : (fun y => (ContinuousLinearMap.id ℝ (G →L[ℝ] K)) (L (ψ y)) (u y)) =
      fun y => L (ψ y) (u y) := rfl
  rw [hfun, iteratedFDerivWithin_of_isOpen m hU hx] at hleib
  -- bound for each term
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (fun y => L (ψ y)) U x‖ *
        ‖iteratedFDerivWithin ℝ (m - k) u U x‖ ≤ (m.choose k : ℝ) * (n ! * D ^ n * ε * B') := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := hk'.trans hm
    have hkN : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hkn
    -- Faà di Bruno
    have hfdb := norm_iteratedFDerivWithin_comp_le (g := L) (f := ψ) (s := U) (t := Set.univ)
      (n := k) hL.contDiffOn hψ hkN uniqueDiffOn_univ hUd (Set.mapsTo_univ _ _) hx (C := ε) (D := D)
      (fun i hi => by
        rw [iteratedFDerivWithin_univ]; exact hLb i (hi.trans hkn))
      (fun i hi1 hi => by
        rw [iteratedFDerivWithin_of_isOpen i hU hx]
        calc ‖iteratedFDeriv ℝ i ψ x‖ ≤ A := hψb x hx i hi1 (hi.trans hkn)
          _ ≤ D := le_max_right _ _
          _ ≤ D ^ i := le_self_pow₀ hD1 (by omega))
    have h1 : ‖iteratedFDerivWithin ℝ k (fun y => L (ψ y)) U x‖ ≤ n ! * D ^ n * ε := by
      have hc : (fun y => L (ψ y)) = L ∘ ψ := rfl
      rw [hc]
      refine hfdb.trans ?_
      have hf : (k ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hkn
      have hp : D ^ k ≤ D ^ n := pow_le_pow_right₀ hD1 hkn
      calc (k ! : ℝ) * ε * D ^ k = (k ! : ℝ) * (D ^ k * ε) := by ring
        _ ≤ (n ! : ℝ) * (D ^ n * ε) := by gcongr
        _ = n ! * D ^ n * ε := by ring
    have h2 : ‖iteratedFDerivWithin ℝ (m - k) u U x‖ ≤ B' := by
      rw [iteratedFDerivWithin_of_isOpen (m - k) hU hx]
      exact (hub x hx (m - k) (by omega)).trans (le_max_left _ _)
    have hc0 : (0 : ℝ) ≤ m.choose k := by positivity
    calc (m.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (fun y => L (ψ y)) U x‖ *
          ‖iteratedFDerivWithin ℝ (m - k) u U x‖
        = (m.choose k : ℝ) * (‖iteratedFDerivWithin ℝ k (fun y => L (ψ y)) U x‖ *
          ‖iteratedFDerivWithin ℝ (m - k) u U x‖) := by ring
      _ ≤ (m.choose k : ℝ) * ((n ! * D ^ n * ε) * B') := by
          gcongr
      _ = (m.choose k : ℝ) * (n ! * D ^ n * ε * B') := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hchoose : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ)) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [hchoose] at hsum
  have hid : ‖ContinuousLinearMap.id ℝ (G →L[ℝ] K)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
      ‖iteratedFDerivWithin ℝ k (fun y => L (ψ y)) U x‖ * ‖iteratedFDerivWithin ℝ (m - k) u U x‖ :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have h2m : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hm
  calc ‖iteratedFDeriv ℝ m (fun y => L (ψ y) (u y)) x‖
      ≤ ‖ContinuousLinearMap.id ℝ (G →L[ℝ] K)‖ * _ := hleib
    _ ≤ 1 * (2 ^ m * (n ! * D ^ n * ε * B')) := by
        gcongr
    _ ≤ 1 * (2 ^ n * (n ! * D ^ n * ε * B')) := by gcongr
    _ = 2 ^ n * n ! * D ^ n * B' * ε := by ring

end DbarRegularity

open DbarRegularity

theorem solution {E F G K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] (U : Set E) (hU : IsOpen U) (n : ℕ)
    (ψ : E → F) (u : E → G) (hψ : ContDiffOn ℝ n ψ U) (hu : ContDiffOn ℝ n u U) (A B : ℝ)
    (hψb : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i ψ x‖ ≤ A)
    (hub : ∀ x ∈ U, ∀ i ≤ n, ‖iteratedFDeriv ℝ i u x‖ ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L : F → G →L[ℝ] K, ContDiff ℝ n L → ∀ ε : ℝ, ∀ x ∈ U,
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i L (ψ x)‖ ≤ ε) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun y => L (ψ y) (u y)) x‖ ≤ c * ε :=
  exists_norm_iteratedFDeriv_clm_comp_apply_le_aux U hU n ψ u hψ hu A B hψb hub
