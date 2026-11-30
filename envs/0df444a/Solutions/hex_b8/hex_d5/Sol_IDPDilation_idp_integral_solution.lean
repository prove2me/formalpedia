-- Prove2me | solution 1 for IDPDilation.idp_integral_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:58.879486+00:00
-- url     : https://prove2.me/submissions/5692970d-5f00-4fe7-9c9e-da1e528fdcea

import Theorems.hex_42.hex_3a.Thm_PLCMarkets_Rationality_LP_exists_rat_point_bitSize
import Theorems.hex_35.hex_2b.Thm_IDPDilation_idp_multiple_rhs

open scoped Pointwise

open FourBlockIP.FPT

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N M : ℕ) (hN : 0 < N)
    (hNM : N ∣ M)
    (hA : ∀ b : Fin m → ℤ, HasIDP ((N : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}))
    (c : Fin m → ℤ) (y : Fin n → ℝ) (hy0 : ∀ j, 0 ≤ y j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = (M : ℝ) * c i) :
    ∃ y' : Fin n → ℤ, (∀ j, 0 ≤ y' j) ∧ ∀ i, ∑ j, A i j * y' j = (M : ℤ) * c i := by
  classical
  have hIDP := IDPDilation.idp_multiple_rhs A N M hN hNM hA c
  set b : Fin m → ℤ := fun i => (M : ℤ) * c i with hb
  -- the system `A z = b, z ≥ 0` written as two inequality blocks
  let Aq : Fin m ⊕ Fin m → Fin n → ℚ :=
    Sum.elim (fun i j => (A i j : ℚ)) (fun i j => -(A i j : ℚ))
  let bq : Fin m ⊕ Fin m → ℚ := Sum.elim (fun i => (b i : ℚ)) (fun i => -(b i : ℚ))
  let A' : Empty → Fin n → ℚ := fun e => e.elim
  let b' : Empty → ℚ := fun e => e.elim
  set H : ℕ := 1 + ∑ i, ∑ j, (A i j).natAbs + ∑ i, (b i).natAbs with hH
  have hAH : ∀ i j, (A i j).natAbs ≤ H := by
    intro i j
    have h1 : (A i j).natAbs ≤ ∑ j', (A i j').natAbs :=
      Finset.single_le_sum (f := fun j' => (A i j').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j', (A i j').natAbs ≤ ∑ i', ∑ j', (A i' j').natAbs :=
      Finset.single_le_sum (f := fun i' => ∑ j', (A i' j').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hbH : ∀ i, (b i).natAbs ≤ H := by
    intro i
    have h1 : (b i).natAbs ≤ ∑ i', (b i').natAbs :=
      Finset.single_le_sum (f := fun i' => (b i').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have habs : ∀ a : ℤ, a.natAbs ≤ H → |a| ≤ (H : ℤ) := by
    intro a ha
    rw [Int.abs_eq_natAbs]; exact_mod_cast ha
  have hAq : ∀ r j, ∃ k : ℤ, ((1 : ℕ) : ℚ) * Aq r j = k ∧ |k| ≤ (H : ℤ) := by
    intro r j
    rcases r with i | i
    · exact ⟨A i j, by simp [Aq], habs _ (hAH i j)⟩
    · exact ⟨-A i j, by simp [Aq], by rw [abs_neg]; exact habs _ (hAH i j)⟩
  have hbq : ∀ r, ∃ k : ℤ, ((1 : ℕ) : ℚ) * bq r = k ∧ |k| ≤ (H : ℤ) := by
    intro r
    rcases r with i | i
    · exact ⟨b i, by simp [bq], habs _ (hbH i)⟩
    · exact ⟨-b i, by simp [bq], by rw [abs_neg]; exact habs _ (hbH i)⟩
  have hA' : ∀ s j, ∃ k : ℤ, ((1 : ℕ) : ℚ) * A' s j = k ∧ |k| ≤ (H : ℤ) :=
    fun s => s.elim
  have hb' : ∀ s, ∃ k : ℤ, ((1 : ℕ) : ℚ) * b' s = k ∧ |k| ≤ (H : ℤ) := fun s => s.elim
  have hyb : ∀ i, ∑ j, (A i j : ℝ) * y j = (b i : ℝ) := by
    intro i; rw [hy i, hb]; push_cast; ring
  have h₁ : ∀ r, ∑ j, (Aq r j : ℝ) * y j ≤ (bq r : ℝ) := by
    intro r
    rcases r with i | i
    · simp only [Aq, bq, Sum.elim_inl]
      push_cast
      rw [hyb i]
    · simp only [Aq, bq, Sum.elim_inr]
      push_cast
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hyb i]
  have h₂ : ∀ s, ∑ j, (A' s j : ℝ) * y j < (b' s : ℝ) := fun s => s.elim
  obtain ⟨z, hz0, hzle, -, -⟩ := PLCMarkets.Rationality.LP.exists_rat_point_bitSize
    Aq bq A' b' 1 H one_pos (by omega) hAq hbq hA' hb' y hy0 h₁ h₂
  have hzeq : ∀ i, ∑ j, (A i j : ℚ) * z j = (b i : ℚ) := by
    intro i
    have h1 := hzle (Sum.inl i)
    have h2 := hzle (Sum.inr i)
    simp only [Aq, bq, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h1 h2
    linarith
  -- clear denominators
  set d : ℕ := ∏ j, (z j).den with hd
  have hdpos : 0 < d := Finset.prod_pos (fun j _ => (z j).den_pos)
  have hdvd : ∀ j, (z j).den ∣ d := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let w : Fin n → ℤ := fun j => (z j).num * ((d / (z j).den : ℕ) : ℤ)
  have hw : ∀ j, (w j : ℚ) = (d : ℚ) * z j := by
    intro j
    obtain ⟨t, ht⟩ := hdvd j
    have hden : (z j).den ≠ 0 := (z j).den_nz
    have htd : d / (z j).den = t := by
      rw [ht, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hden)]
    simp only [w, htd]
    push_cast
    rw [ht]
    push_cast
    have := Rat.mul_den_eq_num (z j)
    rw [← this]; ring
  set yq : Fin n → ℝ := fun j => (z j : ℝ) with hyq
  have hyqQ : yq ∈ {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec ((M : ℤ) • c)} := by
    refine ⟨fun j => by simp only [hyq]; exact_mod_cast hz0 j, ?_⟩
    funext i
    have := hzeq i
    simp only [hyq, castVec, Pi.smul_apply, smul_eq_mul]
    have hc : ((∑ j, (A i j : ℚ) * z j : ℚ) : ℝ) = ((b i : ℚ) : ℝ) := by rw [this]
    push_cast at hc
    rw [hc, hb]
  have hwmem : castVec w ∈ (d : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec ((M : ℤ) • c)} := by
    refine Set.mem_smul_set.mpr ⟨yq, hyqQ, ?_⟩
    funext j
    simp only [hyq, castVec, Pi.smul_apply, smul_eq_mul]
    have := hw j
    have hc : (((w j : ℚ)) : ℝ) = (((d : ℚ) * z j : ℚ) : ℝ) := by rw [this]
    push_cast at hc
    rw [hc]
  obtain ⟨xs, hxs, -⟩ := hIDP d w hwmem
  obtain ⟨hx0, hxA⟩ := hxs ⟨0, hdpos⟩
  refine ⟨xs ⟨0, hdpos⟩, fun j => ?_, fun i => ?_⟩
  · have := hx0 j
    simp only [castVec] at this
    exact_mod_cast this
  · have := congrFun hxA i
    simp only [castVec, Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
