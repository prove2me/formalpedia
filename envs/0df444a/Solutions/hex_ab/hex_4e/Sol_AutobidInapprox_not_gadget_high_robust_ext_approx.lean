-- Prove2me | solution 1 for AutobidInapprox.not_gadget_high_robust_ext_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:14:55.856242+00:00
-- url     : https://prove2.me/submissions/a758a7d4-0258-47e4-85f2-576aae33b736

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem ngy_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem ngy_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem ngy_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem ngy_sum3 {S : Type} [Fintype S] (f : S → ℝ) (j₁ j₂ t : S) (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t)
    (h2t : j₂ ≠ t) (hrest : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → f j = 0) :
    ∑ j, f j = f j₁ + f j₂ + f t := by
  rw [← Finset.sum_subset (Finset.subset_univ {j₁, j₂, t})]
  · rw [Finset.sum_insert (by simp [h12, h1t]), Finset.sum_insert (by simp [h2t]),
      Finset.sum_singleton]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hrest j hj.1 hj.2.1 hj.2.2

theorem ngy_sum_ge3 {S : Type} [Fintype S] (f : S → ℝ) (hnn : ∀ j, 0 ≤ f j) (j₁ j₂ t : S)
    (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t) (h2t : j₂ ≠ t) : f j₁ + f j₂ + f t ≤ ∑ j, f j := by
  have : ∑ j ∈ ({j₁, j₂, t} : Finset S), f j = f j₁ + f j₂ + f t := by
    rw [Finset.sum_insert (by simp [h12, h1t]), Finset.sum_insert (by simp [h2t]),
      Finset.sum_singleton]
    ring
  rw [← this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)

/-- If an item is fully allocated and `o`'s share is below `1`, some other autobidder wins part. -/
theorem ngy_exists_other {N S : Type} [Fintype N] (x : N → S → ℝ) (j : S) (o : N)
    (hsum : ∑ i, x i j = 1) (hlt : x o j < 1) : ∃ i, i ≠ o ∧ x i j ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [Finset.sum_eq_single o (fun i _ hi => hc i hi) (by simp)] at hsum
  linarith

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (v1 : I.val o i₁ = 1 + ε) (v2 : I.val o i₂ = 1) (v3 : I.val o i₃ = 1 / I.M)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβε : β * (3 + 2 * ε) < ε) (hM : 1 + 2 * ε < (1 - β) ^ 4 * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → x o j = 0 ∨ I.val o j = 0)
    (hP1 : 1 - β ≤ I.highestOther m o i₁) (hP1u : I.highestOther m o i₁ ≤ 1)
    (hP2 : 1 + 2 * ε ≤ I.highestOther m o i₂)
    (hP2u : (1 - β) ^ 2 * I.highestOther m o i₂ ≤ 1 + 2 * ε)
    (hP3 : 1 ≤ I.highestOther m o i₃) :
    (1 - β) ^ 3 * m o ≤ 1 + 2 * ε := by
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hmo := (hm o).1
  have hβ1 : β < 1 := by nlinarith
  have h1β : 0 < 1 - β := by linarith
  have hb1 : (1 - β) * (1 + ε) > 1 := by nlinarith
  have hkey : (1 - β) * ((1 - β) + (1 + 2 * ε)) > 2 + ε := by nlinarith
  set P1 := I.highestOther m o i₁
  set P2 := I.highestOther m o i₂
  set P3 := I.highestOther m o i₃
  have hq : 0 < (1 - β) ^ 2 := by positivity
  have hq4 : (1 - β) ^ 4 ≤ 1 - β := by
    have : (1 - β) ^ 4 = (1 - β) * (1 - β) ^ 3 := by ring
    have h3 : (1 - β) ^ 3 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
    nlinarith
  have hMpos : 0 < I.M := by
    have : 0 < (1 - β) ^ 4 * I.M := by linarith
    by_contra hc; push Not at hc
    have : (1 - β) ^ 4 * I.M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  -- o wins item i₁ entirely
  have hx1 : x o i₁ = 1 := by
    by_contra hne
    have hlt : x o i₁ < 1 := lt_of_le_of_ne (hx o i₁).2 hne
    obtain ⟨i', hi', hxi'⟩ := ngy_exists_other x i₁ o (hsum i₁) hlt
    have hp := lt_of_le_of_ne (hx i' i₁).1 (Ne.symm hxi')
    have k := htop i' i₁ hp o
    have kb := ngy_bid_le_ho I m hi' i₁
    rw [bid, v1] at k
    have k1 : (1 - β) * (1 + ε) ≤ (1 - β) * (m o * (1 + ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
    have k2 : I.bid m i' i₁ ≤ 1 := le_trans kb hP1u
    linarith
  -- the approximate RoS constraint of o restricted to i₁, i₂, i₃
  have hros' : (1 - β) * (P1 + x o i₂ * P2 + x o i₃ * P3) ≤
      (1 + ε) + x o i₂ + x o i₃ * (1 / I.M) := by
    have k := hros o
    rw [ngy_sum3 (fun j => x o j * I.val o j) i₁ i₂ i₃ h12 h13 h23
      (fun j a b c => by rcases v0 j a b c with e | e <;> rw [e] <;> ring), v1, v2, v3, hx1] at k
    have hge := ngy_sum_ge3 (fun j => x o j * I.highestOther m o j)
      (fun j => mul_nonneg (hx o j).1 (ngy_ho_nonneg I m o j)) i₁ i₂ i₃ h12 h13 h23
    have := mul_le_mul_of_nonneg_left hge h1β.le
    rw [hx1] at this
    linarith
  have hP2pos : 0 < P2 := by linarith
  -- x o i₃ = 0
  have hx3 : x o i₃ = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (hx o i₃).1 (Ne.symm hne)
    -- near-top on i₃ forces m_o ≥ (1-β) M
    have hmoM : (1 - β) * I.M ≤ m o := by
      have hbo : 0 ≤ I.bid m o i₃ := by
        rw [bid, v3]; exact mul_nonneg (by linarith) (div_nonneg zero_le_one hMpos.le)
      have hle : (1 - β) * P3 ≤ I.bid m o i₃ := by
        have : P3 ≤ I.bid m o i₃ / (1 - β) :=
          ngy_ho_le I m o i₃ (div_nonneg hbo h1β.le) (fun i'' _ => by
            rw [le_div_iff₀ h1β, mul_comm]; exact htop o i₃ hp i'')
        rwa [le_div_iff₀ h1β, mul_comm] at this
      rw [bid, v3] at hle
      have k1 : (1 - β) * 1 ≤ (1 - β) * P3 := mul_le_mul_of_nonneg_left hP3 h1β.le
      have : (1 - β) * 1 ≤ m o * (1 / I.M) := le_trans k1 hle
      rw [mul_one_div, le_div_iff₀ hMpos] at this
      linarith
    -- then o wins all of i₂
    have hx2 : x o i₂ = 1 := by
      by_contra hne2
      have hlt : x o i₂ < 1 := lt_of_le_of_ne (hx o i₂).2 hne2
      obtain ⟨i', hi', hxi'⟩ := ngy_exists_other x i₂ o (hsum i₂) hlt
      have hp2 := lt_of_le_of_ne (hx i' i₂).1 (Ne.symm hxi')
      have k := htop i' i₂ hp2 o
      have kb := ngy_bid_le_ho I m hi' i₂
      rw [bid, v2, mul_one] at k
      -- (1-β)^2 m_o ≤ (1-β) P2 , so (1-β)^4 M ≤ (1-β)^2 P2 ≤ 1 + 2ε
      have k1 : (1 - β) * m o ≤ P2 := le_trans k kb
      have k2 : (1 - β) * ((1 - β) * I.M) ≤ (1 - β) * m o :=
        mul_le_mul_of_nonneg_left hmoM h1β.le
      have k3 : (1 - β) ^ 2 * ((1 - β) * ((1 - β) * I.M)) ≤ (1 - β) ^ 2 * P2 :=
        mul_le_mul_of_nonneg_left (le_trans k2 k1) hq.le
      have e : (1 - β) ^ 2 * ((1 - β) * ((1 - β) * I.M)) = (1 - β) ^ 4 * I.M := by ring
      linarith
    rw [hx2] at hros'
    have hx3u := (hx o i₃).2
    have hP3' : x o i₃ * 1 ≤ x o i₃ * P3 := mul_le_mul_of_nonneg_left hP3 (hx o i₃).1
    -- x/M ≤ (1-β) x since (1-β) M ≥ 1
    have hMb : 1 ≤ (1 - β) * I.M := by nlinarith
    have hxM : x o i₃ * (1 / I.M) ≤ (1 - β) * x o i₃ := by
      rw [mul_one_div, div_le_iff₀ hMpos]
      have := mul_le_mul_of_nonneg_left hMb (hx o i₃).1
      linarith
    have k1 : (1 - β) * ((1 - β) + (1 + 2 * ε)) ≤ (1 - β) * (P1 + 1 * P2) := by
      apply mul_le_mul_of_nonneg_left _ h1β.le
      linarith
    have k2 : (1 - β) * (x o i₃ * 1) ≤ (1 - β) * (x o i₃ * P3) :=
      mul_le_mul_of_nonneg_left hP3' h1β.le
    nlinarith
  -- some competitor wins part of i₂
  rw [hx3, zero_mul, add_zero, zero_mul, add_zero] at hros'
  have hlt2 : x o i₂ < 1 := by
    by_contra hge
    have h1 : x o i₂ = 1 := le_antisymm (hx o i₂).2 (not_lt.1 hge)
    rw [h1] at hros'
    have k1 : (1 - β) * ((1 - β) + (1 + 2 * ε)) ≤ (1 - β) * (P1 + 1 * P2) := by
      apply mul_le_mul_of_nonneg_left _ h1β.le
      linarith
    linarith
  obtain ⟨i', hi', hxi'⟩ := ngy_exists_other x i₂ o (hsum i₂) hlt2
  have hp2 := lt_of_le_of_ne (hx i' i₂).1 (Ne.symm hxi')
  have k := htop i' i₂ hp2 o
  have kb := ngy_bid_le_ho I m hi' i₂
  rw [bid, v2, mul_one] at k
  have k1 : (1 - β) * m o ≤ P2 := le_trans k kb
  have k2 : (1 - β) ^ 2 * ((1 - β) * m o) ≤ (1 - β) ^ 2 * P2 :=
    mul_le_mul_of_nonneg_left k1 hq.le
  have e : (1 - β) ^ 3 * m o = (1 - β) ^ 2 * ((1 - β) * m o) := by ring
  linarith
