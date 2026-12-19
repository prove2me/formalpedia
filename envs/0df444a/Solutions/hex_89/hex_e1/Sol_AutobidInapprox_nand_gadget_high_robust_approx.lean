-- Prove2me | solution 1 for AutobidInapprox.nand_gadget_high_robust_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:54:08.826062+00:00
-- url     : https://prove2.me/submissions/1afeb653-8622-4250-9924-838b04f766cf

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem nrh_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem nrh_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem nrh_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem nrh_sum4 {S : Type} [Fintype S] (f : S → ℝ) (j₁ j₂ j₃ j₄ : S) (h12 : j₁ ≠ j₂)
    (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄) (h23 : j₂ ≠ j₃) (h24 : j₂ ≠ j₄) (h34 : j₃ ≠ j₄) :
    ∑ j ∈ ({j₁, j₂, j₃, j₄} : Finset S), f j = f j₁ + f j₂ + f j₃ + f j₄ := by
  rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
  ring

theorem nrh_exists_other {N S : Type} [Fintype N] (x : N → S → ℝ) (j : S) (o : N)
    (hsum : ∑ i, x i j = 1) (hlt : x o j < 1) : ∃ i, i ≠ o ∧ x i j ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [Finset.sum_eq_single o (fun i _ hi => hc i hi) (by simp)] at hsum
  linarith

/-- `o` wins all of an item on which every competing bid is at most `c` while `o` bids more than
`c / (1 - β)`. -/
theorem nrh_wins {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (β : ℝ) (m : N → ℝ)
    (x : N → S → ℝ) (o : N) (j : S) (c : ℝ) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (htop : ∀ i j, 0 < x i j → ∀ i', (1 - β) * I.bid m i' j ≤ I.bid m i j)
    (hsum : ∑ i, x i j = 1) (hP : I.highestOther m o j ≤ c) (hb : c < (1 - β) * I.bid m o j) :
    x o j = 1 := by
  by_contra hne
  have hlt : x o j < 1 := lt_of_le_of_ne (hx o j).2 hne
  obtain ⟨i', hi', hxi'⟩ := nrh_exists_other x j o hsum hlt
  have hp := lt_of_le_of_ne (hx i' j).1 (Ne.symm hxi')
  have k := htop i' j hp o
  have kb := nrh_bid_le_ho I m hi' j
  linarith

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ i₄ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (v1 : I.val o i₁ = 1 / 2 + ε) (v2 : I.val o i₂ = 1 / 2 + ε) (v3 : I.val o i₃ = 1)
    (v4 : I.val o i₄ = 1 / (2 * I.M))
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβε : β * (3 + 3 * ε) < ε) (hM : 1 + 3 * ε < (1 - β) ^ 4 * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → j ≠ i₄ → x o j = 0 ∨ I.val o j = 0)
    (hP1l : (1 - β) / 2 ≤ I.highestOther m o i₁) (hP1 : I.highestOther m o i₁ ≤ 1 / 2)
    (hP2l : (1 - β) / 2 ≤ I.highestOther m o i₂) (hP2 : I.highestOther m o i₂ ≤ 1 / 2)
    (hP3 : 1 + 3 * ε ≤ I.highestOther m o i₃)
    (hP3u : (1 - β) ^ 2 * I.highestOther m o i₃ ≤ 1 + 3 * ε)
    (hP4 : 1 / 2 ≤ I.highestOther m o i₄) :
    (1 - β) ^ 3 * m o ≤ 1 + 3 * ε := by
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hmo := (hm o).1
  have hβ1 : β < 1 := by nlinarith
  have h1β : 0 < 1 - β := by linarith
  have hq : 0 < (1 - β) ^ 2 := by positivity
  have hkey : (1 - β) * ((1 - β) + (1 + 3 * ε)) > 2 + 2 * ε := by nlinarith
  have hq4 : (1 - β) ^ 4 ≤ 1 - β := by
    have : (1 - β) ^ 4 = (1 - β) * (1 - β) ^ 3 := by ring
    have h3 : (1 - β) ^ 3 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
    nlinarith
  have hMpos : 0 < I.M := by
    by_contra hc; push Not at hc
    have : (1 - β) ^ 4 * I.M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  set P3 := I.highestOther m o i₃
  set P4 := I.highestOther m o i₄
  -- o wins i₁ and i₂ entirely
  have hwin : ∀ j, I.val o j = 1 / 2 + ε → I.highestOther m o j ≤ 1 / 2 → x o j = 1 := by
    intro j hv hp
    apply nrh_wins I β m x o j (1 / 2) hx htop (hsum j) hp
    rw [bid, hv]
    have : (1 - β) * (1 / 2 + ε) ≤ (1 - β) * (m o * (1 / 2 + ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
    nlinarith
  have hx1 := hwin i₁ v1 hP1
  have hx2 := hwin i₂ v2 hP2
  -- RoS of o on the gadget items
  have hros' : (1 - β) * ((1 - β) + x o i₃ * P3 + x o i₄ * P4) ≤
      (1 / 2 + ε) + (1 / 2 + ε) + x o i₃ + x o i₄ * (1 / (2 * I.M)) := by
    have k := hros o
    have hval : ∑ j, x o j * I.val o j =
        (1 / 2 + ε) + (1 / 2 + ε) + x o i₃ + x o i₄ * (1 / (2 * I.M)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂, i₃, i₄} : Finset S)),
        nrh_sum4 _ i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34, v1, v2, v3, v4, hx1, hx2]
      · ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rcases v0 j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 with e | e <;> rw [e] <;> ring
    have hpay : x o i₁ * I.highestOther m o i₁ + x o i₂ * I.highestOther m o i₂ +
        x o i₃ * P3 + x o i₄ * P4 ≤ ∑ j, x o j * I.highestOther m o j := by
      rw [← nrh_sum4 (fun j => x o j * I.highestOther m o j) i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (hx o j).1 (nrh_ho_nonneg I m o j))
    rw [hx1, hx2, one_mul, one_mul] at hpay
    have hpay' : (1 - β) + x o i₃ * P3 + x o i₄ * P4 ≤ ∑ j, x o j * I.highestOther m o j := by
      linarith
    have := mul_le_mul_of_nonneg_left hpay' h1β.le
    linarith
  -- x o i₄ = 0
  have hx4 : x o i₄ = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (hx o i₄).1 (Ne.symm hne)
    have hmoM : (1 - β) * I.M ≤ m o := by
      have hbo : 0 ≤ I.bid m o i₄ := by
        rw [bid, v4]; exact mul_nonneg (by linarith) (div_nonneg zero_le_one (by linarith))
      have hle : (1 - β) * P4 ≤ I.bid m o i₄ := by
        have : P4 ≤ I.bid m o i₄ / (1 - β) :=
          nrh_ho_le I m o i₄ (div_nonneg hbo h1β.le) (fun i'' _ => by
            rw [le_div_iff₀ h1β, mul_comm]; exact htop o i₄ hp i'')
        rwa [le_div_iff₀ h1β, mul_comm] at this
      rw [bid, v4] at hle
      have k1 : (1 - β) * (1 / 2) ≤ (1 - β) * P4 := mul_le_mul_of_nonneg_left hP4 h1β.le
      have : (1 - β) * (1 / 2) ≤ m o * (1 / (2 * I.M)) := le_trans k1 hle
      rw [show m o * (1 / (2 * I.M)) = m o / (2 * I.M) by ring, le_div_iff₀ (by linarith)] at this
      linarith
    have hx3 : x o i₃ = 1 := by
      by_contra hne3
      have hlt : x o i₃ < 1 := lt_of_le_of_ne (hx o i₃).2 hne3
      obtain ⟨i', hi', hxi'⟩ := nrh_exists_other x i₃ o (hsum i₃) hlt
      have hp3 := lt_of_le_of_ne (hx i' i₃).1 (Ne.symm hxi')
      have k := htop i' i₃ hp3 o
      have kb := nrh_bid_le_ho I m hi' i₃
      rw [bid, v3, mul_one] at k
      have k1 : (1 - β) * m o ≤ P3 := le_trans k kb
      have k2 : (1 - β) * ((1 - β) * I.M) ≤ (1 - β) * m o :=
        mul_le_mul_of_nonneg_left hmoM h1β.le
      have k3 : (1 - β) ^ 2 * ((1 - β) * ((1 - β) * I.M)) ≤ (1 - β) ^ 2 * P3 :=
        mul_le_mul_of_nonneg_left (le_trans k2 k1) hq.le
      have e : (1 - β) ^ 2 * ((1 - β) * ((1 - β) * I.M)) = (1 - β) ^ 4 * I.M := by ring
      linarith
    rw [hx3] at hros'
    have hMb : 1 ≤ (1 - β) * I.M := by nlinarith
    have hxM : x o i₄ * (1 / (2 * I.M)) ≤ (1 - β) * (x o i₄ * (1 / 2)) := by
      rw [show x o i₄ * (1 / (2 * I.M)) = x o i₄ / (2 * I.M) by ring, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hMb (hx o i₄).1
      nlinarith
    have k1 : (1 - β) * (x o i₄ * (1 / 2)) ≤ (1 - β) * (x o i₄ * P4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP4 (hx o i₄).1) h1β.le
    have k2 : (1 - β) * (1 + 3 * ε) ≤ (1 - β) * (1 * P3) := by
      apply mul_le_mul_of_nonneg_left _ h1β.le; linarith
    nlinarith [hkey, k1, k2, hxM]
  rw [hx4, zero_mul, add_zero, zero_mul, add_zero] at hros'
  have hlt3 : x o i₃ < 1 := by
    by_contra hge
    have h1 : x o i₃ = 1 := le_antisymm (hx o i₃).2 (not_lt.1 hge)
    rw [h1] at hros'
    have k2 : (1 - β) * (1 + 3 * ε) ≤ (1 - β) * (1 * P3) := by
      apply mul_le_mul_of_nonneg_left _ h1β.le; linarith
    nlinarith [hkey, k2]
  obtain ⟨i', hi', hxi'⟩ := nrh_exists_other x i₃ o (hsum i₃) hlt3
  have hp3 := lt_of_le_of_ne (hx i' i₃).1 (Ne.symm hxi')
  have k := htop i' i₃ hp3 o
  have kb := nrh_bid_le_ho I m hi' i₃
  rw [bid, v3, mul_one] at k
  have k1 : (1 - β) * m o ≤ P3 := le_trans k kb
  have k2 : (1 - β) ^ 2 * ((1 - β) * m o) ≤ (1 - β) ^ 2 * P3 :=
    mul_le_mul_of_nonneg_left k1 hq.le
  have e : (1 - β) ^ 3 * m o = (1 - β) ^ 2 * ((1 - β) * m o) := by ring
  linarith
