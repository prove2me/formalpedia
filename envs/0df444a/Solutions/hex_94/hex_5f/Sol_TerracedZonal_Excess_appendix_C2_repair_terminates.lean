-- Prove2me | solution 1 for TerracedZonal.Excess.appendix_C2_repair_terminates
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:57:15.234887+00:00
-- url     : https://prove2.me/submissions/42168080-e2d1-4abf-82bb-21db04aaa732

import Definitions.hex_85.hex_22.Def_TerracedZonal_Excess_Stage1

namespace TerracedZonal.Excess
open Real

lemma rc_le (N : ℕ) (hN : 3 ≤ N) : ringCount N ≤ N - 2 := by
  unfold ringCount
  apply max_le (by omega)
  set x := (π - 2 * thetaCap N) / h0 N with hx
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hh0 : 0 < h0 N := by unfold h0; apply Real.sqrt_pos.2; positivity
  have key : x < (N:ℝ) - 3/2 := by
    have hpi := Real.pi_gt_three
    have hpi4 := Real.pi_lt_four
    have hs3 : (1.7:ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rcases eq_or_lt_of_le hN with h3 | h4
    · subst h3
      have ht : π / 3 ≤ thetaCap 3 := by
        unfold thetaCap
        rw [← Real.arccos_cos (x := π/3) (by positivity) (by linarith)]
        apply Real.arccos_le_arccos
        rw [Real.cos_pi_div_three]; push_cast; norm_num
      rw [hx, div_lt_iff₀ hh0]
      have : (2*π/9) < h0 3 := by
        unfold h0; rw [Real.lt_sqrt (by positivity)]
        push_cast
        rw [lt_div_iff₀ (by norm_num)]
        nlinarith
      push_cast; nlinarith
    · have hN4 : (4:ℝ) ≤ N := by exact_mod_cast h4
      have ht : 0 ≤ thetaCap N := Real.arccos_nonneg _
      rw [hx, div_lt_iff₀ hh0]
      have : π < ((N:ℝ) - 3/2) * h0 N := by
        unfold h0
        rw [show ((N:ℝ) - 3/2) * Real.sqrt (2 * π * Real.sqrt 3 / N)
            = Real.sqrt (((N:ℝ) - 3/2)^2 * (2 * π * Real.sqrt 3 / N)) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
        rw [Real.lt_sqrt (by positivity), mul_div_assoc', lt_div_iff₀ (by positivity)]
        have h1 : (N:ℝ) * π < 2 * Real.sqrt 3 * ((N:ℝ) - 3/2)^2 := by nlinarith
        nlinarith
      nlinarith
  have hr := abs_sub_round x
  have : (round x : ℝ) < (N:ℝ) - 1 := by
    have := (abs_le.1 hr).1; linarith
  have : round x ≤ (N:ℤ) - 2 := by
    have : (round x : ℝ) < ((N:ℤ) - 1 : ℤ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega
  omega

lemma exists_terrace {N : ℕ} (m : Pops N) (k : ℕ) (hk : k < ringCount N) :
    ∃ a b, IsTerrace m a b ∧ a ≤ k ∧ k ≤ b ∧ popAt m a = popAt m k := by
  classical
  have hA : ∃ d, k - d = 0 ∨ popAt m (k - d - 1) ≠ popAt m k := ⟨k, Or.inl (by simp)⟩
  have hB : ∃ d, k + d + 1 = ringCount N ∨ popAt m (k + d + 1) ≠ popAt m k :=
    ⟨ringCount N - k - 1, Or.inl (by omega)⟩
  have hda := Nat.find_spec hA
  have hdb := Nat.find_spec hB
  have hda' : ∀ d < Nat.find hA, ¬ (k - d = 0 ∨ popAt m (k - d - 1) ≠ popAt m k) :=
    fun d hd => Nat.find_min hA hd
  have hdb' : ∀ d < Nat.find hB, ¬ (k + d + 1 = ringCount N ∨ popAt m (k + d + 1) ≠ popAt m k) :=
    fun d hd => Nat.find_min hB hd
  have hdak : Nat.find hA ≤ k := Nat.find_min' hA (Or.inl (by simp))
  have hdbK : k + Nat.find hB < ringCount N := by
    by_contra hc
    have := hdb' (ringCount N - k - 1) (by omega)
    exact this (Or.inl (by omega))
  have hall : ∀ j, k - Nat.find hA ≤ j → j ≤ k + Nat.find hB → popAt m j = popAt m k := by
    intro j h1 h2
    rcases lt_trichotomy j k with hj | hj | hj
    · have := hda' (k - j - 1) (by omega)
      push Not at this
      have e : k - (k - j - 1) - 1 = j := by omega
      rw [e] at this; exact this.2
    · rw [hj]
    · have := hdb' (j - k - 1) (by omega)
      push Not at this
      have e : k + (j - k - 1) + 1 = j := by omega
      rw [e] at this; exact this.2
  have hak : popAt m (k - Nat.find hA) = popAt m k := hall _ le_rfl (by omega)
  refine ⟨k - Nat.find hA, k + Nat.find hB, ⟨by omega, hdbK, ?_, ?_, ?_⟩, by omega, by omega, hak⟩
  · intro j h1 h2; rw [hall j h1 h2, hak]
  · rw [hak]; exact hda
  · rw [hak]; rcases hdb with h | h
    · left; omega
    · right; exact h

lemma abs_dec (r d : ℤ) (hr : r ≠ 0) (h1 : 0 < d * Int.sign r) (h2 : d * Int.sign r ≤ |r|) :
    |r - d| < |r| := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [Int.sign_eq_neg_one_of_neg h] at h1 h2
    rw [abs_of_neg h] at *
    rw [abs_lt]; constructor <;> linarith
  · rw [Int.sign_eq_one_of_pos h] at h1 h2
    rw [abs_of_pos h] at *
    rw [abs_lt]; constructor <;> linarith

lemma residual_sub {N : ℕ} (m m' : Pops N) : residual N m' = residual N m - massChange m m' := by
  unfold residual massChange; ring

lemma sign_sq (r : ℤ) (hr : r ≠ 0) : Int.sign r * Int.sign r = 1 := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; rfl
  · rw [Int.sign_eq_one_of_pos h]; rfl

lemma popAt_fin {N : ℕ} (m : Pops N) (i : Fin (ringCount N)) : popAt m i.val = m i := by
  unfold popAt; simp

lemma mass_whole {N : ℕ} (m : Pops N) (a b : ℕ) (hT : IsTerrace m a b)
    (hs : 1 ≤ (popAt m a : ℤ) + Int.sign (residual N m)) :
    massChange m (moveResult N m (.wholeTerrace a b)) = ((b - a + 1 : ℕ) : ℤ) * Int.sign (residual N m) := by
  classical
  obtain ⟨hab, hbK, hall, -, -⟩ := hT
  set s := Int.sign (residual N m)
  unfold massChange moveResult
  rw [← Finset.sum_sub_distrib]
  have : ∀ i : Fin (ringCount N), (((if a ≤ i.val ∧ i.val ≤ b then bump s (m i) else m i : ℕ) : ℤ) - (m i : ℤ))
      = if a ≤ i.val ∧ i.val ≤ b then s else 0 := by
    intro i
    split_ifs with h
    · have hp : m i = popAt m a := by rw [← popAt_fin m i]; exact hall _ h.1 h.2
      unfold bump; rw [Int.toNat_of_nonneg (by rw [hp]; omega)]; ring
    · simp
  refine (Finset.sum_congr rfl (fun i _ => this i)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i ≤ b then s else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.range (ringCount N)).filter (fun i => a ≤ i ∧ i ≤ b) = Finset.Icc a b := by
    ext i; simp; omega
  rw [this, Nat.card_Icc]; push_cast; omega

lemma mass_peel {N : ℕ} (m : Pops N) (a : ℕ) (ha : a < ringCount N)
    (hs : 1 ≤ (popAt m a : ℤ) + Int.sign (residual N m)) :
    massChange m (fun i => if i.val = a then bump (Int.sign (residual N m)) (m i) else m i)
      = Int.sign (residual N m) := by
  classical
  set s := Int.sign (residual N m)
  unfold massChange
  rw [← Finset.sum_sub_distrib]
  have : ∀ i : Fin (ringCount N), (((if i.val = a then bump s (m i) else m i : ℕ) : ℤ) - (m i : ℤ))
      = if i = ⟨a, ha⟩ then s else 0 := by
    intro i
    by_cases h : i.val = a
    · have hi : i = ⟨a, ha⟩ := Fin.ext h
      rw [if_pos h, if_pos hi]
      have hp : m i = popAt m a := by rw [← popAt_fin m i, h]
      unfold bump; rw [Int.toNat_of_nonneg (by rw [hp]; omega)]; ring
    · have hi : i ≠ ⟨a, ha⟩ := fun e => h (by rw [e])
      rw [if_neg h, if_neg hi]; simp
  simp_rw [this]
  simp

theorem part2 (N : ℕ) : ∀ m m' : Pops N, RepairStep N m m' → |residual N m'| < |residual N m| := by
  intro m m' ⟨hr, h⟩
  rw [residual_sub m m']
  apply abs_dec _ _ hr
  · rcases h with ⟨mv, hadm, -, rfl⟩ | ⟨-, a, b, hT, hab, hs, rfl⟩
    · cases mv with
      | rightShift k => exact hadm.2.2.2.2.1
      | leftShift k => exact hadm.2.2.2.2.1
      | wholeTerrace a b =>
        rw [mass_whole m a b hadm.1 hadm.2.2, mul_assoc, sign_sq _ hr]; omega
    · rw [mass_peel m a (by have := hT.2.1; omega) hs, sign_sq _ hr]; omega
  · rcases h with ⟨mv, hadm, -, rfl⟩ | ⟨-, a, b, hT, hab, hs, rfl⟩
    · cases mv with
      | rightShift k => exact hadm.2.2.2.2.2
      | leftShift k => exact hadm.2.2.2.2.2
      | wholeTerrace a b =>
        rw [mass_whole m a b hadm.1 hadm.2.2, mul_assoc, sign_sq _ hr]; simpa using hadm.2.1
    · rw [mass_peel m a (by have := hT.2.1; omega) hs, sign_sq _ hr]
      have := abs_pos.2 hr; omega

theorem part3 (N : ℕ) (hN : 3 ≤ N) (m : Pops N) (hr : residual N m ≠ 0) : ∃ m', RepairStep N m m' := by
  classical
  have hK := rc_le N hN
  have hK1 : 1 ≤ ringCount N := le_max_left _ _
  obtain ⟨k, hk, hks⟩ : ∃ k, k < ringCount N ∧ 1 ≤ (popAt m k : ℤ) + Int.sign (residual N m) := by
    rcases lt_or_gt_of_ne hr with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      by_contra hc
      push Not at hc
      have h1 : ∀ i : Fin (ringCount N), (m i : ℤ) ≤ 1 := fun i => by
        have := hc i.val i.isLt; rw [popAt_fin] at this; omega
      have hs : ∑ i, (m i : ℤ) ≤ ∑ i : Fin (ringCount N), (1 : ℤ) := Finset.sum_le_sum (fun i _ => h1 i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      unfold residual at h
      have : (ringCount N : ℤ) ≤ (N : ℤ) - 2 := by omega
      linarith
    · exact ⟨0, by omega, by rw [Int.sign_eq_one_of_pos h]; omega⟩
  obtain ⟨a, b, hT, -, -, hpa⟩ := exists_terrace m k hk
  by_cases hadm : ∃ mv, Admissible N m mv
  · let S : Finset RepairMove := ((Finset.range (ringCount N)).image RepairMove.rightShift ∪
      (Finset.range (ringCount N)).image RepairMove.leftShift ∪
      ((Finset.range (ringCount N) ×ˢ Finset.range (ringCount N)).image
        (fun p => RepairMove.wholeTerrace p.1 p.2))).filter (Admissible N m)
    have hmem : ∀ mv, Admissible N m mv → mv ∈ S := by
      intro mv h
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_product]
      refine ⟨?_, h⟩
      cases mv with
      | rightShift k => left; left; exact ⟨k, by have := h.2.1; omega, rfl⟩
      | leftShift k => left; right; exact ⟨k, by have := h.2.1; omega, rfl⟩
      | wholeTerrace a b =>
        right; exact ⟨(a, b), ⟨by have := h.1.1; have := h.1.2.1; omega, by have := h.1.2.1; omega⟩, rfl⟩
    obtain ⟨mv0, hmv0⟩ := hadm
    obtain ⟨mv, hmvS, hmin⟩ := S.exists_min_image (moveRatio N m) ⟨mv0, hmem _ hmv0⟩
    exact ⟨_, hr, Or.inl ⟨mv, (Finset.mem_filter.1 hmvS).2, fun mv' h' => hmin mv' (hmem _ h'), rfl⟩⟩
  · push Not at hadm
    have hab : a < b := by
      by_contra hc
      have hb : b = a := by have := hT.1; omega
      subst hb
      apply hadm (RepairMove.wholeTerrace b b)
      refine ⟨hT, ?_, by rw [hpa]; exact hks⟩
      simp only [Nat.sub_self, zero_add, Nat.cast_one]
      exact Int.one_le_abs hr
    exact ⟨_, hr, Or.inr ⟨hadm, a, b, hT, hab, by rw [hpa]; exact hks, rfl⟩⟩

theorem part1 (N : ℕ) : ∃ m₀ : Pops N, IsPreRepair N m₀ := by
  classical
  let W := (Fintype.piFinset fun k => Finset.Icc 1 (basePop N k + halfWidth N)).filter (InWindow N)
  have hmem : ∀ m, InWindow N m → m ∈ W := by
    intro m h
    simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun k => ⟨(h k).1, (h k).2.2⟩, h⟩
  have hb : InWindow N (basePop N) := fun k => ⟨le_max_left _ _, by omega, by omega⟩
  obtain ⟨m, hmW, hmin⟩ := W.exists_min_image (Gcost cStep N) ⟨_, hmem _ hb⟩
  exact ⟨m, (Finset.mem_filter.1 hmW).2, fun m' h' => hmin m' (hmem _ h')⟩

theorem part4 (N : ℕ) (hN : 3 ≤ N) (m₀ : Pops N) : ∃ m : Pops N,
      Relation.ReflTransGen (RepairStep N) m₀ m ∧ ∑ k, m k + 2 = N := by
  suffices H : ∀ n : ℕ, ∀ m, Relation.ReflTransGen (RepairStep N) m₀ m →
      (residual N m).natAbs = n → ∃ m' : Pops N,
      Relation.ReflTransGen (RepairStep N) m₀ m' ∧ ∑ k, m' k + 2 = N from
    H _ m₀ Relation.ReflTransGen.refl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm hn
    by_cases hr : residual N m = 0
    · refine ⟨m, hm, ?_⟩
      unfold residual at hr
      have : ((∑ k, m k + 2 : ℕ) : ℤ) = N := by push_cast; omega
      exact_mod_cast this
    · obtain ⟨m', hm'⟩ := part3 N hN m hr
      have hlt := part2 N m m' hm'
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt
      exact ih _ (by rw [← hn]; exact_mod_cast hlt) m' (hm.tail hm') rfl

end TerracedZonal.Excess

open TerracedZonal.Excess in
theorem solution (N : ℕ) (hN : 3 ≤ N) :
    (∃ m₀ : Pops N, IsPreRepair N m₀) ∧
    (∀ m m' : Pops N, RepairStep N m m' → |TerracedZonal.Excess.residual N m'| < |TerracedZonal.Excess.residual N m|) ∧
    (∀ m₀ : Pops N, IsPreRepair N m₀ → ∀ m : Pops N, Relation.ReflTransGen (RepairStep N) m₀ m →
      TerracedZonal.Excess.residual N m ≠ 0 → ∃ m' : Pops N, RepairStep N m m') ∧
    (∀ m₀ : Pops N, IsPreRepair N m₀ → ∃ m : Pops N,
      Relation.ReflTransGen (RepairStep N) m₀ m ∧ ∑ k, m k + 2 = N) :=
  ⟨part1 N, part2 N, fun _ _ m _ hr => part3 N hN m hr, fun m₀ _ => part4 N hN m₀⟩
