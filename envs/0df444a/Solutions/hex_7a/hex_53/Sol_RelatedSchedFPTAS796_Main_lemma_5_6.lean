-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:45:29.891169+00:00
-- url     : https://prove2.me/submissions/1e7c46bb-36d8-4a0d-baed-9d5acb799890

import Definitions.hex_03.hex_b4.Def_RelatedSchedFPTAS796_Main_Model

set_option autoImplicit false


open RelatedSchedFPTAS796.Main
open scoped Pointwise BigOperators

private theorem sumset_of_matching {d k l : ℕ} (A : Fin k → Finset (Fin d → ℤ))
    (h0 : ∀ i, (0 : Fin d → ℤ) ∈ A i) (B : Finset (Fin d → ℤ))
    (hf : ∀ x ∈ B, l ≤ (Finset.univ.filter fun i => x ∈ A i).card) :
    l • (B : Set (Fin d → ℤ)) ⊆ ∑ i, (A i : Set (Fin d → ℤ)) := by
  classical
  intro x hx
  have hnsmul : ∀ n : ℕ, n • (B : Set (Fin d → ℤ)) =
      ∑ _i : Fin n, (B : Set (Fin d → ℤ)) := by intro n; simp
  rw [hnsmul] at hx
  obtain ⟨v, hv, hsum⟩ := (Set.mem_finsetSum Finset.univ
    (fun _ : Fin l => (B : Set (Fin d → ℤ))) x).mp hx
  let choices (j : Fin l) := Finset.univ.filter (fun i => v j ∈ A i)
  have hall : ∀ s : Finset (Fin l), s.card ≤ (s.biUnion choices).card := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj⟩ := hs
      exact (s.card_le_univ.trans_eq (Fintype.card_fin l)).trans
        ((hf (v j) (hv (Finset.mem_univ j))).trans
          (Finset.card_le_card fun i hi => Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hfi, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  let e : Fin l ↪ Fin k := ⟨f, hfi⟩
  let w : Fin k → Fin d → ℤ := Function.extend f v 0
  have mem (i : Fin k) : w i ∈ A i := by
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [show w (f j) = v j from hfi.extend_apply v 0 j]
      exact (Finset.mem_filter.mp (hfm j)).2
    · rw [show w i = 0 from Function.extend_apply' v (fun _ => 0) i hi]
      exact h0 i
  apply (Set.mem_finsetSum Finset.univ (fun i => (A i : Set (Fin d → ℤ))) x).mpr
  refine ⟨w, fun {_} _ => mem _, ?_⟩
  calc
    _ = ∑ i ∈ Finset.univ.map e, w i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply Function.extend_apply' v (fun _ => 0) i
      rintro ⟨j, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    _ = ∑ j, v j := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => hfi.extend_apply v 0 j
    _ = x := hsum

private theorem box_card_missing_axis {d : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (B : Finset (Fin d → ℤ)) (j : Fin d)
    (hB : ∀ x ∈ B, ∀ i, 0 ≤ x i ∧ (x i : ℝ) ≤ q)
    (hz : ∀ x ∈ B, x j = 0) :
    (B.card : ℝ) ≤ (q + 1) ^ (d - 1) := by
  classical
  let axes := ({j} : Finset (Fin d))ᶜ
  have axes_card : Fintype.card ↥axes = d - 1 := by
    simp [axes, Finset.card_compl]
  let e (x : B) (i : axes) : Fin (⌊q⌋₊ + 1) :=
    ⟨(x.val i.val).toNat, Nat.lt_succ_of_le <|
      (Nat.le_floor_iff hq).mpr (by
        have h := Int.toNat_of_nonneg (hB x x.property i).1
        exact (by exact_mod_cast h : (((x.val i.val).toNat : ℕ) : ℝ) = (x.val i.val : ℝ))
          ▸ (hB x x.property i).2)⟩
  have hinj : Function.Injective e := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hij : i = j
    · subst i
      rw [hz x x.property, hz y y.property]
    · have hi : i ∈ axes := by simp [axes, hij]
      have h := congrArg Fin.val (congrFun he ⟨i, hi⟩)
      change (x.val i).toNat = (y.val i).toNat at h
      have h' := congrArg (fun n : ℕ => (n : ℤ)) h
      rwa [Int.toNat_of_nonneg (hB x x.property i).1,
        Int.toNat_of_nonneg (hB y y.property i).1] at h'
  have hc := Fintype.card_le_of_injective e hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, axes_card] at hc
  calc
    _ ≤ ((⌊q⌋₊ + 1 : ℕ) : ℝ) ^ (d - 1) := by exact_mod_cast hc
    _ ≤ _ := by
      gcongr
      simpa using Nat.floor_le hq


theorem solution {d k : ℕ} (ε : ℝ) (hε : 0 < ε) (hk : 1 ≤ k) (A : Fin k → Finset (Fin d → ℤ))
    (hbox : ∀ i, ∀ x ∈ A i, ∀ j, 0 ≤ x j ∧ (x j : ℝ) ≤ 2 / ε)
    (hcl : ∀ i, AxisProjClosed (A i : Set (Fin d → ℤ))) (h0 : ∀ i, (0 : Fin d → ℤ) ∈ A i) :
    ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ k ∧ ∃ B : Finset (Fin d → ℤ),
      (∀ x ∈ B, ∀ j, 0 ≤ x j ∧ (x j : ℝ) ≤ 2 / ε) ∧ AxisProjClosed (B : Set (Fin d → ℤ)) ∧
      (0 : Fin d → ℤ) ∈ B ∧
      k' • (B : Set (Fin d → ℤ)) ⊆ ∑ i, (A i : Set (Fin d → ℤ)) ∧
      (∑ i, ((A i).card : ℝ)) / (2 * (1 + (Nat.log 2 k : ℝ))) ≤ k' * B.card ∧
      ((2 * k * (1 + (Nat.log 2 k : ℝ)) * (2 / ε + 1) ^ (d - 1) < ∑ i, ((A i).card : ℝ)) →
        ∀ j : Fin d, ∃ c : ℤ, 0 < c ∧ Pi.single j c ∈ B) := by
  classical
  let U := Finset.univ.biUnion A
  let freq (x : Fin d → ℤ) := (Finset.univ.filter fun i => x ∈ A i).card
  let ranges := Finset.range (1 + Nat.log 2 k)
  let B (j : ℕ) := U.filter (fun x => 2 ^ j ≤ freq x)
  let score (j : ℕ) := 2 ^ j * (B j).card
  have freq_le (x : Fin d → ℤ) : freq x ≤ k := by
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k)
  have freq_pos (x : Fin d → ℤ) (hx : x ∈ U) : 0 < freq x := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have double_count : ∑ i, (A i).card = ∑ x ∈ U, freq x := by
    calc
      _ = ∑ i : Fin k, (U.filter fun x => x ∈ A i).card := by
        apply Finset.sum_congr rfl
        intro i _
        symm
        congr 1
        ext x
        constructor
        · exact fun hx => (Finset.mem_filter.mp hx).2
        · exact fun hx => Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩, hx⟩
      _ = ∑ i : Fin k, ∑ x ∈ U, if x ∈ A i then 1 else 0 := by
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_boole (fun x => x ∈ A i) U).symm
      _ = ∑ x ∈ U, freq x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_boole (fun i => x ∈ A i) Finset.univ
  have score_sum : ∑ j ∈ ranges, score j = ∑ x ∈ U, ∑ j ∈ ranges,
      if 2 ^ j ≤ freq x then 2 ^ j else 0 := by
    simp only [score, B]
    conv_lhs =>
      congr
      · skip
      · ext j
        rw [mul_comm, ← Nat.nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_comm
  obtain ⟨j, hj, hbest⟩ := Finset.exists_max_image ranges score ⟨0, by simp [ranges]⟩
  have hjlog : j ≤ Nat.log 2 k := by
    have h := Finset.mem_range.mp hj
    omega
  have hpow : 2 ^ j ≤ k :=
    (Nat.pow_le_pow_right (by decide) hjlog).trans (Nat.pow_log_le_self 2 (by omega))
  have hsizes : ∑ i, (A i).card ≤ 2 * (1 + Nat.log 2 k) * score j := by
    rw [double_count]
    calc
      _ ≤ ∑ x ∈ U, 2 * ∑ r ∈ ranges, if 2 ^ r ≤ freq x then 2 ^ r else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        let r := Nat.log 2 (freq x)
        have hr : r ∈ ranges := by
          have h := Nat.log_mono_right (b := 2) (freq_le x)
          exact Finset.mem_range.mpr (by dsimp [r]; omega)
        have hpow := Nat.pow_log_le_self 2 (Nat.ne_of_gt (freq_pos x hx))
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (freq x)
        rw [pow_succ, mul_comm] at hlt
        have hterm : 2 ^ r ≤ ∑ r ∈ ranges, if 2 ^ r ≤ freq x then 2 ^ r else 0 := by
          have := Finset.single_le_sum
            (f := fun r => if 2 ^ r ≤ freq x then 2 ^ r else 0) (fun _ _ => Nat.zero_le _) hr
          simpa [r, hpow] using this
        exact hlt.le.trans (Nat.mul_le_mul_left _ hterm)
      _ = 2 * ∑ r ∈ ranges, score r := by rw [score_sum, Finset.mul_sum]
      _ ≤ _ := by
        rw [mul_assoc]
        apply Nat.mul_le_mul_left
        calc
          _ ≤ ∑ _r ∈ ranges, score j := Finset.sum_le_sum hbest
          _ = _ := by simp [ranges]
  have boxB (x : Fin d → ℤ) (hx : x ∈ B j) : ∀ i, 0 ≤ x i ∧ (x i : ℝ) ≤ 2 / ε := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1
    exact hbox i x hi
  have zeroB : (0 : Fin d → ℤ) ∈ B j := by
    have hf0 : freq 0 = k := by
      simp [freq, h0]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h0 _⟩, hf0 ▸ hpow⟩
  have projectB : AxisProjClosed (B j : Set (Fin d → ℤ)) := by
    intro x hx i
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hcl t x ht i⟩, ?_⟩
    apply hx'.2.trans
    apply Finset.card_le_card
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl t x (Finset.mem_filter.mp ht).2 i⟩
  have sizesR : (∑ i, ((A i).card : ℝ)) ≤
      2 * (1 + (Nat.log 2 k : ℝ)) * ((2 ^ j : ℕ) : ℝ) * (B j).card := by
    push_cast
    exact_mod_cast (show ∑ i, (A i).card ≤ 2 * (1 + Nat.log 2 k) * 2 ^ j * (B j).card
      by simpa only [score, mul_assoc] using hsizes)
  have den : 0 < 2 * (1 + (Nat.log 2 k : ℝ)) := by positivity
  have lower : (∑ i, ((A i).card : ℝ)) / (2 * (1 + (Nat.log 2 k : ℝ))) ≤
      ((2 ^ j : ℕ) : ℝ) * (B j).card := by
    apply (div_le_iff₀ den).mpr
    linear_combination sizesR
  refine ⟨2 ^ j, Nat.one_le_pow j 2 (by decide), hpow, B j, boxB, projectB, zeroB,
    sumset_of_matching A h0 (B j) (fun x hx => (Finset.mem_filter.mp hx).2), lower, ?_⟩
  intro huge i
  by_contra h
  push Not at h
  have hz (x : Fin d → ℤ) (hx : x ∈ B j) : x i = 0 := by
    have hxi := (boxB x hx i).1
    by_contra hn
    exact h (x i) (by omega) (projectB x hx i)
  have small := box_card_missing_axis (2 / ε) (by positivity) (B j) i boxB hz
  have hpowR : ((2 ^ j : ℕ) : ℝ) ≤ k := by exact_mod_cast hpow
  have hscaled := mul_le_mul_of_nonneg_left small (show 0 ≤ ((2 ^ j : ℕ) : ℝ) by positivity)
  have hscaled' := mul_le_mul_of_nonneg_right hpowR (show 0 ≤ (2 / ε + 1) ^ (d - 1) by positivity)
  have hd := (div_le_iff₀ den).mp (lower.trans (hscaled.trans hscaled'))
  apply (not_le_of_gt huge)
  linear_combination hd


