-- Prove2me | solution 1 for SpeedScaling.AVR.realize_allocation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:15:11.828812+00:00
-- url     : https://prove2.me/submissions/ac50a06d-9d69-4d45-9e08-2828e360a877

import Definitions.hex_06.hex_07.Def_SpeedScaling_AVR_Model

set_option autoImplicit false
open SpeedScaling.AVR MeasureTheory

private lemma integral_eq_const_mul_sub_of_Ioo
    {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Ioo a b, f t = c) :
    (∫ t in a..b, f t) = c * (b - a) := by
  have hcongr : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = c := by
    have hne : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hab] at hmem
    exact hf t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  rw [intervalIntegral.integral_congr_ae hcongr]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma intervalIntegrable_of_Ioo_const
    {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Ioo a b, f t = c) :
    IntervalIntegrable f volume a b := by
  have hcongr : (fun _ => c) =ᵐ[volume.restrict (Set.uIoc a b)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hab] at hmem
    exact (hf t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm
  exact (intervalIntegrable_const (c := c)).congr_ae hcongr

private lemma sum_integral_subpartition
    {m : ℕ} (τ : Fin (m + 1) → ℝ) (f : ℝ → ℝ) (ia ib : Fin (m + 1)) (h : ia ≤ ib)
    (hint : ∀ i : Fin m, IntervalIntegrable f volume (τ i.castSucc) (τ i.succ)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => ia.val ≤ i.val ∧ i.val < ib.val),
      ∫ t in τ i.castSucc..τ i.succ, f t) = ∫ t in τ ia..τ ib, f t := by
  have hcard : ∀ d : ℕ, ∀ (a b : Fin (m + 1)), b.val = a.val + d →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val),
        ∫ t in τ i.castSucc..τ i.succ, f t) = ∫ t in τ a..τ b, f t := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hba : a = b := Fin.ext (by omega)
      subst hba
      have hempty : Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < a.val) = ∅ := by
        ext i; simp
      rw [hempty, Finset.sum_empty, intervalIntegral.integral_same]
    | succ d ih =>
      intro a b hab
      have hlt : a.val + d < m := by omega
      let c : Fin (m + 1) := ⟨a.val + d, by omega⟩
      let ilast : Fin m := ⟨a.val + d, hlt⟩
      have hfilt : Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val) =
          insert ilast (Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < c.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ilast, c]
        constructor
        · intro ⟨h1, h2⟩
          by_cases heq : i.val = a.val + d
          · left; exact Fin.ext heq
          · right; omega
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by simp, by simp; omega⟩
          · exact ⟨h1, by omega⟩
      have hnotmem : ilast ∉ Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < c.val) := by
        simp [ilast, c]
      rw [hfilt, Finset.sum_insert hnotmem, ih a c rfl]
      have hcs : ilast.castSucc = c := Fin.ext rfl
      have hsu : ilast.succ = b := Fin.ext (by dsimp [ilast]; omega)
      rw [add_comm]
      have hint_ac : IntervalIntegrable f volume (τ a) (τ c) := by
        clear hfilt hnotmem ih
        have htr : ∀ k : ℕ, (hk : a.val + k ≤ m) →
            IntervalIntegrable f volume (τ a) (τ ⟨a.val + k, Nat.lt_succ_of_le hk⟩) := by
          intro k
          induction k with
          | zero =>
            intro _; simp [IntervalIntegrable.refl]
          | succ k ihk =>
            intro hk
            have hk' : a.val + k < m := by omega
            exact (ihk (by omega)).trans (hint ⟨a.val + k, hk'⟩)
        exact htr d (by omega)
      have hint_cb : IntervalIntegrable f volume (τ c) (τ b) := by
        rw [← hcs, ← hsu]; exact hint ilast
      rw [hcs, hsu]
      exact intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb
  exact hcard (ib.val - ia.val) ia ib (by omega)

private lemma exists_unique_Ico_of_monotone
    {k : ℕ} (f : Fin (k + 1) → ℝ) (hf : Monotone f) {t : ℝ}
    (ht0 : f 0 ≤ t) (ht1 : t < f (Fin.last k)) :
    ∃ j : Fin k, f j.castSucc ≤ t ∧ t < f j.succ := by
  have hS : (Finset.univ.filter (fun r : Fin (k + 1) => t < f r)).Nonempty :=
    ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩⟩
  let r0 := (Finset.univ.filter (fun r : Fin (k + 1) => t < f r)).min' hS
  have hr0_mem : r0 ∈ Finset.univ.filter (fun r : Fin (k + 1) => t < f r) := Finset.min'_mem _ hS
  have hr0_gt : t < f r0 := (Finset.mem_filter.mp hr0_mem).2
  have hr0_ne0 : r0 ≠ 0 := by
    intro h
    rw [h] at hr0_gt
    linarith
  have hr0_pos : 0 < r0.val := Nat.pos_of_ne_zero (fun h => hr0_ne0 (Fin.ext h))
  let j : Fin k := ⟨r0.val - 1, by omega⟩
  have hj_succ : j.succ = r0 := Fin.ext (by dsimp [j]; omega)
  refine ⟨j, ?_, by rw [hj_succ]; exact hr0_gt⟩
  by_contra hlt
  push Not at hlt
  have hmem : j.castSucc ∈ Finset.univ.filter (fun r : Fin (k + 1) => t < f r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have hle : r0 ≤ j.castSucc := Finset.min'_le _ _ hmem
  have : r0.val ≤ j.val := hle
  dsimp [j] at this
  omega

theorem _root_.solution
    {n m : ℕ} (J : Instance n) (τ : Fin (m + 1) → ℝ) (hτ : StrictMono τ)
    (h0 : τ 0 = J.t0) (h1 : τ (Fin.last m) = J.t1)
    (hrefa : ∀ j, ∃ i, τ i = J.a j) (hrefb : ∀ j, ∃ i, τ i = J.b j)
    (w : Fin n → Fin m → ℝ)
    (hw0 : ∀ j i, 0 ≤ w j i)
    (hwin : ∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0)
    (hsum : ∀ j, ∑ i, w j i = J.R j) :
    ∃ S : Schedule n, IsSchedule J S ∧ Feasible J S ∧
      energy (fun x : ℝ => x ^ 2) J S = ∑ i : Fin m, (∑ j, w j i) ^ 2 / (τ i.succ - τ i.castSucc) := by
  let L : Fin m → ℝ := fun i => τ i.succ - τ i.castSucc
  have hLpos : ∀ i, 0 < L i := fun i => sub_pos.mpr (hτ Fin.castSucc_lt_succ)
  let W : Fin m → ℝ := fun i => ∑ j : Fin n, w j i
  have hWnonneg : ∀ i, 0 ≤ W i := fun i => Finset.sum_nonneg (fun j _ => hw0 j i)
  let v : Fin m → ℝ := fun i => W i / L i
  have hvnonneg : ∀ i, 0 ≤ v i := fun i => div_nonneg (hWnonneg i) (hLpos i).le
  let cut : Fin m → Fin (n + 1) → ℝ := fun i k =>
    if W i = 0 then τ i.castSucc
    else τ i.castSucc + L i * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), w j i) / W i
  have hcut_mono : ∀ i, Monotone (cut i) := by
    intro i k1 k2 hk
    dsimp [cut]
    split_ifs with hW0
    · exact le_rfl
    · have hWpos : 0 < W i := lt_of_le_of_ne (hWnonneg i) (Ne.symm hW0)
      gcongr
      · exact (hLpos i).le
      · intro j _ _; exact hw0 j i
      · exact hk
  have hcut0 : ∀ i, cut i 0 = τ i.castSucc := by
    intro i; dsimp [cut]; split_ifs <;> simp
  have hcut_last : ∀ i, 0 < W i → cut i (Fin.last n) = τ i.succ := by
    intro i hWpos
    dsimp [cut]
    rw [if_neg (ne_of_gt hWpos)]
    have hall : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
      ext j; simp
    rw [hall]
    have hWne : W i ≠ 0 := ne_of_gt hWpos
    change τ i.castSucc + L i * W i / W i = τ i.succ
    rw [mul_div_cancel_right₀ _ hWne]
    dsimp [L]; ring
  have hcut_diff : ∀ i (j : Fin n), 0 < W i → cut i j.succ - cut i j.castSucc = L i * w j i / W i := by
    intro i j hWpos
    dsimp [cut]
    rw [if_neg (ne_of_gt hWpos), if_neg (ne_of_gt hWpos)]
    have hfilt : Finset.univ.filter (fun j' : Fin n => j'.val < j.val + 1) =
        insert j (Finset.univ.filter (fun j' : Fin n => j'.val < j.val)) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases h : j'.val = j.val
        · left; exact Fin.ext h
        · right; omega
      · rintro (rfl | hlt) <;> omega
    have hnotmem : j ∉ Finset.univ.filter (fun j' : Fin n => j'.val < j.val) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem]
    ring
  have hcut_bounds : ∀ i k, τ i.castSucc ≤ cut i k ∧ cut i k ≤ τ i.succ := by
    intro i k
    constructor
    · rw [← hcut0 i]; exact hcut_mono i (Fin.zero_le k)
    · by_cases hW0 : W i = 0
      · dsimp [cut]; rw [if_pos hW0]; exact (hτ Fin.castSucc_lt_succ).le
      · have hWpos : 0 < W i := lt_of_le_of_ne (hWnonneg i) (Ne.symm hW0)
        rw [← hcut_last i hWpos]; exact hcut_mono i (Fin.le_last k)
  -- Uniqueness of interval index for τ and cut
  have hτ_unique : ∀ i1 i2 : Fin m, ∀ t : ℝ,
      t ∈ Set.Ico (τ i1.castSucc) (τ i1.succ) → t ∈ Set.Ico (τ i2.castSucc) (τ i2.succ) → i1 = i2 := by
    intro i1 i2 t h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i1.succ ≤ i2.castSucc := hlt
      have := hτ.monotone this
      linarith [h1.2, h2.1]
    · have : i2.succ ≤ i1.castSucc := hgt
      have := hτ.monotone this
      linarith [h2.2, h1.1]
  have hcut_unique : ∀ i : Fin m, ∀ j1 j2 : Fin n, ∀ t : ℝ,
      t ∈ Set.Ico (cut i j1.castSucc) (cut i j1.succ) →
      t ∈ Set.Ico (cut i j2.castSucc) (cut i j2.succ) → j1 = j2 := by
    intro i j1 j2 t h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : j1.succ ≤ j2.castSucc := hlt
      have := hcut_mono i this
      linarith [h1.2, h2.1]
    · have : j2.succ ≤ j1.castSucc := hgt
      have := hcut_mono i this
      linarith [h2.2, h1.1]
  let S : Schedule n := {
    s := fun t => if h : ∃ i : Fin m, t ∈ Set.Ico (τ i.castSucc) (τ i.succ) then v (Classical.choose h) else 0
    job := fun t =>
      if h : ∃ i : Fin m, t ∈ Set.Ico (τ i.castSucc) (τ i.succ) ∧ 0 < W i then
        if h2 : ∃ j : Fin n, t ∈ Set.Ico (cut (Classical.choose h) j.castSucc) (cut (Classical.choose h) j.succ) then
          some (Classical.choose h2)
        else none
      else none
  }
  have hS_s_eq : ∀ i : Fin m, ∀ t ∈ Set.Ico (τ i.castSucc) (τ i.succ), S.s t = v i := by
    intro i t ht
    dsimp [S]
    have hex : ∃ i' : Fin m, t ∈ Set.Ico (τ i'.castSucc) (τ i'.succ) := ⟨i, ht⟩
    rw [dif_pos hex]
    congr 1
    exact hτ_unique _ i t (Classical.choose_spec hex) ht
  have hS_job_none : ∀ i : Fin m, W i = 0 → ∀ t ∈ Set.Ico (τ i.castSucc) (τ i.succ), S.job t = none := by
    intro i hW0 t ht
    dsimp [S]
    rw [dif_neg]
    rintro ⟨i', hi', hW'⟩
    have := hτ_unique i' i t hi' ht
    subst this
    linarith
  have hS_job_some : ∀ i : Fin m, 0 < W i → ∀ j : Fin n,
      ∀ t ∈ Set.Ico (cut i j.castSucc) (cut i j.succ), S.job t = some j := by
    intro i hWpos j t ht
    have htI : t ∈ Set.Ico (τ i.castSucc) (τ i.succ) := by
      refine ⟨le_trans (hcut_bounds i j.castSucc).1 ht.1, lt_of_lt_of_le ht.2 (hcut_bounds i j.succ).2⟩
    dsimp [S]
    have hex1 : ∃ i' : Fin m, t ∈ Set.Ico (τ i'.castSucc) (τ i'.succ) ∧ 0 < W i' := ⟨i, htI, hWpos⟩
    rw [dif_pos hex1]
    have hi_eq : Classical.choose hex1 = i := hτ_unique _ i t (Classical.choose_spec hex1).1 htI
    have hex2 : ∃ j' : Fin n, t ∈ Set.Ico (cut (Classical.choose hex1) j'.castSucc) (cut (Classical.choose hex1) j'.succ) := by
      rw [hi_eq]; exact ⟨j, ht⟩
    rw [dif_pos hex2]
    congr 1
    have hsp : t ∈ Set.Ico (cut i (Classical.choose hex2).castSucc) (cut i (Classical.choose hex2).succ) := by
      simpa only [hi_eq] using Classical.choose_spec hex2
    exact hcut_unique i _ j t hsp ht
  refine ⟨S, ?_, ?_, ?_⟩
  · -- IsSchedule J S
    refine ⟨?_, ?_⟩
    · intro t _
      dsimp [S]
      split_ifs
      · exact hvnonneg _
      · exact le_rfl
    · let B : Finset ℝ := (Finset.univ.image τ) ∪ (Finset.univ.biUnion fun i : Fin m => Finset.univ.image (cut i))
      have ht0_mem : J.t0 ∈ B := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h0⟩)
      have ht1_mem : J.t1 ∈ B := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, h1⟩)
      have hB_bounds : ∀ x ∈ B, J.t0 ≤ x ∧ x ≤ J.t1 := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h
          exact ⟨by rw [← h0]; exact hτ.monotone (Fin.zero_le _), by rw [← h1]; exact hτ.monotone (Fin.le_last _)⟩
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
          refine ⟨le_trans ?_ (hcut_bounds i k).1, le_trans (hcut_bounds i k).2 ?_⟩
          · rw [← h0]; exact hτ.monotone (Fin.zero_le _)
          · rw [← h1]; exact hτ.monotone (Fin.le_last _)
      have hB_card : 2 ≤ B.card := by
        have hsub : ({J.t0, J.t1} : Finset ℝ) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({J.t0, J.t1} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt J.ht)
        linarith [Finset.card_le_card hsub]
      let M : ℕ := B.card - 1
      have hM_pos : 0 < M := by omega
      have hcard_eq : M + 1 = B.card := by omega
      let σ : Fin (M + 1) → ℝ := fun r => B.orderEmbOfFin hcard_eq.symm r
      have hσ_mono : StrictMono σ := (B.orderEmbOfFin hcard_eq.symm).strictMono
      have hσ_mem : ∀ r, σ r ∈ B := fun r => Finset.orderEmbOfFin_mem B hcard_eq.symm r
      have hσ_surj : ∀ x ∈ B, ∃ r : Fin (M + 1), σ r = x := by
        intro x hx
        have hx' : x ∈ Set.range (B.orderEmbOfFin hcard_eq.symm) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        exact hx'
      have hσ0 : σ 0 = J.t0 := by
        apply le_antisymm
        · obtain ⟨r, hr⟩ := hσ_surj J.t0 ht0_mem
          rw [← hr]; exact hσ_mono.monotone (Fin.zero_le r)
        · exact (hB_bounds _ (hσ_mem 0)).1
      have hσ1 : σ (Fin.last M) = J.t1 := by
        apply le_antisymm
        · exact (hB_bounds _ (hσ_mem (Fin.last M))).2
        · obtain ⟨r, hr⟩ := hσ_surj J.t1 ht1_mem
          rw [← hr]; exact hσ_mono.monotone (Fin.le_last r)
      have hno_between : ∀ r : Fin M, ∀ x ∈ B, ¬ (σ r.castSucc < x ∧ x < σ r.succ) := by
        intro r x hx ⟨h1', h2'⟩
        obtain ⟨q, rfl⟩ := hσ_surj x hx
        have hq1 : r.castSucc < q := hσ_mono.lt_iff_lt.mp h1'
        have hq2 : q < r.succ := hσ_mono.lt_iff_lt.mp h2'
        change r.val < q.val at hq1
        change q.val < r.val + 1 at hq2
        omega
      refine ⟨M, σ, hM_pos, hσ_mono, hσ0, hσ1, ?_⟩
      intro r
      have hmid_lt : σ r.castSucc < σ r.succ := hσ_mono Fin.castSucc_lt_succ
      set mid := (σ r.castSucc + σ r.succ) / 2
      have hmid_mem : mid ∈ Set.Ioo (σ r.castSucc) (σ r.succ) := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      have hmid_bounds : τ 0 ≤ mid ∧ mid < τ (Fin.last m) := by
        rw [h0, h1, ← hσ0, ← hσ1]
        exact ⟨le_trans (hσ_mono.monotone (Fin.zero_le _)) hmid_mem.1.le,
               lt_of_lt_of_le hmid_mem.2 (hσ_mono.monotone (Fin.le_last _))⟩
      obtain ⟨i, hi1, hi2⟩ := exists_unique_Ico_of_monotone τ hτ.monotone hmid_bounds.1 hmid_bounds.2
      have hτ_le1 : τ i.castSucc ≤ σ r.castSucc := by
        by_contra hlt; push Not at hlt
        exact hno_between r (τ i.castSucc) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          ⟨hlt, lt_of_le_of_lt hi1 hmid_mem.2⟩
      have hτ_le2 : σ r.succ ≤ τ i.succ := by
        by_contra hlt; push Not at hlt
        exact hno_between r (τ i.succ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          ⟨lt_trans hmid_mem.1 hi2, hlt⟩
      constructor
      · refine ⟨v i, fun t ht => ?_⟩
        exact hS_s_eq i t ⟨le_trans hτ_le1 ht.1.le, lt_of_lt_of_le ht.2 hτ_le2⟩
      · by_cases hW0 : W i = 0
        · refine ⟨none, fun t ht => ?_⟩
          exact hS_job_none i hW0 t ⟨le_trans hτ_le1 ht.1.le, lt_of_lt_of_le ht.2 hτ_le2⟩
        · have hWpos : 0 < W i := lt_of_le_of_ne (hWnonneg i) (Ne.symm hW0)
          have hmid_cut : cut i 0 ≤ mid ∧ mid < cut i (Fin.last n) := by
            rw [hcut0 i, hcut_last i hWpos]; exact ⟨hi1, hi2⟩
          obtain ⟨j, hj1, hj2⟩ := exists_unique_Ico_of_monotone (cut i) (hcut_mono i) hmid_cut.1 hmid_cut.2
          have hcut_mem : ∀ k, cut i k ∈ B := fun k =>
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          have hc_le1 : cut i j.castSucc ≤ σ r.castSucc := by
            by_contra hlt; push Not at hlt
            exact hno_between r (cut i j.castSucc) (hcut_mem _) ⟨hlt, lt_of_le_of_lt hj1 hmid_mem.2⟩
          have hc_le2 : σ r.succ ≤ cut i j.succ := by
            by_contra hlt; push Not at hlt
            exact hno_between r (cut i j.succ) (hcut_mem _) ⟨lt_trans hmid_mem.1 hj2, hlt⟩
          refine ⟨some j, fun t ht => ?_⟩
          exact hS_job_some i hWpos j t ⟨le_trans hc_le1 ht.1.le, lt_of_lt_of_le ht.2 hc_le2⟩
  · -- Feasible J S
    intro j
    have hint_i : ∀ i : Fin m, IntervalIntegrable (execSpeed S j) volume (τ i.castSucc) (τ i.succ) ∧
        (∫ t in τ i.castSucc..τ i.succ, execSpeed S j t) = w j i := by
      intro i
      by_cases hW0 : W i = 0
      · have hwji : w j i = 0 := le_antisymm (by
            have hle : w j i ≤ W i := Finset.single_le_sum (fun j' _ => hw0 j' i) (Finset.mem_univ j)
            linarith) (hw0 j i)
        have hzero : ∀ t ∈ Set.Ioo (τ i.castSucc) (τ i.succ), execSpeed S j t = 0 := by
          intro t ht
          dsimp [execSpeed]
          rw [hS_s_eq i t ⟨ht.1.le, ht.2⟩]
          dsimp [v]; rw [hW0, zero_div, zero_mul]
        exact ⟨intervalIntegrable_of_Ioo_const (hτ Fin.castSucc_lt_succ).le hzero,
               by rw [integral_eq_const_mul_sub_of_Ioo (hτ Fin.castSucc_lt_succ).le hzero, zero_mul, hwji]⟩
      · have hWpos : 0 < W i := lt_of_le_of_ne (hWnonneg i) (Ne.symm hW0)
        set a1 := τ i.castSucc
        set c1 := cut i j.castSucc
        set c2 := cut i j.succ
        set b1 := τ i.succ
        have ha1c1 : a1 ≤ c1 := (hcut_bounds i j.castSucc).1
        have hc1c2 : c1 ≤ c2 := hcut_mono i (Fin.castSucc_lt_succ).le
        have hc2b1 : c2 ≤ b1 := (hcut_bounds i j.succ).2
        have hleft : ∀ t ∈ Set.Ioo a1 c1, execSpeed S j t = 0 := by
          intro t ht
          have htI : t ∈ Set.Ico (cut i 0) (cut i (Fin.last n)) := by
            rw [hcut0 i, hcut_last i hWpos]; exact ⟨ht.1.le, lt_of_lt_of_le ht.2 (le_trans hc1c2 hc2b1)⟩
          obtain ⟨j', hj'1, hj'2⟩ := exists_unique_Ico_of_monotone (cut i) (hcut_mono i) htI.1 htI.2
          have hj'ne : j' ≠ j := by
            intro heq; subst heq; linarith [ht.2, hj'1]
          dsimp [execSpeed]
          rw [hS_job_some i hWpos j' t ⟨hj'1, hj'2⟩, if_neg (by simp [hj'ne]), mul_zero]
        have hmid : ∀ t ∈ Set.Ioo c1 c2, execSpeed S j t = v i := by
          intro t ht
          dsimp [execSpeed]
          rw [hS_s_eq i t ⟨le_trans ha1c1 ht.1.le, lt_of_lt_of_le ht.2 hc2b1⟩,
              hS_job_some i hWpos j t ⟨ht.1.le, ht.2⟩, if_pos rfl, mul_one]
        have hright : ∀ t ∈ Set.Ioo c2 b1, execSpeed S j t = 0 := by
          intro t ht
          have htI : t ∈ Set.Ico (cut i 0) (cut i (Fin.last n)) := by
            rw [hcut0 i, hcut_last i hWpos]; exact ⟨le_trans (le_trans ha1c1 hc1c2) ht.1.le, ht.2⟩
          obtain ⟨j', hj'1, hj'2⟩ := exists_unique_Ico_of_monotone (cut i) (hcut_mono i) htI.1 htI.2
          have hj'ne : j' ≠ j := by
            intro heq; subst heq; linarith [ht.1, hj'2]
          dsimp [execSpeed]
          rw [hS_job_some i hWpos j' t ⟨hj'1, hj'2⟩, if_neg (by simp [hj'ne]), mul_zero]
        have hi1 := intervalIntegrable_of_Ioo_const ha1c1 hleft
        have hi2 := intervalIntegrable_of_Ioo_const hc1c2 hmid
        have hi3 := intervalIntegrable_of_Ioo_const hc2b1 hright
        refine ⟨(hi1.trans hi2).trans hi3, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
            ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            integral_eq_const_mul_sub_of_Ioo ha1c1 hleft,
            integral_eq_const_mul_sub_of_Ioo hc1c2 hmid,
            integral_eq_const_mul_sub_of_Ioo hc2b1 hright]
        rw [zero_mul, zero_add, zero_mul, add_zero]
        dsimp [c1, c2, v]
        rw [hcut_diff i j hWpos]
        have hLne : L i ≠ 0 := ne_of_gt (hLpos i)
        have hWne : W i ≠ 0 := ne_of_gt hWpos
        field_simp
    obtain ⟨ia, hia⟩ := hrefa j
    obtain ⟨ib, hib⟩ := hrefb j
    have hlt : ia < ib := hτ.lt_iff_lt.mp (by rw [hia, hib]; exact J.hab j)
    rw [← hia, ← hib, ← sum_integral_subpartition τ (execSpeed S j) ia ib hlt.le (fun i => (hint_i i).1)]
    have hiff : ∀ i : Fin m, (ia.val ≤ i.val ∧ i.val < ib.val) ↔ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) := by
      intro i
      rw [← hia, ← hib, hτ.le_iff_le, hτ.le_iff_le]
      change (ia.val ≤ i.val ∧ i.val < ib.val) ↔ (ia.val ≤ i.val ∧ i.val + 1 ≤ ib.val)
      omega
    calc
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => ia.val ≤ i.val ∧ i.val < ib.val),
          ∫ t in τ i.castSucc..τ i.succ, execSpeed S j t)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin m => ia.val ≤ i.val ∧ i.val < ib.val), w j i :=
            Finset.sum_congr rfl (fun i _ => (hint_i i).2)
      _ = ∑ i : Fin m, w j i := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro i _ hnot
            rw [Finset.mem_filter] at hnot
            push Not at hnot
            have hnot' : ¬ (ia.val ≤ i.val ∧ i.val < ib.val) := fun h => by linarith [hnot (Finset.mem_univ i) h.1, h.2]
            exact hwin j i (fun h => hnot' ((hiff i).mpr h))
      _ = J.R j := hsum j
  · -- energy equality
    unfold energy
    rw [← h0, ← h1]
    have hint_s2 : ∀ i : Fin m, IntervalIntegrable (fun t => S.s t ^ 2) volume (τ i.castSucc) (τ i.succ) := by
      intro i
      exact intervalIntegrable_of_Ioo_const (hτ Fin.castSucc_lt_succ).le
        (fun t ht => by rw [hS_s_eq i t ⟨ht.1.le, ht.2⟩])
    have hsplit := sum_integral_subpartition τ (fun t => S.s t ^ 2) 0 (Fin.last m) (Fin.zero_le _) hint_s2
    have hall : Finset.univ.filter (fun i : Fin m => (0 : Fin (m + 1)).val ≤ i.val ∧ i.val < (Fin.last m).val) =
        Finset.univ := by
      ext i; simp [Fin.last]
    rw [hall] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_eq_const_mul_sub_of_Ioo (hτ Fin.castSucc_lt_succ).le
      (fun t ht => by rw [hS_s_eq i t ⟨ht.1.le, ht.2⟩])]
    dsimp [v, W, L]
    have hLne : τ i.succ - τ i.castSucc ≠ 0 := ne_of_gt (hLpos i)
    field_simp
