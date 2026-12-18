-- Prove2me | solution 1 for ChoresWMMS.claim_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:13:49.775187+00:00
-- url     : https://prove2.me/submissions/0cca94fa-f47f-4d80-bf0c-705820a6ac26

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.Grp

open Finset

/-- The rank of `orderEmbOfFin s i` in `s` is `i`. -/
theorem rank_orderEmb (s : Finset ℝ) (i : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl i)).card = i := by
  set f := s.orderEmbOfFin rfl
  have : s.filter (· < f i) = (univ.filter (fun j : Fin s.card => j < i)).image f := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hlt⟩
      have : u ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hu
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, f.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem s rfl j, f.lt_iff_lt.mpr hj⟩
  rw [this, Finset.card_image_of_injective _ f.injective]
  have : (univ.filter (fun j : Fin s.card => j < i)) = Finset.Iio i := by ext j; simp
  rw [this, Fin.card_Iio]

theorem card_lt_add_card_gt (s : Finset ℝ) (x : ℝ) (hx : x ∈ s) :
    (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = s.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := (· < x))
  have h2 : s.filter (fun u => ¬ u < x) = insert x (s.filter (x < ·)) := by
    ext u
    simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hu, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · left; exact h.symm
      · right; exact ⟨hu, h⟩
    · rintro (rfl | ⟨hu, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hu, h.le⟩
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  omega

variable {n m : ℕ} [NeZero n]

theorem groupOf_le (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    1 ≤ groupOf I a ∧ groupOf I a ≤ numGroups I := by
  unfold groupOf numGroups
  have hx : I.w a ∈ weightValues I := by unfold weightValues; simp
  have := card_lt_add_card_gt (weightValues I) (I.w a) hx
  constructor <;> omega

/-- The weight of an agent's group is her weight. -/
theorem groupWeight_groupOf (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    groupWeight I (groupOf I a) = I.w a := by
  obtain ⟨h1, h2⟩ := groupOf_le I a
  unfold groupWeight
  rw [dif_pos ⟨h1, h2⟩]
  set s := weightValues I
  have hx : I.w a ∈ s := by simp [s, weightValues]
  obtain ⟨i, hi⟩ : ∃ i, s.orderEmbOfFin rfl i = I.w a := by
    have : I.w a ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this
  have hr := rank_orderEmb s i
  rw [hi] at hr
  have hc := card_lt_add_card_gt s (I.w a) hx
  rw [← hi]
  congr 1
  ext
  simp only [groupOf, numGroups] at *
  show s.card - (1 + (s.filter (fun u => I.w a < u)).card) = i.val
  omega

/-- Agents in a lower-indexed group have a strictly larger weight. -/
theorem w_lt_of_groupOf_lt (I : Instance (Fin n) (Fin m)) (a b : Fin n)
    (h : groupOf I a < groupOf I b) : I.w b < I.w a := by
  by_contra hle
  push Not at hle
  have : groupOf I b ≤ groupOf I a := by
    unfold groupOf
    have : (weightValues I).filter (fun u => I.w b < u) ⊆ (weightValues I).filter (fun u => I.w a < u) := by
      intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_of_le_of_lt hle hu.2⟩
    have := Finset.card_le_card this
    omega
  omega

end ChoresWMMS.Grp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C1

open Finset

variable {n m : ℕ} [NeZero n]

/-- Every group index `1 ≤ r ≤ k` is the group of some agent. -/
theorem exists_groupOf (I : Instance (Fin n) (Fin m)) (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) : ∃ b, groupOf I b = r := by
  set s := weightValues I
  have hk : numGroups I = s.card := rfl
  set idx : Fin s.card := ⟨numGroups I - r, by omega⟩
  set x := s.orderEmbOfFin rfl idx
  have hx : x ∈ s := orderEmbOfFin_mem s rfl _
  obtain ⟨b, -, hb⟩ : ∃ b ∈ (univ : Finset (Fin n)), I.w b = x := by
    simpa [s, weightValues] using hx
  refine ⟨b, ?_⟩
  have hr := Grp.rank_orderEmb s idx
  have hc := Grp.card_lt_add_card_gt s x hx
  unfold groupOf
  rw [hb]
  show 1 + (s.filter (fun u => x < u)).card = r
  have hr' : (s.filter (· < x)).card = numGroups I - r := hr
  have hc' : (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = numGroups I := hc
  omega

theorem groupOf_lt_iff (I : Instance (Fin n) (Fin m)) (a b : Fin n) :
    groupOf I a < groupOf I b ↔ I.w b < I.w a := by
  constructor
  · exact Grp.w_lt_of_groupOf_lt I a b
  · intro h
    unfold groupOf
    have hsub : (weightValues I).filter (fun u => I.w a < u) ⊂
        (weightValues I).filter (fun u => I.w b < u) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨I.w a, ?_, ?_⟩
        · simp [weightValues, h]
        · simp
      · intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans h hu.2⟩
    have := Finset.card_lt_card hsub
    omega

theorem sum_groupTotal (I : Instance (Fin n) (Fin m)) (r : ℕ) (b0 : Fin n)
    (hb0 : groupOf I b0 = r) :
    ∑ j ∈ Ico 1 r, groupTotal I j = ∑ b ∈ univ.filter (fun b => I.w b0 < I.w b), I.w b := by
  have hfil : univ.filter (fun b => I.w b0 < I.w b) =
      univ.filter (fun b => groupOf I b ∈ Ico 1 r) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    rw [← groupOf_lt_iff, hb0]
    have := (Grp.groupOf_le I b).1
    constructor
    · intro h; exact ⟨this, h⟩
    · intro h; exact h.2
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun b => groupOf I b ∈ Ico 1 r))
    (t := Ico 1 r) (g := groupOf I) (fun b hb => by simp only [mem_filter] at hb; exact hb.2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold groupTotal groupSize
  rw [Finset.filter_filter]
  have : (univ.filter fun b => groupOf I b ∈ Ico 1 r ∧ groupOf I b = j) =
      univ.filter fun b => groupOf I b = j := by
    ext b; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hj, h⟩
  rw [this]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mem_filter] at hb
  rw [Nat.cast_one, one_mul, ← hb.2, Grp.groupWeight_groupOf]

theorem claim_1_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (e : Fin m) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I)
    (he : threshold I r < (e.val + 1 : ℕ)) :
    I.v a e ≤ groupWeight I r := by
  obtain ⟨⟨hw, hv⟩, -, -, -, -, -, hido, hwm⟩ := hI
  obtain ⟨b0, hb0⟩ := exists_groupOf I r hr1 hrk
  have hu : groupWeight I r = I.w b0 := by rw [← hb0, Grp.groupWeight_groupOf]
  rw [hu]
  set u := I.w b0 with hu_def
  have hupos : 0 < u := hw b0
  by_contra hgt
  push Not at hgt
  -- a WMMS-defining partition with bundles within the weights
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I a A)
  have hun : unfairness I a P = 1 := by
    have h1 := hwm a
    unfold WMMS at h1
    rw [hP] at h1
    have := hw a
    field_simp at h1
    linarith
  have hPj : ∀ j, I.cost a (bundle P j) ≤ I.w j := by
    intro j
    have h := Finset.le_sup' (fun j => I.cost a (bundle P j) / I.w j) (mem_univ j)
    have h' : I.cost a (bundle P j) / I.w j ≤ unfairness I a P := h
    rw [hun, div_le_one (hw j)] at h'
    exact h'
  set T := univ.filter (fun e' : Fin m => e'.val ≤ e.val) with hT
  have hcardT : T.card = e.val + 1 := by
    have : T = Finset.Iic e := by
      ext e'; simp only [hT, mem_filter, mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    rw [this, Fin.card_Iic]
  have hbig : ∀ e' ∈ T, u < I.v a e' := by
    intro e' he'
    simp only [hT, mem_filter, mem_univ, true_and] at he'
    exact lt_of_lt_of_le hgt (hido a (show e' ≤ e from Fin.le_def.mpr he'))
  have hinP : ∀ e' ∈ T, u < I.w (P e') := by
    intro e' he'
    have h1 : I.v a e' ≤ I.cost a (bundle P (P e')) :=
      Finset.single_le_sum (fun x _ => hv a x) (by simp [bundle])
    linarith [hbig e' he', hPj (P e')]
  -- upper bound
  have hup : ∑ e' ∈ T, I.v a e' ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
    calc ∑ e' ∈ T, I.v a e'
        ≤ ∑ e' ∈ univ.filter (fun e' => u < I.w (P e')), I.v a e' := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e' he'; simp only [mem_filter, mem_univ, true_and]; exact hinP e' he'
          · intro x _ _; exact hv a x
      _ = ∑ j ∈ univ.filter (fun j => u < I.w j), I.cost a (bundle P j) := by
          unfold Instance.cost bundle
          rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun e' => u < I.w (P e')))
            (t := univ.filter (fun j => u < I.w j)) (g := P)
            (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx)]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          apply Finset.sum_congr
          · ext x; simp only [mem_filter, mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨h ▸ hj, h⟩
          · intro _ _; rfl
      _ ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j :=
          Finset.sum_le_sum (fun j _ => hPj j)
  have hsumW := sum_groupTotal I r b0 hb0
  have hthr : threshold I r * u = ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
    unfold threshold
    rw [hu, hsumW, div_mul_cancel₀ _ hupos.ne']
  -- lower bound
  have hlow : (e.val + 1 : ℝ) * u < ∑ e' ∈ T, I.v a e' := by
    have hT0 : T.Nonempty := ⟨e, by simp [hT]⟩
    have := Finset.sum_lt_sum_of_nonempty hT0 (fun e' he' => hbig e' he')
    rw [Finset.sum_const, hcardT, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have : (e.val + 1 : ℝ) * u ≤ threshold I r * u := by
    rw [hthr]; linarith
  have h2 : threshold I r < (e.val + 1 : ℝ) := by exact_mod_cast he
  nlinarith

end ChoresWMMS.C1

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C6

open Finset

variable {n m : ℕ} [NeZero n]

theorem groupWeight_lt (I : Instance (Fin n) (Fin m)) {q q' : ℕ} (h1 : 1 ≤ q) (hqq : q < q')
    (hq' : q' ≤ numGroups I) : groupWeight I q' < groupWeight I q := by
  obtain ⟨b, hb⟩ := C1.exists_groupOf I q h1 (by omega)
  obtain ⟨b', hb'⟩ := C1.exists_groupOf I q' (by omega) hq'
  rw [← hb, ← hb', Grp.groupWeight_groupOf, Grp.groupWeight_groupOf]
  exact Grp.w_lt_of_groupOf_lt I b b' (by omega)

theorem groupWeight_anti (I : Instance (Fin n) (Fin m)) {q q' : ℕ} (h1 : 1 ≤ q) (hqq : q ≤ q')
    (hq' : q' ≤ numGroups I) : groupWeight I q' ≤ groupWeight I q := by
  rcases hqq.lt_or_eq with h | h
  · exact (groupWeight_lt I h1 h hq').le
  · rw [h]

theorem groupWeight_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) {q : ℕ} (h1 : 1 ≤ q)
    (hq : q ≤ numGroups I) : 0 < groupWeight I q := by
  obtain ⟨b, hb⟩ := C1.exists_groupOf I q h1 hq
  rw [← hb, Grp.groupWeight_groupOf]
  exact hv.1 b

/-- `W_1 + ⋯ + W_{q−1}` is the total weight of the agents of groups `< q`. -/
theorem sum_groupTotal_lt (I : Instance (Fin n) (Fin m)) (q : ℕ) :
    ∑ j ∈ Ico 1 q, groupTotal I j = ∑ b ∈ univ.filter (fun b => groupOf I b < q), I.w b := by
  have hfil : univ.filter (fun b => groupOf I b < q) =
      univ.filter (fun b => groupOf I b ∈ Ico 1 q) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    have := (Grp.groupOf_le I b).1
    constructor
    · intro h; exact ⟨this, h⟩
    · intro h; exact h.2
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun b => groupOf I b ∈ Ico 1 q))
    (t := Ico 1 q) (g := groupOf I) (fun b hb => by simp only [mem_filter] at hb; exact hb.2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold groupTotal groupSize
  rw [Finset.filter_filter]
  have : (univ.filter fun b => groupOf I b ∈ Ico 1 q ∧ groupOf I b = j) =
      univ.filter fun b => groupOf I b = j := by
    ext b; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hj, h⟩
  rw [this]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mem_filter] at hb
  rw [Nat.cast_one, one_mul, ← hb.2, Grp.groupWeight_groupOf]

/-- On a canonical instance `L_r` is a natural number. -/
theorem threshold_nat (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) : ∃ N : ℕ, threshold I r = N := by
  obtain ⟨⟨hw, hv⟩, -, -, hwd, -, -, -, -⟩ := hI
  obtain ⟨b0, hb0⟩ := C1.exists_groupOf I r hr1 hrk
  have hu : groupWeight I r = I.w b0 := by rw [← hb0, Grp.groupWeight_groupOf]
  unfold threshold
  rw [C1.sum_groupTotal I r b0 hb0, hu, Finset.sum_div]
  obtain ⟨p0, hp0⟩ := hwd b0
  have hw0 : 0 < I.w 0 := hw 0
  have key : ∀ b ∈ univ.filter (fun b => I.w b0 < I.w b), ∃ k : ℕ, I.w b / I.w b0 = k := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨pb, hpb⟩ := hwd b
    rw [hpb, hp0] at hb ⊢
    have hlt : pb < p0 := by
      by_contra hc
      push Not at hc
      have h2 : (2:ℝ) ^ p0 ≤ 2 ^ pb := pow_le_pow_right₀ (by norm_num) hc
      have h3 : I.w 0 / 2 ^ pb ≤ I.w 0 / 2 ^ p0 :=
        div_le_div_of_nonneg_left hw0.le (by positivity) h2
      linarith
    refine ⟨2 ^ (p0 - pb), ?_⟩
    have h4 : (2:ℝ) ^ p0 = 2 ^ pb * 2 ^ (p0 - pb) := by
      rw [← pow_add]; congr 1; omega
    rw [h4]
    push_cast
    field_simp
  choose! f hf using key
  refine ⟨∑ b ∈ univ.filter (fun b => I.w b0 < I.w b), f b, ?_⟩
  push_cast
  exact Finset.sum_congr rfl hf

theorem proxy_ge (I : Instance (Fin n) (Fin m)) (r q h : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hqk : q ≤ numGroups I)
    (hh : (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) :
    groupWeight I q ≤ proxyCost I r h := by
  unfold proxyCost
  simp only
  have hmem : q ∈ (Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
    simp only [mem_filter, mem_Icc]; exact ⟨⟨hrq, hqk⟩, hh⟩
  split_ifs with hS
  · have hmin := Finset.min'_le _ q hmem
    have hm := Finset.min'_mem _ hS
    simp only [mem_filter, mem_Icc] at hm
    exact groupWeight_anti I (by omega) hmin hqk
  · exact absurd ⟨q, hmem⟩ hS

theorem proxy_le (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r h : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) :
    0 ≤ proxyCost I r h ∧ proxyCost I r h ≤ groupWeight I r := by
  unfold proxyCost
  simp only
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    simp only [mem_filter, mem_Icc] at hm
    exact ⟨(groupWeight_pos I hv (by omega) hm.1.2).le, groupWeight_anti I hr1 hm.1.1 hm.1.2⟩
  · exact ⟨le_refl 0, (groupWeight_pos I hv hr1 hrk).le⟩

/-- If `v*_r(e_h) < w_r`, then `h` lies beyond the block of some group `q ≥ r`, and the agents
whose weight exceeds `v*_r(e_h)` are exactly those of groups `≤ q`. -/
theorem proxy_struct (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r h : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) (hlt : proxyCost I r h < groupWeight I r) :
    ∃ q, r ≤ q ∧ q ≤ numGroups I ∧
      threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ) < h ∧
      ∀ b, proxyCost I r h < I.w b ↔ groupOf I b < q + 1 := by
  unfold proxyCost at hlt ⊢
  simp only at hlt ⊢
  split_ifs at hlt ⊢ with hS
  · set q' := ((Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ))).min' hS with hq'
    have hm := Finset.min'_mem _ hS
    rw [← hq'] at hm
    simp only [mem_filter, mem_Icc] at hm
    have hne : q' ≠ r := by
      intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
    refine ⟨q' - 1, by omega, by omega, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      have hmem : q' - 1 ∈ (Icc r (numGroups I)).filter (fun q =>
          (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
        simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hc⟩
      have := Finset.min'_le _ _ hmem
      rw [← hq'] at this
      omega
    · intro b
      obtain ⟨b', hb'⟩ := C1.exists_groupOf I q' (by omega) hm.1.2
      rw [← hb', Grp.groupWeight_groupOf]
      have := C1.groupOf_lt_iff I b b'
      rw [hb'] at this
      rw [← this]
      omega
  · refine ⟨numGroups I, hrk, le_rfl, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      exact hS ⟨numGroups I, by simp only [mem_filter, mem_Icc]; exact ⟨⟨hrk, le_rfl⟩, hc⟩⟩
    · intro b
      have := (Grp.groupOf_le I b).2
      have := hv.1 b
      constructor
      · intro _; omega
      · intro _; assumption

theorem proxy_block (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r L : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) (hL : threshold I r = L) :
    ∀ q, r ≤ q → q ≤ numGroups I →
      (L : ℝ) * groupWeight I r + ∑ s ∈ Icc r q, groupTotal I s ≤
        ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h := by
  intro q hrq
  induction q, hrq using Nat.le_induction with
  | base =>
    intro hk
    rw [Finset.Icc_self, sum_singleton, sum_singleton]
    have hall : ∀ h ∈ Ioc 0 (L + groupSize I r), groupWeight I r ≤ proxyCost I r h := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_ge I r r h hr1 le_rfl hk
      rw [hL, Icc_self, sum_singleton]
      exact_mod_cast hh.2
    have := Finset.card_nsmul_le_sum _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at this
    unfold groupTotal
    push_cast at this ⊢
    have e : (Ioc 0 (L + groupSize I r)).sum (proxyCost I r) =
        ∑ h ∈ Ioc 0 (L + groupSize I r), proxyCost I r h := rfl
    linarith
  | succ q hrq ih =>
    intro hk
    have ih' := ih (by omega)
    set S := ∑ s ∈ Icc r q, groupSize I s with hSdef
    have hS1 : ∑ s ∈ Icc r (q + 1), groupSize I s = S + groupSize I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hS2 : ∑ s ∈ Icc r (q + 1), groupTotal I s =
        ∑ s ∈ Icc r q, groupTotal I s + groupTotal I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hidx : L + (S + groupSize I (q + 1)) = (L + S) + groupSize I (q + 1) := by ring
    rw [hS1, hS2, hidx]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (L + S)) (Nat.le_add_right _ _)]
    have hall : ∀ h ∈ Ioc (L + S) (L + S + groupSize I (q + 1)),
        groupWeight I (q + 1) ≤ proxyCost I r h := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_ge I r (q + 1) h hr1 (by omega) hk
      rw [hL, Finset.sum_Icc_succ_top (by omega)]
      have : (h : ℝ) ≤ ((L + S + groupSize I (q + 1) : ℕ) : ℝ) := by exact_mod_cast hh.2
      push_cast at this
      rw [hSdef] at this
      push_cast at this
      linarith
    have := Finset.card_nsmul_le_sum _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul] at this
    have hc : ((L + S + groupSize I (q + 1) - (L + S) : ℕ) : ℝ) = groupSize I (q + 1) := by
      congr 1; omega
    rw [hc] at this
    unfold groupTotal
    unfold groupTotal at ih'
    linarith

theorem V_succ (I : Instance (Fin n) (Fin m)) (a : Fin n) (j : ℕ) (hj : j < m) :
    I.cost a (itemInterval 1 (j + 1)) = I.cost a (itemInterval 1 j) + I.v a ⟨j, hj⟩ := by
  have h : (itemInterval 1 (j + 1) : Finset (Fin m)) = insert ⟨j, hj⟩ (itemInterval 1 j) := by
    ext e
    simp only [itemInterval, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hn : (⟨j, hj⟩ : Fin m) ∉ (itemInterval 1 j : Finset (Fin m)) := by
    simp [itemInterval]
  unfold Instance.cost
  rw [h, sum_insert hn]
  ring

theorem V_split (I : Instance (Fin n) (Fin m)) (a : Fin n) (d j : ℕ) (hdj : d ≤ j) :
    I.cost a (itemInterval (d + 1) j) =
      I.cost a (itemInterval 1 j) - I.cost a (itemInterval 1 d) := by
  have h := Finset.sum_filter_add_sum_filter_not (itemInterval 1 j)
    (fun e : Fin m => e.val + 1 ≤ d) (I.v a)
  have h1 : (itemInterval 1 j).filter (fun e : Fin m => e.val + 1 ≤ d) =
      (itemInterval 1 d : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  have h2 : (itemInterval 1 j).filter (fun e : Fin m => ¬ (e.val + 1 ≤ d)) =
      (itemInterval (d + 1) j : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  unfold Instance.cost
  rw [h1, h2] at h
  linarith

theorem P_split (I : Instance (Fin n) (Fin m)) (r d j : ℕ) (hdj : d ≤ j) :
    proxySum I r (d + 1) j = proxySum I r 1 j - proxySum I r 1 d := by
  unfold proxySum
  have e1 : (Icc 1 j : Finset ℕ) = Ioc 0 j := by ext; simp only [mem_Icc, mem_Ioc]; omega
  have e2 : (Icc 1 d : Finset ℕ) = Ioc 0 d := by ext; simp only [mem_Icc, mem_Ioc]; omega
  have e3 : (Icc (d + 1) j : Finset ℕ) = Ioc d j := by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [e1, e2, e3, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le d) hdj]
  ring

theorem P_succ (I : Instance (Fin n) (Fin m)) (r j : ℕ) :
    proxySum I r 1 (j + 1) = proxySum I r 1 j + proxyCost I r (j + 1) := by
  unfold proxySum
  exact Finset.sum_Icc_succ_top (by omega) _

/-- Capacity: if `v_a(e) > u`, the items `e_1, …, e` fit only into the WMMS bins of the agents
heavier than `u`, so they cost `a` at most the total weight of those agents. -/
theorem capacity (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (a : Fin n) (e : Fin m)
    (u : ℝ) (hgt : u < I.v a e) :
    I.cost a (itemInterval 1 (e.val + 1)) ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
  obtain ⟨⟨hw, hv⟩, -, -, -, -, -, hido, hwm⟩ := hI
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I a A)
  have hun : unfairness I a P = 1 := by
    have h1 := hwm a
    unfold WMMS at h1
    rw [hP] at h1
    have := hw a
    field_simp at h1
    linarith
  have hPj : ∀ j, I.cost a (bundle P j) ≤ I.w j := by
    intro j
    have h := Finset.le_sup' (fun j => I.cost a (bundle P j) / I.w j) (mem_univ j)
    have h' : I.cost a (bundle P j) / I.w j ≤ unfairness I a P := h
    rw [hun, div_le_one (hw j)] at h'
    exact h'
  set T := (itemInterval 1 (e.val + 1) : Finset (Fin m)) with hT
  have hbig : ∀ e' ∈ T, u < I.v a e' := by
    intro e' he'
    simp only [hT, itemInterval, mem_filter, mem_univ, true_and] at he'
    exact lt_of_lt_of_le hgt (hido a (show e' ≤ e from Fin.le_def.mpr (by omega)))
  have hinP : ∀ e' ∈ T, u < I.w (P e') := by
    intro e' he'
    have h1 : I.v a e' ≤ I.cost a (bundle P (P e')) :=
      Finset.single_le_sum (fun x _ => hv a x) (by simp [bundle])
    linarith [hbig e' he', hPj (P e')]
  unfold Instance.cost
  calc ∑ e' ∈ T, I.v a e'
      ≤ ∑ e' ∈ univ.filter (fun e' => u < I.w (P e')), I.v a e' := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e' he'; simp only [mem_filter, mem_univ, true_and]; exact hinP e' he'
        · intro x _ _; exact hv a x
    _ = ∑ j ∈ univ.filter (fun j => u < I.w j), I.cost a (bundle P j) := by
        unfold Instance.cost bundle
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun e' => u < I.w (P e')))
          (t := univ.filter (fun j => u < I.w j)) (g := P)
          (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx)]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        apply Finset.sum_congr
        · ext x; simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨h ▸ hj, h⟩
        · intro _ _; rfl
    _ ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j :=
        Finset.sum_le_sum (fun j _ => hPj j)

theorem le_of_gt_lastAbove' (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) (e : Fin m)
    (he : lastAbove I a u + 1 ≤ e.val + 1) : I.v a e ≤ u := by
  by_contra hlt
  push Not at hlt
  have : e.val + 1 ≤ lastAbove I a u := by
    unfold lastAbove
    exact Finset.le_sup (f := fun e : Fin m => e.val + 1) (by simp [hlt])
  omega

theorem lt_of_le_lastAbove (I : Instance (Fin n) (Fin m)) (hido : ∀ i, Antitone (I.v i))
    (a : Fin n) (u : ℝ) (e : Fin m) (he : e.val + 1 ≤ lastAbove I a u) : u < I.v a e := by
  have hne : (univ.filter fun e : Fin m => u < I.v a e).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : lastAbove I a u = 0 := by unfold lastAbove; rw [hne]; rfl
    omega
  obtain ⟨e', he', hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun e : Fin m => e.val + 1)
  simp only [mem_filter, mem_univ, true_and] at he'
  have hsup' : lastAbove I a u = e'.val + 1 := hsup
  have : e ≤ e' := by rw [Fin.le_def]; omega
  exact lt_of_lt_of_le he' (hido a this)

theorem claim_6_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (j : ℕ) (hj : lastAbove I a (groupWeight I (groupOf I a)) < j) (hjm : j ≤ m) :
    I.cost a (itemInterval (lastAbove I a (groupWeight I (groupOf I a)) + 1) j) ≤
      proxySum I (groupOf I a) (lastAbove I a (groupWeight I (groupOf I a)) + 1) j := by
  have hI' := hI
  obtain ⟨hval, -, -, -, -, -, hido, -⟩ := hI'
  obtain ⟨hr1, hrk⟩ := Grp.groupOf_le I a
  set r := groupOf I a with hr
  set u := groupWeight I r with hu
  set d := lastAbove I a u with hd
  have hdm : d ≤ m := by
    rw [hd]; unfold lastAbove
    apply Finset.sup_le
    intro e _
    omega
  obtain ⟨L, hL⟩ := threshold_nat I hI r hr1 hrk
  have hpre : ∀ i, i ≤ d → proxySum I r 1 i ≤ I.cost a (itemInterval 1 i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : (itemInterval 1 0 : Finset (Fin m)) = ∅ := by
        ext e; simp [itemInterval]
      simp [proxySum, Instance.cost, h0]
    | succ i ih =>
      intro hi
      rw [V_succ I a i (by omega), P_succ]
      have h1 := lt_of_le_lastAbove I hido a u ⟨i, by omega⟩ (by simp only; omega)
      have h2 := (proxy_le I hval r (i + 1) hr1 hrk).2
      linarith [ih (by omega)]
  have hmain : ∀ i, d ≤ i → i ≤ m →
      I.cost a (itemInterval 1 i) - proxySum I r 1 i ≤
        I.cost a (itemInterval 1 d) - proxySum I r 1 d := by
    intro i hdi
    induction i, hdi using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ i hdi ih =>
      intro him
      have ih' := ih (by omega)
      by_cases hc : I.v a ⟨i, by omega⟩ ≤ proxyCost I r (i + 1)
      · rw [V_succ I a i (by omega), P_succ]
        linarith
      · push Not at hc
        have hle : I.v a ⟨i, by omega⟩ ≤ u :=
          le_of_gt_lastAbove' I a u ⟨i, by omega⟩ (by simp only; omega)
        obtain ⟨q, hrq, hqk, hcq, hiff⟩ :=
          proxy_struct I hval r (i + 1) hr1 hrk (by linarith)
        have hcap : I.cost a (itemInterval 1 (i + 1)) ≤
            ∑ b ∈ univ.filter (fun b => proxyCost I r (i + 1) < I.w b), I.w b :=
          capacity I hI a ⟨i, by omega⟩ (proxyCost I r (i + 1)) hc
        have hfil : univ.filter (fun b => proxyCost I r (i + 1) < I.w b) =
            univ.filter (fun b => groupOf I b < q + 1) := by
          ext b; simp only [mem_filter, mem_univ, true_and]; exact hiff b
        rw [hfil, ← sum_groupTotal_lt] at hcap
        have hblk := proxy_block I hval r L hr1 hrk hL q hrq hqk
        have hupos : 0 < u := groupWeight_pos I hval hr1 hrk
        have hsplit : ∑ s ∈ Ico 1 (q + 1), groupTotal I s =
            L * u + ∑ s ∈ Icc r q, groupTotal I s := by
          rw [← Finset.sum_Ico_consecutive _ hr1 (by omega : r ≤ q + 1)]
          have h1 : ∑ s ∈ Ico 1 r, groupTotal I s = L * u := by
            have h2 : threshold I r * u = ∑ s ∈ Ico 1 r, groupTotal I s := by
              unfold threshold; rw [← hu, div_mul_cancel₀ _ hupos.ne']
            rw [← h2, hL]
          rw [h1]
          congr 1
        have hC : L + ∑ s ∈ Icc r q, groupSize I s ≤ i + 1 := by
          have h3 : ((L + ∑ s ∈ Icc r q, groupSize I s : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) := by
            push_cast
            rw [hL] at hcq
            push_cast at hcq
            linarith
          have := Nat.cast_lt.mp h3
          omega
        have hmono : ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h ≤
            proxySum I r 1 (i + 1) := by
          unfold proxySum
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; simp only [mem_Ioc, mem_Icc] at hx ⊢; omega
          · intro x _ _; exact (proxy_le I hval r x hr1 hrk).1
        have hd' := hpre d le_rfl
        linarith
  rw [V_split I a d j hj.le, P_split I r d j hj.le]
  have := hmain j hj.le hjm
  linarith

end ChoresWMMS.C6

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C7

open Finset

variable {n m : ℕ} [NeZero n]

/-- Past the block of group `q' − 1`, the proxy cost is at most `w_{q'}`. -/
theorem proxy_le_after (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r q' h : ℕ) (hr1 : 1 ≤ r)
    (hrq : r < q') (hqk : q' ≤ numGroups I)
    (hh : threshold I r + ∑ s ∈ Icc r (q' - 1), (groupSize I s : ℝ) < h) :
    proxyCost I r h ≤ groupWeight I q' := by
  unfold proxyCost
  simp only
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    set q0 := ((Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ))).min' hS with hq0
    simp only [mem_filter, mem_Icc] at hm
    have hge : q' ≤ q0 := by
      by_contra hc
      push Not at hc
      have hsub : ∑ s ∈ Icc r q0, (groupSize I s : ℝ) ≤ ∑ s ∈ Icc r (q' - 1), (groupSize I s : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by intro x hx; simp only [mem_Icc] at hx ⊢; omega)
          (fun _ _ _ => Nat.cast_nonneg _)
      linarith [hm.2]
    exact C6.groupWeight_anti I (by omega) hge hm.1.2
  · exact (C6.groupWeight_pos I hv (by omega) hqk).le

/-- Upper block sums: `v*_r([1, C_q]) ≤ L_r w_r + W_r + ⋯ + W_q`. -/
theorem proxy_block_le (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r L : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) (hL : threshold I r = L) :
    ∀ q, r ≤ q → q ≤ numGroups I →
      ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h ≤
        (L : ℝ) * groupWeight I r + ∑ s ∈ Icc r q, groupTotal I s := by
  intro q hrq
  induction q, hrq using Nat.le_induction with
  | base =>
    intro hk
    rw [Finset.Icc_self, sum_singleton, sum_singleton]
    have hall : ∀ h ∈ Ioc 0 (L + groupSize I r), proxyCost I r h ≤ groupWeight I r :=
      fun h _ => (C6.proxy_le I hv r h hr1 hrk).2
    have := Finset.sum_le_card_nsmul _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at this
    unfold groupTotal
    push_cast at this ⊢
    linarith
  | succ q hrq ih =>
    intro hk
    have ih' := ih (by omega)
    set S := ∑ s ∈ Icc r q, groupSize I s with hSdef
    have hS1 : ∑ s ∈ Icc r (q + 1), groupSize I s = S + groupSize I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hS2 : ∑ s ∈ Icc r (q + 1), groupTotal I s =
        ∑ s ∈ Icc r q, groupTotal I s + groupTotal I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hidx : L + (S + groupSize I (q + 1)) = (L + S) + groupSize I (q + 1) := by ring
    rw [hS1, hS2, hidx]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (L + S)) (Nat.le_add_right _ _)]
    have hall : ∀ h ∈ Ioc (L + S) (L + S + groupSize I (q + 1)),
        proxyCost I r h ≤ groupWeight I (q + 1) := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_le_after I hv r (q + 1) h hr1 (by omega) hk
      rw [hL, Nat.add_sub_cancel]
      have : ((L + S : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
      push_cast at this
      rw [hSdef] at this
      push_cast at this
      linarith
    have := Finset.sum_le_card_nsmul _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul] at this
    have hc : ((L + S + groupSize I (q + 1) - (L + S) : ℕ) : ℝ) = groupSize I (q + 1) := by
      congr 1; omega
    rw [hc] at this
    unfold groupTotal
    unfold groupTotal at ih'
    linarith

theorem claim_7_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (r₁ r₂ : ℕ) (h1 : 1 ≤ r₁) (h12 : r₁ < r₂) (h2 : r₂ ≤ numGroups I) :
    proxySum I r₁ 1 ⌊threshold I r₂⌋₊ ≤
        cappedProxySum I r₁ 1 ⌊threshold I r₂⌋₊ (groupWeight I r₂) ∧
      cappedProxySum I r₁ 1 ⌊threshold I r₂⌋₊ (groupWeight I r₂) <
        3 * ∑ s ∈ Ico 1 r₂, groupTotal I s := by
  have hval : I.Valid := hI.1
  constructor
  · unfold proxySum cappedProxySum
    exact Finset.sum_le_sum (fun h _ => le_max_left _ _)
  obtain ⟨L2, hL2⟩ := C6.threshold_nat I hI r₂ (by omega) h2
  obtain ⟨L1, hL1⟩ := C6.threshold_nat I hI r₁ h1 (by omega)
  have hfl : ⌊threshold I r₂⌋₊ = L2 := by rw [hL2, Nat.floor_natCast]
  rw [hfl]
  set u := groupWeight I r₂ with hu
  have hupos : 0 < u := C6.groupWeight_pos I hval (by omega) h2
  set X := ∑ s ∈ Ico 1 r₂, groupTotal I s with hX
  -- L_{r₂} w_{r₂} = X
  have hLu : (L2 : ℝ) * u = X := by
    have : threshold I r₂ * u = X := by
      unfold threshold; rw [← hu, div_mul_cancel₀ _ hupos.ne']
    rw [← this, hL2]
  -- C = C_{r₂ − 1}
  set C := L1 + ∑ s ∈ Icc r₁ (r₂ - 1), groupSize I s with hC
  have hpt : ∀ h ∈ Icc 1 L2, max (proxyCost I r₁ h) u ≤
      u + (if h ≤ C then proxyCost I r₁ h else 0) := by
    intro h _
    have hp := C6.proxy_le I hval r₁ h h1 (by omega)
    split_ifs with hh
    · rw [max_le_iff]; constructor <;> linarith [hp.1]
    · have : proxyCost I r₁ h ≤ u := by
        apply proxy_le_after I hval r₁ r₂ h h1 h12 h2
        have : ((C : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : C < h)
        rw [hC] at this
        push_cast at this
        rw [hL1]
        linarith
      rw [max_le_iff]; constructor <;> linarith
  have hsum1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum1
  have hsum2 : ∑ h ∈ Icc 1 L2, (if h ≤ C then proxyCost I r₁ h else 0) ≤
      ∑ h ∈ Ioc 0 C, proxyCost I r₁ h := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp only [mem_filter, mem_Icc, mem_Ioc] at hx ⊢; omega
    · intro x _ _; exact (C6.proxy_le I hval r₁ x h1 (by omega)).1
  have hblk := proxy_block_le I hval r₁ L1 h1 (by omega) hL1 (r₂ - 1) (by omega) (by omega)
  -- L_{r₁} w_{r₁} + W_{r₁} + ⋯ + W_{r₂−1} = X
  have hsplit : (L1 : ℝ) * groupWeight I r₁ + ∑ s ∈ Icc r₁ (r₂ - 1), groupTotal I s = X := by
    have hw1 : 0 < groupWeight I r₁ := C6.groupWeight_pos I hval h1 (by omega)
    have h3 : threshold I r₁ * groupWeight I r₁ = ∑ s ∈ Ico 1 r₁, groupTotal I s := by
      unfold threshold; rw [div_mul_cancel₀ _ hw1.ne']
    rw [hL1] at h3
    rw [h3, hX, ← Finset.sum_Ico_consecutive _ h1 h12.le]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp only [mem_Icc, mem_Ico]; omega
  -- X > 0
  have hXpos : 0 < X := by
    rw [hX, C6.sum_groupTotal_lt]
    obtain ⟨b, hb⟩ := C1.exists_groupOf I 1 le_rfl (by omega)
    apply Finset.sum_pos (fun b _ => hval.1 b)
    exact ⟨b, by simp only [mem_filter, mem_univ, true_and]; omega⟩
  have hcap : cappedProxySum I r₁ 1 L2 u = ∑ h ∈ Icc 1 L2, max (proxyCost I r₁ h) u := rfl
  rw [hcap]
  have : (((L2 + 1 - 1 : ℕ)) : ℝ) = L2 := by congr 1
  rw [this] at hsum1
  linarith
end ChoresWMMS.C7

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (r₁ r₂ : ℕ) (h1 : 1 ≤ r₁) (h12 : r₁ < r₂) (h2 : r₂ ≤ numGroups I) :
    proxySum I r₁ 1 ⌊threshold I r₂⌋₊ ≤
        cappedProxySum I r₁ 1 ⌊threshold I r₂⌋₊ (groupWeight I r₂) ∧
      cappedProxySum I r₁ 1 ⌊threshold I r₂⌋₊ (groupWeight I r₂) <
        3 * ∑ s ∈ Finset.Ico 1 r₂, groupTotal I s :=
  C7.claim_7_main I hI r₁ r₂ h1 h12 h2
