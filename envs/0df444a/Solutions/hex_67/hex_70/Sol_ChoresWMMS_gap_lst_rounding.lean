-- Prove2me | solution 1 for ChoresWMMS.gap_lst_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:50:28.683574+00:00
-- url     : https://prove2.me/submissions/6c9781ad-98ea-4161-ad2f-948a5f66d359

import Theorems.hex_ba.hex_5f.Thm_ChoresWMMS_gap_vertex_local_sparsity

open Finset

theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (T b : Fin n → ℝ) (elig : Fin n → Fin m → Prop)
    (hv : ∀ i j, 0 ≤ v i j) (hb0 : ∀ i, 0 ≤ b i) (hb : ∀ i j, elig i j → v i j ≤ b i)
    (hne : ∃ y : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)) :
    ∃ σ : Fin m → Fin n, (∀ j, elig (σ j) j) ∧
      ∀ i, ∑ j ∈ Finset.univ.filter (fun j => σ j = i), v i j ≤ T i + b i := by
  classical
  set P := {y : Fin n → Fin m → ℝ | (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)} with hP
  have hclosed : IsClosed P := by
    have e : P = (⋂ i, ⋂ j, {y : Fin n → Fin m → ℝ | 0 ≤ y i j}) ∩
        (⋂ i, ⋂ j, {y : Fin n → Fin m → ℝ | ¬ elig i j → y i j = 0}) ∩
        (⋂ j, {y : Fin n → Fin m → ℝ | ∑ i, y i j = 1}) ∩
        (⋂ i, {y : Fin n → Fin m → ℝ | ∑ j, v i j * y i j ≤ T i}) := by
      ext y; simp [hP, Set.mem_iInter, and_assoc]
    rw [e]
    refine ((IsClosed.inter (IsClosed.inter ?_ ?_) ?_)).inter ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const (by fun_prop)
    · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      by_cases h : elig i j
      · simp [h]
      · simp only [h, not_false_eq_true, forall_const]
        exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hbdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun y hy => ?_⟩
    obtain ⟨h0, -, h1, -⟩ := hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 i j), ← h1 j]
    exact single_le_sum (f := fun i => y i j) (fun i _ => h0 i j) (mem_univ i)
  have hcomp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨x, hx⟩ := hcomp.extremePoints_nonempty hne
  have hloc := ChoresWMMS.gap_vertex_local_sparsity v T elig x hx
  obtain ⟨hx0, hxe, hx1, hxl⟩ := hx.1
  set t : Fin m → Finset (Fin n) := fun j => univ.filter (fun i => x i j ≠ 0) with ht
  have hmemt : ∀ i j, i ∈ t j ↔ x i j ≠ 0 := fun i j => by simp [ht]
  set Sp := univ.filter (fun j => 2 ≤ (t j).card) with hSp
  -- Hall's condition from local sparsity
  have hall : ∀ s : Finset {j // j ∈ Sp}, s.card ≤ (s.biUnion (fun j => t j.1)).card := by
    intro s
    set J := s.map (Function.Embedding.subtype _) with hJ
    set I := s.biUnion (fun j => t j.1) with hI
    have h1 := hloc I J
    have hsub : J.biUnion (fun j => (t j).image (fun i => (i, j))) ⊆
        univ.filter (fun p : Fin n × Fin m => p.1 ∈ I ∧ p.2 ∈ J ∧ x p.1 p.2 ≠ 0) := by
      intro p hp
      simp only [mem_biUnion, mem_image] at hp
      obtain ⟨j, hj, i, hi, rfl⟩ := hp
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, hj, (hmemt i j).mp hi⟩
      rw [hJ, mem_map] at hj
      obtain ⟨j', hj', rfl⟩ := hj
      exact mem_biUnion.mpr ⟨j', hj', hi⟩
    have hcard : (J.biUnion (fun j => (t j).image (fun i => (i, j)))).card = ∑ j ∈ J, (t j).card := by
      rw [card_biUnion]
      · refine sum_congr rfl (fun j _ => ?_)
        exact card_image_of_injective _ (fun a b h => by simpa using h)
      · intro j1 _ j2 _ hne'
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h⟩ := hp2
        exact hne' (congrArg Prod.snd h).symm
    have h2 : 2 * J.card ≤ ∑ j ∈ J, (t j).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum (fun j hj => ?_)
      rw [hJ, mem_map] at hj
      obtain ⟨j', _, rfl⟩ := hj
      exact (mem_filter.mp j'.2).2
    have h3 := card_le_card hsub
    have hJc : J.card = s.card := card_map _
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun j : {j // j ∈ Sp} => t j.1)).mp hall
  have hex : ∀ j, ∃ i, x i j ≠ 0 := by
    intro j
    by_contra h
    push Not at h
    have := hx1 j
    rw [sum_eq_zero (fun i _ => h i)] at this
    norm_num at this
  choose pick hpick using hex
  set σ : Fin m → Fin n := fun j => if h : j ∈ Sp then f ⟨j, h⟩ else pick j with hσ
  have hσx : ∀ j, x (σ j) j ≠ 0 := by
    intro j
    by_cases h : j ∈ Sp
    · simp only [hσ, dif_pos h]; exact (hmemt _ _).mp (hft ⟨j, h⟩)
    · simp only [hσ, dif_neg h]; exact hpick j
  have helig : ∀ j, elig (σ j) j := fun j => by
    by_contra h
    exact hσx j (hxe _ _ h)
  -- non-split items are integral
  have hint : ∀ j, j ∉ Sp → x (σ j) j = 1 := by
    intro j h
    have hσj : σ j = pick j := by simp only [hσ, dif_neg h]
    rw [hσj, ← hx1 j]
    symm
    apply sum_eq_single
    · intro i _ hi
      by_contra hxi
      apply h
      simp only [hSp, mem_filter, mem_univ, true_and]
      have : 1 < (t j).card := Finset.one_lt_card.mpr
        ⟨i, (hmemt i j).mpr hxi, pick j, (hmemt _ j).mpr (hpick j), hi⟩
      omega
    · intro h'; exact absurd (mem_univ _) h'
  refine ⟨σ, helig, fun i => ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (fun j => j ∈ Sp)]
  have hA : ∑ j ∈ (univ.filter (fun j => σ j = i)).filter (fun j => ¬ j ∈ Sp), v i j ≤ T i := by
    calc ∑ j ∈ (univ.filter (fun j => σ j = i)).filter (fun j => ¬ j ∈ Sp), v i j
        = ∑ j ∈ (univ.filter (fun j => σ j = i)).filter (fun j => ¬ j ∈ Sp), v i j * x i j := by
          refine sum_congr rfl (fun j hj => ?_)
          simp only [mem_filter, mem_univ, true_and] at hj
          have := hint j hj.2
          rw [hj.1] at this
          rw [this, mul_one]
      _ ≤ ∑ j, v i j * x i j :=
          sum_le_univ_sum_of_nonneg (fun j => mul_nonneg (hv i j) (hx0 i j))
      _ ≤ T i := hxl i
  have hB : ∑ j ∈ (univ.filter (fun j => σ j = i)).filter (fun j => j ∈ Sp), v i j ≤ b i := by
    set B := (univ.filter (fun j => σ j = i)).filter (fun j => j ∈ Sp) with hBdef
    have hcard : B.card ≤ 1 := by
      rw [card_le_one]
      intro a ha a' ha'
      simp only [hBdef, mem_filter, mem_univ, true_and] at ha ha'
      have e1 : σ a = f ⟨a, ha.2⟩ := by simp only [hσ, dif_pos ha.2]
      have e2 : σ a' = f ⟨a', ha'.2⟩ := by simp only [hσ, dif_pos ha'.2]
      have : f ⟨a, ha.2⟩ = f ⟨a', ha'.2⟩ := by rw [← e1, ← e2, ha.1, ha'.1]
      exact congrArg Subtype.val (hfinj this)
    have h1 : ∑ j ∈ B, v i j ≤ B.card • b i := by
      apply sum_le_card_nsmul
      intro j hj
      simp only [hBdef, mem_filter, mem_univ, true_and] at hj
      have := helig j
      rw [hj.1] at this
      exact hb i j this
    rw [nsmul_eq_mul] at h1
    have : (B.card : ℝ) * b i ≤ 1 * b i :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hb0 i)
    linarith
  linarith
