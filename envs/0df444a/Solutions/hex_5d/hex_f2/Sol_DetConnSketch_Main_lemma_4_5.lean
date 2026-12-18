-- Prove2me | solution 1 for DetConnSketch.Main.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:45:00.361237+00:00
-- url     : https://prove2.me/submissions/f6ee0257-76a7-47fa-8dc3-fb62a0d42cbd

import Mathlib

open Finset

-- A division-free binomial bound, so the entire union bound can be counted in ℕ.
private lemma choose_mul_pow_bound (m r : ℕ) :
    m.choose r * r ^ r ≤ (3 * m) ^ r := by
  have he : (r : ℝ) ^ r / r.factorial ≤ (3 : ℝ) ^ r := by
    calc
      _ ≤ Real.exp r := Real.pow_div_factorial_le_exp _ (by positivity) _
      _ = Real.exp 1 ^ r := by simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h : (m.choose r : ℝ) * (r : ℝ) ^ r ≤ (3 * (m : ℝ)) ^ r := by
    calc
      _ ≤ ((m : ℝ) ^ r / r.factorial) * (r : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r m) (by positivity)
      _ = ((r : ℝ) ^ r / r.factorial) * (m : ℝ) ^ r := by ring
      _ ≤ 3 ^ r * (m : ℝ) ^ r := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  exact_mod_cast h

-- For a fixed size s, at most 1/(n+1) of all maps send some s rows
-- (2k slots per row) into only r = sk buckets.
private lemma bad_count_bound {n m k s : ℕ} (hk : n + 1 ≤ 2 ^ k)
    (hs : 1 ≤ s) (hsn : s ≤ n) (hm : 12 * (s * k) ≤ m) :
    (n + 1) * (n.choose s * (m.choose (s * k) *
      ((s * k) ^ (s * (2 * k)) * m ^ (n * (2 * k) - s * (2 * k))))) ≤
      m ^ (n * (2 * k)) := by
  let r := s * k
  have hn : (n + 1) * n.choose s ≤ 4 ^ r := by
    have h : n + 1 ≤ (n + 1) ^ s := by
      simpa using Nat.pow_le_pow_right (show 0 < n + 1 by omega) hs
    calc
      _ ≤ (n + 1) ^ s * (n + 1) ^ s :=
        Nat.mul_le_mul h ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
      _ ≤ (2 ^ k) ^ s * (2 ^ k) ^ s :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hk _) (Nat.pow_le_pow_left hk _)
      _ = 4 ^ r := by rw [← pow_mul, mul_comm k s, ← mul_pow]; rfl
  have hslots : s * (2 * k) = r + r := by dsimp [r]; ring
  have hsmall : (n + 1) * n.choose s * (m.choose r * r ^ (s * (2 * k))) ≤
      m ^ (s * (2 * k)) := by
    rw [hslots, pow_add, pow_add]
    calc
      _ = ((n + 1) * n.choose s) * (m.choose r * r ^ r) * r ^ r := by ring
      _ ≤ 4 ^ r * (3 * m) ^ r * r ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (choose_mul_pow_bound m r))
      _ = (m * (12 * r)) ^ r := by rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ (m * m) ^ r := Nat.pow_le_pow_left (Nat.mul_le_mul_left m hm) _
      _ = _ := mul_pow _ _ _
  calc
    _ = ((n + 1) * n.choose s * (m.choose r * r ^ (s * (2 * k)))) *
        m ^ (n * (2 * k) - s * (2 * k)) := by simp only [r, mul_assoc]
    _ ≤ m ^ (s * (2 * k)) * m ^ (n * (2 * k) - s * (2 * k)) :=
      Nat.mul_le_mul_right _ hsmall
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Nat.mul_le_mul_right _ hsn)]

private lemma card_restricted_maps {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}
    (A : Finset α) (B : Finset (Fin m)) :
    (Fintype.piFinset (fun i : α => if i ∈ A then B else univ)).card =
      B.card ^ A.card * m ^ (Fintype.card α - A.card) := by
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_univ, Fintype.card_fin]
  rw [prod_ite (fun _ => B.card) (fun _ => m), filter_mem_eq_inter, univ_inter,
    filter_notMem_eq_sdiff, prod_const, prod_const, card_sdiff_of_subset (subset_univ _),
    card_univ]

private lemma exists_expanding_sets (n m k L : ℕ) (hk : n + 1 ≤ 2 ^ k)
    (hm : 12 * (L * k) ≤ m) (hmpos : 0 < m) :
    ∃ R : Fin n → Finset (Fin m), (∀ v, (R v).card ≤ 2 * k) ∧
      ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ L →
        S.card * k < (S.biUnion R).card := by
  let slots := Fin n × Fin (2 * k)
  let maps (S : Finset (Fin n)) (B : Finset (Fin m)) :=
    Fintype.piFinset (fun i : slots => if i ∈ S ×ˢ (univ : Finset (Fin (2 * k))) then B else univ)
  let bad (s : ℕ) :=
    ((univ : Finset (Fin n)).powersetCard s).biUnion fun S =>
      ((univ : Finset (Fin m)).powersetCard (s * k)).biUnion (maps S)
  let sizes := Icc 1 (min n L)
  let total := m ^ (n * (2 * k))
  have bound (s : ℕ) (hs : s ∈ sizes) : (n + 1) * (bad s).card ≤ total := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hs
    obtain ⟨hsn, hsL⟩ := le_min_iff.mp hhi
    have hr := (Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right k hsL)).trans hm
    refine le_trans (Nat.mul_le_mul_left _ ?_) (bad_count_bound hk hlo hsn hr)
    let count := (s * k) ^ (s * (2 * k)) * m ^ (n * (2 * k) - s * (2 * k))
    have hrow (S : Finset (Fin n)) (hS : S ∈ univ.powersetCard s) :
        (((univ : Finset (Fin m)).powersetCard (s * k)).biUnion (maps S)).card ≤
          m.choose (s * k) * count := by
      have hB (B : Finset (Fin m)) (hb : B ∈ univ.powersetCard (s * k)) :
          (maps S B).card ≤ count := by
        simp only [maps, slots, card_restricted_maps, card_product, card_univ,
          Fintype.card_fin, Fintype.card_prod, (mem_powersetCard.mp hS).2,
          (mem_powersetCard.mp hb).2, count, le_refl]
      simpa only [card_powersetCard, card_univ, Fintype.card_fin] using
        card_biUnion_le_card_mul _ _ _ hB
    simpa only [card_powersetCard, card_univ, Fintype.card_fin, bad, count] using
      card_biUnion_le_card_mul _ _ _ hrow
  have hfew : (sizes.biUnion bad).card < (univ : Finset (slots → Fin m)).card := by
    have hsum : (n + 1) * (sizes.biUnion bad).card ≤ sizes.card * total := by
      calc
        _ ≤ (n + 1) * ∑ s ∈ sizes, (bad s).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ s ∈ sizes, (n + 1) * (bad s).card := mul_sum _ _ _
        _ ≤ _ := by simpa only [smul_eq_mul] using sizes.sum_le_card_nsmul _ _ bound
    have hsize : sizes.card < n + 1 := by simp only [sizes, Nat.card_Icc]; omega
    have hlt := hsum.trans_lt (Nat.mul_lt_mul_of_pos_right hsize (show total > 0 by
      dsimp [total]; positivity))
    simpa only [slots, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      total] using (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hfew
  let R (v : Fin n) := univ.image fun i : Fin (2 * k) => f (v, i)
  refine ⟨R, fun v => card_image_le.trans (by simp), ?_⟩
  intro S hS hL
  by_contra! h
  have hr : S.card * k ≤ (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    have := Nat.mul_le_mul_right k hL
    omega
  obtain ⟨B, hB, _, hb⟩ := exists_subsuperset_card_eq (subset_univ _) h hr
  apply hf
  refine mem_biUnion.mpr ⟨S.card, mem_Icc.mpr ⟨card_pos.mpr hS,
    le_min (by simpa using S.card_le_univ) hL⟩, ?_⟩
  refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
  refine mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨subset_univ _, hb⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  rintro ⟨v, i⟩
  split_ifs with hi
  · exact hB (mem_biUnion.mpr ⟨v, (mem_product.mp hi).1, mem_image_of_mem _ (mem_univ i)⟩)
  · exact mem_univ _

-- More than half as many buckets as slots forces a bucket in just one row.
private lemma unique_bucket {n m k : ℕ} (R : Fin n → Finset (Fin m))
    (hdeg : ∀ v, (R v).card ≤ 2 * k) (S : Finset (Fin n))
    (hexp : S.card * k < (S.biUnion R).card) :
    ∃ j ∈ S.biUnion R, (S.filter fun v => j ∈ R v).card ≤ 1 := by
  by_contra! h
  have hle : (S.biUnion R).card * 2 ≤ S.card * (2 * k) :=
    card_mul_le_card_mul' (fun v j => j ∈ R v) (fun j hj => h j hj)
      (fun v _ => (card_le_card (show (S.biUnion R).bipartiteAbove
        (fun u j => j ∈ R u) v ⊆ R v from fun _ hj => (mem_filter.mp hj).2)).trans (hdeg v))
  rw [show S.card * (2 * k) = S.card * k * 2 by ring] at hle
  omega

-- Peel off a row, interpolate the rest, then adjust its private coordinate.
private lemma interpolate_rows {n m k L : ℕ} (R : Fin n → Finset (Fin m))
    (hdeg : ∀ v, (R v).card ≤ 2 * k)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ L →
      S.card * k < (S.biUnion R).card)
    (S : Finset (Fin n)) (hS : S.card ≤ L) (y : Fin n → ℝ) :
    ∃ w : Fin m → ℝ, ∀ v ∈ S, ∑ j ∈ R v, w j = y v := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨j, hj, huniq⟩ := unique_bucket R hdeg S (hexp S hne hS)
      obtain ⟨v, hv, hjv⟩ := mem_biUnion.mp hj
      obtain ⟨w, hw⟩ := ih (S.erase v) (erase_ssubset hv)
        ((card_le_card (erase_subset _ _)).trans hS)
      let d := y v - ∑ a ∈ R v, w a
      refine ⟨fun a => w a + if a = j then d else 0, fun u hu => ?_⟩
      rw [sum_add_distrib, sum_ite_eq' _ j (fun _ => d)]
      by_cases he : u = v
      · subst u
        rw [if_pos hjv]
        dsimp [d]
        ring
      · have hju : j ∉ R u := fun h =>
          he (card_le_one_iff.mp huniq (mem_filter.mpr ⟨hu, h⟩) (mem_filter.mpr ⟨hv, hjv⟩))
        rw [if_neg hju, add_zero, hw u (mem_erase.mpr ⟨he, hu⟩)]
    · exact ⟨0, fun v hv => (hne ⟨v, hv⟩).elim⟩

private lemma separate_rows {n m k t : ℕ} (R : Fin n → Finset (Fin m))
    (hdeg : ∀ v, (R v).card ≤ 2 * k)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 * t + 1 →
      S.card * k < (S.biUnion R).card)
    (U : Finset (Fin n)) (hU : U.card ≤ t) :
    ∃ w : Fin m → ℝ, ∀ v : Fin n,
      (v ∈ U → ∑ j ∈ R v, w j = 0) ∧ (v ∉ U → 0 < ∑ j ∈ R v, w j) := by
  let B := U.biUnion R
  let A := univ.filter fun v => R v ⊆ B
  -- Rows supported entirely on B can all be interpolated at once.
  have hA : A.card < 2 * t + 1 := by
    by_contra! h
    obtain ⟨S, hSA, hS⟩ := exists_subset_card_eq h
    have hsub : S.biUnion R ⊆ B :=
      biUnion_subset_iff_forall_subset.mpr fun v hv => (mem_filter.mp (hSA hv)).2
    have hex := hexp S (card_pos.mp (by omega)) hS.le
    have hbound : (S.biUnion R).card ≤ 2 * t * k := calc
      _ ≤ B.card := card_le_card hsub
      _ ≤ U.card * (2 * k) := card_biUnion_le_card_mul U R _ (fun v _ => hdeg v)
      _ ≤ t * (2 * k) := Nat.mul_le_mul_right _ hU
      _ = _ := by ring
    rw [hS, add_mul, one_mul] at hex
    omega
  obtain ⟨w, hw⟩ := interpolate_rows R hdeg hexp A hA.le
    (fun v => if v ∈ U then 0 else 1)
  -- A positive increment outside B leaves the interpolation on A unchanged.
  let M := ∑ j, |w j|
  let p (j : Fin m) := if j ∈ B then (0 : ℝ) else M + 1
  have hin (v : Fin n) (hv : R v ⊆ B) :
      ∑ j ∈ R v, (w j + p j) = if v ∈ U then 0 else 1 := by
    have hp : ∑ j ∈ R v, p j = 0 :=
      sum_eq_zero fun j hj => if_pos (hv hj)
    rw [sum_add_distrib, hp, add_zero, hw v (mem_filter.mpr ⟨mem_univ _, hv⟩)]
  refine ⟨fun j => w j + p j, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rw [hin v (subset_biUnion_of_mem R hv), if_pos hv]
  · by_cases h : R v ⊆ B
    · rw [hin v h, if_neg hv]
      exact zero_lt_one
    obtain ⟨j, hj, hjB⟩ := not_subset.mp h
    have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
    have hp : M + 1 ≤ ∑ a ∈ R v, p a := by
      have hnonneg (a : Fin m) (_ : a ∈ R v) : 0 ≤ p a := by
        unfold p
        split <;> positivity
      simpa only [p, if_neg hjB] using single_le_sum hnonneg hj
    have hneg : -(∑ a ∈ R v, w a) ≤ M :=
      (neg_le_abs _).trans ((abs_sum_le_sum_abs w _).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)))
    rw [sum_add_distrib]
    linarith

-- An all-ones column offsets the change from incidence vectors to signs.
private lemma encode_signs {n m : ℕ} (R : Fin n → Finset (Fin m)) :
    ∃ X : Matrix (Fin n) (Fin (m + 1)) ℤ, (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      ∀ w : Fin m → ℝ, ∃ h : Fin (m + 1) → ℝ, ∀ v,
        ∑ j, (X v j : ℝ) * h j = ∑ j ∈ R v, w j := by
  let X : Matrix (Fin n) (Fin (m + 1)) ℤ := Matrix.of fun v =>
    Fin.cons (α := fun _ : Fin (m + 1) => ℤ) 1 (fun j => if j ∈ R v then 1 else -1)
  refine ⟨X, ?_, ?_⟩
  · intro i j
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j =>
      simp only [X, Matrix.of_apply, Fin.cons_succ]
      split <;> simp
  · intro w
    refine ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (∑ j, w j / 2)
      (fun j => w j / 2), fun v => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [X, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul]
    rw [← sum_add_distrib]
    calc
      _ = ∑ j, if j ∈ R v then w j else 0 := by
        refine sum_congr rfl fun j _ => ?_
        split <;> norm_num <;> ring
      _ = _ := by rw [sum_ite_mem, univ_inter]

private lemma dimension_bound (n t : ℕ) (hn : n ≠ 0) :
    ((12 * ((2 * t + 1) * (Nat.log 2 (n + 2) + 1)) + 1 : ℕ) : ℝ) ≤
      73 * ((t : ℝ) + 1) * Real.log ((n : ℝ) + 2) ^ (73 : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show 3 ≤ n + 2 by omega)
  have hl : 1 ≤ Real.log ((n : ℝ) + 2) := by
    linarith [Real.log_le_log (by norm_num) h3, Real.log_three_gt_d9]
  have hp : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have hb := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hb
  have hk : (Nat.log 2 (n + 2) : ℝ) + 1 ≤ 3 * Real.log ((n : ℝ) + 2) := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  push_cast
  calc
    _ ≤ 12 * ((2 * ((t : ℝ) + 1)) * (3 * Real.log ((n : ℝ) + 2))) + 1 := by
      gcongr <;> linarith
    _ ≤ 73 * ((t : ℝ) + 1) * Real.log ((n : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hl (show (1 : ℝ) ≤ 73 by norm_num)

theorem solution:
    ∃ C : ℝ, 0 < C ∧ ∀ n t : ℕ, ∃ (D : ℕ) (X : Matrix (Fin n) (Fin D) ℤ),
      (D : ℝ) ≤ C * ((t : ℝ) + 1) * Real.log ((n : ℝ) + 2) ^ C ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      ∀ U : Finset (Fin n), U.card ≤ t →
        LinearIndependent ℝ (fun u : U => fun j : Fin D => (X u j : ℝ)) ∧
        ∃ h : Fin D → ℝ, ∀ v : Fin n,
          (v ∈ U → ∑ j, (X v j : ℝ) * h j = 0) ∧
          (v ∉ U → 0 < ∑ j, (X v j : ℝ) * h j) := by
  refine ⟨73, by norm_num, fun n t => ?_⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨0, 0, ?_, fun i => Fin.elim0 i,
      fun U _ => ⟨linearIndependent_empty_type, 0, fun v => Fin.elim0 v⟩⟩
    rw [Nat.cast_zero]
    positivity
  let k := Nat.log 2 (n + 2) + 1
  let m := 12 * ((2 * t + 1) * k)
  have hk : n + 1 ≤ 2 ^ k :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)).le
  obtain ⟨R, hdeg, hexp⟩ := exists_expanding_sets n m k (2 * t + 1) hk le_rfl
    (by dsimp [m, k]; positivity)
  obtain ⟨X, hsign, hencode⟩ := encode_signs R
  refine ⟨m + 1, X, dimension_bound n t hn, hsign, fun U hU => ⟨?_, ?_⟩⟩
  · let row (u : U) := fun j : Fin (m + 1) => (X u j : ℝ)
    have dual (u : U) : ∃ h : Fin (m + 1) → ℝ, ∀ v : U,
        row v ⬝ᵥ h = if v = u then 1 else 0 := by
      obtain ⟨w, hw⟩ := interpolate_rows R hdeg hexp U (by omega)
        (fun v => if v = u.val then 1 else 0)
      obtain ⟨h, hh⟩ := hencode w
      refine ⟨h, fun v => ?_⟩
      simpa only [row, dotProduct, Subtype.val_inj] using (hh v).trans (hw v v.property)
    choose g hg using dual
    have hdual (u v : U) : dotProductEquiv ℝ _ (g u) (row v) = if v = u then 1 else 0 := by
      change g u ⬝ᵥ row v = _
      rw [dotProduct_comm, hg]
    exact LinearIndependent.of_pairwise_dual_eq_zero_one row
      (fun u => dotProductEquiv ℝ _ (g u))
      (fun u v h => (hdual u v).trans (if_neg h.symm))
      (fun u => (hdual u u).trans (if_pos rfl))
  · obtain ⟨w, hw⟩ := separate_rows R hdeg hexp U hU
    obtain ⟨h, hh⟩ := hencode w
    exact ⟨h, fun v => by rw [hh v]; exact hw v⟩
