-- Prove2me | solution 1 for P07NormalizedRankTenNotEffectiveEight
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T15:12:18.417684+00:00
-- url     : https://prove2.me/submissions/f0842e4e-69a8-4cd7-9292-03424173dc20

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FourForm

private def rows : Fin 10 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩,
    ⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{1, 4}, by decide⟩,
    ⟨{1, 5}, by decide⟩]

private def cols : Fin 10 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩,
    ⟨{1, 5}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{0, 5}, by decide⟩,
    ⟨{0, 4}, by decide⟩]

/-- In the four-plus-four normal form, a nonzero `(2,2)` coefficient forces
    the exterior-pairing matrix of the four-form to have rank at least ten. -/
theorem normalized_mixed_coefficient_rank_at_least_ten
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (hnorm : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0) :
    10 ≤ (pairing g).rank := by
  classical
  have hA' : ∀ s : Finset (Fin 8), s = {0, 1, 2, 3} → g s = 1 := by
    intro s hs
    simpa only [hs] using hA
  have hAB' : ∀ s : Finset (Fin 8), s = {0, 1, 4, 5} → g s = 1 := by
    intro s hs
    simpa only [hs] using hAB
  have hsub : (pairing g).submatrix rows cols = (1 : Matrix (Fin 10) (Fin 10) (ZMod 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairing, rows, cols] <;>
      first
      | apply hA' <;> decide
      | apply hAB' <;> decide
      | apply hnorm <;> decide
  have h := Matrix.rank_submatrix_le (pairing g) rows cols
  rw [hsub, Matrix.rank_one] at h
  simpa using h

private def tripleRows : Fin 12 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩,
    ⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 6}, by decide⟩,
    ⟨{4, 5}, by decide⟩, ⟨{4, 6}, by decide⟩, ⟨{5, 6}, by decide⟩]

private def tripleCols : Fin 12 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩,
    ⟨{5, 6}, by decide⟩, ⟨{4, 6}, by decide⟩, ⟨{4, 5}, by decide⟩,
    ⟨{0, 6}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 4}, by decide⟩]

/-- In the same normal form, if every `(2,2)` coefficient vanishes but a
    `(1,3)` coefficient is nonzero, the pairing matrix has rank at least 12. -/
theorem normalized_triple_coefficient_rank_at_least_twelve
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hABBB : g {0, 4, 5, 6} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 → g s = 0) :
    12 ≤ (pairing g).rank := by
  classical
  have shape : ∀ i j : Fin 12,
      let a := (tripleRows i).1
      let b := (tripleCols j).1
      if i = j then
        Disjoint a b ∧ (a ∪ b = {0, 1, 2, 3} ∨ a ∪ b = {0, 4, 5, 6})
      else
        ¬Disjoint a b ∨
          (Disjoint a b ∧ (a ∪ b).card = 4 ∧
            (((a ∪ b) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 ∨
             ((a ∪ b) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2)) := by
    decide
  have hsub :
      (pairing g).submatrix tripleRows tripleCols = (1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) := by
    ext i j
    by_cases hij : i = j
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      rcases hh with ⟨hd, hAor⟩
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing, hd]
      rcases hAor with ha | ha
      · simpa only [ha] using hA
      · simpa only [ha] using hABBB
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing]
      rcases hh with hn | ⟨hd, hc, h3or2⟩
      · simp [hn]
      · simp only [hd, ↓reduceIte]
        rcases h3or2 with h3' | h2'
        · exact h3 _ hc h3'
        · exact h2 _ hc h2'
  have h := Matrix.rank_submatrix_le (pairing g) tripleRows tripleCols
  rw [hsub, Matrix.rank_one] at h
  simpa using h

/-- A mixed pair using one of the two inactive B directions in the normalized
    simple `(2,2)` block. -/
def radicalPair : Fin 4 → Fin 2 → Pair :=
  ![![⟨{0, 6}, by decide⟩, ⟨{0, 7}, by decide⟩],
    ![⟨{1, 6}, by decide⟩, ⟨{1, 7}, by decide⟩],
    ![⟨{2, 6}, by decide⟩, ⟨{2, 7}, by decide⟩],
    ![⟨{3, 6}, by decide⟩, ⟨{3, 7}, by decide⟩]]

private def augmentedRows (a : Fin 4) (b : Fin 2) : Fin 11 → Pair :=
  Fin.snoc rows (radicalPair a b)

private def augmentedCols (c : Pair) : Fin 11 → Pair := Fin.snoc cols c

/-- A nonzero pairing through an inactive B direction raises the rank above
    ten when the normalized `(2,2)` part has only its simple coefficient. -/
theorem normalized_radical_coefficient_rank_at_least_eleven
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      s ≠ {0, 1, 4, 5} → g s = 0)
    (a : Fin 4) (b : Fin 2) (c : Pair)
    (hd : Disjoint (radicalPair a b).1 c.1)
    (hc : g ((radicalPair a b).1 ∪ c.1) = 1) :
    11 ≤ (pairing g).rank := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA' : ∀ s : Finset (Fin 8), s = {0, 1, 2, 3} → g s = 1 := by
    intro s hs
    simpa only [hs] using hA
  have hAB' : ∀ s : Finset (Fin 8), s = {0, 1, 4, 5} → g s = 1 := by
    intro s hs
    simpa only [hs] using hAB
  have hsub : (pairing g).submatrix rows cols = (1 : Matrix (Fin 10) (Fin 10) (ZMod 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairing, rows, cols] <;>
      first
      | apply hA' <;> decide
      | apply hAB' <;> decide
      | apply h3 <;> decide
  have shape : ∀ a : Fin 4, ∀ b : Fin 2, ∀ j : Fin 10,
      let r := (radicalPair a b).1
      let s := r ∪ (cols j).1
      ¬Disjoint r (cols j).1 ∨
        (s.card = 4 ∧
          ((s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 ∨
           ((s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 ∧
             s ≠ {0, 1, 4, 5}))) := by
    decide
  have hr (j : Fin 10) : pairing g (radicalPair a b) (cols j) = 0 := by
    have hs := shape a b j
    by_cases hdis : Disjoint (radicalPair a b).1 (cols j).1
    · simp only [pairing, hdis, ↓reduceIte]
      rcases hs with hn | ⟨hcard, hcount⟩
      · exact (hn hdis).elim
      · rcases hcount with hcount | ⟨hcount, hne⟩
        · exact h3 _ hcard hcount
        · exact h2 _ hcard hcount hne
    · simp [pairing, hdis]
  let N := (pairing g).submatrix (augmentedRows a b) (augmentedCols c)
  have hN00 (i j : Fin 10) :
      N i.castSucc j.castSucc = (1 : Matrix (Fin 10) (Fin 10) (ZMod 2)) i j := by
    have h := congrFun (congrFun hsub i) j
    simpa [N, augmentedRows, augmentedCols] using h
  have hNlast (j : Fin 10) : N (Fin.last 10) j.castSucc = 0 := by
    change pairing g ((Fin.snoc rows (radicalPair a b) : Fin 11 → Pair) (Fin.last 10))
      ((Fin.snoc cols c : Fin 11 → Pair) j.castSucc) = 0
    rw [Fin.snoc_last, Fin.snoc_castSucc]
    exact hr j
  have hNdiag : N (Fin.last 10) (Fin.last 10) = 1 := by
    change pairing g ((Fin.snoc rows (radicalPair a b) : Fin 11 → Pair) (Fin.last 10))
      ((Fin.snoc cols c : Fin 11 → Pair) (Fin.last 10)) = 1
    rw [Fin.snoc_last, Fin.snoc_last]
    simp [pairing, hd, hc]
  have htri : N.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · have hne : i ≠ j := by
        intro h
        subst j
        exact (lt_irrefl _ hij)
      simpa [Matrix.one_apply, hne] using hN00 i j
    · have hi := i.isLt
      simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
      omega
    · exact hNlast j
    · exact (lt_irrefl _ hij).elim
  have hdiag : ∀ i, N.diag i ≠ 0 := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · have h : N i.castSucc i.castSucc = 1 := by
        simpa [Matrix.one_apply] using hN00 i i
      change N i.castSucc i.castSucc ≠ 0
      rw [h]
      exact one_ne_zero
    · change N (Fin.last 10) (Fin.last 10) ≠ 0
      rw [hNdiag]
      exact one_ne_zero
  have hdet : N.det ≠ 0 := by
    simpa [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff] using hdiag
  have hrank : N.rank = 11 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have h := Matrix.rank_submatrix_le (pairing g) (augmentedRows a b) (augmentedCols c)
  change N.rank ≤ (pairing g).rank at h
  rwa [hrank] at h

/-- At rank at most ten, the normalized simple `(2,2)` block leaves no
    coefficient with one A and three B variables. -/
theorem normalized_rank_ten_kills_one_three
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      s ≠ {0, 1, 4, 5} → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1 → g s = 0 := by
  classical
  have cover : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1 →
      ∃ a : Fin 4, ∃ b : Fin 2, ∃ c : Pair,
        Disjoint (radicalPair a b).1 c.1 ∧ (radicalPair a b).1 ∪ c.1 = s := by
    set_option maxRecDepth 10000 in
      set_option maxHeartbeats 4000000 in
        decide
  have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  intro s hcard hcount
  rcases binary (g s) with hz | ho
  · exact hz
  · rcases cover s hcard hcount with ⟨a, b, c, hd, hs⟩
    have hc : g ((radicalPair a b).1 ∪ c.1) = 1 := by simpa [hs] using ho
    have h := normalized_radical_coefficient_rank_at_least_eleven g hA hAB h3 h2 a b c hd hc
    omega

private def pureBRows : Fin 12 → Pair :=
  Fin.snoc (Fin.snoc rows ⟨{4, 6}, by decide⟩) ⟨{5, 7}, by decide⟩

private def pureBCols : Fin 12 → Pair :=
  Fin.snoc (Fin.snoc cols ⟨{5, 7}, by decide⟩) ⟨{4, 6}, by decide⟩

/-- At rank at most ten, the pure B coefficient vanishes as well. -/
theorem normalized_rank_ten_kills_pure_b
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      s ≠ {0, 1, 4, 5} → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    g {4, 5, 6, 7} = 0 := by
  classical
  have h1 := normalized_rank_ten_kills_one_three g hA hAB h3 h2 hrank
  have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases binary (g {4, 5, 6, 7}) with hz | hB
  · exact hz
  · have shape : ∀ i j : Fin 12,
        let a := (pureBRows i).1
        let b := (pureBCols j).1
        let s := a ∪ b
        if i = j then
          Disjoint a b ∧ (s = {0, 1, 2, 3} ∨ s = {0, 1, 4, 5} ∨ s = {4, 5, 6, 7})
        else
          ¬Disjoint a b ∨
            (Disjoint a b ∧ s.card = 4 ∧
              ((s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 ∨
               ((s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 ∧ s ≠ {0, 1, 4, 5}) ∨
               (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1)) := by
      decide
    have hsub :
        (pairing g).submatrix pureBRows pureBCols = (1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) := by
      ext i j
      by_cases hij : i = j
      · have hh := shape i j
        simp only [hij, ↓reduceIte] at hh
        rcases hh with ⟨hd, he⟩
        simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing, hd]
        rcases he with he | he | he
        · simpa only [he] using hA
        · simpa only [he] using hAB
        · simpa only [he] using hB
      · have hh := shape i j
        simp only [hij, ↓reduceIte] at hh
        simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing]
        rcases hh with hn | ⟨hd, hcard, hcount⟩
        · simp [hn]
        · simp only [hd, ↓reduceIte]
          rcases hcount with hcount | ⟨hcount, hne⟩ | hcount
          · exact h3 _ hcard hcount
          · exact h2 _ hcard hcount hne
          · exact h1 _ hcard hcount
    have h := Matrix.rank_submatrix_le (pairing g) pureBRows pureBCols
    rw [hsub, Matrix.rank_one] at h
    simp only [Fintype.card_fin] at h
    omega

/-- In the normalized simple `(2,2)` case, pairing rank at most ten forces
    every coefficient involving either of the last two variables to vanish. -/
theorem normalized_rank_ten_supported_on_six
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      s ≠ {0, 1, 4, 5} → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    ∀ s : Finset (Fin 8), s.card = 4 → (6 ∈ s ∨ 7 ∈ s) → g s = 0 := by
  classical
  have h1 := normalized_rank_ten_kills_one_three g hA hAB h3 h2 hrank
  have hB := normalized_rank_ten_kills_pure_b g hA hAB h3 h2 hrank
  have shape : ∀ s : Finset (Fin 8), s.card = 4 → (6 ∈ s ∨ 7 ∈ s) →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 ∨
      ((s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 ∧ s ≠ {0, 1, 4, 5}) ∨
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1 ∨ s = {4, 5, 6, 7} := by
    set_option maxRecDepth 10000 in
      set_option maxHeartbeats 4000000 in
        decide
  intro s hcard hcontains
  rcases shape s hcard hcontains with hcount | ⟨hcount, hne⟩ | hcount | he
  · exact h3 _ hcard hcount
  · exact h2 _ hcard hcount hne
  · exact h1 _ hcard hcount
  · simpa only [he] using hB

/-- If no four-form coefficient contains variable six, contraction in that
    direction is zero and the effective dimension cannot be eight. -/
theorem contraction_rank_ne_eight_of_support_six
    (g : Finset (Fin 8) → ZMod 2)
    (hs : ∀ s : Finset (Fin 8), s.card = 4 → (6 ∈ s ∨ 7 ∈ s) → g s = 0) :
    Module.finrank (ZMod 2) (LinearMap.range (contractionLinear g)) ≠ 8 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : Fin 8 → ZMod 2 := Pi.single 6 1
  have he : e ≠ 0 := by
    intro h
    have hv := congrFun h (6 : Fin 8)
    simp [e] at hv
  have hzero : contractionLinear g e = 0 := by
    funext t
    change (∑ i : Fin 8, if i ∈ t.1 then 0 else g (insert i t.1) * e i) = 0
    rw [Finset.sum_eq_single (6 : Fin 8)]
    · by_cases hm : (6 : Fin 8) ∈ t.1
      · simp [hm]
      · have hc : (insert (6 : Fin 8) t.1).card = 4 := by
          simp [hm, t.2]
        have hg := hs _ hc (Or.inl (by simp))
        simp [hm, hg]
    · intro i _ hi
      simp [e, Pi.single_apply, hi, Ne.symm hi]
    · simp
  intro hrank
  have hdim := (contractionLinear g).finrank_range_add_finrank_ker
  have hsource : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
  rw [hrank, hsource] at hdim
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (contractionLinear g)) = 0 := by omega
  have hinj : Function.Injective (contractionLinear g) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  apply he
  apply hinj
  simpa using hzero

/-- The normalized rank-ten case is incompatible with effective dimension eight. -/
theorem normalized_rank_ten_not_effective_eight
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      s ≠ {0, 1, 4, 5} → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    Module.finrank (ZMod 2) (LinearMap.range (contractionLinear g)) ≠ 8 :=
  contraction_rank_ne_eight_of_support_six g
    (normalized_rank_ten_supported_on_six g hA hAB h3 h2 hrank)

end P07FourForm

theorem solution (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      s ≠ {0, 1, 4, 5} → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) ≠ 8 :=
  P07FourForm.normalized_rank_ten_not_effective_eight g hA hAB h3 h2 hrank

#print axioms solution
