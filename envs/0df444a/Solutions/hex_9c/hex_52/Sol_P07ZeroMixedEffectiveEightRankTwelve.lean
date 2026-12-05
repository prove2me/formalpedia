-- Prove2me | solution 1 for P07ZeroMixedEffectiveEightRankTwelve
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T15:29:20.423251+00:00
-- url     : https://prove2.me/submissions/2f526fe3-c85b-4f6d-b3b0-d93007c8634b

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FourForm.ZeroMixed


private def ab : Fin 4 → Fin 4 → Pair :=
  ![![⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 6}, by decide⟩, ⟨{0, 7}, by decide⟩],
    ![⟨{1, 4}, by decide⟩, ⟨{1, 5}, by decide⟩, ⟨{1, 6}, by decide⟩, ⟨{1, 7}, by decide⟩],
    ![⟨{2, 4}, by decide⟩, ⟨{2, 5}, by decide⟩, ⟨{2, 6}, by decide⟩, ⟨{2, 7}, by decide⟩],
    ![⟨{3, 4}, by decide⟩, ⟨{3, 5}, by decide⟩, ⟨{3, 6}, by decide⟩, ⟨{3, 7}, by decide⟩]]

/-- Indices of the three B variables other than the selected excluded one. -/
private def bs : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

/-- The complementary B-pair to each selected B variable. -/
private def bb : Fin 4 → Fin 3 → Pair :=
  ![![⟨{6, 7}, by decide⟩, ⟨{5, 7}, by decide⟩, ⟨{5, 6}, by decide⟩],
    ![⟨{6, 7}, by decide⟩, ⟨{4, 7}, by decide⟩, ⟨{4, 6}, by decide⟩],
    ![⟨{5, 7}, by decide⟩, ⟨{4, 7}, by decide⟩, ⟨{4, 5}, by decide⟩],
    ![⟨{5, 6}, by decide⟩, ⟨{4, 6}, by decide⟩, ⟨{4, 5}, by decide⟩]]

private def target (a e : Fin 4) : Finset (Fin 8) :=
  (ab a (bs e 0)).1 ∪ (bb e 0).1

private def rows (a e : Fin 4) : Fin 12 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩,
    ab a (bs e 0), ab a (bs e 1), ab a (bs e 2),
    bb e 0, bb e 1, bb e 2]

private def cols (a e : Fin 4) : Fin 12 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩,
    bb e 0, bb e 1, bb e 2,
    ab a (bs e 0), ab a (bs e 1), ab a (bs e 2)]

/-- Any nonzero `(1,3)` coefficient gives a twelve-dimensional minor when the
    `(2,2)` coefficients all vanish. -/
theorem rank_at_least_twelve_of_one_three
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 → g s = 0)
    (s : Finset (Fin 8)) (hs : s.card = 4)
    (hs1 : (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1)
    (hg : g s = 1) :
    12 ≤ (pairing g).rank := by
  classical
  have cover : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1 →
      ∃ a e : Fin 4, target a e = s := by decide
  rcases cover s hs hs1 with ⟨a, e, he⟩
  have htarget : g (target a e) = 1 := by simpa [he] using hg
  have shape : ∀ i j : Fin 12,
      let x := (rows a e i).1
      let y := (cols a e j).1
      if i = j then
        Disjoint x y ∧ (x ∪ y = {0, 1, 2, 3} ∨ x ∪ y = target a e)
      else
        ¬Disjoint x y ∨
          (Disjoint x y ∧ (x ∪ y).card = 4 ∧
            (((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 ∨
             ((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2)) := by
    fin_cases a <;> fin_cases e <;> decide
  have hsub : (pairing g).submatrix (rows a e) (cols a e) =
      (1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) := by
    ext i j
    by_cases hij : i = j
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      rcases hh with ⟨hd, hcase⟩
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing, hd]
      rcases hcase with hcase | hcase
      · simpa only [hcase] using hA
      · simpa only [hcase] using htarget
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing]
      rcases hh with hn | ⟨hd, hc, hcount⟩
      · simp [hn]
      · simp only [hd, ↓reduceIte]
        rcases hcount with hcount | hcount
        · exact h3 _ hc hcount
        · exact h2 _ hc hcount
  have h := Matrix.rank_submatrix_le (pairing g) (rows a e) (cols a e)
  rw [hsub, Matrix.rank_one] at h
  simpa using h



private def pureRows : Fin 12 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩,
    ⟨{4, 5}, by decide⟩, ⟨{4, 6}, by decide⟩, ⟨{4, 7}, by decide⟩,
    ⟨{5, 6}, by decide⟩, ⟨{5, 7}, by decide⟩, ⟨{6, 7}, by decide⟩]

private def pureCols : Fin 12 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩,
    ⟨{6, 7}, by decide⟩, ⟨{5, 7}, by decide⟩, ⟨{5, 6}, by decide⟩,
    ⟨{4, 7}, by decide⟩, ⟨{4, 6}, by decide⟩, ⟨{4, 5}, by decide⟩]

/-- If the pure A and pure B coefficients are both nonzero and the `(2,2)`
    block is zero, the four-form pairing has an identity minor of order 12. -/
theorem rank_at_least_twelve_of_pure_b
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hB : g {4, 5, 6, 7} = 1)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 → g s = 0) :
    12 ≤ (pairing g).rank := by
  classical
  have shape : ∀ i j : Fin 12,
      let x := (pureRows i).1
      let y := (pureCols j).1
      if i = j then
        Disjoint x y ∧ (x ∪ y = {0, 1, 2, 3} ∨ x ∪ y = {4, 5, 6, 7})
      else
        ¬Disjoint x y ∨
          (Disjoint x y ∧ (x ∪ y).card = 4 ∧
            ((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2) := by
    decide
  have hsub : (pairing g).submatrix pureRows pureCols =
      (1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) := by
    ext i j
    by_cases hij : i = j
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      rcases hh with ⟨hd, hcase⟩
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing, hd]
      rcases hcase with hcase | hcase
      · simpa only [hcase] using hA
      · simpa only [hcase] using hB
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing]
      rcases hh with hn | ⟨hd, hc, hcount⟩
      · simp [hn]
      · simp only [hd, ↓reduceIte]
        exact h2 _ hc hcount
  have h := Matrix.rank_submatrix_le (pairing g) pureRows pureCols
  rw [hsub, Matrix.rank_one] at h
  simpa using h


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

/-- In the zero `(2,2)` normal form, effective dimension eight forces the
    four-form pairing to have rank at least twelve. -/
theorem effective_eight_rank_at_least_twelve
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 → g s = 0)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (contractionLinear g)) = 8) :
    12 ≤ (pairing g).rank := by
  classical
  by_contra hn
  have hsmall : (pairing g).rank ≤ 11 := by omega
  have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1 → g s = 0 := by
    intro s hs hs1
    rcases binary (g s) with hz | ho
    · exact hz
    · have h := rank_at_least_twelve_of_one_three g hA h3 h2 s hs hs1 ho
      omega
  have hB : g {4, 5, 6, 7} = 0 := by
    rcases binary (g {4, 5, 6, 7}) with hz | ho
    · exact hz
    · have h := rank_at_least_twelve_of_pure_b g hA ho h2
      omega
  have shape : ∀ s : Finset (Fin 8), s.card = 4 → (6 ∈ s ∨ 7 ∈ s) →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 ∨
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 ∨
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 1 ∨ s = {4, 5, 6, 7} := by
    decide
  have hsupport : ∀ s : Finset (Fin 8), s.card = 4 → (6 ∈ s ∨ 7 ∈ s) → g s = 0 := by
    intro s hs hx
    rcases shape s hs hx with hcount | hcount | hcount | he
    · exact h3 _ hs hcount
    · exact h2 _ hs hcount
    · exact h1 _ hs hcount
    · simpa only [he] using hB
  exact (contraction_rank_ne_eight_of_support_six g hsupport) heff


end P07FourForm.ZeroMixed

theorem solution (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 → g s = 0)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8) :
    12 ≤ (P07FourForm.pairing g).rank :=
  P07FourForm.ZeroMixed.effective_eight_rank_at_least_twelve g hA h3 h2 heff

#print axioms solution
