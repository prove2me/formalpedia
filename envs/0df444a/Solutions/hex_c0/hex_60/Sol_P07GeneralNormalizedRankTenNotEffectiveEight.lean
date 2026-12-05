-- Prove2me | solution 1 for P07GeneralNormalizedRankTenNotEffectiveEight
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:07:42.771194+00:00
-- url     : https://prove2.me/submissions/ec113221-3ccf-482a-ab7f-b907b2252be5

import Theorems.hex_b4.hex_83.Thm_P07RankTenMixedRowsFactor
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Two
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07PurePivot

/-- A rank-bounded matrix with an identity minor factors through its pivots. -/
theorem factor_of_identity_minor
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι (ZMod 2)) (r c : κ → ι)
    (hminor : M.submatrix r c = 1) (hrank : M.rank ≤ Fintype.card κ) :
    ∀ u v : ι, M u v = ∑ i : κ, M u (c i) * M (r i) v := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro u v
  let f : κ ⊕ Unit → ι := Sum.elim r (fun _ => u)
  let g : κ ⊕ Unit → ι := Sum.elim c (fun _ => v)
  let N := M.submatrix f g
  let B : Matrix κ Unit (ZMod 2) := fun i _ => M (r i) v
  let C : Matrix Unit κ (ZMod 2) := fun _ i => M u (c i)
  let D : Matrix Unit Unit (ZMod 2) := fun _ _ => M u v
  have hblock : N = Matrix.fromBlocks 1 B C D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := congrFun (congrFun hminor i) j
        simpa [N, f, g] using h
      | inr j => cases j; rfl
    | inr i =>
      cases i
      cases j with
      | inl j => rfl
      | inr j => cases j; rfl
  have hdet : N.det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    have hle := Matrix.rank_submatrix_le M f g
    change N.rank ≤ M.rank at hle
    simp only [Fintype.card_sum, Fintype.card_unit] at hfull
    omega
  rw [hblock, Matrix.det_fromBlocks_one₁₁, Matrix.det_unique] at hdet
  simp only [Matrix.sub_apply, Matrix.mul_apply] at hdet
  change M u v - ∑ i : κ, M u (c i) * M (r i) v = 0 at hdet
  exact sub_eq_zero.mp hdet


end P07PurePivot

namespace P07FourForm.Gram.Radical

private def ar : Fin 6 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩]
private def ac : Fin 6 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩]
private def br : Fin 4 → Pair := ![ab 0 0, ab 0 1, ab 1 0, ab 1 1]
private def bc : Fin 4 → Pair := ![ab 1 1, ab 1 0, ab 0 1, ab 0 0]
private def r : Fin 6 ⊕ Fin 4 → Pair := Sum.elim ar br
private def c : Fin 6 ⊕ Fin 4 → Pair := Sum.elim ac bc

private def p45 : Pair := ⟨{4, 5}, by decide⟩
private def p46 : Pair := ⟨{4, 6}, by decide⟩
private def p57 : Pair := ⟨{5, 7}, by decide⟩

/-- At pairing rank at most ten, the pure-B coefficient vanishes even when
    the mixed block is not assumed to be supported on a single coefficient. -/
theorem rank_ten_kills_pure_b
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    g {4, 5, 6, 7} = 0 := by
  classical
  have shape : ∀ i j : Fin 6 ⊕ Fin 4,
      let x := (r i).1
      let y := (c j).1
      if i = j then
        Disjoint x y ∧ (x ∪ y = {0, 1, 2, 3} ∨ x ∪ y = {0, 1, 4, 5})
      else
        ¬Disjoint x y ∨
          (Disjoint x y ∧ (x ∪ y).card = 4 ∧
            ((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3) := by decide
  have hminor : (pairing g).submatrix r c =
      (1 : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) (ZMod 2)) := by
    ext i j
    by_cases hij : i = j
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      rcases hh with ⟨hd, he⟩
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing, hd]
      rcases he with he | he
      · simpa only [he] using hA
      · simpa only [he] using hAB
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing]
      rcases hh with hn | ⟨hd, hc, hcount⟩
      · simp [hn]
      · simp only [hd, ↓reduceIte]
        exact h3 _ hc hcount
  let β : ZMod 2 := (coordinates g 0 2) 1
  have hcol (i : Fin 6 ⊕ Fin 4) :
      pairing g p46 (c i) = β * pairing g p45 (c i) := by
    cases i with
    | inl i =>
      fin_cases i
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 2 2 (ab 3 0)
        have e1 : ({2, 3, 6, 4} : Finset (Fin 8)) = {2, 4, 6, 3} := by decide
        have e2 : ({2, 3, 5, 4} : Finset (Fin 8)) = {2, 4, 5, 3} := by decide
        simpa [c, ac, p45, p46, ab, pairing, β, Finset.insert_comm, e1, e2] using h
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 1 2 (ab 3 0)
        have e1 : ({1, 3, 6, 4} : Finset (Fin 8)) = {1, 4, 6, 3} := by decide
        have e2 : ({1, 3, 5, 4} : Finset (Fin 8)) = {1, 4, 5, 3} := by decide
        simpa [c, ac, p45, p46, ab, pairing, β, Finset.insert_comm, e1, e2] using h
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 1 2 (ab 2 0)
        have e1 : ({1, 2, 6, 4} : Finset (Fin 8)) = {1, 4, 6, 2} := by decide
        have e2 : ({1, 2, 5, 4} : Finset (Fin 8)) = {1, 4, 5, 2} := by decide
        simpa [c, ac, p45, p46, ab, pairing, β, Finset.insert_comm, e1, e2] using h
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 0 2 (ab 3 0)
        have e1 : ({0, 3, 6, 4} : Finset (Fin 8)) = {0, 4, 6, 3} := by decide
        have e2 : ({0, 3, 5, 4} : Finset (Fin 8)) = {0, 4, 5, 3} := by decide
        simpa [c, ac, p45, p46, ab, pairing, β, Finset.insert_comm, e1, e2] using h
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 0 2 (ab 2 0)
        have e1 : ({0, 2, 6, 4} : Finset (Fin 8)) = {0, 4, 6, 2} := by decide
        have e2 : ({0, 2, 5, 4} : Finset (Fin 8)) = {0, 4, 5, 2} := by decide
        simpa [c, ac, p45, p46, ab, pairing, β, Finset.insert_comm, e1, e2] using h
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 0 2 (ab 1 0)
        have e1 : ({0, 1, 6, 4} : Finset (Fin 8)) = {0, 4, 6, 1} := by decide
        have e2 : ({0, 1, 5, 4} : Finset (Fin 8)) = {0, 4, 5, 1} := by decide
        simpa [c, ac, p45, p46, ab, pairing, β, Finset.insert_comm, e1, e2] using h
    | inr i =>
      fin_cases i
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 1 2 p45
        simpa [c, bc, p45, p46, ab, pairing, β, Finset.insert_comm] using h
      · simp [c, bc, p45, p46, ab, pairing]
      · have h := P07RankTenMixedRowsFactor g hA hAB h3 hrank 0 2 p45
        simpa [c, bc, p45, p46, ab, pairing, β, Finset.insert_comm] using h
      · simp [c, bc, p45, p46, ab, pairing]
  have hrank' : (pairing g).rank ≤ Fintype.card (Fin 6 ⊕ Fin 4) := by simpa using hrank
  have h46 := P07PurePivot.factor_of_identity_minor (pairing g) r c hminor hrank' p46 p57
  have h45 := P07PurePivot.factor_of_identity_minor (pairing g) r c hminor hrank' p45 p57
  have hp : pairing g p46 p57 = β * pairing g p45 p57 := by
    rw [h46, h45, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcol i]
    ring
  simpa [p45, p46, p57, pairing, Finset.insert_comm] using hp


private def aidx (a : Fin 4) : Fin 8 := ⟨a.val, by omega⟩
private def bidx (b : Fin 4) : Fin 8 := ⟨b.val + 4, by omega⟩

private theorem ab_shape (a b : Fin 4) : (ab a b).1 = {aidx a, bidx b} := by
  fin_cases a <;> fin_cases b <;> decide

private theorem a_ne_b (a b : Fin 4) : bidx b ≠ aidx a := by
  intro he
  have hv := congrArg Fin.val he
  simp [aidx, bidx] at hv
  omega

/-- A mixed-pair matrix entry is a four-form contraction coefficient. -/
private theorem pair_as_contraction
    (g : Finset (Fin 8) → ZMod 2) (a k : Fin 4) (s : Cubic) (p : Pair)
    (hs : s.1 = insert (aidx a) p.1) (hna : aidx a ∉ p.1) :
    pairing g (ab a k) p =
      if bidx k ∈ s.1 then 0 else g (insert (bidx k) s.1) := by
  have hd : Disjoint (ab a k).1 p.1 ↔ bidx k ∉ p.1 := by
    rw [ab_shape]
    simp [Finset.disjoint_left, hna]
  by_cases hb : bidx k ∈ p.1
  · have hm : bidx k ∈ s.1 := by rw [hs]; simp [hb]
    simp [pairing, hd, hb, hm]
  · have hm : bidx k ∉ s.1 := by rw [hs]; simp [hb, a_ne_b]
    simp only [pairing, hd, hb, not_false_eq_true, if_pos, hm, if_false]
    congr 1
    rw [ab_shape, hs]
    ext i
    simp [or_comm, or_left_comm, or_assoc]

/-- General normalized mixed-block rank ten is incompatible with effective
    dimension eight; no simple-support assumption is made on the mixed block. -/
theorem normalized_rank_ten_not_effective_eight_general
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    Module.finrank (ZMod 2) (LinearMap.range (contractionLinear g)) ≠ 8 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let β0 : ZMod 2 := (coordinates g 0 2) 0
  let β1 : ZMod 2 := (coordinates g 0 2) 1
  let e : Fin 8 → ZMod 2 := ![0, 0, 0, 0, β0, β1, 1, 0]
  have he : e ≠ 0 := by
    intro h
    have hv := congrFun h (6 : Fin 8)
    simp [e] at hv
  have hB := rank_ten_kills_pure_b g hA hAB h3 hrank
  have formula (s : Cubic) : (contractionLinear g e) s =
      (if (4 : Fin 8) ∈ s.1 then 0 else g (insert 4 s.1)) * β0 +
      (if (5 : Fin 8) ∈ s.1 then 0 else g (insert 5 s.1)) * β1 +
      (if (6 : Fin 8) ∈ s.1 then 0 else g (insert 6 s.1)) := by
    simp [contractionLinear, e, Fin.sum_univ_succ, ite_mul, add_assoc]
  have hzero : contractionLinear g e = 0 := by
    funext s
    rw [formula]
    by_cases ha : ∃ a : Fin 4, aidx a ∈ s.1
    · obtain ⟨a, ha⟩ := ha
      let p : Pair := ⟨s.1.erase (aidx a), by simp [Finset.card_erase_of_mem ha, s.2]⟩
      have hs : s.1 = insert (aidx a) p.1 := by simp [p, ha]
      have hna : aidx a ∉ p.1 := by simp [p]
      have h0 := pair_as_contraction g a 0 s p hs hna
      have h1 := pair_as_contraction g a 1 s p hs hna
      have h2 := pair_as_contraction g a 2 s p hs hna
      have hrow := P07RankTenMixedRowsFactor g hA hAB h3 hrank a 2 p
      rw [h0, h1, h2] at hrow
      let t4 : ZMod 2 := if (4 : Fin 8) ∈ s.1 then 0 else g (insert 4 s.1)
      let t5 : ZMod 2 := if (5 : Fin 8) ∈ s.1 then 0 else g (insert 5 s.1)
      let t6 : ZMod 2 := if (6 : Fin 8) ∈ s.1 then 0 else g (insert 6 s.1)
      change t6 = β0 * t4 + β1 * t5 at hrow
      change t4 * β0 + t5 * β1 + t6 = 0
      rw [hrow]
      convert (CharTwo.add_self_eq_zero (β0 * t4 + β1 * t5)) using 1 <;> ring
    · have hpure : s.1 ⊆ ({4, 5, 6, 7} : Finset (Fin 8)) := by
        intro i hi
        have shape : ∀ i : Fin 8,
            i ∈ ({4, 5, 6, 7} : Finset (Fin 8)) ∨ ∃ a : Fin 4, aidx a = i := by decide
        rcases shape i with hin | ⟨a, h⟩
        · exact hin
        · exfalso
          apply ha
          exact ⟨a, by simpa [h] using hi⟩
      have full (b : Fin 8) (hb : b ∈ ({4, 5, 6, 7} : Finset (Fin 8)))
          (hnot : b ∉ s.1) : insert b s.1 = {4, 5, 6, 7} := by
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hb hpure)
        simp [hnot, s.2]
      have hz4 : (if (4 : Fin 8) ∈ s.1 then 0 else g (insert 4 s.1)) = 0 := by
        by_cases hm : (4 : Fin 8) ∈ s.1
        · simp [hm]
        · simpa [hm, full 4 (by decide) hm] using hB
      have hz5 : (if (5 : Fin 8) ∈ s.1 then 0 else g (insert 5 s.1)) = 0 := by
        by_cases hm : (5 : Fin 8) ∈ s.1
        · simp [hm]
        · simpa [hm, full 5 (by decide) hm] using hB
      have hz6 : (if (6 : Fin 8) ∈ s.1 then 0 else g (insert 6 s.1)) = 0 := by
        by_cases hm : (6 : Fin 8) ∈ s.1
        · simp [hm]
        · simpa [hm, full 6 (by decide) hm] using hB
      simp [hz4, hz5, hz6]
  intro hrank8
  have hdim := (contractionLinear g).finrank_range_add_finrank_ker
  have hsource : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
  rw [hrank8, hsource] at hdim
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (contractionLinear g)) = 0 := by omega
  have hinj : Function.Injective (contractionLinear g) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  apply he
  apply hinj
  simpa using hzero


end P07FourForm.Gram.Radical

theorem solution (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) ≠ 8 :=
  P07FourForm.Gram.Radical.normalized_rank_ten_not_effective_eight_general g hA hAB h3 hrank

#print axioms solution
