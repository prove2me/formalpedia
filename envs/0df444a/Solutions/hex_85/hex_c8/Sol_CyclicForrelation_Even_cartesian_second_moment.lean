-- Prove2me | solution 1 for CyclicForrelation.Even.cartesian_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:28:03.4755+00:00
-- url     : https://prove2.me/submissions/b09062bc-0434-4758-a799-1f123b610f81

import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling

open Finset

namespace CyclicForrelation.Even.CSM2

theorem fiber_sum {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    [DecidableEq β] (π : ι → α → β) (Φ : (ι → β) → ℝ) :
    ∑ X : ι → α, Φ (fun j => π j (X j)) =
      ∑ z : ι → β, (∏ j, ((univ.filter fun a => π j a = z j).card : ℝ)) * Φ z := by
  classical
  rw [← Finset.sum_fiberwise univ (fun (X : ι → α) j => π j (X j)) (fun (X : ι → α) => Φ (fun j => π j (X j)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have h1 : ∀ X ∈ univ.filter (fun X : ι → α => (fun j => π j (X j)) = z),
      Φ (fun j => π j (X j)) = Φ z := by
    intro X hX; rw [(Finset.mem_filter.1 hX).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : univ.filter (fun X : ι → α => (fun j => π j (X j)) = z) =
      Fintype.piFinset (fun j => univ.filter fun a => π j a = z j) := by
    ext X; simp [Fintype.mem_piFinset, funext_iff]
  rw [this, Fintype.card_piFinset]; push_cast; rfl

variable {C : Type} [Fintype C] [DecidableEq C]

theorem card_eval_eq {q : ℕ} (p : Fin q) (u : C) :
    ((univ.filter fun a : Fin q → C => a p = u).card : ℝ) = (Fintype.card C : ℝ) ^ (q - 1) := by
  have := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset C) p (mem_univ u)
  simp only [Fintype.piFinset_univ, card_univ, Fintype.card_fin] at this
  rw [this]; push_cast; rfl

theorem card_eval2_eq {q : ℕ} (p p' : Fin q) (hp : p ≠ p') (u v : C) :
    ((univ.filter fun a : Fin q → C => (a p, a p') = (u, v)).card : ℝ) =
      (Fintype.card C : ℝ) ^ (q - 2) := by
  have hs : univ.filter (fun a : Fin q → C => (a p, a p') = (u, v)) =
      (Fintype.piFinset (Function.update (fun _ => (univ : Finset C)) p' {v})).filter
        (fun a => a p = u) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, h1⟩
      by_cases hj : j = p'
      · subst hj; simp [h2]
      · simp [Function.update_of_ne hj]
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      have := h1 p'
      simpa using this
  rw [hs]
  erw [Fintype.card_filter_piFinset_eq_of_mem]
  · have hmem : p' ∈ univ.erase p := by simp [Ne.symm hp]
    have : ∀ j, (Function.update (fun _ => (univ : Finset C)) p' {v} j).card =
        Function.update (fun _ => Fintype.card C) p' 1 j := by
      intro j
      by_cases hj : j = p'
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    simp only [this]
    rw [Finset.prod_update_of_mem hmem, Finset.prod_const]
    have hc : ((univ.erase p) \ {p'}).card = q - 2 := by
      rw [Finset.card_sdiff_of_subset (by simpa using hmem), Finset.card_erase_of_mem (mem_univ _)]
      simp; omega
    rw [hc]; push_cast; ring
  · simp [Function.update_of_ne hp]

/-- Merge of coordinates in `S` and outside `S`. -/
def mrg {k : ℕ} (S : Finset (Fin k)) (x : {j // j ∈ S} → C) (y : {j // j ∉ S} → C) :
    Fin k → C := fun j => if hj : j ∈ S then x ⟨j, hj⟩ else y ⟨j, hj⟩

theorem merge_sum {k : ℕ} (S : Finset (Fin k)) (F : (Fin k → C) → ℝ) :
    ∑ x, ∑ y, F (mrg S x y) = ∑ u, F u := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => C)).symm _ _
    (fun _ => rfl)

theorem card_split {k : ℕ} (S : Finset (Fin k)) :
    Fintype.card {j // j ∈ S} + Fintype.card {j // j ∉ S} = k := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have : Fintype.card {j // j ∈ S} ≤ k := by
    simpa using Fintype.card_subtype_le (fun j : Fin k => j ∈ S)
  omega

theorem pair_sum {k q : ℕ} (hq : 1 ≤ q) (i i' : Fin k → Fin q) (S : Finset (Fin k))
    (hS : ∀ j, j ∈ S ↔ i j = i' j) (F G : (Fin k → C) → ℝ) :
    (∑ X : Fin k → Fin q → C, F (fun j => X j (i j)) * G (fun j => X j (i' j))) *
      ((Fintype.card ({j // j ∈ S} → C) : ℝ) * (Fintype.card ({j // j ∉ S} → C) : ℝ) ^ 2) =
    (Fintype.card (Fin k → Fin q → C) : ℝ) *
      ∑ x, ∑ y, ∑ y', F (mrg S x y) * G (mrg S x y') := by
  classical
  set N : ℝ := (Fintype.card C : ℝ) with hN
  set a := Fintype.card {j // j ∈ S}
  set b := Fintype.card {j // j ∉ S}
  have h1 := fiber_sum (ι := Fin k) (α := Fin q → C) (β := C × C)
    (fun j a => (a (i j), a (i' j))) (fun z => F (fun j => (z j).1) * G (fun j => (z j).2))
  simp only at h1
  rw [h1]
  have hcnt : ∀ j (z : C × C),
      ((univ.filter fun a : Fin q → C => (a (i j), a (i' j)) = z).card : ℝ) =
        if j ∈ S then (if z.1 = z.2 then N ^ (q - 1) else 0) else N ^ (q - 2) := by
    intro j z
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      have hii := (hS j).1 hj
      by_cases hz : z.1 = z.2
      · rw [if_pos hz]
        have : (univ.filter fun a : Fin q → C => (a (i j), a (i' j)) = z) =
            univ.filter fun a : Fin q → C => a (i j) = z.1 := by
          ext a; obtain ⟨z1, z2⟩ := z; simp only at hz; subst hz
          simp [hii]
        rw [this, card_eval_eq]
      · rw [if_neg hz]
        have : (univ.filter fun a : Fin q → C => (a (i j), a (i' j)) = z) = ∅ := by
          ext a; obtain ⟨z1, z2⟩ := z; simp only at hz
          simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, notMem_empty, iff_false,
            not_and, hii]
          intro h1 h2; exact hz (h1 ▸ h2)
        rw [this]; simp
    · rw [if_neg hj]
      have hne : i j ≠ i' j := fun h => hj ((hS j).2 h)
      obtain ⟨z1, z2⟩ := z
      exact card_eval2_eq (i j) (i' j) hne z1 z2
  simp only [hcnt]
  -- reindex z by the four merged pieces
  let e : (({j // j ∈ S} → C) × ({j // j ∉ S} → C)) × (({j // j ∈ S} → C) × ({j // j ∉ S} → C))
      ≃ (Fin k → C × C) :=
    ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => C)).symm.prodCongr
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => C)).symm).trans
      (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => C) (fun _ => C)).symm
  rw [← Equiv.sum_comp e]
  have hw : ∀ w : (({j // j ∈ S} → C) × ({j // j ∉ S} → C)) ×
      (({j // j ∈ S} → C) × ({j // j ∉ S} → C)),
      (∏ j, (if j ∈ S then (if (e w j).1 = (e w j).2 then N ^ (q - 1) else 0)
        else N ^ (q - 2))) =
        (if w.1.1 = w.2.1 then (N ^ (q - 1)) ^ a else 0) * (N ^ (q - 2)) ^ b := by
    rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
    congr 1
    · have : ∀ j : {j // j ∈ S}, (if (j : Fin k) ∈ S then
          (if (e ((x, y), (x', y')) j).1 = (e ((x, y), (x', y')) j).2 then N ^ (q - 1) else 0)
          else N ^ (q - 2)) = if x j = x' j then N ^ (q - 1) else 0 := by
        intro j
        rw [if_pos j.2]
        simp [e, Equiv.arrowProdEquivProdArrow, Equiv.piEquivPiSubtypeProd, j.2]
      simp only [this]
      rw [Finset.prod_ite_zero, Finset.prod_const]
      by_cases hx : x = x'
      · rw [if_pos (by intro j _; rw [hx]), if_pos hx]
        congr 1
        first
          | simp [a]
          | (convert Finset.card_univ using 2)
          | (simp only [Finset.card_univ]; convert rfl)
      · rw [if_neg (by intro h; exact hx (funext fun j => h j (by simp))), if_neg hx]
    · have : ∀ j : {j // j ∉ S}, (if (j : Fin k) ∈ S then
          (if (e ((x, y), (x', y')) j).1 = (e ((x, y), (x', y')) j).2 then N ^ (q - 1) else 0)
          else N ^ (q - 2)) = N ^ (q - 2) := by
        intro j; rw [if_neg j.2]
      simp only [this]
      rw [Finset.prod_const, card_univ]
  simp only [hw]
  have hΦ : ∀ w : (({j // j ∈ S} → C) × ({j // j ∉ S} → C)) ×
      (({j // j ∈ S} → C) × ({j // j ∉ S} → C)),
      F (fun j => (e w j).1) * G (fun j => (e w j).2) = F (mrg S w.1.1 w.1.2) * G (mrg S w.2.1 w.2.2) := by
    intro w; rfl
  simp only [hΦ]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  -- collapse x' = x
  have hcol : ∀ x y, (∑ x' : {j // j ∈ S} → C, ∑ y' : {j // j ∉ S} → C,
      (if x = x' then (N ^ (q - 1)) ^ a else 0) * (N ^ (q - 2)) ^ b *
        (F (mrg S x y) * G (mrg S x' y'))) =
      (N ^ (q - 1)) ^ a * (N ^ (q - 2)) ^ b * ∑ y', F (mrg S x y) * G (mrg S x y') := by
    intro x y
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y' _ => ?_); simp
    · intro x' _ hx'; simp [Ne.symm hx']
    · simp
  simp only [hcol, ← Finset.mul_sum]
  -- constants
  have hcardSA : (Fintype.card (Fin k → Fin q → C) : ℝ) = (N ^ q) ^ k := by
    simp [Fintype.card_fun, hN]
  have hca : (Fintype.card ({j // j ∈ S} → C) : ℝ) = N ^ a := by simp [Fintype.card_fun, hN, a]
  have hcb : (Fintype.card ({j // j ∉ S} → C) : ℝ) = N ^ b := by simp [Fintype.card_fun, hN, b]
  rw [hcardSA, hca, hcb]
  have hab : a + b = k := card_split S
  have e1 : (N ^ (q - 1)) ^ a * N ^ a = (N ^ q) ^ a := by
    rw [← mul_pow, ← pow_succ]; congr 2; omega
  have e2 : (N ^ (q - 2)) ^ b * (N ^ b) ^ 2 = (N ^ q) ^ b := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · have : 2 ≤ q := by
        obtain ⟨j⟩ : Nonempty {j // j ∉ S} := Fintype.card_pos_iff.1 hb
        have hne : i j ≠ i' j := fun h => j.2 ((hS j).2 h)
        have h1 := (i j).isLt; have h2 := (i' j).isLt
        have : (i j).val ≠ (i' j).val := fun h => hne (Fin.ext h)
        omega
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
  have e3 : (N ^ q) ^ k = (N ^ q) ^ a * (N ^ q) ^ b := by rw [← pow_add, hab]
  rw [e3, ← e1, ← e2]; ring

theorem single_sum {k q : ℕ} (hq : 1 ≤ q) (i : Fin k → Fin q) (F : (Fin k → C) → ℝ) :
    (∑ X : Fin k → Fin q → C, F (fun j => X j (i j))) * (Fintype.card (Fin k → C) : ℝ) =
    (Fintype.card (Fin k → Fin q → C) : ℝ) * ∑ u, F u := by
  have h1 := fiber_sum (ι := Fin k) (α := Fin q → C) (β := C) (fun j a => a (i j)) F
  rw [h1]
  simp only [card_eval_eq, Finset.prod_const, card_univ, Fintype.card_fin, ← Finset.mul_sum]
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_comm, ← mul_assoc, ← mul_pow, ← pow_succ']
  congr 3
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]

end CyclicForrelation.Even.CSM2

open Finset

namespace CyclicForrelation.Even.CSM2

/-- Agreement set of two index tuples. -/
def agree {k q : ℕ} (i i' : Fin k → Fin q) : Finset (Fin k) := univ.filter fun j => i j = i' j

theorem cube_card (n : ℕ) : (Fintype.card (Cube n) : ℝ) = (cubeSize n : ℝ) := by
  simp [cubeSize, Cube, Fintype.card_fun, ZMod.card]

theorem pair_eq {n k q : ℕ} (hq : 1 ≤ q) (f : OracleTuple n k) (i i' : Fin k → Fin q) :
    ∑ X : SampleArray n k q, cycleKernel f (fun j => X j (i j)) * cycleKernel f (fun j => X j (i' j)) =
      (Fintype.card (SampleArray n k q) : ℝ) * conditionalSecondMoment f (agree i i') := by
  set S := agree i i'
  have hS : ∀ j, j ∈ S ↔ i j = i' j := fun j => by simp [S, agree]
  have h := pair_sum (C := Cube n) hq i i' S hS (cycleKernel f) (cycleKernel f)
  have hNa : (0 : ℝ) < (Fintype.card ({j // j ∈ S} → Cube n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hNb : (0 : ℝ) < (Fintype.card ({j // j ∉ S} → Cube n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm : conditionalSecondMoment f S *
      ((Fintype.card ({j // j ∈ S} → Cube n) : ℝ) *
        (Fintype.card ({j // j ∉ S} → Cube n) : ℝ) ^ 2) =
      ∑ x, ∑ y, ∑ y', cycleKernel f (mrg S x y) * cycleKernel f (mrg S x y') := by
    unfold conditionalSecondMoment conditionalKernel
    set Na := (Fintype.card ({j // j ∈ S} → Cube n) : ℝ)
    set Nb := (Fintype.card ({j // j ∉ S} → Cube n) : ℝ)
    have e1 : ∀ x : {j // j ∈ S} → Cube n,
        ((∑ y : {j // j ∉ S} → Cube n, cycleKernel f
          (fun j => if hj : j ∈ S then x ⟨j, hj⟩ else y ⟨j, hj⟩)) / Nb) ^ 2 * Nb ^ 2 =
        ∑ y, ∑ y', cycleKernel f (mrg S x y) * cycleKernel f (mrg S x y') := by
      intro x
      rw [div_pow, div_mul_cancel₀ _ (by positivity), sq, Finset.sum_mul_sum]
      rfl
    calc _ = (∑ x : {j // j ∈ S} → Cube n,
          ((∑ y : {j // j ∉ S} → Cube n, cycleKernel f
            (fun j => if hj : j ∈ S then x ⟨j, hj⟩ else y ⟨j, hj⟩)) / Nb) ^ 2) * Nb ^ 2 := by
          field_simp
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => e1 x)
  have hpos : (0 : ℝ) < (Fintype.card ({j // j ∈ S} → Cube n) : ℝ) *
      (Fintype.card ({j // j ∉ S} → Cube n) : ℝ) ^ 2 := by positivity
  rw [← hm] at h
  refine mul_right_cancel₀ hpos.ne' ?_
  rw [h, mul_assoc]

theorem single_eq {n k q : ℕ} (hq : 1 ≤ q) (f : OracleTuple n k) (i : Fin k → Fin q) :
    ∑ X : SampleArray n k q, cycleKernel f (fun j => X j (i j)) =
      (Fintype.card (SampleArray n k q) : ℝ) * ((∑ u, cycleKernel f u) /
        (Fintype.card (Fin k → Cube n) : ℝ)) := by
  have h := single_sum (C := Cube n) hq i (cycleKernel f)
  have hpos : (0 : ℝ) < (Fintype.card (Fin k → Cube n) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mul_div_assoc', eq_div_iff hpos.ne']
  exact h

theorem moment_nonneg {n k : ℕ} (f : OracleTuple n k) (S : Finset (Fin k)) :
    0 ≤ conditionalSecondMoment f S := by
  unfold conditionalSecondMoment
  exact div_nonneg (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem moment_empty {n k : ℕ} (f : OracleTuple n k) :
    conditionalSecondMoment f ∅ = ((∑ u, cycleKernel f u) /
        (Fintype.card (Fin k → Cube n) : ℝ)) ^ 2 := by
  have : IsEmpty {j // j ∈ (∅ : Finset (Fin k))} := ⟨fun j => absurd j.2 (Finset.notMem_empty _)⟩
  haveI : Unique ({j // j ∈ (∅ : Finset (Fin k))} → Cube n) := Pi.uniqueOfIsEmpty _
  have hm := merge_sum (C := Cube n) (∅ : Finset (Fin k)) (cycleKernel f)
  rw [Fintype.sum_unique] at hm
  have hc : (Fintype.card ({j // j ∉ (∅ : Finset (Fin k))} → Cube n) : ℝ) =
      (Fintype.card (Fin k → Cube n) : ℝ) := by
    congr 1
    exact Fintype.card_congr (Equiv.arrowCongr (Equiv.subtypeUnivEquiv
      (fun j => Finset.notMem_empty j)) (Equiv.refl _))
  unfold conditionalSecondMoment conditionalKernel
  rw [Fintype.sum_unique]
  rw [show (Fintype.card ({j // j ∈ (∅ : Finset (Fin k))} → Cube n) : ℝ) = 1 by
    rw [Fintype.card_unique, Nat.cast_one]]
  rw [div_one, hc, ← hm]
  rfl

theorem agree_count {k q : ℕ} (S : Finset (Fin k)) :
    (((univ.filter fun p : (Fin k → Fin q) × (Fin k → Fin q) => agree p.1 p.2 = S).card : ℕ) : ℝ)
      ≤ (q : ℝ) ^ k * (q : ℝ) ^ (k - S.card) := by
  have h : (univ.filter fun p : (Fin k → Fin q) × (Fin k → Fin q) => agree p.1 p.2 = S).card ≤
      (univ : Finset ((Fin k → Fin q) × ({j // j ∉ S} → Fin q))).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, fun j => p.2 j.1)) (fun _ _ => mem_univ _) ?_
    rintro ⟨i1, i1'⟩ h1 ⟨i2, i2'⟩ h2 heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    simp only [Prod.mk.injEq, funext_iff] at heq
    obtain ⟨e1, e2⟩ := heq
    have e1' : i1 = i2 := funext e1
    subst e1'
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j ∈ S
    · have a1 : j ∈ agree i1 i1' := h1 ▸ hj
      have a2 : j ∈ agree i1 i2' := h2 ▸ hj
      simp only [agree, mem_filter, mem_univ, true_and] at a1 a2
      simp only; rw [← a1, ← a2]
    · exact e2 ⟨j, hj⟩
  have hcard : (univ : Finset ((Fin k → Fin q) × ({j // j ∉ S} → Fin q))).card =
      q ^ k * q ^ (k - S.card) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have := (Nat.cast_le (α := ℝ)).2 (h.trans hcard.le)
  push_cast at this
  exact this

end CyclicForrelation.Even.CSM2

open Finset

namespace CyclicForrelation.Even.CSM2

theorem main (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (f : OracleTuple n k) :
    (∑ X : SampleArray n k q, (cartesianEstimator f X - cyclicSum f) ^ 2) /
        (Fintype.card (SampleArray n k q) : ℝ) ≤
      (cubeSize n : ℝ) ^ ((k : ℝ) - 2) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty),
          conditionalSecondMoment f S / (q : ℝ) ^ S.card := by
  classical
  set N : ℝ := (cubeSize n : ℝ) with hN
  have hNpos : 0 < N := by
    have : 0 < cubeSize n := by unfold cubeSize; positivity
    rw [hN]; exact_mod_cast this
  set A : ℝ := (Fintype.card (SampleArray n k q) : ℝ) with hA
  have hApos : 0 < A := by rw [hA]; exact_mod_cast Fintype.card_pos
  set Nk : ℝ := (Fintype.card (Fin k → Cube n) : ℝ) with hNk
  have hNk' : Nk = N ^ k := by
    rw [hNk, Fintype.card_fun, Fintype.card_fin]; push_cast; rw [cube_card]
  set h : (Fin k → Cube n) → ℝ := cycleKernel f with hh
  set μ : ℝ := (∑ u, h u) / Nk with hμ
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  set c : ℝ := N ^ ((k : ℝ) / 2 - 1) / (q : ℝ) ^ k with hc
  -- the estimator minus the target
  have hdiff : ∀ X : SampleArray n k q, cartesianEstimator f X - cyclicSum f =
      c * ∑ i : Fin k → Fin q, (h (fun j => X j (i j)) - μ) := by
    intro X
    have hT : cyclicSum f = c * ((q : ℝ) ^ k * μ) := by
      unfold cyclicSum
      rw [← hN]
      have key : N ^ ((k : ℝ) / 2 - 1) = N ^ (-(k : ℝ) / 2 - 1) * N ^ k := by
        rw [← Real.rpow_natCast N k, ← Real.rpow_add hNpos]; congr 1; ring
      rw [hc, hμ, hNk', key]
      field_simp
      rfl
    rw [hT, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    unfold cartesianEstimator
    rw [hc]; ring
  -- covariance of two summands
  have hcov : ∀ i i' : Fin k → Fin q,
      ∑ X : SampleArray n k q, (h (fun j => X j (i j)) - μ) * (h (fun j => X j (i' j)) - μ) =
        A * (conditionalSecondMoment f (agree i i') - μ ^ 2) := by
    intro i i'
    have e : ∀ X : SampleArray n k q,
        (h (fun j => X j (i j)) - μ) * (h (fun j => X j (i' j)) - μ) =
        h (fun j => X j (i j)) * h (fun j => X j (i' j)) - μ * h (fun j => X j (i j)) -
          μ * h (fun j => X j (i' j)) + μ ^ 2 := fun X => by ring
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, pair_eq hq f i i', single_eq hq f i,
      single_eq hq f i', Finset.sum_const, card_univ, nsmul_eq_mul]
    rw [← hμ, ← hA]; ring
  -- the exact second moment
  have hexact : (∑ X : SampleArray n k q, (cartesianEstimator f X - cyclicSum f) ^ 2) / A =
      c ^ 2 * ∑ i : Fin k → Fin q, ∑ i' : Fin k → Fin q,
        (conditionalSecondMoment f (agree i i') - μ ^ 2) := by
    have e1 : ∑ X : SampleArray n k q, (cartesianEstimator f X - cyclicSum f) ^ 2 =
        c ^ 2 * ∑ i : Fin k → Fin q, ∑ i' : Fin k → Fin q, ∑ X : SampleArray n k q,
          (h (fun j => X j (i j)) - μ) * (h (fun j => X j (i' j)) - μ) := by
      calc _ = ∑ X : SampleArray n k q, c ^ 2 * ∑ i : Fin k → Fin q, ∑ i' : Fin k → Fin q,
            (h (fun j => X j (i j)) - μ) * (h (fun j => X j (i' j)) - μ) := by
            refine Finset.sum_congr rfl (fun X _ => ?_)
            rw [hdiff, mul_pow, sq (∑ i : Fin k → Fin q, _), Finset.sum_mul_sum]
        _ = _ := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_comm]
    rw [e1]
    simp only [hcov]
    simp only [← Finset.mul_sum]
    field_simp
  rw [hA] at hexact
  rw [hexact]
  set G : Finset (Fin k) → ℝ := fun S => if S.Nonempty then conditionalSecondMoment f S else 0
    with hG
  have hGnn : ∀ S, 0 ≤ G S := by
    intro S; simp only [hG]; split_ifs
    · exact moment_nonneg f S
    · exact le_refl 0
  have step1 : ∑ i : Fin k → Fin q, ∑ i' : Fin k → Fin q,
      (conditionalSecondMoment f (agree i i') - μ ^ 2) ≤
      ∑ i : Fin k → Fin q, ∑ i' : Fin k → Fin q, G (agree i i') := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun i' _ => ?_))
    by_cases hne : (agree i i').Nonempty
    · simp only [hG, if_pos hne]; nlinarith [sq_nonneg μ]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [hG, hne, Finset.not_nonempty_empty, if_false]
      rw [moment_empty]
      have : ((∑ u, cycleKernel f u) / (Fintype.card (Fin k → Cube n) : ℝ)) ^ 2 = μ ^ 2 := rfl
      rw [this, sub_self]
  have step2 : ∑ i : Fin k → Fin q, ∑ i' : Fin k → Fin q, G (agree i i') =
      ∑ S : Finset (Fin k), (((univ.filter fun p : (Fin k → Fin q) × (Fin k → Fin q) =>
        agree p.1 p.2 = S).card : ℕ) : ℝ) * G S := by
    rw [← Fintype.sum_prod_type' (f := fun i i' => G (agree i i'))]
    rw [← Finset.sum_fiberwise univ (fun p : (Fin k → Fin q) × (Fin k → Fin q) => agree p.1 p.2)
      (fun p => G (agree p.1 p.2))]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  have step3 : ∑ S : Finset (Fin k), (((univ.filter fun p : (Fin k → Fin q) × (Fin k → Fin q) =>
        agree p.1 p.2 = S).card : ℕ) : ℝ) * G S ≤
      ∑ S : Finset (Fin k), ((q : ℝ) ^ k * (q : ℝ) ^ (k - S.card)) * G S :=
    Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_right (agree_count S) (hGnn S))
  have hc2 : c ^ 2 = N ^ ((k : ℝ) - 2) / (q : ℝ) ^ (2 * k) := by
    rw [hc, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← pow_mul]
    congr 2
    · push_cast; ring
    · ring
  have step4 : c ^ 2 * ∑ S : Finset (Fin k), ((q : ℝ) ^ k * (q : ℝ) ^ (k - S.card)) * G S =
      N ^ ((k : ℝ) - 2) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => S.Nonempty), conditionalSecondMoment f S / (q : ℝ) ^ S.card := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    have hs : S.card ≤ k := by simpa using S.card_le_univ
    have hq2 : (q : ℝ) ^ (k - S.card) * (q : ℝ) ^ S.card = (q : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    simp only [hG]
    split_ifs
    · rw [hc2, show (q : ℝ) ^ (2 * k) = (q : ℝ) ^ k * (q : ℝ) ^ (k - S.card) * (q : ℝ) ^ S.card by
        rw [mul_assoc, hq2, two_mul, pow_add]]
      field_simp
    · simp
  have hc2nn : 0 ≤ c ^ 2 := sq_nonneg c
  calc c ^ 2 * ∑ i : Fin k → Fin q, ∑ i' : Fin k → Fin q,
        (conditionalSecondMoment f (agree i i') - μ ^ 2)
      ≤ c ^ 2 * ∑ S : Finset (Fin k), ((q : ℝ) ^ k * (q : ℝ) ^ (k - S.card)) * G S := by
        refine mul_le_mul_of_nonneg_left ?_ hc2nn
        rw [← step2] at step3
        exact step1.trans step3
    _ = _ := step4

end CyclicForrelation.Even.CSM2

open CyclicForrelation.Even

theorem solution (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (f : OracleTuple n k) :
    (∑ X : SampleArray n k q, (cartesianEstimator f X - cyclicSum f) ^ 2) /
        (Fintype.card (SampleArray n k q) : ℝ) ≤
      (cubeSize n : ℝ) ^ ((k : ℝ) - 2) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty),
          conditionalSecondMoment f S / (q : ℝ) ^ S.card :=
  CyclicForrelation.Even.CSM2.main n k q hk hq f
