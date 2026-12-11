-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.character_convolution_identity
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:46:27.155437+00:00
-- url     : https://prove2.me/submissions/f98cf5d8-4e57-46f4-8ea7-3b6d9eaa5dfb

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_65.hex_75.Thm_KWSpectrum_Estimator_eq_17
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_43.hex_36.Thm_MixedCloning_Optimal_hook_content_formula

set_option maxRecDepth 1000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped BigOperators Matrix
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace CharacterConvolution

attribute [local instance] Classical.propDecidable

private abbrev row {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) (i : Fin n) : ℕ :=
  (e i).val.1

private abbrev col {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) (i : Fin n) : ℕ :=
  (e i).val.2

private lemma rowCol_injective {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) :
    Function.Injective (fun i => (row e i, col e i)) :=
  fun _ _ h => e.injective (Subtype.ext h)

/-- When the transported columns meet every row in distinct positions, the
resulting row-column incidences equal those of the original Young diagram. -/
private lemma transported_cells {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (p : Equiv.Perm (Fin n))
    (hp : Function.Injective (fun i => (row e (p i), col e i))) (i : Fin n) :
    (row e (p i), col e i) ∈ L := by
  let fiber (q : Equiv.Perm (Fin n)) (j r : ℕ) :=
    ((Finset.univ : Finset (Fin n)).filter fun x => col e x < j).filter (fun x => row e (q x) = r)
  have card_id (j r : ℕ) : (fiber 1 j r).card = min j (L.rowLen r) := by
    rw [← Finset.card_range (min j (L.rowLen r))]
    apply Finset.card_bij (fun x _ => col e x)
    · intro x hx
      have hx' : col e x < j ∧ row e x = r := ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
      have hm : (row e x, col e x) ∈ L := (e x).property
      exact Finset.mem_range.mpr (lt_min hx'.1 (hx'.2 ▸ YoungDiagram.mem_iff_lt_rowLen.mp hm))
    · intro x hx y hy hxy
      have hx' : col e x < j ∧ row e x = r := ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
      have hy' : col e y < j ∧ row e y = r := ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2, (Finset.mem_filter.mp hy).2⟩
      exact rowCol_injective e (Prod.ext (hx'.2.trans hy'.2.symm) hxy)
    · intro c hc
      have hc' := lt_min_iff.mp (Finset.mem_range.mp hc)
      let x : Fin n := e.symm ⟨(r,c), YoungDiagram.mem_iff_lt_rowLen.mpr hc'.2⟩
      have he : e x = ⟨(r,c), YoungDiagram.mem_iff_lt_rowLen.mpr hc'.2⟩ := e.apply_symm_apply _
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa only [col, he] using hc'.1
        · simp only [Equiv.Perm.one_apply, row, he]
      · simp [col, he]
  have card_le (j r : ℕ) : (fiber p j r).card ≤ (fiber 1 j r).card := by
    rw [card_id]
    apply le_min
    · suffices (fiber p j r).card ≤ (Finset.range j).card by simpa using this
      apply Finset.card_le_card_of_injOn (col e)
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      · intro x hx y hy hxy
        exact hp (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
    · rw [L.rowLen_eq_card]
      apply Finset.card_le_card_of_injOn (fun x => (e (p x)).val)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨(e (p x)).property, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        exact p.injective (e.injective (Subtype.ext hxy))
  let rows := Finset.univ.image (row e)
  have card_sum (q : Equiv.Perm (Fin n)) (j : ℕ) :
      (∑ r ∈ rows, (fiber q j r).card) =
        ((Finset.univ : Finset (Fin n)).filter fun x => col e x < j).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ (q x)))
  let r := row e (p i)
  let j := L.rowLen r
  have hr : r ∈ rows := Finset.mem_image_of_mem _ (Finset.mem_univ (p i))
  have hcards : (fiber p j r).card = (fiber 1 j r).card := by
    have hs := (card_sum p j).trans (card_sum 1 j).symm
    rw [← Finset.sum_erase_add _ _ hr, ← Finset.sum_erase_add _ _ hr] at hs
    have hle : (∑ a ∈ rows.erase r, (fiber p j a).card) ≤
        ∑ a ∈ rows.erase r, (fiber 1 j a).card := Finset.sum_le_sum (fun a _ => card_le j a)
    have := card_le j r
    omega
  let fullRow := (Finset.univ : Finset (Fin n)).filter (fun x => row e (p x) = r)
  have hfull : fullRow.card ≤ L.rowLen r := by
    rw [L.rowLen_eq_card]
    apply Finset.card_le_card_of_injOn (fun x => (e (p x)).val)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(e (p x)).property, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact p.injective (e.injective (Subtype.ext hxy))
  have hsub : fiber p j r ⊆ fullRow := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hset := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcards, card_id, min_self]
    exact hfull)
  have hi : i ∈ fiber p j r := by
    rw [hset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2

private abbrev IsRow {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (a : Equiv.Perm (Fin n)) : Prop := ∀ i, row e (a i) = row e i

private abbrev IsCol {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (b : Equiv.Perm (Fin n)) : Prop := ∀ i, col e (b i) = col e i

private def sgn {n : ℕ} (p : Equiv.Perm (Fin n)) : ℂ :=
  (((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ)

private lemma sgn_mul {n : ℕ} (a b : Equiv.Perm (Fin n)) : sgn (a * b) = sgn a * sgn b := by
  simp [sgn]

private lemma sgn_one {n : ℕ} : sgn (1 : Equiv.Perm (Fin n)) = 1 := by simp [sgn]

private lemma sgn_swap {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    sgn (Equiv.swap i j) = -1 := by simp [sgn, Equiv.Perm.sign_swap h]

private lemma swap_preserves {α β : Type*} [DecidableEq α] (f : α → β)
    {i j : α} (h : f i = f j) (x : α) : f (Equiv.swap i j x) = f x := by
  by_cases hx : x = i
  · subst x; simpa using h.symm
  by_cases hy : x = j
  · subst x; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

/-- A function with the row and column symmetries is determined by its identity value. -/
private lemma double_coset_value {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (f : Equiv.Perm (Fin n) → ℂ)
    (hrow : ∀ a, IsRow e a → ∀ p, f (a * p) = f p)
    (hcol : ∀ b, IsCol e b → ∀ p, f (p * b) = sgn b * f p)
    (p : Equiv.Perm (Fin n)) :
    f p = f 1 * ∑ a ∈ Finset.univ.filter (IsRow e), ∑ b ∈ Finset.univ.filter (IsCol e),
      if p = a * b then sgn b else 0 := by
  classical
  by_cases hi : Function.Injective (fun i => (row e (p i), col e i))
  · let map (i : Fin n) : Fin n := e.symm ⟨_, transported_cells e p hi i⟩
    have hmap (i : Fin n) : (e (map i)).val = (row e (p i), col e i) := by
      dsimp [map]
      rw [e.apply_symm_apply]
    have hmap_inj : Function.Injective map := by
      intro i j h
      apply hi
      exact (hmap i).symm.trans ((congrArg (fun x => (e x).val) h).trans (hmap j))
    let b : Equiv.Perm (Fin n) := Equiv.ofBijective map ⟨hmap_inj,
      Finite.injective_iff_surjective.mp hmap_inj⟩
    let a := p * b⁻¹
    have hbRow (i : Fin n) : row e (b i) = row e (p i) := by
      change row e (map i) = row e (p i)
      exact (Prod.mk.inj (hmap i)).1
    have hb : IsCol e b := by
      intro i
      change col e (map i) = col e i
      exact (Prod.mk.inj (hmap i)).2
    have ha : IsRow e a := by
      intro i
      simpa [a, Equiv.Perm.mul_apply] using (hbRow (b⁻¹ i)).symm
    have hprod : a * b = p := inv_mul_cancel_right p b
    have uniq : ∀ a' b', IsRow e a' → IsCol e b' → a' * b' = p → a' = a ∧ b' = b := by
      intro a' b' ha' hb' heq
      have hbEq : b' = b := by
        ext i : 1
        refine rowCol_injective e (a₁ := b' i) (a₂ := b i) ?_
        apply Prod.ext
        · change row e (b' i) = row e (b i)
          rw [hbRow, ← heq, Equiv.Perm.mul_apply, ha']
        · change col e (b' i) = col e (b i)
          rw [hb', hb]
      subst b'
      exact ⟨mul_right_cancel (heq.trans hprod.symm), rfl⟩
    have hval : f p = sgn b * f 1 := by
      rw [← hprod, hrow a ha]
      simpa only [one_mul] using hcol b hb 1
    rw [hval]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [if_pos hprod.symm, mul_comm]
    · intro b' hb' hne
      exact if_neg (fun h => hne ((uniq a b' ha (Finset.mem_filter.mp hb').2 h.symm).2))
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).elim
    · intro a' ha' hne
      apply Finset.sum_eq_zero
      intro b' hb'
      exact if_neg (fun h => hne ((uniq a' b' (Finset.mem_filter.mp ha').2
        (Finset.mem_filter.mp hb').2 h.symm).1))
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)).elim
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin n,
        (row e (p i), col e i) = (row e (p j), col e j) ∧ i ≠ j := by
      simpa [Function.Injective, and_assoc] using hi
    have hr : IsRow e (Equiv.swap (p i) (p j)) := swap_preserves (row e) ((Prod.mk.inj hij).1)
    have hc : IsCol e (Equiv.swap i j) := swap_preserves (col e) ((Prod.mk.inj hij).2)
    have hswap : Equiv.swap (p i) (p j) * p = p * Equiv.swap i j := by
      ext x : 1
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, p.injective.eq_iff]
      split_ifs <;> simp_all
    have hf := (hrow _ hr p).symm.trans ((congrArg f hswap).trans (hcol _ hc p))
    rw [sgn_swap hne, neg_one_mul] at hf
    have hzero : f p = 0 := by linear_combination hf / 2
    rw [hzero]
    symm
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rw [h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha', ha'] at hij
    exact hne (b.injective (rowCol_injective e (Prod.ext ((Prod.mk.inj hij).1)
      ((hb' i).trans (((Prod.mk.inj hij).2).trans (hb' j).symm)))))

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)

private def sandwich {d n : ℕ} (Y : Partition d n) (k : G n → ℂ) (g : G n) : ℂ :=
  ∑ a ∈ rowPermutations Y, ∑ b ∈ columnPermutations Y, sgn b * k (a⁻¹ * g * b⁻¹)

private lemma mul_preserves {n : ℕ} {α : Type*} (f : Fin n → α) {a b : G n}
    (ha : ∀ i, f (a i) = f i) (hb : ∀ i, f (b i) = f i) (i : Fin n) :
    f ((a * b) i) = f i := (ha (b i)).trans (hb i)

private lemma inv_preserves {n : ℕ} {α : Type*} (f : Fin n → α) {a : G n}
    (ha : ∀ i, f (a i) = f i) (i : Fin n) : f (a⁻¹ i) = f i := by
  simpa using (ha (a⁻¹ i)).symm

private lemma sandwich_row {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (x : G n) (hx : IsRow (cellNumbering Y).symm x) (g : G n) :
    sandwich Y k (x * g) = sandwich Y k g := by
  unfold sandwich
  apply Finset.sum_bij (fun a _ => x⁻¹ * a)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_preserves _ (inv_preserves _ hx)
      (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact mul_left_cancel h
  · intro a ha
    exact ⟨x * a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mul_preserves _ hx (Finset.mem_filter.mp ha).2⟩, inv_mul_cancel_left x a⟩
  · intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [mul_inv_rev, inv_inv, mul_assoc]

private lemma sandwich_col {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (x : G n) (hx : IsCol (cellNumbering Y).symm x) (g : G n) :
    sandwich Y k (g * x) = sgn x * sandwich Y k g := by
  unfold sandwich
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun b _ => b * x⁻¹)
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_preserves _
      (Finset.mem_filter.mp hb).2 (inv_preserves _ hx)⟩
  · intro b _ c _ h
    exact mul_right_cancel h
  · intro b hb
    exact ⟨b * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mul_preserves _ (Finset.mem_filter.mp hb).2 hx⟩, mul_inv_cancel_right b x⟩
  · intro b _
    rw [mul_inv_rev, inv_inv]
    have hsign : sgn b = sgn x * sgn (b * x⁻¹) := by
      rw [mul_comm, ← sgn_mul, inv_mul_cancel_right]
    rw [← mul_assoc (sgn x), ← hsign]
    simp only [mul_assoc]

private def kernel {n : ℕ} (k : G n → ℂ) : Matrix (G n) (G n) ℂ :=
  fun g h => k (g * h⁻¹)

/-- A class kernel acts by a scalar on the Young symmetrizer image. -/
private lemma kernel_young {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (hk : ∀ a b, k (a * b) = k (b * a)) :
    kernel k * youngRightOperator Y = (sandwich Y k 1) • youngRightOperator Y := by
  ext g h
  have hentry : (kernel k * youngRightOperator Y) g h = sandwich Y k (h⁻¹ * g) := by
    simp only [Matrix.mul_apply, kernel, youngRightOperator, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold sandwich
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change k (g * (h * a * b)⁻¹) * sgn b = sgn b * k (a⁻¹ * (h⁻¹ * g) * b⁻¹)
    rw [mul_comm, mul_inv_rev, mul_inv_rev]
    congr 1
    calc
      k (g * (b⁻¹ * (a⁻¹ * h⁻¹))) = k ((g * b⁻¹) * (a⁻¹ * h⁻¹)) := by simp [mul_assoc]
      _ = k ((a⁻¹ * h⁻¹) * (g * b⁻¹)) := hk _ _
      _ = _ := by simp [mul_assoc]
  rw [hentry, double_coset_value (cellNumbering Y).symm (sandwich Y k)
    (sandwich_row Y k) (sandwich_col Y k)]
  simp only [Matrix.smul_apply, smul_eq_mul, youngRightOperator, Matrix.of_apply, sgn, rowPermutations, columnPermutations, mul_assoc, inv_mul_eq_iff_eq_mul]

private lemma kernel_projection {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (hk : ∀ a b, k (a * b) = k (b * a)) :
    kernel k * spechtProjection Y = (sandwich Y k 1) • spechtProjection Y := by
  have hfix (x : EuclideanSpace ℂ (G n)) :
      (Matrix.toEuclideanLin (kernel k)) ((spechtSpace Y).starProjection x) =
        (sandwich Y k 1) • (spechtSpace Y).starProjection x := by
    obtain ⟨y, hy⟩ : (spechtSpace Y).starProjection x ∈ spechtSpace Y := Submodule.coe_mem _
    rw [← hy]
    calc
      _ = Matrix.toEuclideanLin (kernel k * youngRightOperator Y) y := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = _ := by rw [kernel_young Y k hk, map_smul, LinearMap.smul_apply]
  ext g h
  have h := congrArg (fun x : EuclideanSpace ℂ (G n) => x g) (hfix (ket h))
  simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, spechtProjection, Matrix.of_apply, ket, EuclideanSpace.inner_single_left,
    PiLp.smul_apply, smul_eq_mul, map_one, one_mul] using h

private lemma fullCycle_inv {n : ℕ} (p : G n) : fullCycle p⁻¹ = fullCycle p := by
  simp [fullCycle, Equiv.Perm.cycleType_inv]

private lemma fullCycle_conj {n : ℕ} (a p : G n) : fullCycle (a * p * a⁻¹) = fullCycle p := by
  simp [fullCycle, Equiv.Perm.cycleType_conj]

private lemma fullCycle_mul_comm {n : ℕ} (a b : G n) : fullCycle (a * b) = fullCycle (b * a) := by
  have h := fullCycle_conj a (b * a)
  simpa only [← mul_assoc a b a, mul_assoc (a * b), mul_inv_cancel, mul_one] using h

private lemma cycle_quotient_card {n : ℕ} (p : G n) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = (fullCycle p).card := by
  classical
  let map (i : Fin n) : p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
    if hi : i ∈ p.support then
      Sum.inl ⟨p.cycleOf i, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
    else Sum.inr ⟨i, Equiv.Perm.notMem_support.mp hi⟩
  have same (i j : Fin n) : map i = map j ↔ p.SameCycle i j := by
    by_cases hi : i ∈ p.support <;> by_cases hj : j ∈ p.support
    · simp only [map, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
      exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support hi hj).symm
    · simp only [map, dif_pos hi, dif_neg hj, reduceCtorEq, false_iff]
      exact fun h => hj (h.mem_support_iff.mp hi)
    · simp only [map, dif_pos hj, dif_neg hi, reduceCtorEq, false_iff]
      exact fun h => hi (h.mem_support_iff.mpr hj)
    · simp only [map, dif_neg hi, dif_neg hj, Sum.inr.injEq, Subtype.mk.injEq]
      exact ⟨fun h => h.sameCycle p, fun h => h.eq_of_left (Equiv.Perm.notMem_support.mp hi)⟩
  let lift : Quotient (Equiv.Perm.SameCycle.setoid p) →
      p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
    Quotient.lift map fun i j h => (same i j).mpr h
  have hinj : Function.Injective lift := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | h i j => exact fun h => Quotient.sound ((same i j).mp h)
  have hsurj : Function.Surjective lift := by
    rintro (⟨q, hq⟩ | ⟨i, hi⟩)
    · have hc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hq).1
      obtain ⟨i, hi, _⟩ := hc
      have hi : i ∈ q.support := Equiv.Perm.mem_support.mpr hi
      have heq := Equiv.Perm.cycle_is_cycleOf hi hq
      have hp : i ∈ p.support := Equiv.Perm.support_cycleOf_le p i (heq ▸ hi)
      use Quotient.mk _ i
      simp only [lift, Quotient.lift_mk, map, dif_pos hp, Sum.inl.injEq, Subtype.mk.injEq]
      exact heq.symm
    · have hp := Equiv.Perm.notMem_support.mpr hi
      use Quotient.mk _ i
      simp [lift, map, hp]
  rw [Nat.card_congr (Equiv.ofBijective lift ⟨hinj, hsurj⟩)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe,
    Equiv.Perm.card_fixedPoints, Fintype.card_fin, fullCycle,
    Multiset.card_add, Multiset.card_replicate, Equiv.Perm.cycleType_def, Multiset.card_map,
    Finset.card_def]
  rw [← Equiv.Perm.cycleType_def, Equiv.Perm.sum_cycleType]
  rfl

private def coloring_equiv {n d : ℕ} (p : G n) :
    {x : Fin n → Fin d // x ∘ p = x} ≃ (Quotient (Equiv.Perm.SameCycle.setoid p) → Fin d) where
  toFun x := Quotient.lift x.1 (by
    intro i j h
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq p (show p.SameCycle i j from h)
    have he (k : ℕ) : x.1 ((p ^ k) i) = x.1 i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrFun x.2 ((p ^ k) i)).trans ih
    rw [← hm.2.2, he m])
  invFun f := ⟨fun i => f (Quotient.mk _ i), funext fun i =>
    congrArg f (Quotient.sound ((Equiv.Perm.SameCycle.refl p i).apply_left : p.SameCycle (p i) i))⟩
  left_inv x := Subtype.ext rfl
  right_inv f := funext fun q => Quotient.inductionOn q (fun _ => rfl)

/-- The fixed tensor words choose one letter independently on each cycle. -/
private lemma tensor_trace {n d : ℕ} (p : G n) :
    (tensorPermutation d n p).trace = (d : ℂ) ^ (fullCycle p).card := by
  classical
  unfold Matrix.trace
  simp only [Matrix.diag_apply, tensorPermutation, Matrix.of_apply]
  have hp (x : Fin n → Fin d) : x = x ∘ p.symm ↔ x ∘ p = x := by
    constructor <;> intro h <;> funext i
    · simpa using congrFun h (p i)
    · simpa using congrFun h (p.symm i)
  simp only [hp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun x : Fin n → Fin d => x ∘ p = x).card =
      d ^ (fullCycle p).card := by
    let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
    let : Fintype Q := Fintype.ofFinite _
    have hc : Fintype.card {x : Fin n → Fin d // x ∘ p = x} =
        (Finset.univ.filter fun x : Fin n → Fin d => x ∘ p = x).card :=
      Fintype.card_subtype (fun x : Fin n → Fin d => x ∘ p = x)
    rw [← hc, Fintype.card_congr (coloring_equiv (d := d) p), Fintype.card_fun,
      Fintype.card_fin, ← Nat.card_eq_fintype_card, cycle_quotient_card]
  rw [hcard, Nat.cast_pow]


private lemma leftRegular_kernel {n : ℕ} (k : G n → ℂ) (u : G n) :
    (∑ w : G n, k (u * w) • leftRegular w) = leftRegular u⁻¹ * kernel k := by
  apply Matrix.ext
  intro g h
  have hr : (leftRegular u⁻¹ * kernel k) g h = k ((u * g) * h⁻¹) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (u * g)]
    · simp [leftRegular, kernel]
    · intro z _ hz
      have hz' : g ≠ u⁻¹ * z := fun he => hz (by rw [he, mul_inv_cancel_left])
      simp [leftRegular, hz']
    · simp
  rw [hr, Matrix.sum_apply, Finset.sum_eq_single (g * h⁻¹)]
  · simp [leftRegular, mul_assoc]
  · intro w _ hw
    have hw' : g ≠ w * h := fun he => hw (by rw [he, mul_inv_cancel_right])
    simp [leftRegular, hw']
  · simp

private lemma projection_adjoint {d n : ℕ} (Y : Partition d n) :
    (spechtProjection Y)ᴴ = spechtProjection Y := by
  apply Matrix.ext
  intro i j
  let K := spechtSpace Y
  change star (inner ℂ (ket j) (K.starProjection (ket i))) =
    inner ℂ (ket i) (K.starProjection (ket j))
  exact (inner_conj_symm (𝕜 := ℂ) (K.starProjection (ket i)) (ket j)).trans
    (K.inner_starProjection_left_eq_right (ket i) (ket j))

private lemma regular_adjoint {n : ℕ} (p : G n) : (leftRegular p)ᴴ = leftRegular p⁻¹ := by
  apply Matrix.ext
  intro i j
  have he : j = p * i ↔ i = p⁻¹ * j := by
    constructor <;> intro h <;> rw [h] <;> group
  rw [Matrix.conjTranspose_apply]
  simp only [leftRegular, Matrix.of_apply, he]
  split_ifs <;> simp

private lemma spechtCharacter_inv_re {d n : ℕ} (Y : Partition d n) (u : G n) :
    (spechtCharacter Y u⁻¹).re = (spechtCharacter Y u).re := by
  unfold spechtCharacter
  calc
    (leftRegular u⁻¹ * spechtProjection Y).trace.re =
        ((leftRegular u * spechtProjection Y)ᴴ).trace.re := by
      rw [Matrix.conjTranspose_mul, projection_adjoint, regular_adjoint, Matrix.trace_mul_comm]
    _ = _ := by rw [Matrix.trace_conjTranspose]; rfl

private lemma weighted_character {d n : ℕ} (Y : Partition d n) (u : G n) (t : ℝ) :
    (∑ w : G n, (spechtCharacter Y w).re * t ^ (fullCycle (u * w)).card) =
      (sandwich Y (fun w => (t : ℂ) ^ (fullCycle w).card) 1).re *
        (spechtCharacter Y u).re := by
  let k : G n → ℂ := fun w => (t : ℂ) ^ (fullCycle w).card
  have hk (a b : G n) : k (a * b) = k (b * a) := by simp only [k, fullCycle_mul_comm a b]
  have he : (∑ w : G n, k (u * w) * spechtCharacter Y w) =
      sandwich Y k 1 * spechtCharacter Y u⁻¹ := by
    unfold spechtCharacter
    simp only [← smul_eq_mul (a := k _), ← Matrix.trace_smul, ← Matrix.smul_mul,
      ← Matrix.trace_sum, ← Matrix.sum_mul]
    rw [leftRegular_kernel, Matrix.mul_assoc, kernel_projection Y k hk, Matrix.mul_smul,
      Matrix.trace_smul]
    rfl
  have him : (sandwich Y k 1).im = 0 := by
    simp [sandwich, k, sgn, Complex.mul_im, ← Complex.ofReal_pow]
  have h := congrArg Complex.re he
  simp only [Complex.re_sum, Complex.mul_re, him, zero_mul, sub_zero] at h
  simp only [k, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, spechtCharacter_inv_re] at h
  simpa only [← Complex.ofReal_pow, mul_comm (t ^ _) ((spechtCharacter Y _).re)] using h

private lemma rowcol_trivial {d n : ℕ} (Y : Partition d n) (a b : G n)
    (ha : a ∈ rowPermutations Y) (hb : b ∈ columnPermutations Y)
    (hab : (1 : G n) = 1 * a * b) : b = 1 := by
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  refine Equiv.ext fun i => ?_
  have h1 : a (b i) = i := by
    have h := congrArg (fun p : G n => p i) hab.symm
    simpa only [one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
  have hr := ha' (b i)
  rw [h1] at hr
  exact rowCol_injective (cellNumbering Y).symm (Prod.ext hr.symm (hb' i))

private lemma young_one_one {d n : ℕ} (Y : Partition d n) : youngRightOperator Y 1 1 = 1 := by
  have hr : (1 : G n) ∈ rowPermutations Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  have hc : (1 : G n) ∈ columnPermutations Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  unfold youngRightOperator
  rw [Matrix.of_apply, Finset.sum_eq_single_of_mem 1 hr]
  · rw [Finset.sum_eq_single_of_mem 1 hc]
    · simp
    · intro b hb hne
      exact if_neg (fun h => hne (rowcol_trivial Y 1 b hr hb h))
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro h
    have hb1 := rowcol_trivial Y a b ha hb h
    subst b
    exact hne (by simpa using h.symm)

private lemma specht_finrank_ne_zero {d n : ℕ} (Y : Partition d n) :
    Module.finrank ℂ (spechtSpace Y) ≠ 0 := by
  intro h0
  have hbot := Submodule.finrank_eq_zero.mp h0
  let v := Matrix.toEuclideanLin (youngRightOperator Y) (EuclideanSpace.single (1 : G n) (1 : ℂ))
  have hv : v ∈ spechtSpace Y := LinearMap.mem_range_self _ _
  rw [hbot, Submodule.mem_bot] at hv
  have h1 : v (1 : G n) = 1 := by
    simp [v, Matrix.toLpLin_apply, young_one_one]
  rw [hv] at h1
  simp at h1

private lemma spechtCharacter_one {d n : ℕ} (Y : Partition d n) :
    spechtCharacter Y 1 = (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
  unfold spechtCharacter
  have hL : leftRegular (1 : G n) = 1 := by
    apply Matrix.ext
    intro g h
    simp [leftRegular, Matrix.one_apply]
  rw [hL, Matrix.one_mul]
  let K := spechtSpace Y
  let P : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) := K.starProjection.toLinearMap
  have htrace : LinearMap.trace ℂ _ P = (Module.finrank ℂ K : ℂ) := by
    have hP : P = K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap := rfl
    rw [hP, LinearMap.trace_comp_comm']
    have hid : K.orthogonalProjectionOnto.toLinearMap ∘ₗ K.subtype = LinearMap.id := by
      ext x
      simp
    rw [hid, LinearMap.trace_id]
  rw [← htrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (G n) ℂ)]
  simp [Matrix.trace, spechtProjection, P, K, ket, EuclideanSpace.basisFun_apply]

private lemma schurDimension_count {d n : ℕ} (Y : Partition d n) :
    schurDimension Y = MixedCloning.Optimal.schurCount Y.val d := by
  have h (T : Y.val.cells → Fin d) :
      IsSemistandardFilling Y T ↔ MixedCloning.Optimal.IsSSYT Y.val d T := by
    constructor
    · intro h
      refine ⟨?_, fun a b hab hlt => (h a b).2 hab hlt⟩
      intro a b hab hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (h a b).1 hab hlt
      · have : a = b := Subtype.ext (Prod.ext hab heq)
        subst b
        exact le_rfl
    · intro h a b
      exact ⟨fun hab hlt => h.1 a b hab hlt.le, h.2 a b⟩
  unfold schurDimension MixedCloning.Optimal.schurCount
  simp only [schurPolynomial, map_sum, map_prod, MvPolynomial.eval_X, Finset.prod_const_one,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  simpa only [h] using (Fintype.card_subtype (MixedCloning.Optimal.IsSSYT Y.val d)).symm

private lemma piKron_one (d n : ℕ) : piKron n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  apply Matrix.ext
  intro x y
  simp [piKron, Matrix.one_apply, Finset.prod_boole, funext_iff]

private lemma identity_value {d n : ℕ} (Y : Partition d n) :
    (∑ w : G n, (spechtCharacter Y w).re * (d : ℝ) ^ (fullCycle w).card) =
      (n.factorial : ℝ) * schurDimension Y := by
  have h17 := KWSpectrum.Estimator.eq_17 Y (1 : Matrix (Fin d) (Fin d) ℂ)
  have h20 := KWSpectrum.Estimator.eq_20 Y 1 (one_mem _) (fun _ => 1)
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.one_mul, star_one] at h20
  rw [piKron_one, Matrix.one_mul, h20] at h17
  have hτ : (isotypicProjector Y).trace =
      ((Module.finrank ℂ (spechtSpace Y) : ℂ) / n.factorial) *
        ∑ w : G n, spechtCharacter Y w * (d : ℂ) ^ (fullCycle w).card := by
    rw [isotypicProjector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    congr 1
    simp only [Matrix.trace_smul, tensor_trace, smul_eq_mul]
    rw [← Equiv.sum_comp (Equiv.inv (G n))]
    simp only [Equiv.inv_apply, inv_inv, fullCycle_inv]
  rw [hτ] at h17
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hdim : (Module.finrank ℂ (spechtSpace Y) : ℂ) ≠ 0 := by
    exact_mod_cast specht_finrank_ne_zero Y
  field_simp [hn] at h17
  have hc : (∑ w : G n, spechtCharacter Y w * (d : ℂ) ^ (fullCycle w).card) =
      (n.factorial : ℂ) * (schurDimension Y : ℂ) := by
    simpa only [schurDimension, mul_comm] using h17
  have hre := congrArg Complex.re hc
  simpa [map_sum, Complex.mul_re, ← Complex.ofReal_natCast, ← Complex.ofReal_pow] using hre


private lemma fullCycle_card_one (n : ℕ) : (fullCycle (1 : G n)).card = n := by
  simp [fullCycle]

private lemma fullCycle_card_lt {n : ℕ} {w : G n} (hw : w ≠ 1) :
    (fullCycle w).card < n := by
  have hsum (s : Multiset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) : 2 * s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have ht := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have h := hsum w.cycleType (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
  have hc := Equiv.Perm.card_cycleType_pos.mpr hw
  have hle : w.support.card ≤ n := by simpa using Finset.card_le_univ w.support
  rw [Equiv.Perm.sum_cycleType] at h
  simp only [fullCycle, Multiset.card_add, Multiset.card_replicate]
  omega

/-- The leading coefficient identifies the constant in the hook-content formula. -/
private lemma identity_polynomial (nu : YoungDiagram) (t : ℝ) :
    (∑ w : G nu.card, character nu w * t ^ (fullCycle w).card) =
      character nu 1 * contentProduct t nu := by
  let P : Polynomial ℝ := ∑ w : G nu.card, Polynomial.C (character nu w) * Polynomial.X ^ (fullCycle w).card
  let Q : Polynomial ℝ := ∏ c ∈ nu.cells, (Polynomial.X + Polynomial.C (content c : ℝ))
  let hookProd : ℝ := ∏ c ∈ nu.cells, (MixedCloning.Optimal.hook nu c : ℝ)
  let a : ℝ := (nu.card.factorial : ℝ) / hookProd
  have hP (x : ℝ) : P.eval x = ∑ w : G nu.card, character nu w * x ^ (fullCycle w).card := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hQ (x : ℝ) : Q.eval x = contentProduct x nu := by
    simp only [Q, contentProduct, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
  have hpq : P = Polynomial.C a * Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    let inputs : ℕ → ℝ := fun m => ((nu.colLen 0 + m : ℕ) : ℝ)
    have hinj : Function.Injective inputs := by
      intro m k h
      change ((nu.colLen 0 + m : ℕ) : ℝ) = ((nu.colLen 0 + k : ℕ) : ℝ) at h
      have h' : nu.colLen 0 + m = nu.colLen 0 + k := by exact_mod_cast h
      omega
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨m, rfl⟩
    let d := nu.colLen 0 + m
    have hd : nu.colLen 0 ≤ d := Nat.le_add_right _ _
    let Y : Partition d nu.card := ⟨nu, rfl, hd⟩
    change P.eval (d : ℝ) = (Polynomial.C a * Q).eval (d : ℝ)
    simp only [hP, Polynomial.eval_mul, Polynomial.eval_C, hQ, a]
    have ht := identity_value Y
    change (∑ w : G nu.card, character nu w * (d : ℝ) ^ (fullCycle w).card) =
      (nu.card.factorial : ℝ) * schurDimension Y at ht
    rw [ht, schurDimension_count Y]
    change (nu.card.factorial : ℝ) * (MixedCloning.Optimal.schurCount nu d : ℝ) = _
    rw [MixedCloning.Optimal.hook_content_formula d nu hd, Finset.prod_div_distrib]
    unfold hookProd contentProduct MixedCloning.Optimal.content content
    ring
  have hPc : P.coeff nu.card = character nu 1 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (1 : G nu.card)]
    · simp [fullCycle_card_one]
    · intro w _ hw
      have h := (fullCycle_card_lt hw).ne
      simp [Ne.symm h]
    · simp
  have hQdeg : Q.natDegree = nu.card := by
    unfold Q
    rw [Polynomial.natDegree_prod_of_monic nu.cells _ (fun c _ => Polynomial.monic_X_add_C _)]
    exact (Finset.sum_const_nat (fun _ _ => Polynomial.natDegree_X_add_C _)).trans (mul_one _)
  have hQc : Q.coeff nu.card = 1 := by
    rw [← hQdeg]
    exact (Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_add_C _)).coeff_natDegree
  have ha : character nu 1 = a := by
    have h := congrArg (fun R : Polynomial ℝ => R.coeff nu.card) hpq
    simpa only [hPc, Polynomial.coeff_C_mul, hQc, mul_one] using h
  rw [← hP, hpq, Polynomial.eval_mul, Polynomial.eval_C, hQ, ha]

private lemma convolution (nu : YoungDiagram) (u : G nu.card) (t : ℝ) :
    (∑ w : G nu.card, character nu w * t ^ (fullCycle (u * w)).card) =
      character nu u * contentProduct t nu := by
  let Y := ownShape nu
  let a := (sandwich Y (fun w => (t : ℂ) ^ (fullCycle w).card) 1).re
  have h := weighted_character Y u t
  change (∑ w : G nu.card, character nu w * t ^ (fullCycle (u * w)).card) =
    a * character nu u at h
  have h1 := weighted_character Y 1 t
  simp only [one_mul] at h1
  change (∑ w : G nu.card, character nu w * t ^ (fullCycle w).card) = a * character nu 1 at h1
  rw [identity_polynomial] at h1
  have hχ : character nu 1 ≠ 0 := by
    change (spechtCharacter Y 1).re ≠ 0
    rw [spechtCharacter_one, Complex.natCast_re]
    exact_mod_cast specht_finrank_ne_zero Y
  have ha : a = contentProduct t nu := by
    apply mul_right_cancel₀ hχ
    rw [← h1, mul_comm]
  rw [h, ha, mul_comm]

end CharacterConvolution

/-- The convolution of a Specht character with the full-cycle weight. -/
theorem solution (nu : YoungDiagram) (u : Equiv.Perm (Fin nu.card)) (d : ℕ) (_hd : 0 < d) :
    ((∑ w : Equiv.Perm (Fin nu.card),
      character nu w * (d : ℝ)^(fullCycle (u*w)).card) / nu.card.factorial) =
      character nu u * contentProduct d nu / nu.card.factorial := by
  rw [CharacterConvolution.convolution]
