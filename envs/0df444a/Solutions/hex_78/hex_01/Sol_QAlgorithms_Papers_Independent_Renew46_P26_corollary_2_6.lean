-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Renew46.P26.corollary_2_6
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:42:48.267964+00:00
-- url     : https://prove2.me/submissions/390a6f39-f191-464d-8162-541e79e9f4e0

import Definitions.hex_51.hex_e9.Def_QAlgorithms_Papers_Independent_Renew46_P26

open QAlgorithms.Papers.Independent.Renew46.P26
open scoped BigOperators

noncomputable section
namespace P26Proof

open Equiv Equiv.Perm

private abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
private abbrev basis {n : ℕ} : PermN n →* SymmetricAlgebra n := MonoidAlgebra.of ℂ _

private def conjugate {n : ℕ} (g : PermN n) : SymmetricAlgebra n ≃ₐ[ℂ] SymmetricAlgebra n :=
  MonoidAlgebra.domCongr ℂ ℂ (MulAut.conj g)

private lemma conjugate_basis {n : ℕ} (g p : PermN n) :
    conjugate g (basis p) = basis (g * p * g⁻¹) := by
  simp [conjugate]

private lemma conjugate_coeff {n : ℕ} (g : PermN n) (a : SymmetricAlgebra n) (p : PermN n) :
    (conjugate g a).coeff p = a.coeff (g⁻¹ * p * g) := by
  simp [conjugate]

private lemma conjugate_eq_mul {n : ℕ} (g : PermN n) (a : SymmetricAlgebra n) :
    conjugate g a = basis g * a * basis g⁻¹ := by
  induction a using MonoidAlgebra.induction_on with
  | of p => simp only [conjugate_basis, map_mul]
  | add a b ha hb => simp [ha, hb, mul_add, add_mul]
  | smul r a ha => simp [ha]

private lemma conjugate_fixed_iff {n : ℕ} (g : PermN n) (a : SymmetricAlgebra n) :
    conjugate g a = a ↔ Commute (basis g) a := by
  rw [conjugate_eq_mul, Commute, SemiconjBy]
  have hg : basis g⁻¹ * basis g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hg' : basis g * basis g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  constructor
  · intro h
    have hh := congrArg (· * basis g) h
    rwa [mul_assoc (basis g * a), hg, mul_one] at hh
  · intro h
    rw [h, mul_assoc, hg', mul_one]

private lemma central_iff {n : ℕ} (a : SymmetricAlgebra n) :
    a ∈ Subalgebra.center ℂ (SymmetricAlgebra n) ↔ ∀ g : PermN n, conjugate g a = a := by
  rw [Subalgebra.mem_center_iff]
  simp only [conjugate_fixed_iff]
  constructor
  · exact fun h g => h (basis g)
  · intro h b
    change Commute b a
    induction b using MonoidAlgebra.induction_on with
    | of g => exact h g
    | add b c hb hc => exact hb.add_left hc
    | smul r b hb => exact hb.smul_left r

private def classSum {n : ℕ} (p : PermN n) : SymmetricAlgebra n :=
  ∑ q ∈ Finset.univ.filter (IsConj p), basis q

private lemma classSum_coeff {n : ℕ} (p q : PermN n) :
    (classSum p).coeff q = if IsConj p q then 1 else 0 := by
  classical
  simp [classSum, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, Finsupp.single_apply]

private lemma classSum_central {n : ℕ} (p : PermN n) :
    classSum p ∈ Subalgebra.center ℂ (SymmetricAlgebra n) := by
  rw [central_iff]
  intro g
  ext q
  rw [conjugate_coeff, classSum_coeff, classSum_coeff]
  have h : IsConj q (g⁻¹ * q * g) := isConj_iff.mpr ⟨g⁻¹, by simp⟩
  simp only [show IsConj p (g⁻¹ * q * g) ↔ IsConj p q from
    ⟨fun hp => hp.trans h.symm, fun hp => hp.trans h⟩]

private lemma central_coeff_eq {n : ℕ} {a : SymmetricAlgebra n}
    (ha : a ∈ Subalgebra.center ℂ (SymmetricAlgebra n)) {p q : PermN n} (h : IsConj p q) :
    a.coeff p = a.coeff q := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  have hh := congrArg (fun (b : SymmetricAlgebra n) => b.coeff p)
    ((central_iff a).mp ha g⁻¹)
  rwa [conjugate_coeff, inv_inv, eq_comm] at hh

private lemma conjugate_swap {n : ℕ} (g : PermN n) (j i : Fin n) :
    conjugate g (swapAlgebraElement j i) = swapAlgebraElement (g j) (g i) := by
  change conjugate g (basis (swap j i)) = basis (swap (g j) (g i))
  rw [conjugate_basis, mul_swap_eq_swap_mul, mul_assoc, mul_inv_cancel, mul_one]

private def starSum {n : ℕ} (i : Fin n) (s : Finset (Fin n)) : SymmetricAlgebra n :=
  ∑ j ∈ s, swapAlgebraElement j i

private lemma conjugate_starSum {n : ℕ} (g : PermN n) (i : Fin n) (s : Finset (Fin n)) :
    conjugate g (starSum i s) = starSum (g i) (s.map g.toEmbedding) := by
  simp [starSum, conjugate_swap]

private lemma yjm_eq_starSum {n : ℕ} (i : Fin n) : yjm i = starSum i (Finset.Iio i) := by
  unfold yjm starSum
  congr 1
  apply Finset.ext
  simp

private lemma yjm_conjugate_fixed {n : ℕ} (g : PermN n) (i : Fin n)
    (hi : g i = i) (h : ∀ j, g j < i ↔ j < i) : conjugate g (yjm i) = yjm i := by
  rw [yjm_eq_starSum, conjugate_starSum, hi]
  congr 1
  ext j
  obtain ⟨j, rfl⟩ := g.surjective j
  simp [h]

private lemma yjm_commute {n : ℕ} (i j : Fin n) : Commute (yjm i) (yjm j) := by
  wlog h : i ≤ j generalizing i j
  · exact (this j i (le_of_not_ge h)).symm
  rcases h.eq_or_lt with rfl | h
  · exact Commute.refl _
  rw [yjm_eq_starSum i, starSum]
  apply Commute.sum_left
  intro k hk
  have hk' := Finset.mem_Iio.mp hk
  change Commute (basis (swap k i)) (yjm j)
  apply (conjugate_fixed_iff _ _).mp
  apply yjm_conjugate_fixed
  · exact swap_apply_of_ne_of_ne (hk'.trans h).ne.symm h.ne.symm
  · intro l
    simp only [Equiv.swap_apply_def]
    split_ifs with h₁ h₂ <;> simp_all [hk'.trans h]

private lemma adjacent_star_decomposition {n : ℕ} (p q : Fin n) (hpq : p.val + 1 = q.val) :
    yjm q = starSum q (Finset.Iio p) + swapAlgebraElement p q := by
  have he : Finset.Iio q = insert p (Finset.Iio p) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  rw [yjm_eq_starSum, he, starSum, Finset.sum_insert (by simp), add_comm]
  rfl

private lemma adjacent_conjugations {n : ℕ} (p q : Fin n) (hpq : p.val + 1 = q.val) :
    let s := swapAlgebraElement p q
    let c := conjugate (swap p q)
    c (yjm p) = yjm q - s ∧ c (yjm q) = yjm p + s := by
  dsimp only
  have hlt : p < q := by omega
  have hsm (i : Fin n) :
      conjugate (swap p q) (starSum i (Finset.Iio p)) =
        starSum (swap p q i) (Finset.Iio p) := by
    simp only [starSum, map_sum, conjugate_swap]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_Iio.mp hj
    rw [swap_apply_of_ne_of_ne h.ne (h.trans hlt).ne]
  have hs : conjugate (swap p q) (swapAlgebraElement p q) = swapAlgebraElement p q := by
    rw [conjugate_swap, swap_apply_left, swap_apply_right]
    simp [swapAlgebraElement, swap_comm q p]
  have hd := adjacent_star_decomposition p q hpq
  refine ⟨?_, ?_⟩
  · rw [yjm_eq_starSum p, hsm, swap_apply_left, hd, add_sub_cancel_right]
  · rw [hd, map_add, hsm, swap_apply_right, hs, ← yjm_eq_starSum]

private lemma pair_power_recurrence {R : Type*} [Ring R] {x y : R} (h : Commute x y) (r : ℕ) :
    x ^ (r + 2) + y ^ (r + 2) =
      (x + y) * (x ^ (r + 1) + y ^ (r + 1)) - (x * y) * (x ^ r + y ^ r) := by
  have h₁ : y * x ^ (r + 1) = x * y * x ^ r := by rw [pow_succ', ← mul_assoc, h.eq]
  have h₂ : x * y ^ (r + 1) = x * y * y ^ r := by rw [pow_succ', mul_assoc]
  rw [pow_succ' x (r + 1), pow_succ' y (r + 1)]
  simp only [mul_add, add_mul, h₁, h₂]
  abel

private lemma pair_powers_fixed {R : Type*} [Ring R] (c : R →+* R) {x y : R}
    (h : Commute x y) (hadd : c (x + y) = x + y) (hmul : c (x * y) = x * y) (r : ℕ) :
    c (x ^ r + y ^ r) = x ^ r + y ^ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r
    · simp
    · simpa using hadd
    · rw [pair_power_recurrence h, map_sub, map_mul, map_mul, hadd, hmul,
        ih (r + 1) (by omega), ih r (by omega)]

/-- Adjacent conjugations preserve the sum and product of the two affected generators. -/
private lemma powerSum_central {n : ℕ} (r : ℕ) :
    (∑ i : Fin n, yjm i ^ r) ∈ Subalgebra.center ℂ (SymmetricAlgebra n) := by
  classical
  rw [central_iff]
  intro g
  rw [conjugate_fixed_iff]
  let a : SymmetricAlgebra n := ∑ i : Fin n, yjm i ^ r
  change Commute (basis g) a
  cases n with
  | zero =>
    have : g = 1 := Subsingleton.elim _ _
    simp only [this, map_one, Commute.one_left]
  | succ n =>
    have hg : g ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hg using Submonoid.closure_induction with
    | one => exact map_one basis ▸ Commute.one_left a
    | mul g h _ _ hg hh => simpa only [map_mul] using hg.mul_left hh
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      let p := i.castSucc
      let q := i.succ
      have hpq : p.val + 1 = q.val := rfl
      have hlt : p < q := by omega
      let s := swapAlgebraElement p q
      let c := conjugate (swap p q)
      have ⟨hx, hy⟩ := adjacent_conjugations p q hpq
      change c (yjm p) = yjm q - s at hx
      change c (yjm q) = yjm p + s at hy
      have hsq : s * s = 1 := by
        change basis (swap p q) * basis (swap p q) = 1
        rw [← map_mul, swap_mul_self, map_one]
      have hx' : s * yjm p = (yjm q - s) * s := by
        change c (yjm p) = yjm q - s at hx
        rw [conjugate_eq_mul] at hx
        change s * yjm p * basis (swap p q)⁻¹ = _ at hx
        rw [swap_inv, show basis (swap p q) = s from rfl] at hx
        have hh := congrArg (· * s) hx
        rwa [mul_assoc (s * yjm p), hsq, mul_one] at hh
      have hpair : c (yjm p ^ r + yjm q ^ r) = yjm p ^ r + yjm q ^ r := by
        apply pair_powers_fixed c.toRingHom (yjm_commute p q) _ _ r
        · change c (_ + _) = _
          rw [map_add, hx, hy]
          abel
        · change c (_ * _) = _
          rw [sub_mul] at hx'
          rw [map_mul, hx, hy, sub_mul, mul_add, mul_add, hx', (yjm_commute p q).eq]
          abel
      apply (conjugate_fixed_iff _ _).mp
      change c a = a
      have ha : a = yjm p ^ r + yjm q ^ r +
          ∑ k ∈ (Finset.univ.erase p).erase q, yjm k ^ r := by
        dsimp [a]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlt.ne.symm, Finset.mem_univ q⟩),
          add_assoc]
      rw [ha, map_add, hpair, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hq := (Finset.mem_erase.mp hk).1
      have hp := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [map_pow]
      congr 1
      apply yjm_conjugate_fixed
      · exact swap_apply_of_ne_of_ne hp hq
      · intro j
        have hk : p < k ↔ q < k := by omega
        simp only [swap_apply_def]
        split_ifs with hj hj' <;> simp_all

private def starWord {n : ℕ} (i : Fin n) (l : List (Fin n)) : PermN n :=
  (l.map (swap · i)).prod

private lemma starWord_support {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    (starWord i l).support ⊆ insert i l.toFinset := by
  intro j hj
  contrapose! hj
  have hnot : j ≠ i ∧ j ∉ l.toFinset := by simpa [Finset.mem_insert, not_or] using hj
  have hfix : starWord i l j = j := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hl : j ∉ l.toFinset := by simpa using fun h : j ∈ l => hnot.2 (by simp [h])
      have ha : j ≠ a := fun he => hnot.2 (by simp [he])
      change (swap a i * starWord i l) j = j
      rw [mul_apply, ih (fun hh => (Finset.mem_insert.mp hh).elim hnot.1 hl) ⟨hnot.1, hl⟩, swap_apply_of_ne_of_ne ha hnot.1]
  exact notMem_support.mpr hfix

/-- A word of distinct transpositions about one pivot gives a cycle in reverse leaf order. -/
private lemma starWord_formPerm {n : ℕ} (i : Fin n) (l : List (Fin n))
    (h : (i :: l).Nodup) : starWord i l = (i :: l.reverse).formPerm := by
  induction l with
  | nil => simp [starWord]
  | cons a l ih =>
    have hd : (a :: i :: l.reverse).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.mem_reverse, List.nodup_reverse] at h ⊢
      exact ⟨by push Not at *; tauto, by tauto⟩
    have hi : (i :: l).Nodup := by simp_all
    calc
      starWord i (a :: l) = swap a i * starWord i l := rfl
      _ = (a :: i :: l.reverse).formPerm := by rw [ih hi, List.formPerm_cons_cons]
      _ = (i :: (a :: l).reverse).formPerm := by
        apply List.formPerm_eq_of_isRotated hd
        simpa using (List.isRotated_append (l := [a]) (l' := i :: l.reverse))

private lemma starWord_card {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    (starWord i l).support.card ≤ l.length + 1 := by
  calc
    _ ≤ (insert i l.toFinset).card := Finset.card_le_card (starWord_support i l)
    _ ≤ l.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ _ := Nat.add_le_add_right (List.toFinset_card_le l) _

private lemma starWord_cycle {n : ℕ} (i : Fin n) (l : List (Fin n))
    (hl : l ≠ []) (he : (starWord i l).support.card = l.length + 1) :
    (starWord i l).IsCycle := by
  have hcard : (insert i l.toFinset).card = l.length + 1 := by
    have h₁ := Finset.card_le_card (starWord_support i l)
    have h₂ := Finset.card_insert_le i l.toFinset
    have h₃ := List.toFinset_card_le l
    omega
  have hd : (i :: l).Nodup := by
    change Multiset.Nodup ⟦i :: l⟧
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change (i :: l).toFinset.card = _
    rwa [List.toFinset_cons]
  rw [starWord_formPerm i l hd]
  apply List.isCycle_formPerm
  · simpa [List.nodup_cons] using hd
  · simp only [List.length_cons, List.length_reverse]
    have : 0 < l.length := List.length_pos_iff.mpr hl
    omega

private def lowerWord {n : ℕ} (i : Fin n) {r : ℕ} (w : Fin r → {j : Fin n // j < i}) :
    List (Fin n) := List.ofFn fun k => (w k).val

private lemma power_expand {n : ℕ} (i : Fin n) (r : ℕ) :
    yjm i ^ r = ∑ w : Fin r → {j : Fin n // j < i}, basis (starWord i (lowerWord i w)) := by
  classical
  induction r with
  | zero =>
    simp [lowerWord, starWord, MonoidAlgebra.one_def]
  | succ r ih =>
    conv_lhs => rw [pow_succ', ih, yjm_eq_starSum, starSum]
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => {j : Fin n // j < i})).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    have hf : ∀ (j : {j : Fin n // j < i}) (w : Fin r → {j : Fin n // j < i}),
        lowerWord i (Fin.cons j w) = j.val :: lowerWord i w := by
      intro j w
      simp [lowerWord, List.ofFn_succ]
    rw [Finset.sum_subtype (Finset.Iio i) (fun j => Finset.mem_Iio)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change _ = basis (starWord i (lowerWord i (Fin.cons j w)))
    rw [hf]
    change basis (swap j.val i) * basis (starWord i (lowerWord i w)) =
      basis (swap j.val i * starWord i (lowerWord i w))
    exact (map_mul _ _ _).symm

private lemma exists_starWord {n : ℕ} (p : PermN n) (hp : p.IsCycle) :
    ∃ i : Fin n, ∃ w : Fin (p.support.card - 1) → {j : Fin n // j < i},
      starWord i (lowerWord i w) = p := by
  classical
  have hne : p.support.Nonempty := Finset.card_pos.mp (by have := hp.two_le_card_support; omega)
  let i := p.support.max' hne
  have him : i ∈ p.support := Finset.max'_mem _ _
  have hcy : p.cycleOf i = p := hp.cycleOf_eq (mem_support.mp him)
  obtain ⟨a, l, hlist⟩ : ∃ a l, p.toList i = a :: l := by
    cases h : p.toList i with
    | nil => exact ((toList_eq_nil_iff.mp h) him).elim
    | cons a l => exact ⟨a, l, rfl⟩
  have ha : a = i := by
    have := toList_getElem_zero p i him
    simp only [hlist, List.getElem_cons_zero] at this
    exact this
  subst a
  have hd : (i :: l).Nodup := hlist ▸ nodup_toList p i
  have hlen : l.reverse.length = p.support.card - 1 := by
    have h := length_toList p i
    simp only [hlist, hcy, List.length_cons] at h
    simp [h.symm]
  have hlt (j : Fin n) (hj : j ∈ l.reverse) : j < i := by
    have hj' := List.mem_reverse.mp hj
    have hm : j ∈ p.support := by
      have hh : j ∈ p.toList i := by simp [hlist, hj']
      rw [← hcy, mem_support_cycleOf_iff]
      exact mem_toList_iff.mp hh
    apply (Finset.le_max' _ _ hm).lt_of_ne
    intro he
    change j = i at he
    rw [he] at hj'
    exact hd.notMem hj'
  let w : Fin (p.support.card - 1) → {j : Fin n // j < i} := fun k =>
    ⟨l.reverse[k.val]'(by simpa only [hlen] using k.isLt), hlt _ (List.getElem_mem _ )⟩
  have hw : lowerWord i w = l.reverse := by
    apply List.ext_getElem
    · simp [lowerWord, hlen]
    · intro k hk₁ hk₂
      simp [lowerWord, w]
  refine ⟨i, w, ?_⟩
  rw [hw, starWord_formPerm i l.reverse (by simpa [List.nodup_cons] using hd), List.reverse_reverse,
    ← hlist, formPerm_toList, hcy]

private lemma classSum_one {n : ℕ} : classSum (1 : PermN n) = 1 := by
  ext q
  simp only [classSum_coeff, isConj_one_right, eq_comm (a := q), MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma conj_support_card {n : ℕ} {p q : PermN n} (h : IsConj p q) :
    q.support.card = p.support.card := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact card_support_conj

private lemma coeff_sub_classSum {n : ℕ} (a : SymmetricAlgebra n)
    (ha : a ∈ Subalgebra.center ℂ (SymmetricAlgebra n)) (p q : PermN n) :
    (a - a.coeff p • classSum p).coeff q = if IsConj p q then 0 else a.coeff q := by
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, classSum_coeff]
  split_ifs with h
  · rw [central_coeff_eq ha h, mul_one, sub_self]
  · rw [mul_zero, sub_zero]

/-- Subtracting an entire conjugacy class decreases the number of nonzero coefficients. -/
private lemma central_mem_of_coeff {n : ℕ} (A : Subalgebra ℂ (SymmetricAlgebra n))
    (a : SymmetricAlgebra n) (ha : a ∈ Subalgebra.center ℂ (SymmetricAlgebra n))
    (h : ∀ p, a.coeff p ≠ 0 → classSum p ∈ A) : a ∈ A := by
  classical
  induction hs : a.coeff.support.card using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases hz : a = 0
    · simp [hz]
    have hne : a.coeff.support.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      exact hz (MonoidAlgebra.coeff_inj.mp (Finsupp.support_eq_empty.mp he))
    obtain ⟨p, hp⟩ := hne
    let b := a - a.coeff p • classSum p
    have hbq := coeff_sub_classSum a ha p
    have hb : b ∈ Subalgebra.center ℂ (SymmetricAlgebra n) :=
      sub_mem ha (Subalgebra.smul_mem _ (classSum_central p) _)
    have hsub : b.coeff.support ⊆ a.coeff.support := by
      intro q hq
      rw [Finsupp.mem_support_iff, hbq] at hq
      by_cases hc : IsConj p q
      · simp only [if_pos hc, ne_self_iff_false] at hq
      · exact Finsupp.mem_support_iff.mpr (by simpa only [if_neg hc] using hq)
    have hlt : b.coeff.support.card < k := by
      rw [← hs]
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
      intro eq
      have : p ∈ b.coeff.support := eq.symm ▸ hp
      apply (Finsupp.mem_support_iff.mp this)
      change (a - a.coeff p • classSum p).coeff p = 0
      rw [hbq, if_pos (IsConj.refl p)]
    have hbA := ih b.coeff.support.card hlt b hb (fun q hq => h q (Finsupp.mem_support_iff.mp
      (hsub (Finsupp.mem_support_iff.mpr hq)))) rfl
    have hcA := A.smul_mem (h p (Finsupp.mem_support_iff.mp hp)) (a.coeff p)
    simpa only [b, sub_add_cancel] using A.add_mem hbA hcA

private lemma coeff_basis_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PermN n)
    (q : PermN n) :
    (∑ j ∈ s, basis (f j)).coeff q = ((s.filter (fun j => f j = q)).card : ℂ) := by
  classical
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, Finsupp.single_apply]

/-- Isolate the class of the maximal-support terms, using the coefficient at its representative. -/
private lemma classSum_of_top_terms {n : ℕ} {ι : Type*} (A : Subalgebra ℂ (SymmetricAlgebra n))
    (p : PermN n) (s : Finset ι) (f : ι → PermN n)
    (ha : (∑ j ∈ s, basis (f j)) ∈ A)
    (hc : (∑ j ∈ s, basis (f j)) ∈ Subalgebra.center ℂ (SymmetricAlgebra n))
    (hw : ∃ j ∈ s, f j = p)
    (htop : ∀ j ∈ s, (f j).support.card < p.support.card ∨ IsConj p (f j))
    (hlow : ∀ q : PermN n, q.support.card < p.support.card → classSum q ∈ A) : classSum p ∈ A := by
  classical
  let a := ∑ j ∈ s, basis (f j)
  let z := a.coeff p
  have hz : z ≠ 0 := by
    have hpos : 0 < (s.filter (fun j => f j = p)).card := by
      obtain ⟨j, hj, he⟩ := hw
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩
    dsimp [z, a]
    rw [coeff_basis_sum]
    exact_mod_cast hpos.ne'
  let b := a - z • classSum p
  have hb : b ∈ Subalgebra.center ℂ (SymmetricAlgebra n) :=
    sub_mem hc (Subalgebra.smul_mem _ (classSum_central p) _)
  have hbA : b ∈ A := central_mem_of_coeff A b hb fun q hq => by
    change (a - a.coeff p • classSum p).coeff q ≠ 0 at hq
    rw [coeff_sub_classSum a hc p q] at hq
    by_cases hconj : IsConj p q
    · simp only [if_pos hconj, ne_self_iff_false] at hq
    · have hn : a.coeff q ≠ 0 := by simpa only [if_neg hconj] using hq
      have hpos : (s.filter (fun j => f j = q)).Nonempty := by
        apply Finset.card_pos.mp
        by_contra! hnpos
        apply hn
        change (∑ j ∈ s, basis (f j)).coeff q = 0
        rw [coeff_basis_sum, Nat.eq_zero_of_le_zero hnpos, Nat.cast_zero]
      obtain ⟨j, hj⟩ := hpos
      obtain ⟨hjs, rfl⟩ := Finset.mem_filter.mp hj
      exact hlow _ ((htop j hjs).resolve_right hconj)
  have hzA : z • classSum p ∈ A := by
    have hh : a - b ∈ A := A.sub_mem ha hbA
    simpa only [b, sub_sub_cancel] using hh
  simpa [smul_smul, inv_mul_cancel₀ hz] using A.smul_mem hzA z⁻¹

private lemma isConj_of_isCycle {n : ℕ} {p q : PermN n} (hp : p.IsCycle) (hq : q.IsCycle)
    (h : q.support.card = p.support.card) : IsConj p q := by
  rw [isConj_iff_cycleType_eq, hp.cycleType, hq.cycleType, h]

private lemma classSum_cycle_mem {n : ℕ} (A : Subalgebra ℂ (SymmetricAlgebra n))
    (hy : ∀ i : Fin n, yjm i ∈ A) {p : PermN n} (hp : p.IsCycle)
    (hlow : ∀ q : PermN n, q.support.card < p.support.card → classSum q ∈ A) : classSum p ∈ A := by
  classical
  let r := p.support.card - 1
  let f : (Σ i : Fin n, Fin r → {j : Fin n // j < i}) → PermN n :=
    fun w => starWord w.1 (lowerWord w.1 w.2)
  have hs : (∑ w ∈ Finset.univ.sigma (fun _ => Finset.univ), basis (f w)) =
      ∑ i : Fin n, yjm i ^ r := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact (power_expand i r).symm
  refine classSum_of_top_terms A p (Finset.univ.sigma fun _ => Finset.univ) f ?_ ?_ ?_ ?_ hlow
  · rw [hs]
    exact A.sum_mem fun i _ => A.pow_mem (hy i) r
  · rw [hs]
    exact powerSum_central r
  · obtain ⟨i, w, hw⟩ := exists_starWord p hp
    exact ⟨⟨i, w⟩, by simp, hw⟩
  · rintro ⟨i, w⟩ _
    have hr : r + 1 = p.support.card := by have := hp.two_le_card_support; dsimp [r]; omega
    have hlen : (lowerWord i w).length = r := List.length_ofFn
    have hle := starWord_card i (lowerWord i w)
    rcases hle.lt_or_eq with hlt | he
    · exact Or.inl (by rwa [hlen, hr] at hlt)
    · have hne : lowerWord i w ≠ [] := by
        intro h
        rw [h, List.length_nil] at hlen
        have := hp.two_le_card_support
        omega
      exact Or.inr (isConj_of_isCycle hp (starWord_cycle _ _ hne he) (by rwa [hlen, hr] at he))

/-- Overlapping supports give lower terms, while disjoint supports give the combined cycle type. -/
private lemma classSum_mul_mem {n : ℕ} (A : Subalgebra ℂ (SymmetricAlgebra n))
    {p q : PermN n} (hpq : Perm.Disjoint p q)
    (hp : classSum p ∈ A) (hq : classSum q ∈ A)
    (hlow : ∀ g : PermN n, g.support.card < (p * q).support.card → classSum g ∈ A) :
    classSum (p * q) ∈ A := by
  classical
  let sp := Finset.univ.filter (IsConj p)
  let sq := Finset.univ.filter (IsConj q)
  let f : PermN n × PermN n → PermN n := fun t => t.1 * t.2
  have he : (∑ t ∈ sp ×ˢ sq, basis (f t)) = classSum p * classSum q := by
    change (∑ t ∈ sp ×ˢ sq, basis (f t)) = (∑ a ∈ sp, basis a) * (∑ b ∈ sq, basis b)
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact map_mul basis a b
  refine classSum_of_top_terms A (p * q) (sp ×ˢ sq) f ?_ ?_ ?_ ?_ hlow
  · rw [he]
    exact A.mul_mem hp hq
  · rw [he]
    exact mul_mem (classSum_central p) (classSum_central q)
  · exact ⟨(p, q), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl _⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl _⟩⟩, rfl⟩
  · rintro ⟨a, b⟩ hab
    have ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hac : IsConj p a := (Finset.mem_filter.mp ha).2
    have hbc : IsConj q b := (Finset.mem_filter.mp hb).2
    have ha' := conj_support_card hac
    have hb' := conj_support_card hbc
    have hle : (a * b).support.card ≤ (a.support ∪ b.support).card :=
      Finset.card_le_card (support_mul_le a b)
    change (a * b).support.card < (p * q).support.card ∨ IsConj (p * q) (a * b)
    rw [hpq.card_support_mul]
    by_cases hdisj : Perm.Disjoint a b
    · right
      rw [isConj_iff_cycleType_eq, hpq.cycleType_mul, hdisj.cycleType_mul,
        isConj_iff_cycleType_eq.mp hac, isConj_iff_cycleType_eq.mp hbc]
    · left
      have hlt : (a.support ∪ b.support).card < a.support.card + b.support.card :=
        lt_of_le_of_ne (Finset.card_union_le _ _) fun h =>
          hdisj (disjoint_iff_disjoint_support.mpr (Finset.card_union_eq_card_add_card.mp h))
      omega

private lemma cycle_or_split {n : ℕ} (p : PermN n) :
    p = 1 ∨ p.IsCycle ∨ ∃ a b : PermN n, a ≠ 1 ∧ b ≠ 1 ∧ Perm.Disjoint a b ∧ a * b = p := by
  induction p using cycle_induction_on with
  | base_one => exact Or.inl rfl
  | base_cycles p hp => exact Or.inr (Or.inl hp)
  | induction_disjoint a b hab ha _ _ =>
    by_cases hb : b = 1
    · exact Or.inr (Or.inl (by simpa [hb] using ha))
    · exact Or.inr (Or.inr ⟨a, b, ha.ne_one, hb, hab, rfl⟩)

private lemma center_le_yjm {n : ℕ} (A : Subalgebra ℂ (SymmetricAlgebra n))
    (hy : ∀ i : Fin n, yjm i ∈ A) : Subalgebra.center ℂ (SymmetricAlgebra n) ≤ A := by
  have hclass (p : PermN n) : classSum p ∈ A := by
    induction h : p.support.card using Nat.strong_induction_on generalizing p with
    | h k ih =>
      have hlow (q : PermN n) (hq : q.support.card < p.support.card) : classSum q ∈ A :=
        ih _ (h ▸ hq) q rfl
      rcases cycle_or_split p with hp | hp | ⟨a, b, ha, hb, hd, rfl⟩
      · rw [hp, classSum_one]
        exact A.one_mem
      · exact classSum_cycle_mem A hy hp hlow
      · have ha₂ := two_le_card_support_of_ne_one ha
        have hb₂ := two_le_card_support_of_ne_one hb
        have hs := hd.card_support_mul
        exact classSum_mul_mem A hd (hlow _ (by omega)) (hlow _ (by omega)) hlow
  intro a ha
  exact central_mem_of_coeff A a ha fun p _ => hclass p

private lemma prefix_swap {m n : ℕ} (h : m ≤ n) (i j : Fin m) :
    prefixInclusion h (swapAlgebraElement i j) =
      swapAlgebraElement (prefixEmbedding h i) (prefixEmbedding h j) := by
  let e := prefixEmbedding h
  have he : (swap i j).viaEmbedding e = swap (e i) (e j) := by
    ext x
    by_cases hm : x ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hm
      rw [viaEmbedding_apply, e.injective.map_swap]
    · rw [viaEmbedding_apply_of_notMem _ _ _ hm, swap_apply_of_ne_of_ne]
      · exact fun he => hm ⟨i, he.symm⟩
      · exact fun he => hm ⟨j, he.symm⟩
  simp only [prefixInclusion, swapAlgebraElement, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, viaEmbeddingHom_apply]
  change MonoidAlgebra.single ((swap i j).viaEmbedding e) 1 = _
  rw [he]

private lemma prefix_yjm {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    prefixInclusion h (yjm i) = yjm (prefixEmbedding h i) := by
  classical
  simp only [yjm_eq_starSum, starSum, map_sum, prefix_swap]
  rw [← Finset.sum_map (Finset.Iio i) (prefixEmbedding h)
    (fun j => swapAlgebraElement j (prefixEmbedding h i))]
  congr 1
  ext j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    have hki : k < i := Finset.mem_Iio.mp hk
    exact Finset.mem_Iio.mpr (show (prefixEmbedding h) k < (prefixEmbedding h) i from hki)
  · intro hj
    have hji' : j < (prefixEmbedding h) i := Finset.mem_Iio.mp hj
    have hji : j.val < i.val := hji'
    exact Finset.mem_map.mpr ⟨⟨j.val, hji.trans i.isLt⟩, Finset.mem_Iio.mpr hji, rfl⟩

private lemma prefix_transpositions_mem_gz {m n : ℕ} (h : m ≤ n) :
    (∑ i : Fin m, yjm (prefixEmbedding h i)) ∈ gzAlgebra n := by
  have hc : (∑ i : Fin m, yjm i) ∈ Subalgebra.center ℂ (SymmetricAlgebra m) := by
    simpa only [pow_one] using (powerSum_central (n := m) 1)
  apply Algebra.subset_adjoin
  refine ⟨m, h, ∑ i : Fin m, yjm i, hc, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => prefix_yjm h i

/-- A generator is the difference of consecutive prefix transposition sums. -/
private lemma yjm_mem_gz {n : ℕ} (i : Fin n) : yjm i ∈ gzAlgebra n := by
  let h : i.val + 1 ≤ n := i.isLt
  let h' : i.val ≤ n := Nat.le_of_lt i.isLt
  have hc := prefix_transpositions_mem_gz h
  have hc' := prefix_transpositions_mem_gz h'
  rw [Fin.sum_univ_castSucc] at hc
  change (∑ j : Fin i.val, yjm (prefixEmbedding h' j)) + yjm i ∈ gzAlgebra n at hc
  have hm := (gzAlgebra n).sub_mem hc hc'
  simpa only [add_sub_cancel_left] using hm

end P26Proof

open P26Proof in
theorem solution (n : ℕ) :
    gzAlgebra n = Algebra.adjoin ℂ (Set.range (yjm (n := n))) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ⟨m, h, a, ha, rfl⟩
    let A := Algebra.adjoin ℂ (Set.range (yjm (n := n)))
    have hc := center_le_yjm (A.comap (prefixInclusion h)) (fun i => by
      change prefixInclusion h (yjm i) ∈ A
      rw [prefix_yjm]
      exact Algebra.subset_adjoin ⟨_, rfl⟩)
    exact hc ha
  · exact Algebra.adjoin_le (Set.range_subset_iff.mpr yjm_mem_gz)
