-- Prove2me | solution 1 for TransvCZAlmostGood.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:12:50.012891+00:00
-- url     : https://prove2.me/submissions/ca5f8e08-d259-42c5-8407-2987aae8b553

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

open Classical

namespace W3A17

open Finset

variable {F : Type} [Field F] [Fintype F]

/-- resample the coordinates `(j, p j)` of `x` to the values `w j`. -/
noncomputable def upd {t n : ℕ} (p : Fin t → Fin n) (x : Fin t → Fin n → F) (w : Fin t → F) :
    Fin t → Fin n → F :=
  fun j b => if b = p j then w j else x j b

lemma upd_upd {t n : ℕ} (p : Fin t → Fin n) (x : Fin t → Fin n → F) (w : Fin t → F) :
    upd p (upd p x w) (fun j => x j (p j)) = x := by
  funext j b
  unfold upd
  by_cases h : b = p j
  · subst h; simp
  · simp [h]

lemma upd_at {t n : ℕ} (p : Fin t → Fin n) (x : Fin t → Fin n → F) (w : Fin t → F) (j : Fin t) :
    upd p x w j (p j) = w j := by
  simp [upd]

lemma upd_ne {t n : ℕ} (p : Fin t → Fin n) (x : Fin t → Fin n → F) (w : Fin t → F) (j : Fin t)
    (b : Fin n) (hb : b ≠ p j) : upd p x w j b = x j b := by
  simp [upd, hb]

/-- Fiber counting: if every fiber of the resampling map has at most `K q^(t-1)` bad points, then
`|Bad| q ≤ K |X|`. -/
lemma card_mul_le_of_fiber {t n : ℕ} (ht : 1 ≤ t) (p : Fin t → Fin n)
    (Bad : Finset (Fin t → Fin n → F)) (K : ℕ)
    (h : ∀ x' : Fin t → Fin n → F,
      (univ.filter (fun w : Fin t → F => upd p x' w ∈ Bad)).card ≤ K * (Fintype.card F) ^ (t - 1)) :
    Bad.card * Fintype.card F ≤ K * Fintype.card (Fin t → Fin n → F) := by
  set q := Fintype.card F with hqdef
  have h1 : Bad.card * q ^ t ≤
      (univ.filter (fun xw : (Fin t → Fin n → F) × (Fin t → F) => upd p xw.1 xw.2 ∈ Bad)).card := by
    have hc : (Bad ×ˢ (univ : Finset (Fin t → F))).card = Bad.card * q ^ t := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun xw => (upd p xw.1 xw.2, fun j => xw.1 j (p j)))
    · intro xw hxw
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true] at hxw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [upd_upd]
      exact hxw
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2⟩ := hab
      have ha : a.1 = b.1 := by
        have e1 : upd p (upd p a.1 a.2) (fun j => a.1 j (p j)) =
            upd p (upd p b.1 b.2) (fun j => b.1 j (p j)) := by rw [h1, h2]
        simpa [upd_upd] using e1
      have hb : a.2 = b.2 := by
        funext j
        have := congrFun (congrFun h1 j) (p j)
        simpa [upd_at] using this
      exact Prod.ext ha hb
  have h2 : (univ.filter (fun xw : (Fin t → Fin n → F) × (Fin t → F) => upd p xw.1 xw.2 ∈ Bad)).card
      = ∑ x' : Fin t → Fin n → F, (univ.filter (fun w : Fin t → F => upd p x' w ∈ Bad)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.card_filter]
  have h3 : ∑ x' : Fin t → Fin n → F, (univ.filter (fun w : Fin t → F => upd p x' w ∈ Bad)).card
      ≤ Fintype.card (Fin t → Fin n → F) * (K * q ^ (t - 1)) := by
    calc _ ≤ ∑ _x' : Fin t → Fin n → F, K * q ^ (t - 1) := Finset.sum_le_sum fun x' _ => h x'
      _ = _ := by simp
  have hqt : q ^ t = q * q ^ (t - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq0 : 0 < q := Fintype.card_pos
  have key : Bad.card * q * q ^ (t - 1) ≤ K * Fintype.card (Fin t → Fin n → F) * q ^ (t - 1) := by
    calc Bad.card * q * q ^ (t - 1) = Bad.card * q ^ t := by rw [hqt]; ring
      _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h3
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key (pow_pos hq0 _)


/-- exponent vectors of total degree `< D` supported on `U`. -/
def monSet (t D : ℕ) (U : Finset (Fin t)) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t => Finset.range D).filter
    (fun e => ∑ j, e j < D ∧ ∀ j, j ∉ U → e j = 0)

/-- exponent vector as a finsupp -/
noncomputable def toFs {t : ℕ} (e : Fin t → ℕ) : Fin t →₀ ℕ := Finsupp.equivFunOnFinite.symm e

lemma toFs_apply {t : ℕ} (e : Fin t → ℕ) (j : Fin t) : toFs e j = e j := rfl

lemma toFs_injective {t : ℕ} : Function.Injective (toFs (t := t)) :=
  Finsupp.equivFunOnFinite.symm.injective

/-- the polynomial with coefficient vector `g` on the monomials of `monSet t D U`. -/
noncomputable def polyOf {t : ℕ} (D : ℕ) (U : Finset (Fin t)) (g : (Fin t → ℕ) → F) :
    MvPolynomial (Fin t) F :=
  ∑ e ∈ monSet t D U, MvPolynomial.monomial (toFs e) (g e)

lemma eval_polyOf {t : ℕ} (D : ℕ) (U : Finset (Fin t)) (g : (Fin t → ℕ) → F) (w : Fin t → F) :
    MvPolynomial.eval w (polyOf D U g) = ∑ e ∈ monSet t D U, g e * ∏ j, w j ^ e j := by
  unfold polyOf
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  · rfl
  · intro i; simp

lemma coeff_polyOf {t : ℕ} (D : ℕ) (U : Finset (Fin t)) (g : (Fin t → ℕ) → F) (e : Fin t → ℕ)
    (he : e ∈ monSet t D U) : MvPolynomial.coeff (toFs e) (polyOf D U g) = g e := by
  unfold polyOf
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h; exact hb (toFs_injective h)
  · intro h; exact absurd he h

lemma polyOf_ne_zero {t : ℕ} (D : ℕ) (U : Finset (Fin t)) (g : (Fin t → ℕ) → F)
    (h : ∃ e ∈ monSet t D U, g e ≠ 0) : polyOf D U g ≠ 0 := by
  obtain ⟨e, he, hg⟩ := h
  intro h0
  have := coeff_polyOf D U g e he
  rw [h0, MvPolynomial.coeff_zero] at this
  exact hg this.symm

lemma totalDegree_polyOf_le {t : ℕ} (D : ℕ) (U : Finset (Fin t)) (g : (Fin t → ℕ) → F) :
    (polyOf D U g).totalDegree ≤ D - 1 := by
  unfold polyOf
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 : ∑ j, e j < D := (Finset.mem_filter.1 he).2.1
  have h2 : (toFs e).sum (fun _ => id) = ∑ j, e j := by
    rw [Finsupp.sum_fintype]
    · rfl
    · intro i; rfl
  rw [h2]; omega

lemma degreeOf_polyOf_eq_zero {t : ℕ} (D : ℕ) (U : Finset (Fin t)) (g : (Fin t → ℕ) → F)
    (j : Fin t) (hj : j ∉ U) : (polyOf D U g).degreeOf j = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  unfold polyOf at hm
  have hm' := MvPolynomial.support_sum hm
  simp only [Finset.mem_biUnion] at hm'
  obtain ⟨e, he, hme⟩ := hm'
  have hme2 := MvPolynomial.support_monomial_subset hme
  rw [Finset.mem_singleton] at hme2
  subst hme2
  rw [toFs_apply]
  exact le_of_eq ((Finset.mem_filter.1 he).2.2 j hj)

/-- the linear-algebra step: fewer points than monomials gives a nontrivial vanishing
combination. -/
lemma exists_rel {t n D : ℕ} (U : Finset (Fin t)) (x : Fin t → Fin n → F)
    (S : Finset (Fin t → Fin n)) (hS : S.card < (monSet t D U).card) :
    ∃ g : (Fin t → ℕ) → F, (∃ e ∈ monSet t D U, g e ≠ 0) ∧
      ∀ s ∈ S, ∑ e ∈ monSet t D U, g e * ∏ j, x j (s j) ^ e j = 0 := by
  let v : (monSet t D U) → (S → F) := fun e s => ∏ j, x j (s.1 j) ^ e.1 j
  have hnot : ¬ LinearIndependent F v := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h1
    simp only [Fintype.card_coe] at h1
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg, i, hi⟩ := hnot
  refine ⟨fun e => if h : e ∈ monSet t D U then g ⟨e, h⟩ else 0, ⟨i.1, i.2, by simp [hi]⟩, ?_⟩
  intro s hs
  have h1 := congrFun hg ⟨s, hs⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h1
  rw [← h1, ← Finset.sum_coe_sort (monSet t D U)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

/-- Schwartz–Zippel: a nonzero polynomial has at most `deg · q^(t-1)` zeros on `F^t`. -/
lemma card_zeros_le {t : ℕ} (ht : 1 ≤ t) (G : MvPolynomial (Fin t) F) (hG : G ≠ 0) :
    (univ.filter (fun w : Fin t → F => MvPolynomial.eval w G = 0)).card ≤
      G.totalDegree * (Fintype.card F) ^ (t - 1) := by
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hG (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ] at hsz
  set Z := (univ.filter (fun w : Fin t → F => MvPolynomial.eval w G = 0)).card
  set q := Fintype.card F
  have hq0 : 0 < q := Fintype.card_pos
  rw [Finset.card_univ] at hsz
  have hqt : (q : ℚ≥0) ^ t = q * q ^ (t - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℚ≥0) < q := by exact_mod_cast hq0
  have hpos2 : (0 : ℚ≥0) < (q : ℚ≥0) ^ t := pow_pos hpos t
  rw [div_le_div_iff₀ hpos2 hpos, hqt] at hsz
  have h3 : (Z : ℚ≥0) ≤ G.totalDegree * q ^ (t - 1) := by
    have h4 : (Z : ℚ≥0) * q ≤ (G.totalDegree * q ^ (t - 1)) * q := by
      calc (Z : ℚ≥0) * q ≤ G.totalDegree * (q * q ^ (t - 1)) := hsz
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 hpos
  exact_mod_cast h3

/-- evaluation only sees the variables that occur. -/
lemma eval_congr_of_degreeOf {t : ℕ} (G : MvPolynomial (Fin t) F) (w w' : Fin t → F)
    (h : ∀ j, G.degreeOf j ≠ 0 → w j = w' j) :
    MvPolynomial.eval w G = MvPolynomial.eval w' G := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : G.degreeOf j = 0
  · have : d j = 0 := by
      have := MvPolynomial.monomial_le_degreeOf j hd
      omega
    simp [this]
  · rw [h j hj]


/-- allowed sample points of an event at `p` with variable set `U`. -/
def region {t n : ℕ} (p : Fin t → Fin n) (U : Finset (Fin t)) : Finset (Fin t → Fin n) :=
  univ.filter (fun s => (∀ j ∈ U, s j ≠ p j) ∧ ∀ j, j ∉ U → s j = p j)

lemma card_region_le {t n : ℕ} (p : Fin t → Fin n) (U : Finset (Fin t)) (hU : U.Nonempty) :
    (region p U).card ≤ (n - 1) ^ t := by
  have h : region p U = Fintype.piFinset (fun j => if j ∈ U then univ.erase (p j) else {p j}) := by
    ext s
    simp only [region, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j ∈ U
      · simp [hj, h1 j hj]
      · simp [hj, h2 j hj]
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have := h j; simp [hj] at this; exact this
      · have := h j; simp [hj] at this; exact this
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ j, ((if j ∈ U then univ.erase (p j) else {p j}) : Finset (Fin n)).card =
      if j ∈ U then n - 1 else 1 := by
    intro j
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · simp
  simp_rw [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hc : (univ.filter (fun j => j ∈ U)).card = U.card := by
    congr 1; ext j; simp
  rw [hc]
  rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
  · rw [h0, zero_pow (Finset.card_ne_zero.2 hU)]; exact Nat.zero_le _
  · exact Nat.pow_le_pow_right h0 (by simpa using Finset.card_le_univ U)

/-- the good event: a polynomial of total degree `< D` in the variables `U` vanishing on `S` and
not at `p`. -/
def GoodAt {t n : ℕ} (x : Fin t → Fin n → F) (p : Fin t → Fin n) (U : Finset (Fin t)) (D : ℕ)
    (S : Finset (Fin t → Fin n)) : Prop :=
  ∃ G : MvPolynomial (Fin t) F, G.totalDegree < D ∧ (∀ j, j ∉ U → G.degreeOf j = 0) ∧
    (∀ s ∈ S, MvPolynomial.eval (fun j => x j (s j)) G = 0) ∧
    MvPolynomial.eval (fun j => x j (p j)) G ≠ 0

lemma fiber_bad_le {t n : ℕ} (ht : 1 ≤ t) (p : Fin t → Fin n) (U : Finset (Fin t)) (D : ℕ)
    (S : Finset (Fin t → Fin n)) (hSr : S ⊆ region p U) (hS : S.card < (monSet t D U).card)
    (x' : Fin t → Fin n → F) :
    (univ.filter (fun w : Fin t → F =>
      upd p x' w ∈ univ.filter (fun x => ¬ GoodAt x p U D S))).card ≤
      (D - 1) * (Fintype.card F) ^ (t - 1) := by
  obtain ⟨g, hg0, hgS⟩ := exists_rel U x' S hS
  set G := polyOf D U g with hG
  have hGne : G ≠ 0 := polyOf_ne_zero D U g hg0
  have hDpos : 0 < D := by
    obtain ⟨e, he, _⟩ := hg0
    have := (Finset.mem_filter.1 he).2.1
    omega
  have hsub : univ.filter (fun w : Fin t → F =>
      upd p x' w ∈ univ.filter (fun x => ¬ GoodAt x p U D S)) ⊆
      univ.filter (fun w : Fin t → F => MvPolynomial.eval w G = 0) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_contra hne
    apply hw
    refine ⟨G, lt_of_le_of_lt (totalDegree_polyOf_le D U g) (by omega),
      fun j hj => degreeOf_polyOf_eq_zero D U g j hj, ?_, ?_⟩
    · intro s hs
      have hsr := hSr hs
      simp only [region, Finset.mem_filter, Finset.mem_univ, true_and] at hsr
      rw [eval_congr_of_degreeOf G _ (fun j => x' j (s j))]
      · rw [hG, eval_polyOf]; exact hgS s hs
      · intro j hj
        have hjU : j ∈ U := by
          by_contra hjU; exact hj (degreeOf_polyOf_eq_zero D U g j hjU)
        exact upd_ne p x' w j (s j) (hsr.1 j hjU)
    · simp only [upd_at]; exact hne
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ G.totalDegree * (Fintype.card F) ^ (t - 1) := card_zeros_le ht G hGne
    _ ≤ _ := Nat.mul_le_mul_right _ (totalDegree_polyOf_le D U g)

lemma fiber_inj_le {t n : ℕ} (ht : 1 ≤ t) (j : Fin t) (b b' : Fin n) (hbb : b ≠ b')
    (x' : Fin t → Fin n → F) :
    (univ.filter (fun w : Fin t → F =>
      upd (fun _ => b) x' w ∈ univ.filter (fun x : Fin t → Fin n → F => x j b = x j b'))).card ≤
      1 * (Fintype.card F) ^ (t - 1) := by
  have h1 : univ.filter (fun w : Fin t → F =>
      upd (fun _ => b) x' w ∈ univ.filter (fun x : Fin t → Fin n → F => x j b = x j b')) =
      univ.filter (fun w : Fin t → F => w j = x' j b') := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [upd_ne (fun _ => b) x' w j b' (Ne.symm hbb)]
    have := upd_at (fun _ => b) x' w j
    rw [this]
  rw [h1, one_mul]
  have h2 : (univ.filter (fun w : Fin t → F => w j = x' j b')).card =
      Fintype.card {w : Fin t → F // w j = x' j b'} := by
    rw [Fintype.card_subtype]
  rw [h2]
  have e := (Equiv.piSplitAt j (fun _ => F))
  have h3 : Fintype.card {w : Fin t → F // w j = x' j b'} =
      Fintype.card ({k : Fin t // k ≠ j} → F) := by
    apply Fintype.card_congr
    exact {
      toFun := fun w k => w.1 k.1
      invFun := fun v => ⟨fun k => if h : k = j then x' j b' else v ⟨k, h⟩, by simp⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext k
        by_cases h : k = j
        · subst h; simp [w.2]
        · simp [h]
      right_inv := by
        intro v
        funext k
        simp [k.2] }
  rw [h3, Fintype.card_fun]
  have h4 : Fintype.card {k : Fin t // k ≠ j} = t - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [h4]


lemma monSet_zero {t : ℕ} (U : Finset (Fin t)) : monSet t 0 U = ∅ := by
  ext e; simp [monSet]

/-- the counting argument: evaluation points satisfying all good events exist. -/
theorem exists_good {t n : ℕ} (ht : 1 ≤ t) (Us : Finset (Finset (Fin t)))
    (hUs : ∀ U ∈ Us, U.Nonempty)
    (hq : t * n * (n - 1) + n ^ t * Us.card * ((n - 1) * (n - 3)) * 2 ^ ((n - 1) ^ t) <
      Fintype.card F) :
    ∃ x : Fin t → Fin n → F, (∀ j, Function.Injective (x j)) ∧
      ∀ p : Fin t → Fin n, ∀ U ∈ Us, ∀ D, D ≤ n - 2 → ∀ S : Finset (Fin t → Fin n),
        S ⊆ region p U → S.card < (monSet t D U).card → GoodAt x p U D S := by
  set q := Fintype.card F with hqdef
  set X := Fintype.card (Fin t → Fin n → F) with hXdef
  let BI : Finset (Fin t → Fin n → F) :=
    ((univ : Finset (Fin t × Fin n × Fin n)).filter (fun a => a.2.1 ≠ a.2.2)).biUnion
      (fun a => univ.filter (fun x : Fin t → Fin n → F => x a.1 a.2.1 = x a.1 a.2.2))
  let BH : Finset (Fin t → Fin n → F) :=
    (univ : Finset (Fin t → Fin n)).biUnion (fun p => Us.biUnion (fun U =>
      (range (n - 1)).biUnion (fun D =>
        ((region p U).powerset.filter (fun S => S.card < (monSet t D U).card)).biUnion
          (fun S => univ.filter (fun x => ¬ GoodAt x p U D S)))))
  have hBI : BI.card * q ≤ (t * n * (n - 1)) * X := by
    calc BI.card * q ≤ (∑ a ∈ (univ : Finset (Fin t × Fin n × Fin n)).filter
          (fun a => a.2.1 ≠ a.2.2),
          (univ.filter (fun x : Fin t → Fin n → F => x a.1 a.2.1 = x a.1 a.2.2)).card) * q :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ a ∈ (univ : Finset (Fin t × Fin n × Fin n)).filter (fun a => a.2.1 ≠ a.2.2),
          (univ.filter (fun x : Fin t → Fin n → F => x a.1 a.2.1 = x a.1 a.2.2)).card * q :=
        Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ (univ : Finset (Fin t × Fin n × Fin n)).filter (fun a => a.2.1 ≠ a.2.2),
          1 * X := by
        refine Finset.sum_le_sum fun a ha => ?_
        exact card_mul_le_of_fiber ht (fun _ => a.2.1) _ 1
          (fun x' => fiber_inj_le ht a.1 a.2.1 a.2.2 (Finset.mem_filter.1 ha).2 x')
      _ ≤ (t * n * (n - 1)) * X := by
        rw [Finset.sum_const, smul_eq_mul, one_mul]
        apply Nat.mul_le_mul_right
        have hfe : (univ : Finset (Fin t × Fin n × Fin n)).filter (fun a => a.2.1 ≠ a.2.2) =
            (univ : Finset (Fin t)) ×ˢ (univ : Finset (Fin n)).offDiag := by
          ext a; simp [Finset.mem_offDiag]
        rw [hfe, Finset.card_product, Finset.offDiag_card]
        simp only [Finset.card_univ, Fintype.card_fin]
        have e : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_one]
        rw [e, mul_assoc]
  have hBH1 : BH.card ≤ ∑ p : Fin t → Fin n, ∑ U ∈ Us, ∑ D ∈ range (n - 1),
      ∑ S ∈ (region p U).powerset.filter (fun S => S.card < (monSet t D U).card),
        (univ.filter (fun x : Fin t → Fin n → F => ¬ GoodAt x p U D S)).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun U _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun D _ => ?_)
    exact Finset.card_biUnion_le
  have hBH2 : BH.card * q ≤ ∑ p : Fin t → Fin n, ∑ U ∈ Us, ∑ D ∈ range (n - 1),
      ∑ S ∈ (region p U).powerset.filter (fun S => S.card < (monSet t D U).card),
        (n - 3) * X := by
    refine (Nat.mul_le_mul_right q hBH1).trans ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun U _ =>
      Finset.sum_le_sum fun D hD => Finset.sum_le_sum fun S hS => ?_
    have hS' := Finset.mem_filter.1 hS
    have hD' : D < n - 1 := Finset.mem_range.1 hD
    calc _ ≤ (D - 1) * X := card_mul_le_of_fiber ht p _ (D - 1)
          (fun x' => fiber_bad_le ht p U D S (Finset.mem_powerset.1 hS'.1) hS'.2 x')
      _ ≤ (n - 3) * X := Nat.mul_le_mul_right _ (by omega)
  have hBH3 : (∑ p : Fin t → Fin n, ∑ U ∈ Us, ∑ D ∈ range (n - 1),
      ∑ S ∈ (region p U).powerset.filter (fun S => S.card < (monSet t D U).card),
        (n - 3) * X) ≤ (n ^ t * Us.card * ((n - 1) * (n - 3)) * 2 ^ ((n - 1) ^ t)) * X := by
    calc _ ≤ ∑ _p : Fin t → Fin n, ∑ _U ∈ Us, ∑ _D ∈ range (n - 1),
          2 ^ ((n - 1) ^ t) * ((n - 3) * X) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun U hU =>
            Finset.sum_le_sum fun D _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          apply Nat.mul_le_mul_right
          calc _ ≤ ((region p U).powerset).card := Finset.card_filter_le _ _
            _ = 2 ^ (region p U).card := Finset.card_powerset _
            _ ≤ 2 ^ ((n - 1) ^ t) :=
              Nat.pow_le_pow_right (by norm_num) (card_region_le p U (hUs U hU))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, smul_eq_mul]
        ring
  set Good : (Fin t → Fin n → F) → Prop := fun x => (∀ j, Function.Injective (x j)) ∧
      ∀ p : Fin t → Fin n, ∀ U ∈ Us, ∀ D, D ≤ n - 2 → ∀ S : Finset (Fin t → Fin n),
        S ⊆ region p U → S.card < (monSet t D U).card → GoodAt x p U D S with hGood
  have hsub : univ.filter (fun x => ¬ Good x) ⊆ BI ∪ BH := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGood, not_and_or] at hx
    rcases hx with hx | hx
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      rw [Function.Injective] at hj
      push Not at hj
      obtain ⟨b, b', hbb, hne⟩ := hj
      apply Finset.mem_union_left
      simp only [BI, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(j, b, b'), hne, hbb⟩
    · push Not at hx
      obtain ⟨p, U, hU, D, hD, S, hSr, hSc, hng⟩ := hx
      apply Finset.mem_union_right
      have hD0 : D ≠ 0 := by
        rintro rfl; rw [monSet_zero] at hSc; simp at hSc
      simp only [BH, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, Finset.mem_powerset]
      exact ⟨p, U, hU, D, by omega, S, ⟨hSr, hSc⟩, hng⟩
  have hcard : (univ.filter (fun x => ¬ Good x)).card * q < X * q := by
    calc (univ.filter (fun x => ¬ Good x)).card * q ≤ (BI ∪ BH).card * q :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (BI.card + BH.card) * q := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
      _ = BI.card * q + BH.card * q := by ring
      _ ≤ (t * n * (n - 1)) * X +
            (n ^ t * Us.card * ((n - 1) * (n - 3)) * 2 ^ ((n - 1) ^ t)) * X :=
          Nat.add_le_add hBI (hBH2.trans hBH3)
      _ = (t * n * (n - 1) + n ^ t * Us.card * ((n - 1) * (n - 3)) * 2 ^ ((n - 1) ^ t)) * X := by
          ring
      _ < q * X := by
          apply Nat.mul_lt_mul_of_pos_right hq
          exact Fintype.card_pos
      _ = X * q := by ring
  have hlt : (univ.filter (fun x => ¬ Good x)).card < (univ : Finset (Fin t → Fin n → F)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hcard
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
  exact hx


/-- a polynomial with all partial degrees `< m` is a tensor codeword. -/
lemma tensorEval_of_poly {t n m : ℕ} (x : Fin t → Fin n → F) (Ψ : MvPolynomial (Fin t) F)
    (hdeg : ∀ j, Ψ.degreeOf j < m) :
    ∃ c : (Fin t → Fin m) → F, ∀ a,
      TransvCZAlmostGood.tensorEval x c a = MvPolynomial.eval (fun j => x j (a j)) Ψ := by
  let φ : (Fin t → Fin m) → (Fin t →₀ ℕ) := fun i => toFs (fun j => (i j : ℕ))
  have hφ : Function.Injective φ := by
    intro i i' h
    funext j
    have := congrArg (fun f : Fin t →₀ ℕ => f j) h
    simp only [φ, toFs_apply] at this
    exact Fin.ext this
  refine ⟨fun i => MvPolynomial.coeff (φ i) Ψ, fun a => ?_⟩
  unfold TransvCZAlmostGood.tensorEval
  rw [MvPolynomial.eval_eq']
  have hsupp : Ψ.support ⊆ (univ : Finset (Fin t → Fin m)).image φ := by
    intro d hd
    rw [Finset.mem_image]
    refine ⟨fun j => ⟨d j, lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf j hd) (hdeg j)⟩,
      Finset.mem_univ _, ?_⟩
    ext j; simp [φ, toFs_apply]
  rw [Finset.sum_subset hsupp (fun d _ hd => by
    rw [MvPolynomial.notMem_support_iff.1 hd, zero_mul])]
  rw [Finset.sum_image (fun i _ i' _ h => hφ h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [φ, toFs_apply]

/-- `∏_{b ∈ B} (X_j - x_j(b))`. -/
noncomputable def linProd {t n : ℕ} (x : Fin t → Fin n → F) (j : Fin t) (B : Finset (Fin n)) :
    MvPolynomial (Fin t) F :=
  ∏ b ∈ B, (MvPolynomial.X j - MvPolynomial.C (x j b))

lemma eval_linProd {t n : ℕ} (x : Fin t → Fin n → F) (j : Fin t) (B : Finset (Fin n))
    (w : Fin t → F) : MvPolynomial.eval w (linProd x j B) = ∏ b ∈ B, (w j - x j b) := by
  simp [linProd, map_prod]

lemma degreeOf_linProd_le {t n : ℕ} (x : Fin t → Fin n → F) (j : Fin t) (B : Finset (Fin n))
    (k : Fin t) : (linProd x j B).degreeOf k ≤ if k = j then B.card else 0 := by
  unfold linProd
  refine (MvPolynomial.degreeOf_prod_le k B _).trans ?_
  have h1 : ∀ b ∈ B, (MvPolynomial.X j - MvPolynomial.C (x j b) : MvPolynomial (Fin t) F).degreeOf k
      ≤ if k = j then 1 else 0 := by
    intro b _
    rw [sub_eq_add_neg, ← MvPolynomial.C_neg]
    refine (MvPolynomial.degreeOf_add_le k _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]
    simp
  calc _ ≤ ∑ b ∈ B, (if k = j then 1 else 0) := Finset.sum_le_sum h1
    _ = _ := by split_ifs <;> simp


lemma card_monSet_two (D : ℕ) : (monSet 2 D univ).card = (D + 1).choose 2 := by
  have h1 : (monSet 2 D univ).card = ((range D).sigma (fun k => Finset.HasAntidiagonal.antidiagonal k)).card := by
    refine Finset.card_bij' (fun e _ => ⟨e 0 + e 1, (e 0, e 1)⟩) (fun s _ => ![s.2.1, s.2.2])
      ?_ ?_ ?_ ?_
    · intro e he
      simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_two] at he
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨he.2.1, trivial⟩
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hs
      simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_two, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true,
        and_true]
      refine ⟨fun j => ?_, ?_⟩
      · fin_cases j <;> simp <;> omega
      · simp; omega
    · intro e _
      funext j; fin_cases j <;> simp
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hs
      ext <;> simp [hs.2]
  rw [h1, Finset.card_sigma]
  simp only [Finset.Nat.card_antidiagonal]
  have h2 : ∑ k ∈ range D, (k + 1) = ∑ k ∈ range (D + 1), k := by
    rw [Finset.sum_range_succ' (fun k => k) D]; simp
  rw [h2, Finset.sum_range_id, Nat.choose_two_right]

lemma le_choose_D2 (s : ℕ) : s ≤ (TransvCZAlmostGood.D2 s + 1).choose 2 := by
  unfold TransvCZAlmostGood.D2
  apply Nat.sInf_mem (s := {d : ℕ | s ≤ (d + 1).choose 2})
  refine ⟨s, ?_⟩
  show s ≤ (s + 1).choose 2
  rw [Nat.choose_two_right]
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- points of `M` on the line through `p` in direction `j` other than `p` give at most
`(M ∩ ℓ).ncard - 1` values. -/
lemma card_line_le {t n : ℕ} (M : Set (Fin t → Fin n)) (p : Fin t → Fin n) (hp : p ∈ M)
    (j : Fin t) :
    (univ.filter (fun b : Fin n => b ≠ p j ∧ Function.update p j b ∈ M)).card + 1 ≤
      (M ∩ RandProdExp.TwoSided.axisLine j p).ncard := by
  set B := univ.filter (fun b : Fin n => b ≠ p j ∧ Function.update p j b ∈ M)
  have hsub : (↑(insert p (B.image (fun b => Function.update p j b))) : Set (Fin t → Fin n)) ⊆
      M ∩ RandProdExp.TwoSided.axisLine j p := by
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at hy
    rcases hy with rfl | ⟨b, hb, rfl⟩
    · exact ⟨hp, fun k _ => rfl⟩
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨hb.2, fun k hk => ?_⟩
      simp [Function.update_of_ne hk]
  have hpn : p ∉ B.image (fun b => Function.update p j b) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro b hb h
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    apply hb.1
    have := congrFun h j
    simpa using this
  have hcard : (insert p (B.image (fun b => Function.update p j b))).card = B.card + 1 := by
    rw [Finset.card_insert_of_notMem hpn, Finset.card_image_of_injective _
      (Function.update_injective p j)]
  rw [← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

lemma line_le_maxLine {t n : ℕ} (M : Set (Fin t → Fin n)) (j : Fin t) (p : Fin t → Fin n) :
    (M ∩ RandProdExp.TwoSided.axisLine j p).ncard ≤ TransvCZAlmostGood.maxLine M := by
  unfold TransvCZAlmostGood.maxLine
  exact Finset.le_sup (f := fun p : Fin t × (Fin t → Fin n) =>
    (M ∩ RandProdExp.TwoSided.axisLine p.1 p.2).ncard) (Finset.mem_univ (j, p))

lemma eval_linProd_eq_zero {t n : ℕ} (x : Fin t → Fin n → F) (j : Fin t) (B : Finset (Fin n))
    (a : Fin t → Fin n) (ha : a j ∈ B) :
    MvPolynomial.eval (fun k => x k (a k)) (linProd x j B) = 0 := by
  rw [eval_linProd]
  exact Finset.prod_eq_zero ha (sub_self _)

lemma eval_linProd_ne_zero {t n : ℕ} (x : Fin t → Fin n → F) (j : Fin t)
    (hinj : Function.Injective (x j)) (B : Finset (Fin n)) (a : Fin t → Fin n) (ha : a j ∉ B) :
    MvPolynomial.eval (fun k => x k (a k)) (linProd x j B) ≠ 0 := by
  rw [eval_linProd]
  rw [Finset.prod_ne_zero_iff]
  intro b hb h
  rw [sub_eq_zero] at h
  exact ha (hinj h ▸ hb)

lemma tensorEval_sum {t n m : ℕ} (x : Fin t → Fin n → F) {ι : Type} (s : Finset ι)
    (a : ι → F) (c : ι → (Fin t → Fin m) → F) (y : Fin t → Fin n) :
    TransvCZAlmostGood.tensorEval x (∑ k ∈ s, a k • c k) y =
      ∑ k ∈ s, a k * TransvCZAlmostGood.tensorEval x (c k) y := by
  unfold TransvCZAlmostGood.tensorEval
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- surjectivity and independence from point interpolation. -/
lemma surj_li_of_interp {t n m : ℕ} (x : Fin t → Fin n → F) (M : Set (Fin t → Fin n))
    (hint : ∀ p ∈ M, ∃ c : (Fin t → Fin m) → F, TransvCZAlmostGood.tensorEval x c p ≠ 0 ∧
      ∀ y ∈ M, y ≠ p → TransvCZAlmostGood.tensorEval x c y = 0) :
    (∀ v : (Fin t → Fin n) → F, ∃ c : (Fin t → Fin m) → F, ∀ p ∈ M,
        TransvCZAlmostGood.tensorEval x c p = v p) ∧
      LinearIndependent F
        (fun p : M => fun i : Fin t → Fin m => ∏ j, x j (p.1 j) ^ (i j : ℕ)) := by
  choose! c hc0 hc1 using hint
  have hMfin : M.Finite := Set.toFinite M
  constructor
  · intro v
    refine ⟨∑ q ∈ hMfin.toFinset, (v q / TransvCZAlmostGood.tensorEval x (c q) q) • c q,
      fun p hp => ?_⟩
    rw [tensorEval_sum, Finset.sum_eq_single p]
    · rw [div_mul_cancel₀ _ (hc0 p hp)]
    · intro q hq hqp
      rw [Set.Finite.mem_toFinset] at hq
      rw [hc1 q hq p hp (Ne.symm hqp), mul_zero]
    · intro h; exact absurd ((Set.Finite.mem_toFinset hMfin).2 hp) h
  · rw [linearIndependent_iff']
    intro s g hsum p hps
    have h1 : ∑ i : Fin t → Fin m, c p.1 i *
        (∑ q ∈ s, g q • (fun i : Fin t → Fin m => ∏ j, x j (q.1 j) ^ (i j : ℕ))) i = 0 := by
      rw [hsum]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∀ q ∈ s, (∑ i : Fin t → Fin m, c p.1 i * (g q * ∏ j, x j (q.1 j) ^ (i j : ℕ))) =
        g q * TransvCZAlmostGood.tensorEval x (c p.1) q.1 := by
      intro q _
      unfold TransvCZAlmostGood.tensorEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single p] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (hc0 p.1 p.2)
    · intro q _ hqp
      rw [hc1 p.1 p.2 q.1 q.2 (fun h => hqp (Subtype.ext h)), mul_zero]
    · intro h; exact absurd hps h


lemma card_monSet_erase (j : Fin 3) (D : ℕ) :
    (monSet 3 D (univ.erase j)).card = (D + 1).choose 2 := by
  rw [← card_monSet_two D]
  refine Finset.card_bij' (fun e _ => Fin.removeNth j e) (fun f _ => Fin.insertNth j 0 f)
    ?_ ?_ ?_ ?_
  · intro e he
    simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_not] at he
    have hej : e j = 0 := he.2.2 j rfl
    have hsum : ∑ i : Fin 3, e i = e j + ∑ i : Fin 2, e (j.succAbove i) :=
      Fin.sum_univ_succAbove e j
    simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨fun i => he.1 _, ?_⟩
    simp only [Fin.removeNth]
    omega
  · intro f hf
    simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true] at hf
    have hsum : ∑ i : Fin 3, (Fin.insertNth j 0 f : Fin 3 → ℕ) i =
        (Fin.insertNth j 0 f : Fin 3 → ℕ) j +
          ∑ i : Fin 2, (Fin.insertNth j 0 f : Fin 3 → ℕ) (j.succAbove i) :=
      Fin.sum_univ_succAbove _ j
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add] at hsum
    simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_not]
    refine ⟨fun k => ?_, by omega, fun k hk => by subst hk; simp⟩
    rcases Fin.eq_self_or_eq_succAbove j k with h | ⟨i, rfl⟩
    · subst h; simp; omega
    · simp only [Fin.insertNth_apply_succAbove]; exact hf.1 i
  · intro e he
    simp only [monSet, Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      not_not] at he
    have hej : e j = 0 := he.2.2 j rfl
    rw [← hej]; exact Fin.insertNth_self_removeNth j e
  · intro f _
    exact Fin.removeNth_insertNth (α := fun _ => ℕ) j 0 f

lemma card_monSet_three (D : ℕ) : (monSet 3 D univ).card = (D + 2).choose 3 := by
  have h1 : (monSet 3 D univ).card =
      ((range D).sigma (fun e0 => monSet 2 (D - e0) univ)).card := by
    refine Finset.card_bij' (fun e _ => ⟨e 0, Fin.tail e⟩) (fun s _ => Fin.cons s.1 s.2)
      ?_ ?_ ?_ ?_
    · intro e he
      simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true] at he
      have hs : ∑ i : Fin 3, e i = e 0 + ∑ i : Fin 2, e i.succ := Fin.sum_univ_succ e
      simp only [Finset.mem_sigma, Finset.mem_range, monSet, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, and_true]
      have ht : ∑ i : Fin 2, Fin.tail e i = ∑ i : Fin 2, e i.succ := rfl
      refine ⟨by omega, fun i => ?_, by omega⟩
      have : Fin.tail e i ≤ ∑ i : Fin 2, Fin.tail e i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, monSet, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, and_true] at hs
      have hsum : ∑ i : Fin 3, (Fin.cons s.1 s.2 : Fin 3 → ℕ) i =
          (Fin.cons s.1 s.2 : Fin 3 → ℕ) 0 + ∑ i : Fin 2, (Fin.cons s.1 s.2 : Fin 3 → ℕ) i.succ :=
        Fin.sum_univ_succ _
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨fun k => ?_, by omega⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · simp; omega
      · simp only [Fin.cons_succ]; have := hs.2.1 i; omega
    · intro e _
      exact Fin.cons_self_tail e
    · intro s _
      simp
  rw [h1, Finset.card_sigma]
  simp only [card_monSet_two]
  have h2 : ∑ e0 ∈ range D, (D - e0 + 1).choose 2 = ∑ i ∈ range D, (i + 2).choose 2 := by
    rw [← Finset.sum_range_reflect (fun i => (i + 2).choose 2) D]
    refine Finset.sum_congr rfl fun e0 he0 => ?_
    rw [Finset.mem_range] at he0
    congr 1; omega
  rw [h2]
  rcases D with _ | k
  · simp
  · rw [Nat.sum_range_add_choose k 2]

lemma le_choose_D3 (s : ℕ) : s ≤ (TransvCZAlmostGood.D3 s + 2).choose 3 := by
  unfold TransvCZAlmostGood.D3
  apply Nat.sInf_mem (s := {d : ℕ | s ≤ (d + 2).choose 3})
  refine ⟨s, ?_⟩
  show s ≤ (s + 2).choose 3
  have h1 : s ≤ (s + 1).choose 2 := by
    rw [Nat.choose_two_right]
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      simp only [Nat.add_sub_cancel]
      nlinarith
  have h2 : (s + 2).choose 3 = (s + 1).choose 2 + (s + 1).choose 3 := Nat.choose_succ_succ _ _
  omega

lemma slice_le_maxSlice {n : ℕ} (M : Set (Fin 3 → Fin n)) (j : Fin 3) (a : Fin n) :
    (M ∩ {x | x j = a}).ncard ≤ TransvCZAlmostGood.maxSlice M := by
  unfold TransvCZAlmostGood.maxSlice
  exact Finset.le_sup (f := fun p : Fin 3 × Fin n => (M ∩ {x | x p.1 = p.2}).ncard)
    (Finset.mem_univ (j, a))

lemma card_add_one_le_ncard {t n : ℕ} (S : Finset (Fin t → Fin n)) (p : Fin t → Fin n)
    (A : Set (Fin t → Fin n)) (hp : p ∉ S) (h : (↑(insert p S) : Set (Fin t → Fin n)) ⊆ A) :
    S.card + 1 ≤ A.ncard := by
  rw [← Finset.card_insert_of_notMem hp, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard h (Set.toFinite _)

lemma eq_update_of {t n : ℕ} {y p : Fin t → Fin n} (j : Fin t) (h : ∀ k, k ≠ j → y k = p k) :
    y = Function.update p j (y j) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk, h k hk]

/-- Lagrange interpolation in 3D when `n ≤ m`. -/
lemma lagrange3 {n m : ℕ} (x : Fin 3 → Fin n → F) (hinj : ∀ j, Function.Injective (x j))
    (hmn : n ≤ m) (p : Fin 3 → Fin n) :
    ∃ c : (Fin 3 → Fin m) → F, TransvCZAlmostGood.tensorEval x c p ≠ 0 ∧
      ∀ y, y ≠ p → TransvCZAlmostGood.tensorEval x c y = 0 := by
  set Ψ := ∏ j : Fin 3, linProd x j (univ.erase (p j)) with hΨ
  have hn1 : 1 ≤ n := by have := (p 0).2; omega
  have hdeg : ∀ k, Ψ.degreeOf k < m := by
    intro k
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_prod_le k univ _) ?_
    have h : ∀ j ∈ (univ : Finset (Fin 3)), (linProd x j (univ.erase (p j))).degreeOf k ≤
        if j = k then n - 1 else 0 := by
      intro j _
      refine (degreeOf_linProd_le x j _ k).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    refine lt_of_le_of_lt (Finset.sum_le_sum h) ?_
    rw [Finset.sum_ite_eq' univ k (fun _ => n - 1)]
    simp; omega
  obtain ⟨c, hc⟩ := tensorEval_of_poly x Ψ hdeg
  refine ⟨c, ?_, fun y hy => ?_⟩
  · rw [hc, hΨ, map_prod, Finset.prod_ne_zero_iff]
    intro j _
    exact eval_linProd_ne_zero x j (hinj j) _ p (by simp)
  · rw [hc, hΨ, map_prod]
    have : ∃ j, y j ≠ p j := by
      by_contra h; push Not at h; exact hy (funext h)
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (eval_linProd_eq_zero x j _ y (by simp [hj]))

open TransvCZAlmostGood in
/-- point interpolation under (4.36) for good evaluation points. -/
lemma interp3 {n m : ℕ} (x : Fin 3 → Fin n → F) (hinj : ∀ j, Function.Injective (x j))
    (hgood : ∀ p : Fin 3 → Fin n, ∀ U ∈ ({univ, univ.erase 0, univ.erase 1, univ.erase 2} :
        Finset (Finset (Fin 3))), ∀ D, D ≤ n - 2 → ∀ S : Finset (Fin 3 → Fin n),
        S ⊆ region p U → S.card < (monSet 3 D U).card → GoodAt x p U D S)
    (M : Set (Fin 3 → Fin n)) (hM : Cond436 m M) (p : Fin 3 → Fin n) (hp : p ∈ M) :
    ∃ c : (Fin 3 → Fin m) → F, tensorEval x c p ≠ 0 ∧ ∀ y ∈ M, y ≠ p → tensorEval x c y = 0 := by
  by_cases hmn : n ≤ m
  · obtain ⟨c, h1, h2⟩ := lagrange3 x hinj hmn p
    exact ⟨c, h1, fun y _ hy => h2 y hy⟩
  push Not at hmn
  have hMfin : M.Finite := Set.toFinite M
  set D2' := D2 (maxSlice M) with hD2'
  set D3' := D3 M.ncard with hD3'
  -- lines through p
  set Bs : Fin 3 → Finset (Fin n) := fun j =>
    univ.filter (fun a : Fin n => a ≠ p j ∧ Function.update p j a ∈ M) with hBs
  have hB : ∀ j, (Bs j).card + 1 ≤ maxLine M := fun j =>
    (card_line_le M p hp j).trans (line_le_maxLine M j p)
  have hcond : 2 * (((maxLine M : ℤ) - 1) + D2') + D3' ≤ (m : ℤ) - 1 := hM
  have hΔ : 1 ≤ maxLine M := le_trans (Nat.le_add_left 1 _) (hB 0)
  have hD2n : D2' ≤ n - 2 := by omega
  have hD3n : D3' ≤ n - 2 := by omega
  -- the slice sets
  set Ts : Fin 3 → Finset (Fin 3 → Fin n) := fun j =>
    hMfin.toFinset.filter (fun y => y j = p j ∧ ∀ k, k ≠ j → y k ≠ p k) with hTs
  have hTs1 : ∀ j, Ts j ⊆ region p (univ.erase j) := by
    intro j y hy
    simp only [hTs, Finset.mem_filter] at hy
    simp only [region, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true, not_not]
    exact ⟨fun k hk => hy.2.2 k hk, fun k hk => hk ▸ hy.2.1⟩
  have hTs2 : ∀ j, (Ts j).card < (monSet 3 D2' (univ.erase j)).card := by
    intro j
    rw [card_monSet_erase]
    have hpT : p ∉ Ts j := by
      intro h
      simp only [hTs, Finset.mem_filter] at h
      have hk : (j + 1 : Fin 3) ≠ j := by fin_cases j <;> decide
      exact h.2.2 (j + 1) hk rfl
    have h1 := card_add_one_le_ncard (Ts j) p (M ∩ {x | x j = p j}) hpT (by
      intro y hy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hy
      rcases hy with rfl | hy
      · exact ⟨hp, rfl⟩
      · simp only [hTs, Finset.mem_filter, Set.Finite.mem_toFinset] at hy
        exact ⟨hy.1, hy.2.1⟩)
    have h2 := slice_le_maxSlice M j (p j)
    have h3 : maxSlice M ≤ (D2' + 1).choose 2 := le_choose_D2 _
    omega
  set T := hMfin.toFinset.filter (fun y => ∀ k, y k ≠ p k) with hTdef
  have hT1 : T ⊆ region p univ := by
    intro y hy
    simp only [hTdef, Finset.mem_filter] at hy
    simp only [region, Finset.mem_filter, Finset.mem_univ, true_and, not_true_eq_false,
      IsEmpty.forall_iff, implies_true, and_true]
    exact fun k _ => hy.2 k
  have hT2 : T.card < (monSet 3 D3' univ).card := by
    rw [card_monSet_three]
    have hpT : p ∉ T := by
      intro h; simp only [hTdef, Finset.mem_filter] at h; exact h.2 0 rfl
    have h1 := card_add_one_le_ncard T p M hpT (by
      intro y hy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hy
      rcases hy with rfl | hy
      · exact hp
      · simp only [hTdef, Finset.mem_filter, Set.Finite.mem_toFinset] at hy
        exact hy.1)
    have h3 : M.ncard ≤ (D3' + 2).choose 3 := le_choose_D3 _
    omega
  have hUs : ∀ j : Fin 3, univ.erase j ∈ ({univ, univ.erase 0, univ.erase 1, univ.erase 2} :
      Finset (Finset (Fin 3))) := by
    intro j; fin_cases j <;> simp
  obtain ⟨G, hGdeg, -, hGS, hGp⟩ := hgood p univ (by simp) D3' hD3n T hT1 hT2
  have hGs := fun j => hgood p (univ.erase j) (hUs j) D2' hD2n (Ts j) (hTs1 j) (hTs2 j)
  choose Gs hGsdeg hGs0 hGsS hGsp using hGs
  set Ψ := (∏ j : Fin 3, linProd x j (Bs j)) * G * ∏ j : Fin 3, Gs j with hΨ
  have hdeg : ∀ k, Ψ.degreeOf k < m := by
    intro k
    have e1 := MvPolynomial.degreeOf_mul_le k ((∏ j : Fin 3, linProd x j (Bs j)) * G)
      (∏ j : Fin 3, Gs j)
    have e2 := MvPolynomial.degreeOf_mul_le k (∏ j : Fin 3, linProd x j (Bs j)) G
    have e3 : (∏ j : Fin 3, linProd x j (Bs j)).degreeOf k ≤ (Bs k).card := by
      refine (MvPolynomial.degreeOf_prod_le k univ _).trans ?_
      have h : ∀ j ∈ (univ : Finset (Fin 3)), (linProd x j (Bs j)).degreeOf k ≤
          if j = k then (Bs k).card else 0 := by
        intro j _
        refine (degreeOf_linProd_le x j _ k).trans ?_
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      refine (Finset.sum_le_sum h).trans ?_
      rw [Finset.sum_ite_eq' univ k (fun _ => (Bs k).card)]
      simp
    have e4 : G.degreeOf k ≤ D3' - 1 := by
      have := MvPolynomial.degreeOf_le_totalDegree G k; omega
    have e5 : (∏ j : Fin 3, Gs j).degreeOf k ≤ 2 * (D2' - 1) := by
      refine (MvPolynomial.degreeOf_prod_le k univ _).trans ?_
      have h : ∀ j ∈ (univ : Finset (Fin 3)), (Gs j).degreeOf k ≤
          if j = k then 0 else D2' - 1 := by
        intro j _
        by_cases hjk : j = k
        · subst hjk; simp only [if_true]
          exact le_of_eq (hGs0 j j (by simp))
        · simp only [hjk, if_false]
          have := MvPolynomial.degreeOf_le_totalDegree (Gs j) k
          have := hGsdeg j
          omega
      refine (Finset.sum_le_sum h).trans ?_
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
      have hc : (univ.filter (fun j : Fin 3 => ¬ j = k)).card = 2 := by
        fin_cases k <;> decide
      rw [hc]
    have hBk := hB k
    show ((∏ j : Fin 3, linProd x j (Bs j)) * G * ∏ j : Fin 3, Gs j).degreeOf k < m
    omega
  obtain ⟨c, hc⟩ := tensorEval_of_poly x Ψ hdeg
  refine ⟨c, ?_, fun y hy hyp => ?_⟩
  · rw [hc, hΨ, map_mul, map_mul, map_prod, map_prod]
    refine mul_ne_zero (mul_ne_zero ?_ hGp) ?_
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      exact eval_linProd_ne_zero x j (hinj j) _ p (by simp [hBs])
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      exact hGsp j
  · rw [hc, hΨ, map_mul, map_mul, map_prod, map_prod]
    have hL : ∀ j, (∀ k, k ≠ j → y k = p k) → y j ≠ p j →
        (∏ j, MvPolynomial.eval (fun k => x k (y k)) (linProd x j (Bs j))) *
          MvPolynomial.eval (fun k => x k (y k)) G *
            ∏ j, MvPolynomial.eval (fun k => x k (y k)) (Gs j) = 0 := by
      intro j hk hj
      have hyB : y j ∈ Bs j := by
        simp only [hBs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj, (eq_update_of j hk) ▸ hy⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (eval_linProd_eq_zero x j _ y hyB),
        zero_mul, zero_mul]
    have hS : ∀ j, y j = p j → (∀ k, k ≠ j → y k ≠ p k) →
        (∏ j, MvPolynomial.eval (fun k => x k (y k)) (linProd x j (Bs j))) *
          MvPolynomial.eval (fun k => x k (y k)) G *
            ∏ j, MvPolynomial.eval (fun k => x k (y k)) (Gs j) = 0 := by
      intro j hj hk
      have hyT : y ∈ Ts j := by
        simp only [hTs, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hy, hj, hk⟩
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (hGsS j y hyT))
    have hA : (∀ k, y k ≠ p k) →
        (∏ j, MvPolynomial.eval (fun k => x k (y k)) (linProd x j (Bs j))) *
          MvPolynomial.eval (fun k => x k (y k)) G *
            ∏ j, MvPolynomial.eval (fun k => x k (y k)) (Gs j) = 0 := by
      intro hall
      have hyT : y ∈ T := by
        simp only [hTdef, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hy, hall⟩
      rw [hGS y hyT, mul_zero, zero_mul]
    have f3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    by_cases h0 : y 0 = p 0 <;> by_cases h1 : y 1 = p 1 <;> by_cases h2 : y 2 = p 2
    · exfalso; apply hyp; funext k
      rcases f3 k with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    · refine hL 2 (fun k hk => ?_) h2
      rcases f3 k with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact absurd rfl hk
    · refine hL 1 (fun k hk => ?_) h1
      rcases f3 k with rfl | rfl | rfl
      · exact h0
      · exact absurd rfl hk
      · exact h2
    · refine hS 0 h0 (fun k hk => ?_)
      rcases f3 k with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact h1
      · exact h2
    · refine hL 0 (fun k hk => ?_) h0
      rcases f3 k with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact h1
      · exact h2
    · refine hS 1 h1 (fun k hk => ?_)
      rcases f3 k with rfl | rfl | rfl
      · exact h0
      · exact absurd rfl hk
      · exact h2
    · refine hS 2 h2 (fun k hk => ?_)
      rcases f3 k with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact absurd rfl hk
    · refine hA (fun k => ?_)
      rcases f3 k with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2


lemma arith3 (n : ℕ) : 3 * n * (n - 1) + n ^ 3 * 4 * ((n - 1) * (n - 3)) * 2 ^ ((n - 1) ^ 3) ≤
    2 ^ (n ^ 3) := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;> norm_num
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 3 = k := by omega
  rw [e1, e2]
  have hpow : 2 ^ ((k + 3) ^ 3) = 2 ^ ((k + 2) ^ 3) * 2 ^ (3 * (k + 2) ^ 2 + 3 * (k + 2) + 1) := by
    rw [← pow_add]; congr 1; ring
  rw [hpow]
  have hA : 3 * (k + 3) * (k + 2) + (k + 3) ^ 3 * 4 * ((k + 2) * k) ≤
      2 ^ (3 * (k + 2) ^ 2 + 3 * (k + 2) + 1) := by
    have hk1 : (k + 2) * k ≤ (k + 3) ^ 2 := by nlinarith
    have hk2 : 3 * (k + 3) * (k + 2) ≤ 4 * (k + 3) ^ 5 := by
      have : (1 : ℕ) ≤ (k + 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h1 : 3 * (k + 3) * (k + 2) + (k + 3) ^ 3 * 4 * ((k + 2) * k) ≤ 8 * (k + 3) ^ 5 := by
      have : (k + 3) ^ 3 * 4 * ((k + 2) * k) ≤ (k + 3) ^ 3 * 4 * (k + 3) ^ 2 :=
        Nat.mul_le_mul_left _ hk1
      nlinarith
    have h2 : k + 3 < 2 ^ (k + 3) := Nat.lt_two_pow_self
    have h3 : (k + 3) ^ 5 ≤ 2 ^ (5 * (k + 3)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2.le 5
    have h5 : 5 * (k + 3) + 3 ≤ 3 * (k + 2) ^ 2 + 3 * (k + 2) + 1 := by nlinarith
    calc 3 * (k + 3) * (k + 2) + (k + 3) ^ 3 * 4 * ((k + 2) * k) ≤ 8 * (k + 3) ^ 5 := h1
      _ ≤ 8 * 2 ^ (5 * (k + 3)) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (5 * (k + 3) + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h5
  have hB : 1 ≤ 2 ^ ((k + 2) ^ 3) := Nat.one_le_two_pow
  calc 3 * (k + 3) * (k + 2) + (k + 3) ^ 3 * 4 * ((k + 2) * k) * 2 ^ ((k + 2) ^ 3)
      ≤ 3 * (k + 3) * (k + 2) * 2 ^ ((k + 2) ^ 3) +
          (k + 3) ^ 3 * 4 * ((k + 2) * k) * 2 ^ ((k + 2) ^ 3) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hB) _
    _ = (3 * (k + 3) * (k + 2) + (k + 3) ^ 3 * 4 * ((k + 2) * k)) * 2 ^ ((k + 2) ^ 3) := by ring
    _ ≤ 2 ^ (3 * (k + 2) ^ 2 + 3 * (k + 2) + 1) * 2 ^ ((k + 2) ^ 3) := Nat.mul_le_mul_right _ hA
    _ = _ := mul_comm _ _

end W3A17

open TransvCZAlmostGood
open Classical in
/-- Lemma 4.4: for `q > 2^{n^3}` there are evaluation sets `x_0, x_1, x_2` such that for every
`M ⊆ [n]^3` satisfying (4.36) the evaluation map of the tensor RS code is surjective onto `F^M`;
equivalently the tensors `(1, …, x_a^{m-1}) ⊗ (1, …, y_b^{m-1}) ⊗ (1, …, z_c^{m-1})`,
`(a, b, c) ∈ M`, are independent. -/
theorem solution {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ)
    (hq : 2 ^ (n ^ 3) < Fintype.card F) :
    ∃ x : Fin 3 → Fin n → F, (∀ j, Function.Injective (x j)) ∧
      ∀ M : Set (Fin 3 → Fin n), Cond436 m M →
        (∀ v : (Fin 3 → Fin n) → F, ∃ c : (Fin 3 → Fin m) → F, ∀ p ∈ M, tensorEval x c p = v p) ∧
        LinearIndependent F
          (fun p : M => fun i : Fin 3 → Fin m => ∏ j, x j (p.1 j) ^ (i j : ℕ)) := by
  have hUc : ({Finset.univ, Finset.univ.erase 0, Finset.univ.erase 1, Finset.univ.erase 2} :
      Finset (Finset (Fin 3))).card = 4 := by decide
  have hUs : ∀ U ∈ ({Finset.univ, Finset.univ.erase 0, Finset.univ.erase 1,
      Finset.univ.erase 2} : Finset (Finset (Fin 3))), U.Nonempty := by decide
  have hq' : 3 * n * (n - 1) + n ^ 3 * ({Finset.univ, Finset.univ.erase 0, Finset.univ.erase 1,
      Finset.univ.erase 2} : Finset (Finset (Fin 3))).card * ((n - 1) * (n - 3)) *
        2 ^ ((n - 1) ^ 3) < Fintype.card F := by
    rw [hUc]; exact lt_of_le_of_lt (W3A17.arith3 n) hq
  obtain ⟨x, hinj, hgood⟩ := W3A17.exists_good (F := F) (t := 3) (by norm_num) _ hUs hq'
  refine ⟨x, hinj, fun M hM => ?_⟩
  exact W3A17.surj_li_of_interp x M (fun p hp => W3A17.interp3 x hinj hgood M hM p hp)
