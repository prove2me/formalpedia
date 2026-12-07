-- Prove2me | solution 1 for LosslessCond.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:03:46.109682+00:00
-- url     : https://prove2.me/submissions/8fe33197-71ee-4782-b948-e32dd05747a6

import Mathlib
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank

set_option autoImplicit false

namespace LC42

open DetCCHard

/-- The real `0/1` matrix of a Boolean table. -/
noncomputable def bm {X Y : Type} (N : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if N x y then (1 : ℝ) else 0

/-- The leaf condition: columns answering `b` on every row of `U`. -/
def Zs {X Y : Type} (M : X → Y → Bool) (b : Bool) (U : Set X) : Set Y :=
  {y | ∀ x ∈ U, M x y = b}

/-- `J - I` has independent rows when the index set has at least two elements. -/
theorem li_JI {ι : Type} [Fintype ι] [DecidableEq ι] (h2 : 2 ≤ Fintype.card ι) :
    LinearIndependent ℝ (Matrix.of fun (i j : ι) => if i = j then (0 : ℝ) else 1).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hj : ∀ j, ∑ i, c i * (if i = j then (0 : ℝ) else 1) = 0 := by
    intro j
    have := congrFun hc j
    simpa [Matrix.row, Finset.sum_apply] using this
  have hS : ∀ j, c j = ∑ i, c i := by
    intro j
    have h1 : ∑ i, c i * (if i = j then (0 : ℝ) else 1) = ∑ i, c i - c j := by
      have : ∀ i, c i * (if i = j then (0 : ℝ) else 1) = c i - (if i = j then c i else 0) := by
        intro i; by_cases h : i = j <;> simp [h]
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := hj j
    rw [h1] at this
    linarith
  have hsum : ∑ i, c i = (Fintype.card ι : ℝ) * ∑ i, c i := by
    conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hS j)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
  have hS0 : ∑ i, c i = 0 := by
    by_contra hne
    have : (Fintype.card ι : ℝ) = 1 := by
      have h := hsum
      field_simp at h
      linarith
    linarith
  intro i
  rw [hS i, hS0]

/-- Part 1: at most `r` row requirements suffice. -/
theorem short {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : realRank M ≤ r) (b : Bool) (U : Set X) :
    ∃ U' : Finset X, ↑U' ⊆ U ∧ U'.card ≤ r ∧ Zs M b (U' : Set X) = Zs M b U := by
  classical
  have hex : ∃ n : ℕ, ∃ T : Finset X, T.card = n ∧ ↑T ⊆ U ∧ Zs M b (T : Set X) = Zs M b U := by
    refine ⟨_, (Set.toFinite U).toFinset, rfl, by simp, by simp⟩
  obtain ⟨T, hTn, hTU, hTZ⟩ := Nat.find_spec hex
  have hmin : ∀ T' : Finset X, ↑T' ⊆ U → Zs M b (T' : Set X) = Zs M b U → T.card ≤ T'.card := by
    intro T' h1 h2
    rw [hTn]
    exact Nat.find_min' hex ⟨T', rfl, h1, h2⟩
  refine ⟨T, hTU, ?_, hTZ⟩
  -- witnesses
  have hw : ∀ x ∈ T, ∃ y, M x y ≠ b ∧ ∀ x' ∈ T, x' ≠ x → M x' y = b := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hsub : (↑(T.erase x) : Set X) ⊆ U := fun z hz =>
      hTU (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hz)))
    have hZ : Zs M b (↑(T.erase x) : Set X) = Zs M b U := by
      rw [← hTZ]
      ext y
      constructor
      · intro hy z hz
        by_cases hzx : z = x
        · subst hzx
          by_contra hne
          obtain ⟨x', hx', hne', hbad⟩ := hcon y hne
          exact hbad (hy x' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne', hx'⟩)))
        · exact hy z (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzx, Finset.mem_coe.1 hz⟩))
      · intro hy z hz
        exact hy z (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hz)))
    have := hmin _ hsub hZ
    rw [Finset.card_erase_of_mem hx] at this
    have : 0 < T.card := Finset.card_pos.2 ⟨x, hx⟩
    omega
  choose w hw1 hw2 using hw
  set C : Matrix ↥T ↥T ℝ := (bm M).submatrix (Subtype.val : ↥T → X) (fun t => w t.1 t.2)
    with hC
  have hCr : C.rank ≤ r := le_trans (Matrix.rank_submatrix_le _ _ _) hrank
  have hcard : Fintype.card ↥T = T.card := by simp
  cases b with
  | false =>
    have hC1 : C = 1 := by
      ext t t'
      simp only [hC, Matrix.submatrix_apply, bm, Matrix.of_apply, Matrix.one_apply]
      by_cases h : t = t'
      · subst h
        have := hw1 t.1 t.2
        simp only [ne_eq, Bool.not_eq_false] at this
        simp [this]
      · have := hw2 t'.1 t'.2 t.1 t.2 (fun h' => h (Subtype.ext h'))
        simp [this, h]
    rw [hC1, Matrix.rank_one, hcard] at hCr
    exact hCr
  | true =>
    by_cases h2 : 2 ≤ T.card
    · have hCJ : C = Matrix.of fun (i j : ↥T) => if i = j then (0 : ℝ) else 1 := by
        ext t t'
        simp only [hC, Matrix.submatrix_apply, bm, Matrix.of_apply]
        by_cases h : t = t'
        · subst h
          have := hw1 t.1 t.2
          simp only [ne_eq, Bool.not_eq_true] at this
          simp [this]
        · have := hw2 t'.1 t'.2 t.1 t.2 (fun h' => h (Subtype.ext h'))
          simp [this, h]
      have hli := li_JI (ι := ↥T) (by rw [hcard]; exact h2)
      rw [← hCJ] at hli
      have := hli.rank_matrix
      rw [this, hcard] at hCr
      exact hCr
    · omega

/-- Number of rows of `T` answering one on column `y`. -/
def cnt {X Y : Type} (M : X → Y → Bool) (T : Finset X) (y : Y) : ℕ :=
  (T.filter (fun x => M x y = true)).card

theorem Zs_false {X Y : Type} (M : X → Y → Bool) (T : Finset X) :
    Zs M false (T : Set X) = {y | cnt M T y = 0} := by
  ext y
  simp only [Zs, cnt, Set.mem_setOf_eq, Finset.mem_coe, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h x hx; simp [h x hx]
  · intro h x hx; simpa using h hx

theorem Zs_true {X Y : Type} (M : X → Y → Bool) (T : Finset X) :
    Zs M true (T : Set X) = {y | cnt M T y = T.card} := by
  ext y
  simp only [Zs, cnt, Set.mem_setOf_eq, Finset.mem_coe]
  rw [Finset.card_filter_eq_iff]

theorem cnt_real {X Y : Type} [Fintype X] (M : X → Y → Bool) (T : Finset X) (y : Y) :
    (cnt M T y : ℝ) = ∑ x ∈ T, (bm M).col y x := by
  unfold cnt
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Sums over rows are determined by their values on basis columns. -/
theorem cnt_ext {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool)
    (b : Set (X → ℝ)) (hspan : Submodule.span ℝ b = Submodule.span ℝ (Set.range (bm M).col))
    (c : ↥b → Y) (hc : ∀ v : ↥b, (bm M).col (c v) = v.1) (T T' : Finset X)
    (h : ∀ v, cnt M T (c v) = cnt M T' (c v)) : ∀ y, cnt M T y = cnt M T' y := by
  classical
  intro y
  let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    (∑ x ∈ T, (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ)) - ∑ x ∈ T', (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ)
  have hφ : ∀ u : X → ℝ, φ u = ∑ x ∈ T, u x - ∑ x ∈ T', u x := by
    intro u
    simp [φ, LinearMap.sub_apply, LinearMap.sum_apply]
  have hker : Submodule.span ℝ b ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    intro v hv
    show φ v = 0
    have := h ⟨v, hv⟩
    have h1 := cnt_real M T (c ⟨v, hv⟩)
    have h2 := cnt_real M T' (c ⟨v, hv⟩)
    rw [hc] at h1 h2
    rw [hφ, ← h1, ← h2, this, sub_self]
  have hy : (bm M).col y ∈ LinearMap.ker φ :=
    hker (by rw [hspan]; exact Submodule.subset_span ⟨y, rfl⟩)
  have hy' : φ ((bm M).col y) = 0 := hy
  rw [hφ, ← cnt_real, ← cnt_real] at hy'
  have : (cnt M T y : ℝ) = cnt M T' y := by linarith
  exact_mod_cast this

/-- Part 2: the count of leaf conditions. -/
theorem count {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : realRank M ≤ r) :
    {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, Zs M b U)}.ncard
      ≤ 2 * (r + 1) ^ (r + 1) := by
  classical
  obtain ⟨bs, hbt, hspan, hli⟩ :=
    exists_linearIndependent (K := ℝ) (t := Set.range (bm M).col)
  haveI : Finite ↥bs := hli.finite
  haveI : Fintype ↥bs := Fintype.ofFinite _
  have hcard : Fintype.card ↥bs ≤ r := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, ← Matrix.rank_eq_finrank_span_cols,
      ← Nat.card_eq_fintype_card] at h
    rw [← Nat.card_eq_fintype_card]
    exact le_of_eq_of_le h.symm hrank
  have hch : ∀ v : ↥bs, ∃ y, (bm M).col y = v.1 := fun v => hbt v.2
  choose c hc using hch
  let F : Bool × Fin (r + 1) × (↥bs → Fin (r + 1)) → Bool × Set Y := fun d =>
    (d.1, if h : ∃ T : Finset X, T.card = d.2.1.1 ∧ ∀ v, cnt M T (c v) = (d.2.2 v).1
      then Zs M d.1 (h.choose : Set X) else ∅)
  have hsub : {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, Zs M b U)}
      ⊆ Set.range F := by
    rintro _ ⟨b, U, rfl⟩
    obtain ⟨T, -, hTc, hTZ⟩ := short M r hr hrank b U
    have hcnt : ∀ y, cnt M T y < r + 1 := fun y =>
      lt_of_le_of_lt (Finset.card_filter_le _ _) (by omega)
    refine ⟨(b, ⟨T.card, by omega⟩, fun v => ⟨cnt M T (c v), hcnt _⟩), ?_⟩
    have hex : ∃ T' : Finset X, T'.card = T.card ∧ ∀ v, cnt M T' (c v) = cnt M T (c v) :=
      ⟨T, rfl, fun _ => rfl⟩
    show (b, if h : ∃ T' : Finset X, T'.card = T.card ∧ ∀ v, cnt M T' (c v) = cnt M T (c v)
      then Zs M b (h.choose : Set X) else ∅) = (b, Zs M b U)
    rw [dif_pos hex, ← hTZ]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    have hall := cnt_ext M bs hspan c hc _ _ h2
    have hfun : cnt M hex.choose = cnt M T := funext hall
    congr 1
    cases b with
    | false => rw [Zs_false, Zs_false, hfun]
    | true => rw [Zs_true, Zs_true, hfun, h1]
  calc {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, Zs M b U)}.ncard
      ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Bool × Fin (r + 1) × (↥bs → Fin (r + 1))) := by
        rw [← Set.image_univ]
        refine le_trans (Set.ncard_image_le Set.finite_univ) ?_
        rw [Set.ncard_univ]
    _ = 2 * ((r + 1) * (r + 1) ^ Fintype.card ↥bs) := by
        rw [Nat.card_eq_fintype_card]; simp
    _ ≤ 2 * (r + 1) ^ (r + 1) := by
        rw [pow_succ' (r + 1) r]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) hcard))

end LC42

theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : DetCCHard.realRank M ≤ r) :
    (∀ (b : Bool) (U : Set X), ∃ U' : Finset X, ↑U' ⊆ U ∧ U'.card ≤ r ∧
      {y | ∀ x ∈ (U' : Set X), M x y = b} = {y | ∀ x ∈ U, M x y = b}) ∧
    {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, {y | ∀ x ∈ U, M x y = b})}.ncard ≤
      2 * (r + 1) ^ (r + 1) :=
  ⟨fun b U => LC42.short M r hr hrank b U, LC42.count M r hr hrank⟩
