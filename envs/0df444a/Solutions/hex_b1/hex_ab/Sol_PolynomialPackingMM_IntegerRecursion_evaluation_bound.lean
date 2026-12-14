-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.evaluation_bound
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:21:02.230402+00:00
-- url     : https://prove2.me/submissions/462f7146-5b04-42cb-bf23-eebc54159157

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_b1ab81ab

open PolynomialPackingMM.IntegerRecursion

/-! ## Vandermonde core -/

lemma core (N : ℕ) : ∃ (E : Fin N → ℕ → ℚ) (W : ℤ → Fin N → ℚ),
    (∀ ν x y, E ν (x + y) = E ν x * E ν y) ∧
    ∀ e : ℕ, e < N → ∀ d : ℤ, ∑ ν, E ν e * W d ν = if (e : ℤ) = d then 1 else 0 := by
  classical
  let x : Fin N → ℚ := fun ν => ((ν : ℕ) : ℚ)
  have hx : Function.Injective x := by
    intro a b hab
    simp only [x, Nat.cast_inj] at hab
    exact Fin.ext hab
  let V := Matrix.vandermonde x
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hx
  have hMV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hdet)
  refine ⟨fun ν e => x ν ^ e,
    fun d ν => if h : 0 ≤ d ∧ d < N then V⁻¹ ⟨d.toNat, by omega⟩ ν else 0, ?_, ?_⟩
  · intro ν a b; exact pow_add _ _ _
  · intro e he d
    by_cases hd : 0 ≤ d ∧ d < N
    · simp only [dif_pos hd]
      have h1 := congrFun (congrFun hMV ⟨d.toNat, by omega⟩) ⟨e, he⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [V, Matrix.vandermonde_apply] at h1
      have h2 : ∑ ν, x ν ^ e * V⁻¹ ⟨d.toNat, by omega⟩ ν =
          ∑ ν, V⁻¹ ⟨d.toNat, by omega⟩ ν * x ν ^ e :=
        Finset.sum_congr rfl (fun ν _ => mul_comm _ _)
      rw [h2]
      simp only [V]
      rw [h1]
      by_cases hde : (e : ℤ) = d
      · rw [if_pos hde, if_pos]
        apply Fin.ext
        simp only
        omega
      · rw [if_neg hde, if_neg]
        intro h
        apply hde
        have := congrArg Fin.val h
        simp only at this
        omega
    · simp only [dif_neg hd, mul_zero, Finset.sum_const_zero]
      rw [if_neg]
      omega

/-! ## Univariate decompositions -/

lemma uni_opt (α β γ : ℤ) (n1 n2 n3 : ℕ) (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h3 : 1 ≤ n3) (N : ℕ)
    (hN : N = n1 + n2 - 1 ∨ N = n1 + n3 - 1 ∨ N = n2 + n3 - 1) :
    ∃ u v w : Fin N → ℤ → ℚ, ∀ a b c : ℤ, α ≤ a → a < α + n1 → β ≤ b → b < β + n2 →
      γ ≤ c → c < γ + n3 → ∑ ν, u ν a * v ν b * w ν c = if a + b = c then 1 else 0 := by
  obtain ⟨E, W, hE, hEW⟩ := core N
  rcases hN with hN | hN | hN
  · refine ⟨fun ν a => E ν (a - α).toNat, fun ν b => E ν (b - β).toNat,
      fun ν c => W (c - α - β) ν, ?_⟩
    intro a b c ha1 ha2 hb1 hb2 hc1 hc2
    have h : ∀ ν, E ν (a - α).toNat * E ν (b - β).toNat * W (c - α - β) ν =
        E ν ((a - α).toNat + (b - β).toNat) * W (c - α - β) ν := by
      intro ν; rw [hE]
    simp only [h]
    rw [hEW ((a - α).toNat + (b - β).toNat) (by omega)]
    by_cases hc : a + b = c
    · rw [if_pos hc, if_pos]; omega
    · rw [if_neg hc, if_neg]; omega
  · refine ⟨fun ν a => E ν (a - α).toNat, fun ν b => W (γ + n3 - 1 - α - b) ν,
      fun ν c => E ν (γ + n3 - 1 - c).toNat, ?_⟩
    intro a b c ha1 ha2 hb1 hb2 hc1 hc2
    have h : ∀ ν, E ν (a - α).toNat * W (γ + n3 - 1 - α - b) ν * E ν (γ + n3 - 1 - c).toNat =
        E ν ((a - α).toNat + (γ + n3 - 1 - c).toNat) * W (γ + n3 - 1 - α - b) ν := by
      intro ν; rw [hE]; ring
    simp only [h]
    rw [hEW ((a - α).toNat + (γ + n3 - 1 - c).toNat) (by omega)]
    by_cases hc : a + b = c
    · rw [if_pos hc, if_pos]; omega
    · rw [if_neg hc, if_neg]; omega
  · refine ⟨fun ν a => W (γ + n3 - 1 - β - a) ν, fun ν b => E ν (b - β).toNat,
      fun ν c => E ν (γ + n3 - 1 - c).toNat, ?_⟩
    intro a b c ha1 ha2 hb1 hb2 hc1 hc2
    have h : ∀ ν, W (γ + n3 - 1 - β - a) ν * E ν (b - β).toNat * E ν (γ + n3 - 1 - c).toNat =
        E ν ((b - β).toNat + (γ + n3 - 1 - c).toNat) * W (γ + n3 - 1 - β - a) ν := by
      intro ν; rw [hE]; ring
    simp only [h]
    rw [hEW ((b - β).toNat + (γ + n3 - 1 - c).toNat) (by omega)]
    by_cases hc : a + b = c
    · rw [if_pos hc, if_pos]; omega
    · rw [if_neg hc, if_neg]; omega


/-! ## Key helpers -/

lemma getD_ofFn' {m : ℕ} (e : Fin m → ℤ) (k : Fin m) : (List.ofFn e).getD k 0 = e k := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

lemma mem_ck {m : ℕ} (I : Finset (Exponent m)) (p q : ℕ) (k : Key) :
    k ∈ coefficientKeys I p q ↔ ∃ e ∈ I, ∃ i < p, ∃ j < q, k = (List.ofFn e, i, j) := by
  unfold coefficientKeys
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨e, i, j, ⟨⟨he, hi⟩, hj⟩, rfl⟩
    exact ⟨e, he, i, hi, j, hj, rfl⟩
  · rintro ⟨e, he, i, hi, j, hj, rfl⟩
    exact ⟨e, i, j, ⟨⟨he, hi⟩, hj⟩, rfl⟩

lemma zipWith_ofFn' {n : ℕ} (a b : Fin n → ℤ) :
    List.zipWith (· + ·) (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => a i + b i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

lemma rat_eq (q : ℚ) : rationalLaurent q = algebraMap ℚ Laurent q := rfl

lemma isRat_rL (q : ℚ) : IsRationalLaurent (rationalLaurent q) := by
  intro k hk
  show (AddMonoidAlgebra.single 0 q).coeff k = 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hk)]

lemma get_single (P : SelectedProduct) (i : Fin [P].length) : [P].get i = P := by
  obtain ⟨_ | n, hn⟩ := i
  · rfl
  · simp at hn

lemma fin_single (P : SelectedProduct) (i j : Fin [P].length) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [List.length_singleton] at hi hj
  exact Fin.ext (by omega)

/-! ## From a finite-type-indexed decomposition to a bilinear algorithm -/

lemma of_fintype {T : Tasks} {ι : Type} [Fintype ι] (Lq : ι → Key → ℚ) (Rq : ι → Key → ℚ)
    (Wq : Key → ι → ℚ)
    (h : ∀ (o : OutputIndex T) (a : LeftIndex T) (b : RightIndex T),
      ∑ x, Lq x a.2.val * Rq x b.2.val * Wq o.2.val x = targetCoefficient T o a b) :
    HasBilinearAlgorithm .exact T (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨fun ν a => rationalLaurent (Lq (e ν) a.2.val),
    fun ν b => rationalLaurent (Rq (e ν) b.2.val),
    fun o ν => rationalLaurent (Wq o.2.val (e ν))⟩, ?_⟩
  refine ⟨fun ν a => isRat_rL _, fun ν b => isRat_rL _, fun o ν => isRat_rL _, ?_⟩
  intro o a b
  show ∑ ν, rationalLaurent (Lq (e ν) a.2.val) * rationalLaurent (Rq (e ν) b.2.val) *
    rationalLaurent (Wq o.2.val (e ν)) = _
  rw [e.sum_comp (fun x => rationalLaurent (Lq x a.2.val) * rationalLaurent (Rq x b.2.val) *
    rationalLaurent (Wq o.2.val x))]
  rw [← h o a b]
  simp only [rat_eq, map_sum, map_mul]

/-! ## Range bounds -/

noncomputable def minE {m : ℕ} (I : Finset (Exponent m)) (k : Fin m) : ℤ :=
  if h : I.Nonempty then (I.image (fun e => e k)).min' (h.image _) else 0

lemma range_bounds {m : ℕ} (I : Finset (Exponent m)) (k : Fin m) (e : Exponent m)
    (he : e ∈ I) : minE I k ≤ e k ∧ e k < minE I k + rangeLength I k := by
  have hne : I.Nonempty := ⟨e, he⟩
  unfold minE rangeLength
  rw [dif_pos hne, dif_pos hne]
  have h1 : (I.image (fun e => e k)).min' (hne.image _) ≤ e k :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem (fun e : Exponent m => e k) he)
  have h2 : e k ≤ (I.image (fun e => e k)).max' (hne.image _) :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun e : Exponent m => e k) he)
  constructor
  · exact h1
  · omega

lemma rl_pos {m : ℕ} (I : Finset (Exponent m)) (hI : I.Nonempty) (k : Fin m) :
    1 ≤ rangeLength I k := by
  obtain ⟨e, he⟩ := hI
  have := range_bounds I k e he
  omega

/-! ## Index sums -/

lemma idx_sum (p q r : ℕ) (ai aj bi bj oi oj : ℕ) (hai : ai < p) (haj : aj < q) (hbj : bj < r) :
    ∑ t : Fin p × Fin q × Fin r,
      (if (t.1 : ℕ) = ai ∧ (t.2.1 : ℕ) = aj then (1:ℚ) else 0) *
      (if (t.2.1 : ℕ) = bi ∧ (t.2.2 : ℕ) = bj then (1:ℚ) else 0) *
      (if (t.1 : ℕ) = oi ∧ (t.2.2 : ℕ) = oj then (1:ℚ) else 0) =
    if oi = ai ∧ aj = bi ∧ oj = bj then 1 else 0 := by
  rw [Finset.sum_eq_single (⟨ai, hai⟩, ⟨aj, haj⟩, ⟨bj, hbj⟩)]
  · dsimp only
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rintro ⟨i, j, l⟩ - ht
    dsimp only
    by_cases h1 : (i : ℕ) = ai ∧ (j : ℕ) = aj
    · by_cases h2 : (j : ℕ) = bi ∧ (l : ℕ) = bj
      · exfalso; apply ht
        simp only [Prod.mk.injEq, Fin.ext_iff]
        exact ⟨h1.1, h1.2, h2.2⟩
      · rw [if_neg h2, mul_zero, zero_mul]
    · rw [if_neg h1, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_split {α β : Type} [Fintype α] [Fintype β] (f1 f2 f3 : α → ℚ) (g1 g2 g3 : β → ℚ) :
    ∑ x : α × β, (f1 x.1 * g1 x.2) * (f2 x.1 * g2 x.2) * (f3 x.1 * g3 x.2) =
      (∑ t, f1 t * f2 t * f3 t) * (∑ μ, g1 μ * g2 μ * g3 μ) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun μ _ => by
    (try dsimp only); ring))

lemma prod_sum_pi {n : ℕ} (N : Fin n → ℕ) (F G H : ∀ k, Fin (N k) → ℚ) :
    ∑ μ : (∀ k, Fin (N k)), (∏ k, F k (μ k)) * (∏ k, G k (μ k)) * (∏ k, H k (μ k)) =
      ∏ k, ∑ ν, F k ν * G k ν * H k ν := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma key_identity (n p q r : ℕ) (N : Fin n → ℕ) (u v w : ∀ k, Fin (N k) → ℤ → ℚ)
    (ea eb eo : Fin n → ℤ) (ai aj bi bj oi oj : ℕ) (hai : ai < p) (haj : aj < q) (hbj : bj < r)
    (huvw : ∀ k, ∑ ν, u k ν (ea k) * v k ν (eb k) * w k ν (eo k) =
      if ea k + eb k = eo k then 1 else 0) :
    ∑ x : (Fin p × Fin q × Fin r) × (∀ k, Fin (N k)),
      ((if (x.1.1 : ℕ) = ai ∧ (x.1.2.1 : ℕ) = aj then (1:ℚ) else 0) * ∏ k, u k (x.2 k) (ea k)) *
      ((if (x.1.2.1 : ℕ) = bi ∧ (x.1.2.2 : ℕ) = bj then (1:ℚ) else 0) *
        ∏ k, v k (x.2 k) (eb k)) *
      ((if (x.1.1 : ℕ) = oi ∧ (x.1.2.2 : ℕ) = oj then (1:ℚ) else 0) *
        ∏ k, w k (x.2 k) (eo k)) =
    localCoefficient (List.ofFn eo, oi, oj) (List.ofFn ea, ai, aj) (List.ofFn eb, bi, bj) := by
  rw [sum_split (fun t : Fin p × Fin q × Fin r =>
      if (t.1 : ℕ) = ai ∧ (t.2.1 : ℕ) = aj then (1:ℚ) else 0)
    (fun t => if (t.2.1 : ℕ) = bi ∧ (t.2.2 : ℕ) = bj then (1:ℚ) else 0)
    (fun t => if (t.1 : ℕ) = oi ∧ (t.2.2 : ℕ) = oj then (1:ℚ) else 0)
    (fun μ : (∀ k, Fin (N k)) => ∏ k, u k (μ k) (ea k))
    (fun μ : (∀ k, Fin (N k)) => ∏ k, v k (μ k) (eb k))
    (fun μ : (∀ k, Fin (N k)) => ∏ k, w k (μ k) (eo k))]
  rw [idx_sum p q r ai aj bi bj oi oj hai haj hbj,
    prod_sum_pi N (fun k ν => u k ν (ea k)) (fun k ν => v k ν (eb k)) (fun k ν => w k ν (eo k)),
    Finset.prod_congr rfl (fun k _ => huvw k), Fintype.prod_boole]
  unfold localCoefficient
  simp only [zipWith_ofFn', List.ofFn_inj]
  have hiff : (∀ k, ea k + eb k = eo k) ↔ (eo = fun i => ea i + eb i) := by
    constructor
    · intro h; funext k; exact (h k).symm
    · intro h k; rw [h]
  by_cases hA : oi = ai ∧ aj = bi ∧ oj = bj
  · by_cases hB : (eo = fun i => ea i + eb i)
    · rw [if_pos hA, if_pos (hiff.2 hB), if_pos (And.intro hB hA), mul_one]
    · rw [if_pos hA, if_neg (mt hiff.1 hB), if_neg (not_and_of_not_left _ hB), mul_zero]
  · rw [if_neg hA, zero_mul, if_neg (not_and_of_not_right _ hA)]

/-! ## The two cases -/

lemma empty_case (P : SelectedProduct)
    (hne : ¬ (P.shape.left.Nonempty ∧ P.shape.right.Nonempty ∧ P.shape.output.Nonempty)) :
    HasBilinearAlgorithm .exact [P] 0 := by
  refine ⟨⟨fun ν => ν.elim0, fun ν => ν.elim0, fun _ ν => ν.elim0⟩, ?_⟩
  refine ⟨fun ν => ν.elim0, fun ν => ν.elim0, fun _ ν => ν.elim0, ?_⟩
  intro o a b
  exfalso
  apply hne
  obtain ⟨i, ko, hko⟩ := o
  obtain ⟨j, ka, hka⟩ := a
  obtain ⟨l, kb, hkb⟩ := b
  rw [get_single] at hko hka hkb
  obtain ⟨eo, heo, -⟩ := (mem_ck _ _ _ _).1 hko
  obtain ⟨ea, hea, -⟩ := (mem_ck _ _ _ _).1 hka
  obtain ⟨eb, heb, -⟩ := (mem_ck _ _ _ _).1 hkb
  exact ⟨⟨ea, hea⟩, ⟨eb, heb⟩, ⟨eo, heo⟩⟩

theorem main (n : ℕ) (L R O : Finset (Exponent n)) (edge : Fin 3 → ℕ+)
    (hne : L.Nonempty ∧ R.Nonempty ∧ O.Nonempty) :
    ∃ r : ℕ, r ≤ (⟨⟨n, L, R, O⟩, edge⟩ : SelectedProduct).effort ∧
      HasBilinearAlgorithm .exact [(⟨⟨n, L, R, O⟩, edge⟩ : SelectedProduct)] r := by
  classical
  let N : Fin n → ℕ := fun k => min (rangeLength L k + rangeLength R k - 1)
      (min (rangeLength L k + rangeLength O k - 1) (rangeLength R k + rangeLength O k - 1))
  have huni : ∀ k : Fin n, ∃ u v w : Fin (N k) → ℤ → ℚ, ∀ a b c : ℤ,
      minE L k ≤ a → a < minE L k + rangeLength L k → minE R k ≤ b →
      b < minE R k + rangeLength R k → minE O k ≤ c → c < minE O k + rangeLength O k →
      ∑ ν, u ν a * v ν b * w ν c = if a + b = c then 1 else 0 := by
    intro k
    apply uni_opt _ _ _ _ _ _ (rl_pos L hne.1 k) (rl_pos R hne.2.1 k) (rl_pos O hne.2.2 k)
    have hNk : N k = min (rangeLength L k + rangeLength R k - 1)
        (min (rangeLength L k + rangeLength O k - 1) (rangeLength R k + rangeLength O k - 1)) := rfl
    rw [hNk]
    rcases min_choice (rangeLength L k + rangeLength R k - 1)
      (min (rangeLength L k + rangeLength O k - 1) (rangeLength R k + rangeLength O k - 1))
      with h | h
    · left; exact h
    · rcases min_choice (rangeLength L k + rangeLength O k - 1)
        (rangeLength R k + rangeLength O k - 1) with h' | h'
      · right; left; rw [h, h']
      · right; right; rw [h, h']
  choose u v w huvw using huni
  let P : SelectedProduct := ⟨⟨n, L, R, O⟩, edge⟩
  let Lq : ((Fin P.p × Fin P.q × Fin P.r) × (∀ k : Fin n, Fin (N k))) → Key → ℚ := fun x a =>
    (if (x.1.1 : ℕ) = a.2.1 ∧ (x.1.2.1 : ℕ) = a.2.2 then (1:ℚ) else 0) *
      ∏ k, u k (x.2 k) (a.1.getD k 0)
  let Rq : ((Fin P.p × Fin P.q × Fin P.r) × (∀ k : Fin n, Fin (N k))) → Key → ℚ := fun x b =>
    (if (x.1.2.1 : ℕ) = b.2.1 ∧ (x.1.2.2 : ℕ) = b.2.2 then (1:ℚ) else 0) *
      ∏ k, v k (x.2 k) (b.1.getD k 0)
  let Wq : Key → ((Fin P.p × Fin P.q × Fin P.r) × (∀ k : Fin n, Fin (N k))) → ℚ := fun o x =>
    (if (x.1.1 : ℕ) = o.2.1 ∧ (x.1.2.2 : ℕ) = o.2.2 then (1:ℚ) else 0) *
      ∏ k, w k (x.2 k) (o.1.getD k 0)
  have hid : ∀ (o : OutputIndex [P]) (a : LeftIndex [P]) (b : RightIndex [P]),
      ∑ x, Lq x a.2.val * Rq x b.2.val * Wq o.2.val x = targetCoefficient [P] o a b := by
    intro o a b
    obtain ⟨i, ko, hko⟩ := o
    obtain ⟨j, ka, hka⟩ := a
    obtain ⟨l, kb, hkb⟩ := b
    have hko' : ko ∈ P.outputKeys := by rw [get_single] at hko; exact hko
    have hka' : ka ∈ P.leftKeys := by rw [get_single] at hka; exact hka
    have hkb' : kb ∈ P.rightKeys := by rw [get_single] at hkb; exact hkb
    have hij : i = j ∧ i = l := ⟨fin_single P i j, fin_single P i l⟩
    unfold targetCoefficient
    dsimp only
    rw [if_pos hij]
    obtain ⟨eo, heo, oi, hoi, oj, hoj, rfl⟩ := (mem_ck _ _ _ _).1 hko'
    obtain ⟨ea, hea, ai, hai, aj, haj, rfl⟩ := (mem_ck _ _ _ _).1 hka'
    obtain ⟨eb, heb, bi, hbi, bj, hbj, rfl⟩ := (mem_ck _ _ _ _).1 hkb'
    dsimp only [Lq, Rq, Wq]
    simp only [getD_ofFn']
    refine key_identity n P.p P.q P.r N u v w ea eb eo ai aj bi bj oi oj hai haj hbj ?_
    intro k
    have hA := range_bounds L k ea hea
    have hB := range_bounds R k eb heb
    have hO := range_bounds O k eo heo
    exact huvw k _ _ _ hA.1 hA.2 hB.1 hB.2 hO.1 hO.2
  refine ⟨_, le_of_eq ?_, of_fintype Lq Rq Wq hid⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  unfold SelectedProduct.effort Shape.effort
  dsimp only
  rw [if_pos hne]
  simp only [N, P]
  ring

end P2M_b1ab81ab

theorem solution :
  ∀ P : SelectedProduct,
  ∃ r : ℕ, r ≤ P.effort ∧ HasBilinearAlgorithm .exact [P] r := by
  intro P
  obtain ⟨⟨n, L, R, O⟩, edge⟩ := P
  by_cases hne : L.Nonempty ∧ R.Nonempty ∧ O.Nonempty
  · exact P2M_b1ab81ab.main n L R O edge hne
  · exact ⟨0, Nat.zero_le _, P2M_b1ab81ab.empty_case _ hne⟩
