-- Prove2me | solution 1 for CubicProductLB.eq_360
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:04:05.448611+00:00
-- url     : https://prove2.me/submissions/3b241395-ebc1-499a-a6b5-4dcfc71fc1c5

import Mathlib
import Definitions.hex_19.hex_b1.Def_CubicProductLB_signCube
import Definitions.hex_c7.hex_4c.Def_CubicProductLB_signedMod
import Definitions.hex_f2.hex_e4.Def_CubicProductLB_ListedFactor
import Definitions.hex_d2.hex_e6.Def_CubicProductLB_ProductRep
import Definitions.hex_6c.hex_38.Def_CubicProductLB_CubicRep
import Definitions.hex_6c.hex_9e.Def_CubicProductLB_padOnes

section
namespace Q662.Dev.Eq360
open CubicProductLB

theorem pad_prod {N n : ℕ} (h : N ≤ n) (x : Fin N → ZMod 3) (e : Fin n → ℕ) :
    ∏ j : Fin n, padOnes (n := n) x j ^ e j = ∏ i : Fin N, x i ^ e (Fin.castLE h i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.prod_univ_add]
  have h1 : ∀ i : Fin k, padOnes (n := N + k) x (Fin.natAdd N i) ^ e (Fin.natAdd N i) = 1 := by
    intro i; simp [padOnes]
  simp only [h1, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : padOnes (n := N + k) x (Fin.castAdd k i) = x i := by simp [padOnes]
  rw [this]; rfl

theorem negCount_pad {N n : ℕ} (h : N ≤ n) (x : Fin N → ZMod 3) :
    negCount (padOnes (n := n) x) = negCount x := by
  unfold negCount
  have : (Finset.univ.filter fun i : Fin n => padOnes (n := n) x i = -1) =
      (Finset.univ.filter fun i : Fin N => x i = -1).image (Fin.castLE h) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      by_cases hl : (j : ℕ) < N
      · refine ⟨⟨j, hl⟩, ?_, rfl⟩
        simpa [padOnes, hl] using hj
      · exfalso; simp [padOnes, hl] at hj
        have : (1 : ZMod 3) ≠ -1 := by decide
        exact this hj
    · rintro ⟨i, hi, rfl⟩
      simpa [padOnes] using hi
  rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective h)]

theorem signedMod_pad {q N n : ℕ} (h : N ≤ n) (x : Fin N → ZMod 3) :
    signedMod q n (padOnes (n := n) x) = signedMod q N x := by
  unfold signedMod; rw [negCount_pad h x]

def restrictMono {N n : ℕ} (h : N ≤ n) (m : ListedMonomial n) : ListedMonomial N :=
  ⟨m.coeff, m.coeff_ne, fun i => m.exps (Fin.castLE h i)⟩

theorem eval_restrict {N n : ℕ} (h : N ≤ n) (l : ListedFactor n) (x : Fin N → ZMod 3) :
    ListedFactor.eval (l.map (restrictMono h)) x = ListedFactor.eval l (padOnes x) := by
  unfold ListedFactor.eval
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp, restrictMono]
  rw [pad_prod h x m.exps]

theorem cost_restrict {N n : ℕ} (h : N ≤ n) (l : ListedFactor n) :
    ListedFactor.cost (l.map (restrictMono h)) ≤ ListedFactor.cost l := by
  unfold ListedFactor.cost
  simp only [List.map_map]
  apply List.sum_le_sum
  intro m _
  simp only [Function.comp, restrictMono]
  calc ∑ i : Fin N, m.exps (Fin.castLE h i)
      = ∑ j ∈ Finset.univ.image (Fin.castLE h), m.exps j := by
        rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective h hab)]
    _ ≤ ∑ j, m.exps j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

noncomputable def restrictFinsupp {N n : ℕ} (h : N ≤ n) (m : Fin n →₀ ℕ) : Fin N →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE h) m (fun a _ b _ hab => Fin.castLE_injective h hab)

theorem restrictFinsupp_apply {N n : ℕ} (h : N ≤ n) (m : Fin n →₀ ℕ) (i : Fin N) :
    restrictFinsupp h m i = m (Fin.castLE h i) := rfl

theorem restrict_sum_le {N n : ℕ} (h : N ≤ n) (m : Fin n →₀ ℕ) :
    (restrictFinsupp h m).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
  unfold Finsupp.sum
  calc ∑ i ∈ (restrictFinsupp h m).support, restrictFinsupp h m i
      = ∑ j ∈ (restrictFinsupp h m).support.image (Fin.castLE h), m j := by
        rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective h hab)]; rfl
    _ ≤ ∑ j ∈ m.support, m j := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        simp only [Finset.mem_image] at hj
        obtain ⟨i, hi, rfl⟩ := hj
        simp only [Finsupp.mem_support_iff, restrictFinsupp_apply] at hi ⊢
        exact hi

theorem eval_monomial_restrict {N n : ℕ} (h : N ≤ n) (m : Fin n →₀ ℕ) (c : ZMod 3)
    (x : Fin N → ZMod 3) :
    MvPolynomial.eval x (MvPolynomial.monomial (restrictFinsupp h m) c) =
      MvPolynomial.eval (padOnes (n := n) x) (MvPolynomial.monomial m c) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rw [pad_prod h x (fun j => m j)]
  rfl

theorem restrict_poly {N n : ℕ} (h : N ≤ n) (d : ℕ) (Q : MvPolynomial (Fin n) (ZMod 3))
    (hm : ∀ m ∈ Q.support, ∀ i, m i ≤ 1) (hd : Q.totalDegree ≤ d) :
    ∃ Q' : MvPolynomial (Fin N) (ZMod 3), (∀ m ∈ Q'.support, ∀ i, m i ≤ 1) ∧ Q'.totalDegree ≤ d ∧
      ∀ x : Fin N → ZMod 3, MvPolynomial.eval x Q' = MvPolynomial.eval (padOnes (n := n) x) Q := by
  classical
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial (restrictFinsupp h m) (Q.coeff m), ?_, ?_, ?_⟩
  · intro s hs i
    have := MvPolynomial.support_sum (s := Q.support)
      (f := fun m => MvPolynomial.monomial (restrictFinsupp h m) (Q.coeff m)) hs
    rw [Finset.mem_biUnion] at this
    obtain ⟨m, hmS, hs'⟩ := this
    have := MvPolynomial.support_monomial_subset hs'
    rw [Finset.mem_singleton] at this
    subst this
    rw [restrictFinsupp_apply]; exact hm m hmS _
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmS => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    exact (restrict_sum_le h m).trans (le_trans (MvPolynomial.le_totalDegree hmS) hd)
  · intro x
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum Q, map_sum]
    exact Finset.sum_congr rfl fun m _ => eval_monomial_restrict h m _ x

theorem part4 (q : ℕ) (N n : ℕ) (hN : N ≤ n) (r : CubicRep q n) :
    ∃ r' : CubicRep q N, r'.cost ≤ r.cost ∧
      ∀ x ∈ signCube N,
        (r'.factors.map fun l => ListedFactor.eval l x) =
          r.factors.map fun l => ListedFactor.eval l (padOnes x) := by
  have pad_mem : ∀ x ∈ signCube N, padOnes (n := n) x ∈ signCube n := by
    intro x hx i
    unfold padOnes
    by_cases hi : (i : ℕ) < N
    · simp only [hi, dif_pos]; exact hx _
    · simp only [hi, dif_neg, not_false_eq_true]; simp
  refine ⟨⟨r.factors.map (fun l => l.map (restrictMono hN)), ?_, ?_⟩, ?_, ?_⟩
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨l0, hl0, rfl⟩ := hl
    obtain ⟨Q, hQm, hQd, hQe⟩ := r.deg_le l0 hl0
    obtain ⟨Q', h1, h2, h3⟩ := restrict_poly hN 3 Q hQm hQd
    refine ⟨Q', h1, h2, fun x hx => ?_⟩
    rw [h3, hQe _ (pad_mem x hx), eval_restrict]
  · intro x hx
    have := r.rep _ (pad_mem x hx)
    rw [signedMod_pad hN x] at this
    rw [← this]
    simp only [List.map_map, Function.comp]
    congr 1
    apply List.map_congr_left
    intro l _
    exact eval_restrict hN l x
  · unfold ProductRep.cost
    simp only [List.map_map]
    apply List.sum_le_sum
    intro l _
    exact cost_restrict hN l
  · intro x hx
    simp only [List.map_map, Function.comp]
    apply List.map_congr_left
    intro l _
    exact eval_restrict hN l x

theorem chk_eq_360 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) :
    (∀ N₀ : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, N₀ ≤ 3 * 2 ^ Nat.log 2 (n / 3)) ∧
    (∀ n ≥ 3, 3 * 2 ^ Nat.log 2 (n / 3) ≤ n ∧ n < 2 * (3 * 2 ^ Nat.log 2 (n / 3))) ∧
    (∀ N n : ℕ, N ≤ n → ∀ x ∈ signCube N, signedMod q n (padOnes x) = signedMod q N x) ∧
    (∀ N n : ℕ, N ≤ n → ∀ r : CubicRep q n, ∃ r' : CubicRep q N,
      r'.cost ≤ r.cost ∧
      ∀ x ∈ signCube N,
        (r'.factors.map fun l => ListedFactor.eval l x) =
          r.factors.map fun l => ListedFactor.eval l (padOnes x)) := by
  refine ⟨?_, ?_, fun N n h x _ => signedMod_pad h x, fun N n h r => part4 q N n h r⟩
  · intro N₀
    refine ⟨3 * 2 ^ N₀, fun n hn => ?_⟩
    have h1 : 2 ^ N₀ ≤ n / 3 := by omega
    have h2 : N₀ ≤ Nat.log 2 (n / 3) := Nat.le_log_of_pow_le (by norm_num) h1
    have h3 : N₀ < 2 ^ N₀ := Nat.lt_two_pow_self
    have h4 : 2 ^ N₀ ≤ 2 ^ Nat.log 2 (n / 3) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  · intro n hn
    have hm : 1 ≤ n / 3 := by omega
    have h1 : 2 ^ Nat.log 2 (n / 3) ≤ n / 3 := Nat.pow_log_le_self 2 (by omega)
    have h2 : n / 3 < 2 ^ (Nat.log 2 (n / 3) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [pow_succ] at h2
    constructor <;> omega

end Q662.Dev.Eq360
end

theorem solution : type_of% @Q662.Dev.Eq360.chk_eq_360 := @Q662.Dev.Eq360.chk_eq_360
