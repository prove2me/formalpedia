-- Prove2me | solution 1 for ProConChoice.Rational.integral_step
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T13:36:54.890208+00:00
-- url     : https://prove2.me/submissions/c551576a-4862-424d-9be7-54506236fac0

import Mathlib
import Definitions.hex_38.hex_15.Def_ProConChoice_Rational_Model
import Definitions.hex_bf.hex_10.Def_ProConChoice_Rational_RandomChoice
import Theorems.hex_66.hex_bb.Thm_ProConChoice_Rational_step_2
import Theorems.hex_e7.hex_83.Thm_ProConChoice_Rational_lemma_3
import Theorems.hex_9e.hex_0a.Thm_ProConChoice_Rational_lemma_4
import Theorems.hex_e4.hex_75.Thm_ProConChoice_Rational_rs_cs_matrix_tu
import Theorems.hex_a0.hex_96.Thm_ProConChoice_Rational_step_1

open Finset ProConChoice.Rational

/-! ### Theorem 3 (transportation with bounded entries), copied without the unused `hc` -/

lemma ib_tblock {m n : ℕ} (x : Fin m → ℝ) (u : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hu : ∀ j, 0 ≤ u j) (hs : ∑ i, x i = ∑ j, u j) :
    (∀ i, ∑ j, x i * u j / ∑ k, u k = x i) ∧ (∀ j, ∑ i, x i * u j / ∑ k, u k = u j) ∧
      (∀ i j, 0 ≤ x i * u j / ∑ k, u k ∧ x i * u j / ∑ k, u k ≤ x i) := by
  rcases (sum_nonneg fun j _ => hu j : 0 ≤ ∑ k, u k).eq_or_lt with hU | hU
  · have hu0 : ∀ j, u j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).1 hU.symm j (mem_univ j)
    have hx0 : ∀ i, x i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).1 (hs.trans hU.symm) i (mem_univ i)
    refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩ <;> simp [hu0, hx0]
  · refine ⟨fun i => ?_, fun j => ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [← sum_div, ← mul_sum]; field_simp
    · rw [← sum_div, ← sum_mul, hs]; field_simp
    · exact div_nonneg (mul_nonneg (hx i) (hu j)) hU.le
    · rw [div_le_iff₀ hU]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => hu k) (mem_univ j)) (hx i)

lemma ib_tcore {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) (x y : Fin m → ℝ) (u v : Fin n → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (hxy : ∀ i, x i - y i = r i) (huv : ∀ j, u j - v j = c j)
    (hxu : ∑ i, x i = ∑ j, u j) (hyv : ∑ i, y i = ∑ j, v j) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j) ∧ (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) := by
  obtain ⟨h1r, h1c, h1b⟩ := ib_tblock x u hx0 hu0 hxu
  obtain ⟨h2r, h2c, h2b⟩ := ib_tblock y v hy0 hv0 hyv
  refine ⟨fun i j => x i * u j / ∑ k, u k - y i * v j / ∑ k, v k, fun i => ?_, fun j => ?_,
    fun i j => ?_⟩
  · rw [sum_sub_distrib, h1r, h2r, hxy]
  · rw [sum_sub_distrib, h1c, h2c, huv]
  · have := h1b i j; have := h2b i j; have := hx1 i; have := hy1 i
    constructor <;> linarith

lemma ib_pn (a : ℝ) : max a 0 - max (-a) 0 = a ∧ max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; constructor <;> ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; constructor <;> ring

lemma ib_thm3 (m n : ℕ) (hn : 0 < n) (r : Fin m → ℝ) (c : Fin n → ℝ)
    (hr : ∀ i, -1 ≤ r i ∧ r i ≤ 1) (hsum : ∑ i, r i = ∑ j, c j)
    (hbound : ∑ i, |r i| + ∑ j, |c j| ≤ 2 * (m : ℝ)) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j) ∧ (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i, max (r i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ i, max (-r i) 0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ j, max (c j) 0 := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = ∑ j, max (-c j) 0 := ⟨_, rfl⟩
  have hRabs : ∑ i, |r i| = P + N := by
    rw [hP, hN, ← sum_add_distrib]; exact sum_congr rfl fun i _ => (ib_pn (r i)).2.symm
  have hRsum : ∑ i, r i = P - N := by
    rw [hP, hN, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => (ib_pn (r i)).1.symm
  have hCabs : ∑ j, |c j| = Q + N' := by
    rw [hQ, hN', ← sum_add_distrib]; exact sum_congr rfl fun j _ => (ib_pn (c j)).2.symm
  have hCsum : ∑ j, c j = Q - N' := by
    rw [hQ, hN', ← sum_sub_distrib]; exact sum_congr rfl fun j _ => (ib_pn (c j)).1.symm
  have hRle : ∑ i, |r i| ≤ m := by
    simpa using sum_le_sum fun i (_ : i ∈ univ) => (abs_le.2 (hr i) : |r i| ≤ 1)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = max (-(P - Q)) 0 := ⟨_, rfl⟩
  obtain ⟨dp, hdp⟩ : ∃ dp : ℝ, dp = max (P - Q) 0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = m - ∑ i, |r i| := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have he0 : 0 ≤ e := he ▸ le_max_right _ _
  have hes : e ≤ s := by
    rw [he]; refine max_le ?_ hs0
    rw [hRsum, hCsum] at hsum; rw [hRabs, hCabs] at hbound; rw [hs, hRabs]; linarith
  have hed : dp - e = P - Q := by rw [hdp, he]; exact (ib_pn (P - Q)).1
  have hdp0 : 0 ≤ dp := hdp ▸ le_max_right _ _
  have hq0 : 0 ≤ e / s := div_nonneg he0 hs0
  have hq1 : e / s ≤ 1 := div_le_one_of_le₀ hes hs0
  have ht : ∑ i, (1 - |r i|) * (e / s) = e := by
    rw [← sum_mul]
    have : ∑ i, (1 - |r i|) = s := by simp [sum_sub_distrib, hs]
    rw [this]
    rcases hs0.eq_or_lt with h | h
    · rw [← h] at hes ⊢; simp; linarith
    · field_simp
  have hdn : ∑ _j : Fin n, dp / n = dp := by simp; field_simp
  exact ib_tcore r c
    (fun i => max (r i) 0 + (1 - |r i|) * (e / s)) (fun i => max (-r i) 0 + (1 - |r i|) * (e / s))
    (fun j => max (c j) 0 + dp / n) (fun j => max (-c j) 0 + dp / n)
    (fun i => add_nonneg (le_max_right _ _)
      (mul_nonneg (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)]) hq0))
    (fun i => by
      have h1 := mul_le_of_le_one_right (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)] :
        (0 : ℝ) ≤ 1 - |r i|) hq1
      have := (ib_pn (r i)).2; have := le_max_right (-r i) 0
      linarith)
    (fun i => add_nonneg (le_max_right _ _)
      (mul_nonneg (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)]) hq0))
    (fun i => by
      have h1 := mul_le_of_le_one_right (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)] :
        (0 : ℝ) ≤ 1 - |r i|) hq1
      have := (ib_pn (r i)).2; have := le_max_right (r i) 0
      linarith)
    (fun j => add_nonneg (le_max_right _ _) (div_nonneg hdp0 hnR.le))
    (fun j => add_nonneg (le_max_right _ _) (div_nonneg hdp0 hnR.le))
    (fun i => by linarith [(ib_pn (r i)).1])
    (fun j => by linarith [(ib_pn (c j)).1])
    (by rw [sum_add_distrib, sum_add_distrib, ← hP, ← hQ, ht, hdn]; linarith)
    (by
      rw [sum_add_distrib, sum_add_distrib, ← hN, ← hN', ht, hdn]
      rw [hRsum, hCsum] at hsum; linarith)

/-- Theorem 3 for rows/columns indexed by finsets; zero outside the block. -/
lemma ib_transport {α β : Type*} [DecidableEq α] [DecidableEq β] (R : Finset α) (S : Finset β)
    (hS : S.Nonempty) (r : α → ℝ) (c : β → ℝ) (hr : ∀ a ∈ R, -1 ≤ r a ∧ r a ≤ 1)
    (hsum : ∑ a ∈ R, r a = ∑ b ∈ S, c b)
    (hb : ∑ a ∈ R, |r a| + ∑ b ∈ S, |c b| ≤ 2 * (R.card : ℝ)) :
    ∃ B : α → β → ℝ, (∀ a b, -1 ≤ B a b ∧ B a b ≤ 1) ∧ (∀ a ∈ R, ∑ b ∈ S, B a b = r a) ∧
      (∀ b ∈ S, ∑ a ∈ R, B a b = c b) := by
  let eR := R.equivFin
  let eS := S.equivFin
  have hRs : ∀ f : α → ℝ, ∑ i, f (eR.symm i) = ∑ a ∈ R, f a := fun f => by
    rw [Equiv.sum_comp eR.symm (fun x => f x), sum_coe_sort]
  have hSs : ∀ f : β → ℝ, ∑ j, f (eS.symm j) = ∑ b ∈ S, f b := fun f => by
    rw [Equiv.sum_comp eS.symm (fun x => f x), sum_coe_sort]
  obtain ⟨A, hA1, hA2, hA3⟩ := ib_thm3 R.card S.card (card_pos.2 hS) (fun i => r (eR.symm i))
    (fun j => c (eS.symm j)) (fun i => hr _ (eR.symm i).2) (by rw [hRs r, hSs c, hsum])
    (by rw [hRs (fun a => |r a|), hSs (fun b => |c b|)]; exact hb)
  refine ⟨fun a b => if h : a ∈ R ∧ b ∈ S then A (eR ⟨a, h.1⟩) (eS ⟨b, h.2⟩) else 0,
    fun a b => ?_, fun a ha => ?_, fun b hb => ?_⟩
  · dsimp only; split_ifs
    · exact hA3 _ _
    · norm_num
  · rw [← sum_coe_sort S]
    have : ∀ b : S, (if h : a ∈ R ∧ (b : β) ∈ S then A (eR ⟨a, h.1⟩) (eS ⟨b, h.2⟩) else 0) =
        A (eR ⟨a, ha⟩) (eS b) := fun b => by rw [dif_pos ⟨ha, b.2⟩]
    rw [sum_congr rfl fun b _ => this b, Equiv.sum_comp eS (fun j => A (eR ⟨a, ha⟩) j), hA1]
    simp
  · rw [← sum_coe_sort R]
    have : ∀ a : R, (if h : (a : α) ∈ R ∧ b ∈ S then A (eR ⟨a, h.1⟩) (eS ⟨b, h.2⟩) else 0) =
        A (eR a) (eS ⟨b, hb⟩) := fun a => by rw [dif_pos ⟨a.2, hb⟩]
    rw [sum_congr rfl fun a _ => this a, Equiv.sum_comp eR (fun i => A i (eS ⟨b, hb⟩)), hA2]
    simp

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Alternating sums over supersets -/

/-- `∑_{T ⊇ S, T ∩ A = ∅} (-1)^{|T|-|S|} = [Sᶜ ⊆ A]` when `A` misses `S`. -/
lemma ib_core (S A : Finset X) (hAS : ∀ a ∈ A, a ∉ S) :
    ∑ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T),
      (if (∀ a ∈ A, a ∉ T) then (-1 : ℝ) ^ (T.card - S.card) else 0) =
      if Sᶜ \ A = ∅ then 1 else 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Finset X, B = Sᶜ \ A := ⟨_, rfl⟩
  have hdisj : ∀ U ∈ B.powerset, Disjoint S U := by
    intro U hU
    rw [disjoint_left]; intro a haS haU
    have := mem_powerset.1 hU haU
    rw [hB, mem_sdiff, mem_compl] at this
    exact this.1 haS
  have hset : ((univ : Finset X).powerset.filter (fun T => S ⊆ T)).filter
      (fun T => ∀ a ∈ A, a ∉ T) = B.powerset.image (fun U => S ∪ U) := by
    ext T
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hST, hT⟩
      refine ⟨T \ S, ?_, union_sdiff_of_subset hST⟩
      intro a ha
      rw [mem_sdiff] at ha
      rw [hB, mem_sdiff, mem_compl]
      exact ⟨ha.2, fun haA => hT a haA ha.1⟩
    · rintro ⟨U, hU, rfl⟩
      refine ⟨subset_union_left, fun a haA h => ?_⟩
      rcases mem_union.1 h with h | h
      · exact hAS a haA h
      · have := hU h
        rw [hB, mem_sdiff] at this
        exact this.2 haA
  rw [← sum_filter, hset, sum_image]
  · have hpow : ∀ U ∈ B.powerset, (-1 : ℝ) ^ ((S ∪ U).card - S.card) = (-1) ^ U.card := by
      intro U hU
      rw [card_union_eq_card_add_card.2 (hdisj U hU), Nat.add_sub_cancel_left]
    rw [sum_congr rfl hpow]
    have hz := congrArg (fun z : ℤ => (z : ℝ)) (sum_powerset_neg_one_pow_card (x := B))
    push_cast at hz
    rw [hz, hB]
  · intro U hU V hV h
    have h' : (S ∪ U) \ S = (S ∪ V) \ S := by simp only at h; rw [h]
    rwa [union_sdiff_cancel_left (hdisj U hU), union_sdiff_cancel_left (hdisj V hV)] at h'

/-- `π` lists exactly `Sᶜ` before reaching `y`. -/
def ib_cond {k : ℕ} (π : Fin k ↪ X) (S : Finset X) (y : X) : Prop :=
  ∃ i, π i = y ∧ (∀ j, j < i → π j ∉ S) ∧ ∀ z, z ∉ S → ∃ j, j < i ∧ π j = z

instance {k : ℕ} (π : Fin k ↪ X) (S : Finset X) (y : X) : Decidable (ib_cond π S y) := by
  unfold ib_cond; infer_instance

lemma ib_alt {k : ℕ} (π : Fin k ↪ X) (S : Finset X) (y : X) (hy : y ∈ S) :
    ∑ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T),
      (if TopAlong π T y then (-1 : ℝ) ^ (T.card - S.card) else 0) =
      if ib_cond π S y then 1 else 0 := by
  by_cases hyπ : ∃ i, π i = y
  · obtain ⟨i, hi⟩ := hyπ
    obtain ⟨A, hA⟩ : ∃ A : Finset X, A = (Iio i).image π := ⟨_, rfl⟩
    have hP : ∀ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T),
        TopAlong π T y ↔ ∀ a ∈ A, a ∉ T := by
      intro T hT
      have hST : S ⊆ T := (mem_filter.1 hT).2
      constructor
      · rintro ⟨i', hi', _, hbefore⟩ a ha
        rw [hA, mem_image] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        have : i' = i := π.injective (hi'.trans hi.symm)
        exact hbefore j (this ▸ mem_Iio.1 hj)
      · intro h
        exact ⟨i, hi, hST hy, fun j hj => h (π j) (hA ▸ mem_image.2 ⟨j, mem_Iio.2 hj, rfl⟩)⟩
    have hcond : ib_cond π S y ↔ (∀ a ∈ A, a ∉ S) ∧ Sᶜ \ A = ∅ := by
      constructor
      · rintro ⟨i', hi', h1, h2⟩
        have : i' = i := π.injective (hi'.trans hi.symm)
        subst this
        refine ⟨fun a ha => ?_, ?_⟩
        · rw [hA, mem_image] at ha; obtain ⟨j, hj, rfl⟩ := ha; exact h1 j (mem_Iio.1 hj)
        · rw [sdiff_eq_empty_iff_subset]; intro z hz
          rw [mem_compl] at hz; obtain ⟨j, hj, rfl⟩ := h2 z hz
          rw [hA]; exact mem_image.2 ⟨j, mem_Iio.2 hj, rfl⟩
      · rintro ⟨h1, h2⟩
        refine ⟨i, hi, fun j hj => h1 _ (hA ▸ mem_image.2 ⟨j, mem_Iio.2 hj, rfl⟩),
          fun z hz => ?_⟩
        have : z ∈ A := sdiff_eq_empty_iff_subset.1 h2 (mem_compl.2 hz)
        rw [hA, mem_image] at this; obtain ⟨j, hj, hjz⟩ := this; exact ⟨j, mem_Iio.1 hj, hjz⟩
    by_cases hAS : ∀ a ∈ A, a ∉ S
    · rw [sum_congr rfl fun T hT => if_congr (hP T hT) rfl rfl, ib_core S A hAS]
      exact if_congr (by rw [hcond]; exact ⟨fun h => ⟨hAS, h⟩, fun h => h.2⟩) rfl rfl
    · rw [if_neg (fun h => hAS (hcond.1 h).1)]
      push Not at hAS
      obtain ⟨a, haA, haS⟩ := hAS
      exact sum_eq_zero fun T hT => if_neg fun h => (hP T hT).1 h a haA ((mem_filter.1 hT).2 haS)
  · push Not at hyπ
    rw [if_neg (fun ⟨i, hi, _⟩ => hyπ i hi)]
    exact sum_eq_zero fun T _ => if_neg (by rintro ⟨i, hi, _, _⟩; exact hyπ i hi)

/-- Generalized identity (32): on the represented range, `q(y,S)` sums `λ` over the prefixes
that list exactly `Sᶜ` before `y`. -/
lemma ib_G {k : ℕ} (p : X → Finset X → ℝ) (lam : (Fin k ↪ X) → ℝ) (hrep : Represents k lam p)
    (S : Finset X) (hS : Fintype.card X < S.card + k) (y : X) (hy : y ∈ S) :
    mobiusQ p y S = ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => ib_cond π S y), lam π := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset X),
      F = (univ : Finset X).powerset.filter (fun T => S ⊆ T) := ⟨_, rfl⟩
  have hq : mobiusQ p y S = ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) *
      ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π T y), lam π := by
    unfold mobiusQ; rw [insert_eq_of_mem hy, ← hF]
    refine sum_congr rfl fun T hT => ?_
    have hST : S ⊆ T := by rw [hF] at hT; exact (mem_filter.1 hT).2
    rw [hrep T (by have := card_le_card hST; omega) y (hST hy)]
  rw [hq]
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have h := ib_alt π S y hy
  rw [← hF] at h
  calc ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) * (if TopAlong π T y then lam π else 0)
      = (∑ T ∈ F, if TopAlong π T y then (-1 : ℝ) ^ (T.card - S.card) else 0) * lam π := by
        rw [sum_mul]; refine sum_congr rfl fun T _ => ?_; split_ifs <;> ring
    _ = _ := by rw [h]; split_ifs <;> ring

/-- Identity (32): for `y ∉ S`, `q(y,S)` sums `λ` over the prefixes avoiding `S` ending in `y`. -/
lemma ib_F3 {k : ℕ} (hk : 1 ≤ k) (p : X → Finset X → ℝ) (lam : (Fin k ↪ X) → ℝ)
    (hrep : Represents k lam p) (S : Finset X) (hS : S.card + k = Fintype.card X)
    (y : X) (hy : y ∉ S) :
    mobiusQ p y S = ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter
      (fun π => (∀ i, π i ∉ S) ∧ π ⟨k - 1, by omega⟩ = y), lam π := by
  have h1 : mobiusQ p y S = mobiusQ p y (insert y S) := by
    unfold mobiusQ; rw [insert_eq_of_mem (mem_insert_self y S)]
  have hcard : (insert y S).card = S.card + 1 := card_insert_of_notMem hy
  rw [h1, ib_G p lam hrep (insert y S) (by omega) y (mem_insert_self _ _)]
  refine sum_congr (filter_congr fun π _ => ?_) fun _ _ => rfl
  have hScard : Sᶜ.card = k := by rw [card_compl]; omega
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have hsub : (insert y S)ᶜ ⊆ (Iio i).image π := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := h2 z (mem_compl.1 hz)
      exact mem_image.2 ⟨j, mem_Iio.2 hj, rfl⟩
    have hc := card_le_card hsub
    rw [card_compl, hcard] at hc
    have := card_image_le (s := Iio i) (f := π)
    rw [Fin.card_Iio] at this
    have hi' : i = ⟨k - 1, by omega⟩ := Fin.ext (by have := i.isLt; simp only; omega)
    rw [hi'] at hi h1
    refine ⟨fun j hjS => ?_, hi⟩
    by_cases hj : j = ⟨k - 1, by omega⟩
    · rw [hj, hi] at hjS; exact hy hjS
    · have hjl : j < ⟨k - 1, by omega⟩ :=
        lt_of_le_of_ne (Fin.le_def.2 (by have := j.isLt; simp only; omega)) hj
      exact h1 j hjl (mem_insert_of_mem hjS)
  · rintro ⟨hav, hl⟩
    refine ⟨⟨k - 1, by omega⟩, hl, fun j hj hjS => ?_, fun z hz => ?_⟩
    · rcases mem_insert.1 hjS with h | h
      · exact absurd (π.injective (h.trans hl.symm)) (ne_of_lt hj)
      · exact hav j h
    · have hzS : z ∉ S := fun h => hz (mem_insert_of_mem h)
      have hzy : z ≠ y := fun h => hz (h ▸ mem_insert_self _ _)
      have himg : univ.image π = Sᶜ := by
        refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
        · obtain ⟨j, _, rfl⟩ := mem_image.1 ht; exact mem_compl.2 (hav j)
        · rw [hScard, card_image_of_injective _ π.injective, card_univ, Fintype.card_fin]
      have : z ∈ univ.image π := himg ▸ mem_compl.2 hzS
      obtain ⟨j, _, rfl⟩ := mem_image.1 this
      refine ⟨j, lt_of_le_of_ne (Fin.le_def.2 (by have := j.isLt; simp only; omega)) ?_, rfl⟩
      rintro rfl; exact hzy hl

/-! ### Counting and integrality -/

lemma ib_card {k : ℕ} (S : Finset X) (hS : S.card + k = Fintype.card X) :
    ((univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S)).card = k.factorial := by
  let e : {π : Fin k ↪ X // ∀ i, π i ∉ S} ≃ (Fin k ↪ ↥(Sᶜ)) :=
    { toFun := fun π => ⟨fun i => ⟨π.1 i, mem_compl.2 (π.2 i)⟩,
        fun i j h => π.1.injective (congrArg Subtype.val h)⟩
      invFun := fun σ => ⟨σ.trans (Function.Embedding.subtype _), fun i => mem_compl.1 (σ i).2⟩
      left_inv := fun π => by ext; rfl
      right_inv := fun σ => by ext; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, card_compl, show Fintype.card X - S.card = k by omega,
    Nat.descFactorial_self]

lemma ib_int (C : Finset X → X) (x : X) (S : Finset X) :
    ∃ z : ℤ, mobiusQ (choiceRCF C) x S = z := by
  refine ⟨∑ T ∈ (univ : Finset X).powerset.filter (fun T => insert x S ⊆ T),
    (-1 : ℤ) ^ (T.card - (insert x S).card) * (if C T = x then 1 else 0), ?_⟩
  unfold mobiusQ choiceRCF; push_cast; rfl

omit [Fintype X] in
lemma ib_rcf (C : Finset X → X) (hC : IsChoiceFunction C) : IsRCF (choiceRCF C) := by
  intro S hS
  refine ⟨fun x _ => by unfold choiceRCF; split_ifs <;> norm_num, ?_⟩
  unfold choiceRCF
  simp [hC S hS]

lemma ib_pow_le (k : ℕ) (hk : 4 ≤ k) : 2 ^ k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith

/-- For `k ≤ 2` each class `{π avoids S, last = y}` has at most one prefix. -/
lemma ib_small {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) (lam : (Fin k ↪ X) → ℤ) (qZ : X → ℤ)
    (S : Finset X) (hS : S.card + k = Fintype.card X)
    (hF3 : ∀ y ∉ S, qZ y = ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter
      (fun π => (∀ i, π i ∉ S) ∧ π ⟨k - 1, by omega⟩ = y), lam π) :
    ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), |lam π| ≤
      ∑ y ∈ Sᶜ, |qZ y| := by
  have hScard : Sᶜ.card = k := by rw [card_compl]; omega
  have huniq : ∀ π π' : Fin k ↪ X, (∀ i, π i ∉ S) → (∀ i, π' i ∉ S) →
      π ⟨k - 1, by omega⟩ = π' ⟨k - 1, by omega⟩ → π = π' := by
    intro π π' hπ hπ' h
    ext i
    interval_cases k
    · have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [this]; exact h
    · by_cases hi : i = ⟨1, by omega⟩
      · rw [hi]; exact h
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; have := Fin.val_ne_of_ne hi; simp only at this ⊢; omega)
        subst hi0
        by_contra hne
        have h01 : π ⟨0, by omega⟩ ≠ π ⟨1, by omega⟩ := fun e => by
          have := π.injective e; simp at this
        have h01' : π' ⟨0, by omega⟩ ≠ π ⟨1, by omega⟩ := fun e => by
          have := π'.injective (e.trans h); simp at this
        have hsub : ({π ⟨0, by omega⟩, π' ⟨0, by omega⟩, π ⟨1, by omega⟩} : Finset X) ⊆ Sᶜ := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> exact mem_compl.2 (by first | exact hπ _ | exact hπ' _)
        have := card_le_card hsub
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne, h01⟩),
          card_pair h01', hScard] at this
        omega
  rw [← sum_fiberwise_of_maps_to (t := Sᶜ) (g := fun π : Fin k ↪ X => π ⟨k - 1, by omega⟩)
    (fun π hπ => by simp only [mem_filter] at hπ; exact mem_compl.2 (hπ.2 _))]
  refine sum_le_sum fun y hy => ?_
  rw [hF3 y (mem_compl.1 hy), ← filter_filter]
  set Fy := ((univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S)).filter
    (fun π => π ⟨k - 1, by omega⟩ = y)
  rcases Fy.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]; simp
  · have : Fy = {a} := by
      refine eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩
      simp only [Fy, mem_filter, mem_univ, true_and] at ha hb
      exact huniq b a hb.1 ha.1 (hb.2.trans ha.2.symm)
    rw [this, sum_singleton, sum_singleton]

end

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Tools for the case `k = 3`, `|S| = 2` -/

lemma ib_reindex (S : Finset X) (f : Finset X → ℝ) :
    ∑ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T), f T =
      ∑ U ∈ Sᶜ.powerset, f (S ∪ U) := by
  symm
  refine sum_nbij' (fun U => S ∪ U) (fun T => T \ S) (fun U _ => ?_) (fun T _ => ?_)
    (fun U hU => ?_) (fun T hT => ?_) (fun _ _ => rfl)
  · simp
  · simp only [mem_powerset]; intro t ht; rw [mem_sdiff] at ht; exact mem_compl.2 ht.2
  · exact union_sdiff_cancel_left
      (disjoint_left.2 fun t htS htU => mem_compl.1 (mem_powerset.1 hU htU) htS)
  · exact union_sdiff_of_subset (mem_filter.1 hT).2

omit [Fintype X] in
lemma ib_par (B : Finset X) (hB : B.Nonempty) (α β : ℝ) :
    ∑ U ∈ B.powerset, (if Even U.card then α else β) = (α + β) * 2 ^ B.card / 2 := by
  have h1 : ∑ U ∈ B.powerset, (-1 : ℝ) ^ U.card = 0 := by
    have hz := congrArg (fun z : ℤ => (z : ℝ)) (sum_powerset_neg_one_pow_card (x := B))
    push_cast at hz; rw [hz, if_neg hB.ne_empty]
  have hpt : ∀ U ∈ B.powerset, (if Even U.card then α else β) =
      (α + β) / 2 + (α - β) / 2 * (-1 : ℝ) ^ U.card := by
    intro U _
    rcases Nat.even_or_odd U.card with h | h
    · rw [if_pos h, h.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]; ring
  rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, h1, sum_const, card_powerset, nsmul_eq_mul]
  push_cast; ring

lemma ib_qU (p : X → Finset X → ℝ) (S : Finset X) (x : X) (hx : x ∈ S) :
    mobiusQ p x S = ∑ U ∈ Sᶜ.powerset, (-1 : ℝ) ^ U.card * p x (S ∪ U) := by
  unfold mobiusQ
  rw [insert_eq_of_mem hx, ib_reindex S (fun T => (-1 : ℝ) ^ (T.card - S.card) * p x T)]
  refine sum_congr rfl fun U hU => ?_
  have hU' : Disjoint S U :=
    disjoint_left.2 fun t htS htU => mem_compl.1 (mem_powerset.1 hU htU) htS
  rw [card_union_eq_card_add_card.2 hU', Nat.add_sub_cancel_left]

omit [Fintype X] in
lemma ib_p01 (C : Finset X → X) (x : X) (T : Finset X) :
    choiceRCF C x T = 0 ∨ choiceRCF C x T = 1 := by
  unfold choiceRCF; split_ifs <;> simp

/-- `q(x,S) = 2^{|Sᶜ|-1}` forces `p(x,T) = [|T \ S| even]` on `T ⊇ S`. -/
lemma ib_pat_pos (C : Finset X → X) (S : Finset X) (hSc : Sᶜ.Nonempty) (x : X) (hx : x ∈ S)
    (h : mobiusQ (choiceRCF C) x S = 2 ^ Sᶜ.card / 2) :
    ∀ T, S ⊆ T → choiceRCF C x T = if Even (T.card - S.card) then 1 else 0 := by
  rw [ib_qU _ S x hx] at h
  have hg := ib_par Sᶜ hSc 1 0
  have hle : ∀ U ∈ Sᶜ.powerset, (-1 : ℝ) ^ U.card * choiceRCF C x (S ∪ U) ≤
      if Even U.card then 1 else 0 := by
    intro U _
    rcases Nat.even_or_odd U.card with he | ho
    · rw [he.neg_one_pow, if_pos he]
      rcases ib_p01 C x (S ∪ U) with h' | h' <;> rw [h'] <;> norm_num
    · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)]
      rcases ib_p01 C x (S ∪ U) with h' | h' <;> rw [h'] <;> norm_num
  have heq := (sum_eq_sum_iff_of_le hle).1 (by rw [h, hg]; ring)
  intro T hST
  have hU : T \ S ∈ Sᶜ.powerset := by
    rw [mem_powerset]; intro t ht; rw [mem_sdiff] at ht; exact mem_compl.2 ht.2
  have e := heq (T \ S) hU
  rw [union_sdiff_of_subset hST, card_sdiff_of_subset hST] at e
  rcases Nat.even_or_odd (T.card - S.card) with he | ho
  · rw [he.neg_one_pow, if_pos he, one_mul] at e; rw [if_pos he, e]
  · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)] at e
    rw [if_neg (Nat.not_even_iff_odd.2 ho)]; linarith

/-- `q(x,S) = -2^{|Sᶜ|-1}` forces `p(x,T) = [|T \ S| odd]` on `T ⊇ S`. -/
lemma ib_pat_neg (C : Finset X → X) (S : Finset X) (hSc : Sᶜ.Nonempty) (x : X) (hx : x ∈ S)
    (h : mobiusQ (choiceRCF C) x S = -(2 ^ Sᶜ.card / 2)) :
    ∀ T, S ⊆ T → choiceRCF C x T = if Even (T.card - S.card) then 0 else 1 := by
  rw [ib_qU _ S x hx] at h
  have hg := ib_par Sᶜ hSc 0 1
  have hle : ∀ U ∈ Sᶜ.powerset, -((-1 : ℝ) ^ U.card * choiceRCF C x (S ∪ U)) ≤
      if Even U.card then 0 else 1 := by
    intro U _
    rcases Nat.even_or_odd U.card with he | ho
    · rw [he.neg_one_pow, if_pos he]
      rcases ib_p01 C x (S ∪ U) with h' | h' <;> rw [h'] <;> norm_num
    · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)]
      rcases ib_p01 C x (S ∪ U) with h' | h' <;> rw [h'] <;> norm_num
  have heq := (sum_eq_sum_iff_of_le hle).1 (by rw [sum_neg_distrib, h, hg]; ring)
  intro T hST
  have hU : T \ S ∈ Sᶜ.powerset := by
    rw [mem_powerset]; intro t ht; rw [mem_sdiff] at ht; exact mem_compl.2 ht.2
  have e := heq (T \ S) hU
  rw [union_sdiff_of_subset hST, card_sdiff_of_subset hST] at e
  rcases Nat.even_or_odd (T.card - S.card) with he | ho
  · rw [he.neg_one_pow, if_pos he, one_mul] at e; rw [if_pos he]; linarith
  · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)] at e
    rw [if_neg (Nat.not_even_iff_odd.2 ho)]; linarith

/-- Moving from `S` to `S ∪ {w}` flips the parity pattern. -/
lemma ib_shift (p : X → Finset X → ℝ) (S : Finset X) (x : X) (hx : x ∈ S) (w : X) (hw : w ∉ S)
    (hne : (insert w S)ᶜ.Nonempty) (α β : ℝ)
    (hpat : ∀ T, S ⊆ T → p x T = if Even (T.card - S.card) then α else β) :
    mobiusQ p x (insert w S) = (β - α) * 2 ^ (insert w S)ᶜ.card / 2 := by
  rw [ib_qU p (insert w S) x (mem_insert_of_mem hx)]
  have : ∀ U ∈ (insert w S)ᶜ.powerset, (-1 : ℝ) ^ U.card * p x (insert w S ∪ U) =
      if Even U.card then β else -α := by
    intro U hU
    have hU' : Disjoint (insert w S) U :=
      disjoint_left.2 fun t htS htU => mem_compl.1 (mem_powerset.1 hU htU) htS
    have hsub : S ⊆ insert w S ∪ U := (subset_insert _ _).trans subset_union_left
    rw [hpat _ hsub, card_union_eq_card_add_card.2 hU', card_insert_of_notMem hw,
      show S.card + 1 + U.card - S.card = U.card + 1 by omega]
    rcases Nat.even_or_odd U.card with he | ho
    · rw [he.neg_one_pow, if_pos he, if_neg (Nat.not_even_iff_odd.2 he.add_one)]; ring
    · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho), if_pos ho.add_one]; ring
  rw [sum_congr rfl this, ib_par _ hne]; ring

lemma ib_zero (C : Finset X → X) (S S' : Finset X) (hSS : S ⊆ S') (y : X)
    (hC : ∀ T, S ⊆ T → C T ≠ y) : mobiusQ (choiceRCF C) y S' = 0 := by
  unfold mobiusQ choiceRCF
  refine sum_eq_zero fun T hT => ?_
  have : S ⊆ T := (hSS.trans (subset_insert _ _)).trans (mem_filter.1 hT).2
  rw [if_neg (hC T this), mul_zero]

/-- The 3-prefix `(a, b, c)`. -/
def ib_mk3 (a b c : X) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) : Fin 3 ↪ X :=
  ⟨![a, b, c], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

omit [Fintype X] [DecidableEq X] in
lemma ib_mk3_apply (a b c : X) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (i : Fin 3) :
    ib_mk3 a b c h i = ![a, b, c] i := rfl

omit [Fintype X] [DecidableEq X] in
lemma ib_mk3_eq (a b c : X) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (ρ : Fin 3 ↪ X) :
    ρ = ib_mk3 a b c h ↔ ρ 0 = a ∧ ρ 1 = b ∧ ρ 2 = c := by
  constructor
  · rintro rfl; simp [ib_mk3_apply]
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> simp [ib_mk3_apply, h0, h1, h2]

omit [Fintype X] [DecidableEq X] in
lemma ib_cond1 (S' : Finset X) (a z : X) (hc : ∀ t, t ∉ S' ↔ t = a) (ρ : Fin 3 ↪ X) :
    ib_cond ρ S' z ↔ ρ 0 = a ∧ ρ 1 = z := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    obtain ⟨j, hj, hja⟩ := h2 a ((hc a).2 rfl)
    fin_cases i
    · exact absurd hj (Fin.not_lt_zero _)
    · fin_cases j
      · exact ⟨hja, hi⟩
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    · have h0 := (hc _).1 (h1 0 (by decide))
      have h1' := (hc _).1 (h1 1 (by decide))
      exact absurd (ρ.injective (h0.trans h1'.symm)) (by decide)
  · rintro ⟨h0, h1⟩
    refine ⟨1, h1, fun j hj => ?_, fun t ht => ⟨0, by decide, ?_⟩⟩
    · have : j = 0 := by fin_cases j <;> simp_all
      rw [this, hc]; exact h0
    · rw [h0, (hc t).1 ht]

omit [Fintype X] [DecidableEq X] in
lemma ib_cond2 (S' : Finset X) (a b z : X) (hab : a ≠ b) (hc : ∀ t, t ∉ S' ↔ t = a ∨ t = b)
    (ρ : Fin 3 ↪ X) :
    ib_cond ρ S' z ↔ ρ 2 = z ∧ ((ρ 0 = a ∧ ρ 1 = b) ∨ (ρ 0 = b ∧ ρ 1 = a)) := by
  have h01 : ρ 0 ≠ ρ 1 := fun e => absurd (ρ.injective e) (by decide)
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    obtain ⟨j, hj, hja⟩ := h2 a ((hc a).2 (Or.inl rfl))
    obtain ⟨j', hj', hjb⟩ := h2 b ((hc b).2 (Or.inr rfl))
    fin_cases i
    · exact absurd hj (Fin.not_lt_zero _)
    · have e1 : j = 0 := by fin_cases j <;> simp_all
      have e2 : j' = 0 := by fin_cases j' <;> simp_all
      subst e1 e2; exact absurd (hja.symm.trans hjb) hab
    · refine ⟨hi, ?_⟩
      rcases (hc _).1 (h1 0 (by decide)) with h0 | h0 <;>
        rcases (hc _).1 (h1 1 (by decide)) with h1' | h1'
      · exact absurd (h0.trans h1'.symm) h01
      · exact Or.inl ⟨h0, h1'⟩
      · exact Or.inr ⟨h0, h1'⟩
      · exact absurd (h0.trans h1'.symm) h01
  · rintro ⟨h2, h⟩
    have hj : ∀ j : Fin 3, j < 2 → j = 0 ∨ j = 1 := by decide
    refine ⟨2, h2, fun j hj' hjS => ?_, fun t ht => ?_⟩
    · have := (hc (ρ j)).2
      rcases hj j hj' with rfl | rfl <;> rcases h with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> simp_all
    · rcases (hc t).1 ht with rfl | rfl <;> rcases h with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · exact ⟨0, by decide, e0⟩
      · exact ⟨1, by decide, e1⟩
      · exact ⟨1, by decide, e1⟩
      · exact ⟨0, by decide, e0⟩

end

/-- The bad case `k = 3`, `|S| = 2` is impossible: a row of the block with `λ ≠ 0` contradicts
`q(x₁,S) = 4`, `q(x₂,S) = -4`. -/
lemma ib_hard {X : Type*} [Fintype X] [DecidableEq X] (C : Finset X → X)
    (lam : (Fin 3 ↪ X) → ℤ) (hlam : ∀ π, lam π = -1 ∨ lam π = 0 ∨ lam π = 1)
    (hrep : Represents 3 (fun π => (lam π : ℝ)) (choiceRCF C))
    (S : Finset X) (hS : S.card + 3 = Fintype.card X) (x1 x2 : X) (hx12 : x1 ≠ x2)
    (hSeq : S = {x1, x2})
    (h1 : mobiusQ (choiceRCF C) x1 S = 4) (h2 : mobiusQ (choiceRCF C) x2 S = -4)
    (π0 : Fin 3 ↪ X) (hπ0 : ∀ i, π0 i ∉ S) (hne : lam π0 ≠ 0) : False := by
  have hx1S : x1 ∈ S := by rw [hSeq]; simp
  have hx2S : x2 ∈ S := by rw [hSeq]; simp
  have hSmem : ∀ t, t ∈ S ↔ t = x1 ∨ t = x2 := fun t => by rw [hSeq]; simp
  have hS2 : S.card = 2 := by rw [hSeq, card_pair hx12]
  have hScard : Sᶜ.card = 3 := by rw [card_compl]; omega
  have hSc : Sᶜ.Nonempty := card_pos.1 (by omega)
  -- the row `π0 = (a, b, w)`; `Sᶜ = {a, b, w}`
  set a := π0 0 with ha_def
  set b := π0 1 with hb_def
  set w := π0 2 with hw_def
  have hab : a ≠ b := fun e => absurd (π0.injective e) (by decide)
  have haw : a ≠ w := fun e => absurd (π0.injective e) (by decide)
  have hbw : b ≠ w := fun e => absurd (π0.injective e) (by decide)
  have haS : a ∉ S := hπ0 0
  have hbS : b ∉ S := hπ0 1
  have hwS : w ∉ S := hπ0 2
  have hcomp : ∀ t, t ∉ S ↔ t = a ∨ t = b ∨ t = w := by
    intro t
    have himg : univ.image π0 = Sᶜ := eq_of_subset_of_card_le
      (fun t ht => by obtain ⟨j, _, rfl⟩ := mem_image.1 ht; exact mem_compl.2 (hπ0 j))
      (by rw [hScard, card_image_of_injective _ π0.injective, card_univ, Fintype.card_fin])
    constructor
    · intro ht
      obtain ⟨j, _, rfl⟩ := mem_image.1 (himg ▸ mem_compl.2 ht : t ∈ univ.image π0)
      fin_cases j <;> simp [a, b, w]
    · rintro (rfl | rfl | rfl) <;> assumption
  have hax1 : a ≠ x1 := fun e => haS (e ▸ hx1S)
  have hax2 : a ≠ x2 := fun e => haS (e ▸ hx2S)
  have hbx1 : b ≠ x1 := fun e => hbS (e ▸ hx1S)
  have hbx2 : b ≠ x2 := fun e => hbS (e ▸ hx2S)
  have hwx1 : w ≠ x1 := fun e => hwS (e ▸ hx1S)
  have hwx2 : w ≠ x2 := fun e => hwS (e ▸ hx2S)
  -- parity patterns of `p(x1, ·)` and `p(x2, ·)` above `S`
  have hpos := ib_pat_pos C S hSc x1 hx1S (by rw [h1, hScard]; norm_num)
  have hneg := ib_pat_neg C S hSc x2 hx2S (by rw [h2, hScard]; norm_num)
  have hCT : ∀ T, S ⊆ T → C T = x1 ∨ C T = x2 := by
    intro T hT
    have e1 := hpos T hT; have e2 := hneg T hT
    unfold choiceRCF at e1 e2
    by_cases he : Even (T.card - S.card)
    · rw [if_pos he] at e1; left; by_contra hc; rw [if_neg hc] at e1; norm_num at e1
    · rw [if_neg he] at e2; right; by_contra hc; rw [if_neg hc] at e2; norm_num at e2
  have hCne : ∀ y ∉ S, ∀ T, S ⊆ T → C T ≠ y := by
    intro y hy T hT e
    rcases hCT T hT with h | h <;> rw [h] at e <;> subst e <;> contradiction
  -- `S' = S ∪ {w}` has complement `{a, b}`
  have hS'c : ∀ t, t ∉ insert w S ↔ t = a ∨ t = b := by
    intro t; rw [mem_insert, not_or, hcomp t]
    constructor
    · rintro ⟨hw', h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hw'
    · rintro (rfl | rfl)
      · exact ⟨haw, Or.inl rfl⟩
      · exact ⟨hbw, Or.inr (Or.inl rfl)⟩
  have hS'cset : (insert w S)ᶜ = {a, b} := by ext t; rw [mem_compl, hS'c]; simp
  have hS'card : (insert w S)ᶜ.card = 2 := by rw [hS'cset, card_pair hab]
  have hS'ne : (insert w S)ᶜ.Nonempty := by rw [hS'cset]; simp
  have hq1' : mobiusQ (choiceRCF C) x1 (insert w S) = -2 := by
    rw [ib_shift _ S x1 hx1S w hwS hS'ne 1 0 hpos, hS'card]; norm_num
  have hq2' : mobiusQ (choiceRCF C) x2 (insert w S) = 2 := by
    rw [ib_shift _ S x2 hx2S w hwS hS'ne 0 1 hneg, hS'card]; norm_num
  have hq3 : mobiusQ (choiceRCF C) b (univ.erase a) = 0 :=
    ib_zero C S _ (fun t ht => mem_erase.2 ⟨fun e => haS (by rw [← e]; exact ht), mem_univ _⟩) b
      (hCne b hbS)
  have hcardS' : (insert w S).card = 3 := by rw [card_insert_of_notMem hwS, hS2]
  have hcardE : (univ.erase a).card = Fintype.card X - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  have G1 := ib_G _ _ hrep (insert w S) (by omega) x1 (mem_insert_of_mem hx1S)
  have G2 := ib_G _ _ hrep (insert w S) (by omega) x2 (mem_insert_of_mem hx2S)
  have G3 := ib_G _ _ hrep (univ.erase a) (by omega) b (mem_erase.2 ⟨hab.symm, mem_univ _⟩)
  -- the prefix sets in `G1`, `G2`, `G3`
  have hne2 : ∀ z (haz : a ≠ z) (hbz : b ≠ z),
      ib_mk3 a b z ⟨hab, haz, hbz⟩ ≠ ib_mk3 b a z ⟨hab.symm, hbz, haz⟩ := by
    intro z haz hbz e
    have := congrArg (fun ρ : Fin 3 ↪ X => ρ 0) e
    simp [ib_mk3_apply] at this; exact hab this
  have set1 : ∀ z (haz : a ≠ z) (hbz : b ≠ z),
      (univ : Finset (Fin 3 ↪ X)).filter (fun ρ => ib_cond ρ (insert w S) z) =
        {ib_mk3 a b z ⟨hab, haz, hbz⟩, ib_mk3 b a z ⟨hab.symm, hbz, haz⟩} := by
    intro z haz hbz
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ib_mk3_eq,
      ib_cond2 _ a b z hab hS'c ρ]
    tauto
  have hE : ∀ t, t ∉ univ.erase a ↔ t = a := fun t => by simp
  have set3 : (univ : Finset (Fin 3 ↪ X)).filter (fun ρ => ib_cond ρ (univ.erase a) b) =
      {ib_mk3 a b w ⟨hab, haw, hbw⟩, ib_mk3 a b x1 ⟨hab, hax1, hbx1⟩,
        ib_mk3 a b x2 ⟨hab, hax2, hbx2⟩} := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ib_mk3_eq,
      ib_cond1 _ a b hE ρ]
    constructor
    · rintro ⟨h0, h1⟩
      have n0 : ρ 2 ≠ a := fun e => absurd (ρ.injective (e.trans h0.symm)) (by decide)
      have n1 : ρ 2 ≠ b := fun e => absurd (ρ.injective (e.trans h1.symm)) (by decide)
      by_cases hm : ρ 2 ∈ S
      · rcases (hSmem _).1 hm with h | h
        · exact Or.inr (Or.inl ⟨h0, h1, h⟩)
        · exact Or.inr (Or.inr ⟨h0, h1, h⟩)
      · rcases (hcomp _).1 hm with h | h | h
        · exact absurd h n0
        · exact absurd h n1
        · exact Or.inl ⟨h0, h1, h⟩
    · rintro (⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩) <;> exact ⟨h0, h1⟩
  have hne3 : ∀ c c' (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (h' : a ≠ b ∧ a ≠ c' ∧ b ≠ c'), c ≠ c' →
      ib_mk3 a b c h ≠ ib_mk3 a b c' h' := by
    intro c c' h h' hcc e
    have := congrArg (fun ρ : Fin 3 ↪ X => ρ 2) e
    simp [ib_mk3_apply] at this; exact hcc this
  rw [hq1', set1 x1 hax1 hbx1, sum_pair (hne2 x1 hax1 hbx1)] at G1
  rw [hq2', set1 x2 hax2 hbx2, sum_pair (hne2 x2 hax2 hbx2)] at G2
  rw [hq3, set3, sum_insert (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne3 _ _ _ _ hwx1, hne3 _ _ _ _ hwx2⟩),
    sum_pair (hne3 _ _ _ _ hx12)] at G3
  have E1 : lam (ib_mk3 a b x1 ⟨hab, hax1, hbx1⟩) + lam (ib_mk3 b a x1 ⟨hab.symm, hbx1, hax1⟩)
      = -2 := by exact_mod_cast G1.symm
  have E2 : lam (ib_mk3 a b x2 ⟨hab, hax2, hbx2⟩) + lam (ib_mk3 b a x2 ⟨hab.symm, hbx2, hax2⟩)
      = 2 := by exact_mod_cast G2.symm
  have E3 : lam (ib_mk3 a b w ⟨hab, haw, hbw⟩) + (lam (ib_mk3 a b x1 ⟨hab, hax1, hbx1⟩) +
      lam (ib_mk3 a b x2 ⟨hab, hax2, hbx2⟩)) = 0 := by exact_mod_cast G3.symm
  have hπe : π0 = ib_mk3 a b w ⟨hab, haw, hbw⟩ := (ib_mk3_eq _ _ _ _ π0).2 ⟨rfl, rfl, rfl⟩
  rw [hπe] at hne
  have := hlam (ib_mk3 a b x1 ⟨hab, hax1, hbx1⟩)
  have := hlam (ib_mk3 b a x1 ⟨hab.symm, hbx1, hax1⟩)
  have := hlam (ib_mk3 a b x2 ⟨hab, hax2, hbx2⟩)
  have := hlam (ib_mk3 b a x2 ⟨hab.symm, hbx2, hax2⟩)
  omega

theorem ib_block_real {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X → X) (hC : IsChoiceFunction C) (k : ℕ) (hk : 1 ≤ k) (hkn : k < Fintype.card X)
    (lam : (Fin k ↪ X) → ℤ) (hlam : ∀ π, lam π = -1 ∨ lam π = 0 ∨ lam π = 1)
    (hrep : Represents k (fun π => (lam π : ℝ)) (choiceRCF C))
    (S : Finset X) (hS : S.card + k = Fintype.card X) :
    ∃ B : (Fin k ↪ X) → X → ℝ, (∀ π x, -1 ≤ B π x ∧ B π x ≤ 1) ∧
      (∀ π : Fin k ↪ X, (∀ i, π i ∉ S) → ∑ x ∈ S, B π x = lam π) ∧
      (∀ x ∈ S, ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), B π x =
        mobiusQ (choiceRCF C) x S) := by
  have hrcf := ib_rcf C hC
  set R := (univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S) with hR
  have hmemR : ∀ π, π ∈ R ↔ ∀ i, π i ∉ S := fun π => by simp [hR]
  have hRc : R.card = k.factorial := ib_card S hS
  have hSne : S.Nonempty := card_pos.1 (by omega)
  choose qZ hqZ using fun x => ib_int C x S
  have hF1 : ∑ x ∈ S, qZ x = ∑ π ∈ R, lam π := by
    have := step_2 (choiceRCF C) hrcf k hk hkn _ hrep S hS
    simp only [hqZ] at this; exact_mod_cast this
  have hF2 : ∑ a, |qZ a| ≤ 2 ^ k := by
    have := lemma_3 (choiceRCF C) hrcf S hSne
    rw [show Fintype.card X - S.card = k by omega] at this
    simp only [hqZ] at this; exact_mod_cast this
  have hF3 : ∀ y ∉ S, qZ y = ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter
      (fun π => (∀ i, π i ∉ S) ∧ π ⟨k - 1, by omega⟩ = y), lam π := by
    intro y hy
    have := ib_F3 hk (choiceRCF C) _ hrep S hS y hy
    rw [hqZ] at this; exact_mod_cast this
  have hsig : ∑ π ∈ R, lam π = ∑ y ∈ Sᶜ, qZ y := by
    rw [sum_congr rfl fun y hy => hF3 y (mem_compl.1 hy)]
    simp_rw [← filter_filter]
    exact (sum_fiberwise_of_maps_to (t := Sᶜ) (g := fun π : Fin k ↪ X => π ⟨k - 1, by omega⟩)
      (fun π hπ => mem_compl.2 ((hmemR π).1 hπ _)) _).symm
  have hlamb : ∀ π, |lam π| ≤ 1 := fun π => by
    rcases hlam π with h | h | h <;> rw [h] <;> norm_num
  have hAr : ∑ π ∈ R, |lam π| ≤ k.factorial := by
    have := sum_le_sum fun π (_ : π ∈ R) => hlamb π
    simp only [sum_const, nsmul_eq_mul, mul_one, hRc] at this; exact this
  have hCs : ∑ x ∈ S, |qZ x| + ∑ y ∈ Sᶜ, |qZ y| ≤ 2 ^ k := by rw [sum_add_sum_compl]; exact hF2
  have hs0 : 0 ≤ ∑ y ∈ Sᶜ, |qZ y| := sum_nonneg fun _ _ => abs_nonneg _
  have habs : ∀ z : ℤ, |z| = z - 2 * min z 0 := fun z => by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h, min_eq_right h]; ring
    · rw [abs_of_nonpos h, min_eq_left h]; ring
  have heven : ∑ π ∈ R, |lam π| + ∑ x ∈ S, |qZ x| =
      2 * (∑ π ∈ R, lam π - ∑ π ∈ R, min (lam π) 0 - ∑ x ∈ S, min (qZ x) 0) := by
    simp_rw [habs, sum_sub_distrib, ← mul_sum]; rw [hF1]; ring
  -- Theorem 3 applies under the bound `Σ|r| + Σ|c| ≤ 2m`
  have htrans : ∑ π ∈ R, |lam π| + ∑ x ∈ S, |qZ x| ≤ 2 * k.factorial →
      ∃ B : (Fin k ↪ X) → X → ℝ, (∀ π x, -1 ≤ B π x ∧ B π x ≤ 1) ∧
        (∀ π : Fin k ↪ X, (∀ i, π i ∉ S) → ∑ x ∈ S, B π x = lam π) ∧
        (∀ x ∈ S, ∑ π ∈ R, B π x = mobiusQ (choiceRCF C) x S) := by
    intro hb
    obtain ⟨B, h1, h2, h3⟩ := ib_transport R S hSne (fun π => (lam π : ℝ))
      (fun x => mobiusQ (choiceRCF C) x S)
      (fun π _ => abs_le.1 (by exact_mod_cast hlamb π))
      (by simp only [hqZ]; exact_mod_cast hF1.symm)
      (by simp only [hqZ, hRc]; exact_mod_cast hb)
    exact ⟨B, h1, fun π hπ => h2 π ((hmemR π).2 hπ), h3⟩
  rcases (show k ≤ 2 ∨ k = 3 ∨ 4 ≤ k by omega) with hk2 | hk3 | hk4
  · apply htrans
    have := ib_small hk hk2 lam qZ S hS hF3
    have hf : (2 : ℤ) ^ k ≤ 2 * k.factorial := by interval_cases k <;> decide
    linarith
  · subst hk3
    have hf : (Nat.factorial 3 : ℤ) = 6 := by decide
    rw [hf] at hAr htrans
    norm_num at hCs
    by_cases hb : ∑ π ∈ R, |lam π| + ∑ x ∈ S, |qZ x| ≤ 2 * 6
    · exact htrans hb
    -- bad case: `s = 0`, `Σ|r| = 6`, `Σ_S |c| = 8`
    push Not at hb
    obtain ⟨t, ht⟩ : ∃ t, ∑ π ∈ R, |lam π| + ∑ x ∈ S, |qZ x| = 2 * t := ⟨_, heven⟩
    obtain ⟨hAr6, hCs8, hs00⟩ : ∑ π ∈ R, |lam π| = 6 ∧ ∑ x ∈ S, |qZ x| = 8 ∧
        ∑ y ∈ Sᶜ, |qZ y| = 0 := by omega
    have hq0 : ∀ y ∉ S, qZ y = 0 := fun y hy => abs_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 hs00 y (mem_compl.2 hy))
    have hsig0 : ∑ π ∈ R, lam π = 0 := by
      rw [hsig]; exact sum_eq_zero fun y hy => hq0 y (mem_compl.1 hy)
    have hcol0 : ∑ x ∈ S, qZ x = 0 := hF1.trans hsig0
    have hq4 : ∀ x, |qZ x| ≤ 4 := by
      intro x
      by_cases hx : x ∈ S
      · have e1 := add_sum_erase S qZ hx
        have e2 := add_sum_erase S (fun x => |qZ x|) hx
        have e3 := abs_sum_le_sum_abs qZ (S.erase x)
        have e4 : |qZ x| = |∑ y ∈ S.erase x, qZ y| := by
          rw [show qZ x = -∑ y ∈ S.erase x, qZ y by linarith, abs_neg]
        linarith
      · rw [hq0 x hx]; norm_num
    rcases (show S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card by omega) with hS1 | hS2 | hS3
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hS1
      rw [sum_singleton] at hCs8; have := hq4 x; omega
    · exfalso
      obtain ⟨x1, x2, hx12, hSeq⟩ := card_eq_two.1 hS2
      obtain ⟨π0, hπ0R, hπ0⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ π ∈ R, |lam π| ≠ 0)
      have hne : lam π0 ≠ 0 := abs_ne_zero.1 hπ0
      have hc0 := hcol0; have hc8 := hCs8
      rw [hSeq, sum_pair hx12] at hc0 hc8
      have hcases : (qZ x1 = 4 ∧ qZ x2 = -4) ∨ (qZ x1 = -4 ∧ qZ x2 = 4) := by
        rcases abs_cases (qZ x1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          rcases abs_cases (qZ x2) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ib_hard C lam hlam hrep S hS x1 x2 hx12 hSeq (by rw [hqZ, ha]; norm_num)
          (by rw [hqZ, hb]; norm_num) π0 ((hmemR π0).1 hπ0R) hne
      · exact ib_hard C lam hlam hrep S hS x2 x1 hx12.symm (hSeq.trans (pair_comm _ _))
          (by rw [hqZ, hb]; norm_num) (by rw [hqZ, ha]; norm_num) π0 ((hmemR π0).1 hπ0R) hne
    · -- `|S| ≥ 3`: the rank-two block `r_π/|S| + c_x/6`
      have hSr : (3 : ℝ) ≤ S.card := by exact_mod_cast hS3
      have hcolR : ∑ x ∈ S, (qZ x : ℝ) = 0 := by exact_mod_cast hcol0
      have hrowR : ∑ π ∈ R, (lam π : ℝ) = 0 := by exact_mod_cast hsig0
      refine ⟨fun π x => (lam π : ℝ) / S.card + mobiusQ (choiceRCF C) x S / 6,
        fun π x => ?_, fun π _ => ?_, fun x _ => ?_⟩
      · have h1 : |(lam π : ℝ)| ≤ 1 := by exact_mod_cast hlamb π
        have h2 : |mobiusQ (choiceRCF C) x S| ≤ 4 := by rw [hqZ]; exact_mod_cast hq4 x
        have h1' : |(lam π : ℝ) / S.card| ≤ 1 / 3 := by
          rw [abs_div, Nat.abs_cast, div_le_iff₀ (by linarith)]
          nlinarith [abs_nonneg (lam π : ℝ)]
        have h3' := abs_le.1 h1'; have h4' := abs_le.1 h2
        constructor <;> linarith
      · rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
        simp only [hqZ]
        rw [hcolR]; field_simp; ring
      · rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, hrowR, hRc]
        norm_num; ring
  · apply htrans
    have hf : (2 : ℤ) ^ k ≤ k.factorial := by exact_mod_cast ib_pow_le k hk4
    linarith


open Finset ProConChoice.Rational



section
variable {X : Type*} [Fintype X] [DecidableEq X]

lemma is_q_int (C : Finset X → X) (x : X) (S : Finset X) :
    ∃ z : ℤ, mobiusQ (choiceRCF C) x S = z := by
  refine ⟨∑ T ∈ (univ : Finset X).powerset.filter (fun T => insert x S ⊆ T),
    (-1 : ℤ) ^ (T.card - (insert x S).card) * (if C T = x then 1 else 0), ?_⟩
  simp only [mobiusQ, choiceRCF]
  push_cast
  rfl

/-- An integral `{-1,0,1}` solution of the block, from a real one, by total unimodularity. -/
lemma is_block_int (C : Finset X → X) (hC : IsChoiceFunction C) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k < Fintype.card X)
    (lam : (Fin k ↪ X) → ℤ) (hlam : ∀ π, lam π = -1 ∨ lam π = 0 ∨ lam π = 1)
    (hrep : Represents k (fun π => (lam π : ℝ)) (choiceRCF C))
    (S : Finset X) (hS : S.card + k = Fintype.card X) :
    ∃ A : (Fin k ↪ X) → X → ℤ, (∀ π x, A π x = -1 ∨ A π x = 0 ∨ A π x = 1) ∧
      (∀ π : Fin k ↪ X, (∀ i, π i ∉ S) → ∑ x ∈ S, (A π x : ℝ) = lam π) ∧
      (∀ x ∈ S, ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), (A π x : ℝ) =
        mobiusQ (choiceRCF C) x S) := by
  obtain ⟨B, hB1, hBr, hBc⟩ := ib_block_real C hC k hk hkn lam hlam hrep S hS
  let M : Matrix ({π : Fin k ↪ X // ∀ i, π i ∉ S} ⊕ {x : X // x ∈ S})
      ({π : Fin k ↪ X // ∀ i, π i ∉ S} × {x : X // x ∈ S}) ℝ :=
    Matrix.of (fun r c => Sum.elim (fun i => if c.1 = i then (1 : ℝ) else 0)
      (fun j => if c.2 = j then (1 : ℝ) else 0) r)
  have hM : M.IsTotallyUnimodular := rs_cs_matrix_tu
  let b : {π : Fin k ↪ X // ∀ i, π i ∉ S} ⊕ {x : X // x ∈ S} → ℝ :=
    Sum.elim (fun i => (lam i.1 : ℝ)) (fun j => mobiusQ (choiceRCF C) j.1 S)
  have hb : ∀ r, ∃ z : ℤ, b r = z := by
    rintro (i | j)
    · exact ⟨lam i.1, rfl⟩
    · exact is_q_int C j.1 S
  have hmv : ∀ v : {π : Fin k ↪ X // ∀ i, π i ∉ S} × {x : X // x ∈ S} → ℝ,
      (∀ i, M.mulVec v (Sum.inl i) = ∑ j, v (i, j)) ∧
      (∀ j, M.mulVec v (Sum.inr j) = ∑ i, v (i, j)) := by
    intro v
    constructor
    · intro i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, ite_mul, one_mul,
        zero_mul]
      rw [Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun y _ => by simp
    · intro j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, ite_mul, one_mul,
        zero_mul]
      rw [Fintype.sum_prod_type]
      simp
  let Q : Set ({π : Fin k ↪ X // ∀ i, π i ∉ S} × {x : X // x ∈ S} → ℝ) :=
    {v | M.mulVec v = b ∧ ∀ c, -1 ≤ v c ∧ v c ≤ 1}
  have hQne : Q.Nonempty := by
    refine ⟨fun c => B c.1.1 c.2.1, ?_, fun c => hB1 _ _⟩
    funext r
    rcases r with i | j
    · rw [(hmv _).1 i]
      show ∑ j : {x : X // x ∈ S}, B i.1 j.1 = (lam i.1 : ℝ)
      rw [← hBr i.1 i.2]
      exact (Finset.sum_subtype S (fun x => Iff.rfl) (fun x => B i.1 x)).symm
    · rw [(hmv _).2 j]
      show ∑ i : {π : Fin k ↪ X // ∀ i, π i ∉ S}, B i.1 j.1 = mobiusQ (choiceRCF C) j.1 S
      rw [← hBc j.1 j.2]
      exact (Finset.sum_subtype _ (fun π => by simp) (fun π => B π j.1)).symm
  have hQc : IsCompact Q := by
    have hbox : IsCompact (Set.pi Set.univ
        (fun _ : {π : Fin k ↪ X // ∀ i, π i ∉ S} × {x : X // x ∈ S} => Set.Icc (-1 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    refine hbox.of_isClosed_subset ?_ ?_
    · show IsClosed ({v | M.mulVec v = b} ∩ {v | ∀ c, -1 ≤ v c ∧ v c ≤ 1})
      refine IsClosed.inter (isClosed_eq ?_ continuous_const) ?_
      · exact Continuous.matrix_mulVec continuous_const continuous_id
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun c =>
          (isClosed_le continuous_const (continuous_apply c)).inter
            (isClosed_le (continuous_apply c) continuous_const)
    · intro v hv c _
      exact ⟨(hv.2 c).1, (hv.2 c).2⟩
  obtain ⟨v, hv⟩ := hQc.extremePoints_nonempty hQne
  have hvQ : v ∈ Q := extremePoints_subset hv
  have hint := lemma_4 M hM b hb v hv
  choose z hz using hint
  have hz1 : ∀ c, z c = -1 ∨ z c = 0 ∨ z c = 1 := by
    intro c
    have h1 := (hvQ.2 c).1
    have h2 := (hvQ.2 c).2
    rw [hz c] at h1 h2
    have : (-1 : ℤ) ≤ z c := by exact_mod_cast h1
    have : z c ≤ 1 := by exact_mod_cast h2
    omega
  refine ⟨fun π x => if h : (∀ i, π i ∉ S) ∧ x ∈ S then z (⟨π, h.1⟩, ⟨x, h.2⟩) else 0,
    ?_, ?_, ?_⟩
  · intro π x
    dsimp only
    split_ifs
    · exact hz1 _
    · simp
  · intro π hπ
    have h := congrFun hvQ.1 (Sum.inl ⟨π, hπ⟩)
    rw [(hmv v).1] at h
    simp only [b, Sum.elim_inl] at h
    rw [Finset.sum_subtype S (fun x => Iff.rfl), ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [dif_pos ⟨hπ, j.2⟩, hz]
  · intro x hx
    have h := congrFun hvQ.1 (Sum.inr ⟨x, hx⟩)
    rw [(hmv v).2] at h
    simp only [b, Sum.elim_inr] at h
    rw [Finset.sum_subtype (p := fun π : Fin k ↪ X => ∀ i, π i ∉ S) _ (fun π => by simp), ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [dif_pos ⟨i.2, hx⟩, hz]

/-- Append `x` to a prefix `π` that does not contain it. -/
def isSnoc {k : ℕ} (π : Fin k ↪ X) (x : X) (hx : ∀ i, π i ≠ x) : Fin (k + 1) ↪ X :=
  ⟨Fin.lastCases x (fun i => π i), by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab; exact absurd hab.symm (hx j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab; exact absurd hab (hx i)
      | cast j => simp only [Fin.lastCases_castSucc] at hab; rw [π.injective hab]⟩

omit [Fintype X] [DecidableEq X] in
@[simp] lemma isSnoc_last {k : ℕ} (π : Fin k ↪ X) (x : X) (hx : ∀ i, π i ≠ x) :
    isSnoc π x hx (Fin.last k) = x := by
  show Fin.lastCases (motive := fun _ => X) x (fun i => π i) (Fin.last k) = x
  simp

omit [Fintype X] [DecidableEq X] in
@[simp] lemma isSnoc_castSucc {k : ℕ} (π : Fin k ↪ X) (x : X) (hx : ∀ i, π i ≠ x) (i : Fin k) :
    isSnoc π x hx (Fin.castSucc i) = π i := by
  show Fin.lastCases (motive := fun _ => X) x (fun i => π i) (Fin.castSucc i) = π i
  simp

omit [Fintype X] [DecidableEq X] in
lemma isSnoc_restr {k : ℕ} (π : Fin k ↪ X) (x : X) (hx : ∀ i, π i ≠ x) :
    Fin.castSuccEmb.trans (isSnoc π x hx) = π := by
  ext i; simp

/-- The complement of the range of a prefix. -/
def isComp {k : ℕ} (π : Fin k ↪ X) : Finset X := univ.filter (fun x => ∀ i, π i ≠ x)

lemma isComp_card {k : ℕ} (π : Fin k ↪ X) : (isComp π).card + k = Fintype.card X := by
  have h : isComp π = (univ.image π)ᶜ := by
    ext x; simp [isComp]
  rw [h, card_compl, card_image_of_injective _ π.injective, card_univ, Fintype.card_fin]
  have : k ≤ Fintype.card X := by
    simpa using Fintype.card_le_of_injective π π.injective
  omega

omit [Fintype X] in
lemma isComp_av {k : ℕ} [Fintype X] (π : Fin k ↪ X) (i : Fin k) : π i ∉ isComp π := by
  simp [isComp]

lemma isComp_eq {k : ℕ} (π : Fin k ↪ X) (S : Finset X) (hS : S.card + k = Fintype.card X)
    (hπ : ∀ i, π i ∉ S) : isComp π = S := by
  ext x
  simp only [isComp, mem_filter, mem_univ, true_and]
  constructor
  · intro hx
    by_contra hxS
    have hsub : insert x (univ.image π) ⊆ Sᶜ := by
      intro y hy
      rw [mem_insert, mem_image] at hy
      rw [mem_compl]
      rcases hy with rfl | ⟨i, _, rfl⟩
      · exact hxS
      · exact hπ i
    have hx' : x ∉ univ.image π := by
      rw [mem_image]; rintro ⟨i, _, hi⟩; exact hx i hi
    have := card_le_card hsub
    rw [card_insert_of_notMem hx', card_image_of_injective _ π.injective, card_univ,
      Fintype.card_fin, card_compl] at this
    omega
  · intro hx i hi
    exact hπ i (hi ▸ hx)

/-- If `|T| + k > n`, a `k`-prefix meets `T`. -/
lemma is_meets {k : ℕ} (π : Fin k ↪ X) (T : Finset X) (hT : Fintype.card X < T.card + k) :
    ¬ ∀ i, π i ∉ T := by
  intro h
  have hsub : univ.image π ⊆ Tᶜ := by
    intro y hy
    rw [mem_image] at hy
    obtain ⟨i, _, rfl⟩ := hy
    exact mem_compl.2 (h i)
  have := card_le_card hsub
  rw [card_image_of_injective _ π.injective, card_univ, Fintype.card_fin, card_compl] at this
  have := card_le_univ T
  omega

omit [Fintype X] [DecidableEq X] in
lemma is_top_split {k : ℕ} (π' : Fin (k + 1) ↪ X) (S : Finset X) (x : X) (hx : x ∈ S) :
    TopAlong π' S x ↔ TopAlong (Fin.castSuccEmb.trans π') S x ∨
      ((∀ i : Fin k, π' (Fin.castSucc i) ∉ S) ∧ π' (Fin.last k) = x) := by
  constructor
  · rintro ⟨i, hi, hxS, hbefore⟩
    by_cases hl : i = Fin.last k
    · right
      subst hl
      exact ⟨fun j => hbefore _ (Fin.castSucc_lt_last j), hi⟩
    · left
      obtain ⟨i'', rfl⟩ := Fin.exists_castSucc_eq.2 hl
      refine ⟨i'', by simpa using hi, hxS, fun j hj => ?_⟩
      have := hbefore (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.2 hj)
      simpa using this
  · rintro (⟨i'', hi, hxS, hbefore⟩ | ⟨hav, hl⟩)
    · refine ⟨Fin.castSucc i'', by simpa using hi, hxS, fun j hj => ?_⟩
      have hjk : (j : ℕ) < k := by
        have h1 := Fin.lt_def.1 hj
        have h2 := i''.isLt
        simp only [Fin.val_castSucc] at h1
        omega
      have hj' : j = Fin.castSucc ⟨j, hjk⟩ := Fin.ext rfl
      have := hbefore ⟨j, hjk⟩ (by
        rw [Fin.lt_def]; have h1 := Fin.lt_def.1 hj; simp only [Fin.val_castSucc] at h1; exact h1)
      rw [hj']
      simpa using this
    · refine ⟨Fin.last k, hl, hx, fun j hj => ?_⟩
      have hjk : (j : ℕ) < k := by
        have h1 := Fin.lt_def.1 hj
        simp only [Fin.val_last] at h1
        exact h1
      have hj' : j = Fin.castSucc ⟨j, hjk⟩ := Fin.ext rfl
      rw [hj']
      exact hav _

lemma is_refine {k : ℕ} (lam : (Fin k ↪ X) → ℝ) (lam' : (Fin (k + 1) ↪ X) → ℝ)
    (href : Refines k lam lam') (P : (Fin k ↪ X) → Prop) [DecidablePred P] :
    ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter P, lam π =
      ∑ π' ∈ (univ : Finset (Fin (k + 1) ↪ X)).filter
        (fun π' => P (Fin.castSuccEmb.trans π')), lam' π' := by
  have hfib : ∀ π : Fin k ↪ X, lam π = ∑ π' ∈ (univ : Finset (Fin (k + 1) ↪ X)).filter
      (fun π' => Fin.castSuccEmb.trans π' = π), lam' π' := by
    intro π
    rw [href π]
    refine sum_congr ?_ fun _ _ => rfl
    ext π'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; ext i; simpa using h i
    · intro h i; rw [← h]; simp
  rw [sum_congr rfl (fun π _ => hfib π),
    ← sum_fiberwise ((univ : Finset (Fin (k + 1) ↪ X)).filter
      (fun π' => P (Fin.castSuccEmb.trans π'))) (fun π' => Fin.castSuccEmb.trans π') lam',
    sum_filter]
  refine sum_congr rfl fun π _ => ?_
  split_ifs with hP
  · refine sum_congr ?_ fun _ _ => rfl
    ext π'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ hP, h⟩
    · rintro ⟨_, h⟩; exact h
  · symm
    refine sum_eq_zero fun π' hπ' => ?_
    simp only [mem_filter, mem_univ, true_and] at hπ'
    exact absurd (hπ'.2 ▸ hπ'.1) hP

end

theorem solution {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X → X) (hC : IsChoiceFunction C) (k : ℕ) (hk : 1 ≤ k) (hkn : k < Fintype.card X)
    (lam : (Fin k ↪ X) → ℤ) (hlam : ∀ π, lam π = -1 ∨ lam π = 0 ∨ lam π = 1)
    (hrep : Represents k (fun π => (lam π : ℝ)) (choiceRCF C)) :
    ∃ lam' : (Fin (k + 1) ↪ X) → ℤ, (∀ π', lam' π' = -1 ∨ lam' π' = 0 ∨ lam' π' = 1) ∧
      Refines k (fun π => (lam π : ℝ)) (fun π' => (lam' π' : ℝ)) ∧
      Represents (k + 1) (fun π' => (lam' π' : ℝ)) (choiceRCF C) := by
  have hblk : ∀ S : Finset X, ∃ A : (Fin k ↪ X) → X → ℤ, S.card + k = Fintype.card X →
      (∀ π x, A π x = -1 ∨ A π x = 0 ∨ A π x = 1) ∧
      (∀ π : Fin k ↪ X, (∀ i, π i ∉ S) → ∑ x ∈ S, (A π x : ℝ) = lam π) ∧
      (∀ x ∈ S, ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), (A π x : ℝ) =
        mobiusQ (choiceRCF C) x S) := by
    intro S
    by_cases hS : S.card + k = Fintype.card X
    · obtain ⟨A, h⟩ := is_block_int C hC k hk hkn lam hlam hrep S hS
      exact ⟨A, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hS⟩
  choose Ab hAb using hblk
  set lam' : (Fin (k + 1) ↪ X) → ℤ := fun π' =>
    Ab (isComp (Fin.castSuccEmb.trans π')) (Fin.castSuccEmb.trans π') (π' (Fin.last k)) with hlam'
  have href : Refines k (fun π => (lam π : ℝ)) (fun π' => (lam' π' : ℝ)) := by
    intro π
    show (lam π : ℝ) = ∑ π' ∈ (univ : Finset (Fin (k + 1) ↪ X)).filter
      (fun π' => ∀ i : Fin k, π' (Fin.castSucc i) = π i), (lam' π' : ℝ)
    rw [← (hAb (isComp π) (isComp_card π)).2.1 π (isComp_av π)]
    refine (Finset.sum_bij' (fun π' _ => π' (Fin.last k))
      (fun x hx => isSnoc π x (fun i h => by
        simp only [isComp, mem_filter, mem_univ, true_and] at hx; exact hx i h)) ?_ ?_ ?_ ?_ ?_).symm
    · intro π' hπ'
      simp only [mem_filter, mem_univ, true_and] at hπ'
      simp only [isComp, mem_filter, mem_univ, true_and]
      intro i h
      rw [← hπ' i] at h
      exact absurd (π'.injective h) (Fin.castSucc_lt_last i).ne
    · intro x hx
      simp only [mem_filter, mem_univ, true_and]
      intro i; simp
    · intro π' hπ'
      simp only [mem_filter, mem_univ, true_and] at hπ'
      have hr : Fin.castSuccEmb.trans π' = π := by ext i; simpa using hπ' i
      ext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp [← hπ' j]
    · intro x hx; simp
    · intro π' hπ'
      simp only [mem_filter, mem_univ, true_and] at hπ'
      have hr : Fin.castSuccEmb.trans π' = π := by ext i; simpa using hπ' i
      simp only [hlam', hr]
  refine ⟨lam', fun π' => (hAb _ (isComp_card _)).1 _ _, href, ?_⟩
  intro T hT x hx
  by_cases hTk : Fintype.card X < T.card + k
  · rw [hrep T hTk x hx, is_refine _ _ href (fun π => TopAlong π T x)]
    refine sum_congr ?_ fun _ _ => rfl
    ext π'
    simp only [mem_filter, mem_univ, true_and]
    rw [is_top_split π' T x hx]
    constructor
    · exact Or.inl
    · rintro (h | ⟨hav, _⟩)
      · exact h
      · exact absurd (fun i => by simpa using hav i) (is_meets (Fin.castSuccEmb.trans π') T hTk)
  · have hT' : T.card + k = Fintype.card X := by omega
    refine step_1 (choiceRCF C) k hk hkn (fun π => (lam π : ℝ)) (fun π' => (lam' π' : ℝ)) hrep
      href T hT' ?_ x hx
    intro y hy
    rw [← (hAb T hT').2.2 y hy]
    refine Finset.sum_bij' (fun π' _ => Fin.castSuccEmb.trans π')
      (fun π hπ => isSnoc π y (fun i h => by
        simp only [mem_filter, mem_univ, true_and] at hπ; exact hπ i (h ▸ hy))) ?_ ?_ ?_ ?_ ?_
    · intro π' hπ'
      simp only [mem_filter, mem_univ, true_and] at hπ' ⊢
      intro i; simpa using hπ'.1 i
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      exact ⟨fun i => by simpa using hπ i, by simp⟩
    · intro π' hπ'
      simp only [mem_filter, mem_univ, true_and] at hπ'
      ext i
      induction i using Fin.lastCases with
      | last => simp [hπ'.2]
      | cast j => simp
    · intro π hπ; exact isSnoc_restr π y _
    · intro π' hπ'
      simp only [mem_filter, mem_univ, true_and] at hπ'
      have hav : ∀ i, (Fin.castSuccEmb.trans π') i ∉ T := fun i => by simpa using hπ'.1 i
      simp only [hlam', isComp_eq _ T hT' hav, hπ'.2]
