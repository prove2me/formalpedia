-- Prove2me | solution 1 for ReplicableDecisions.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:24:57.797225+00:00
-- url     : https://prove2.me/submissions/1ce677e1-dce9-4d2d-8200-801c0f9f0731

import Mathlib
import Definitions.hex_2b.hex_7b.Def_ReplicableDecisions_IsValid
import Definitions.hex_d4.hex_4a.Def_ReplicableDecisions_weakGraph
import Definitions.hex_94.hex_e2.Def_ReplicableDecisions_forcedDist

open MeasureTheory

open ReplicableDecisions

theorem l33_prod_sqrt {Z : Type} [Fintype Z] (P Q : Z → ℝ) (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    (n : ℕ) :
    ∑ x : Fin n → Z, Real.sqrt (productLaw P x * productLaw Q x) =
      (∑ z, Real.sqrt (P z * Q z)) ^ n := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold productLaw
  rw [← Finset.prod_mul_distrib]
  rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun j _ => mul_nonneg (hP _) (hQ _))
    (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (Real.mul_self_sqrt (mul_nonneg (hP _) (hQ _))).symm

/-- Total variation bound through the Bhattacharyya coefficient. -/
theorem l33_tv {X : Type*} [Fintype X] (p q w : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hb : 15 / 16 ≤ (∑ x, Real.sqrt (p x * q x)) ^ 2) :
    ∑ x, p x * w x - ∑ x, q x * w x ≤ 1 / 4 := by
  set b := ∑ x, Real.sqrt (p x * q x) with hbdef
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
  have e1 : ∑ x, p x * w x - ∑ x, q x * w x =
      ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) * ((Real.sqrt (p x) + Real.sqrt (q x)) * (w x - 1 / 2)) := by
    have : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) * ((Real.sqrt (p x) + Real.sqrt (q x)) * (w x - 1 / 2))
        = p x * w x - q x * w x - (1 / 2) * p x + (1 / 2) * q x := by
      intro x
      have h1 := Real.sq_sqrt (hp x)
      have h2 := Real.sq_sqrt (hq x)
      linear_combination (w x - 1 / 2) * h1 - (w x - 1 / 2) * h2
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sp, sq]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (p x) - Real.sqrt (q x))
    (fun x => (Real.sqrt (p x) + Real.sqrt (q x)) * (w x - 1 / 2))
  have e2 : ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = 2 - 2 * b := by
    have : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = p x + q x - 2 * Real.sqrt (p x * q x) := by
      intro x
      rw [Real.sqrt_mul (hp x)]
      have h1 := Real.sq_sqrt (hp x)
      have h2 := Real.sq_sqrt (hq x)
      linear_combination h1 + h2
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sp, sq]
    ring
  have e3 : ∑ x, ((Real.sqrt (p x) + Real.sqrt (q x)) * (w x - 1 / 2)) ^ 2 ≤ (2 + 2 * b) / 4 := by
    have : ∀ x, ((Real.sqrt (p x) + Real.sqrt (q x)) * (w x - 1 / 2)) ^ 2 ≤
        (p x + q x + 2 * Real.sqrt (p x * q x)) / 4 := by
      intro x
      rw [Real.sqrt_mul (hp x)]
      have h1 := Real.sq_sqrt (hp x)
      have h2 := Real.sq_sqrt (hq x)
      have h3 : (w x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hw0 x, hw1 x]
      have h4 : 0 ≤ (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 := sq_nonneg _
      calc ((Real.sqrt (p x) + Real.sqrt (q x)) * (w x - 1 / 2)) ^ 2
          = (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 * (w x - 1 / 2) ^ 2 := by ring
        _ ≤ (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h3 h4
        _ = _ := by linear_combination (1 / 4) * h1 + (1 / 4) * h2
    calc _ ≤ ∑ x, (p x + q x + 2 * Real.sqrt (p x * q x)) / 4 := Finset.sum_le_sum fun x _ => this x
      _ = (2 + 2 * b) / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sp, sq]
        ring
  rw [e1]
  set S := ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) * ((Real.sqrt (p x) + Real.sqrt (q x)) * (w x - 1 / 2))
  rw [e2] at cs
  have hb1 : 0 ≤ 2 - 2 * b := by rw [← e2]; exact Finset.sum_nonneg fun x _ => sq_nonneg _
  have h5 : S ^ 2 ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_left e3 hb1
    nlinarith
  nlinarith

/-- Collision bound. -/
theorem l33_coll {Y : Type*} [Fintype Y] [DecidableEq Y] (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y)
    (sq : ∑ y, q y = 1) (y0 : Y) (hmax : ∀ y, q y ≤ q y0) (hm : q y0 ≤ 3 / 4) :
    3 / 8 ≤ ∑ y, q y * (1 - q y) := by
  have hpair : ∀ y, y ≠ y0 → q y + q y0 ≤ 1 := by
    intro y hy
    rw [← sq, ← Finset.sum_pair hy]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hq i)
  by_cases hhalf : q y0 ≤ 1 / 2
  · have : ∑ y, q y * (1 / 2) ≤ ∑ y, q y * (1 - q y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by linarith [hmax y]) (hq y)
    rw [← Finset.sum_mul, sq] at this
    linarith
  · push_neg at hhalf
    have h1 : ∀ y, q y * q y0 - (if y = y0 then q y0 * (2 * q y0 - 1) else 0) ≤ q y * (1 - q y) := by
      intro y
      by_cases hy : y = y0
      · subst hy; simp only [if_true]; nlinarith
      · simp only [hy, if_false, sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [hpair y hy]) (hq y)
    have h2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 y
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq, Finset.sum_ite_eq' ] at h2
    simp only [Finset.mem_univ, if_true] at h2
    nlinarith

theorem l33_q {X : Type*} {Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (a : X → Y) :
    (∀ y, 0 ≤ ∑ x, p x * (if a x = y then (1 : ℝ) else 0)) ∧
    (∑ y, ∑ x, p x * (if a x = y then (1 : ℝ) else 0) = 1) ∧
    (∑ x, ∑ x', p x * p x' * (if a x ≠ a x' then (1 : ℝ) else 0) =
      ∑ y, (∑ x, p x * (if a x = y then (1 : ℝ) else 0)) *
        (1 - ∑ x, p x * (if a x = y then (1 : ℝ) else 0))) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (by split_ifs <;> norm_num), ?_, ?_⟩
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [sp]
  · have h1 : ∀ y, 1 - ∑ x, p x * (if a x = y then (1 : ℝ) else 0) =
        ∑ x, p x * (if a x ≠ y then (1 : ℝ) else 0) := by
      intro y
      rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
      refine sp.symm.trans (Finset.sum_congr rfl fun x _ => ?_)
      by_cases h : a x = y
      · rw [if_pos h, if_neg (not_not.mpr h)]; ring
      · rw [if_neg h, if_pos h]; ring
    simp_rw [h1, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single (a x)]
    · by_cases h : a x' = a x
      · rw [if_pos rfl, if_neg (not_not.mpr h), if_neg (not_not.mpr h.symm)]; ring
      · have h' : a x ≠ a x' := fun e => h e.symm
        rw [if_pos rfl, if_pos h, if_pos h']; ring
    · intro y _ hy
      have : a x ≠ y := fun e => hy e.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem l33_push {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Type*} [Fintype T] [DecidableEq T] (cell : Ω → T) (hcell : ∀ a, MeasurableSet (cell ⁻¹' {a}))
    (U : Set T) [DecidablePred (· ∈ U)] :
    μ.real {ω | cell ω ∈ U} = ∑ a, μ.real (cell ⁻¹' {a}) * (if a ∈ U then (1 : ℝ) else 0) := by
  have := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ.filter (· ∈ U)) (f := cell)
    (fun a _ => hcell a)
  rw [Finset.sum_filter] at this
  have e : cell ⁻¹' ↑(Finset.univ.filter (· ∈ U)) = {ω | cell ω ∈ U} := by
    ext ω; simp
  rw [e] at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem t32_ceil (D : ℕ) : ⌈(D : ℝ) / 2⌉₊ = (D + 1) / 2 := by
  rcases Nat.even_or_odd' D with ⟨q, rfl | rfl⟩
  · rw [show (2 * q + 1) / 2 = q by omega]
    push_cast
    rw [show (2 * (q : ℝ)) / 2 = q by ring]
    exact Nat.ceil_natCast q
  · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith


open Classical in
noncomputable def l34_eD {ι : Type*} {Z : Type} {Y : Type*} [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Y) {n : ℕ} (a : (Fin n → Z) → Y) (i : ι) : ℝ :=
  ∑ x, productLaw (E.P i) x * (if a x ∉ Γ i then (1 : ℝ) else 0)

open Classical in
noncomputable def l34_rD {ι : Type*} {Z : Type} {Y : Type*} [Fintype Z] (E : Experiment ι Z)
    {n : ℕ} (a : (Fin n → Z) → Y) (i : ι) : ℝ :=
  ∑ x, ∑ x', productLaw (E.P i) x * productLaw (E.P i) x' * (if a x ≠ a x' then (1 : ℝ) else 0)

theorem l34_nn {ι : Type*} {Z : Type} {Y : Type*} [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Y) {n : ℕ} (a : (Fin n → Z) → Y) (i : ι) :
    0 ≤ l34_eD E Γ a i ∧ 0 ≤ l34_rD E a i := by
  classical
  have hp : ∀ (x : Fin n → Z), 0 ≤ productLaw (E.P i) x :=
    fun x => Finset.prod_nonneg fun _ _ => (E.mem_simplex i).1 _
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (by split_ifs <;> norm_num)
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
      mul_nonneg (mul_nonneg (hp x) (hp x')) (by split_ifs <;> norm_num)

open Classical in
theorem l34_wrong {ι : Type*} {Z : Type} {Y : Type*} [Fintype ι] [Fintype Z] [Fintype Y]
    (E : Experiment ι Z) (Γ : ι → Set Y)
    {n : ℕ} (a : (Fin n → Z) → Y) (c : ι → Y)
    (hc : ∀ j y, ∑ x, productLaw (E.P j) x * (if a x = y then (1 : ℝ) else 0) ≤
      ∑ x, productLaw (E.P j) x * (if a x = c j then (1 : ℝ) else 0))
    (i : ι) (hwrong : c i ∉ Γ i) : 1 ≤ l34_eD E Γ a i + l34_rD E a i := by
  have hp : ∀ j (x : Fin n → Z), 0 ≤ productLaw (E.P j) x :=
    fun j x => Finset.prod_nonneg fun _ _ => (E.mem_simplex j).1 _
  have sp : ∀ j, ∑ x : Fin n → Z, productLaw (E.P j) x = 1 := by
    intro j
    unfold productLaw
    rw [← Fintype.sum_pow, (E.mem_simplex j).2, one_pow]
  obtain ⟨qnn, qsum, hrep⟩ := l33_q _ (hp i) (sp i) a
  have h1 : ∑ x, productLaw (E.P i) x * (if a x = c i then (1 : ℝ) else 0) ≤ l34_eD E Γ a i := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp i x)
    by_cases h : a x = c i
    · simp [h, hwrong]
    · simp only [h, if_false]; split_ifs <;> norm_num
  have h2 : 1 - ∑ x, productLaw (E.P i) x * (if a x = c i then (1 : ℝ) else 0) ≤ l34_rD E a i := by
    unfold l34_rD
    rw [hrep]
    have : ∑ y, (∑ x, productLaw (E.P i) x * (if a x = y then (1 : ℝ) else 0)) *
        (1 - ∑ x, productLaw (E.P i) x * (if a x = c i then (1 : ℝ) else 0)) ≤
        ∑ y, (∑ x, productLaw (E.P i) x * (if a x = y then (1 : ℝ) else 0)) *
        (1 - ∑ x, productLaw (E.P i) x * (if a x = y then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by linarith [hc i y]) (qnn y)
    rw [← Finset.sum_mul, qsum, one_mul] at this
    exact this
  linarith

open Classical in
theorem l34_bd {ι : Type*} {Z : Type} {Y : Type*} [Fintype ι] [Fintype Z] [Fintype Y]
    (E : Experiment ι Z)
    {n : ℕ} (hn : 1 ≤ n) (a : (Fin n → Z) → Y) (c : ι → Y)
    (hc : ∀ j y, ∑ x, productLaw (E.P j) x * (if a x = y then (1 : ℝ) else 0) ≤
      ∑ x, productLaw (E.P j) x * (if a x = c j then (1 : ℝ) else 0))
    (i j : ι) (hadj : (weakGraph E (1 / Real.sqrt (32 * n))).Adj i j) (hne : c j ≠ c i) :
    1 ≤ 8 / 3 * l34_rD E a i := by
  have hp : ∀ j (x : Fin n → Z), 0 ≤ productLaw (E.P j) x :=
    fun j x => Finset.prod_nonneg fun _ _ => (E.mem_simplex j).1 _
  have sp : ∀ j, ∑ x : Fin n → Z, productLaw (E.P j) x = 1 := by
    intro j
    unfold productLaw
    rw [← Fintype.sum_pow, (E.mem_simplex j).2, one_pow]
  obtain ⟨qnn, qsum, hrep⟩ := l33_q _ (hp i) (sp i) a
  by_cases hm : ∑ x, productLaw (E.P i) x * (if a x = c i then (1 : ℝ) else 0) ≤ 3 / 4
  · have := l33_coll _ qnn qsum (c i) (hc i) hm
    rw [← hrep] at this
    unfold l34_rD
    linarith
  · push_neg at hm
    exfalso
    obtain ⟨hij, hh⟩ := hadj
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold hellinger at hh
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by positivity), one_pow] at hh
    unfold hellingerSq FuchsVdGraaf.bhattacharyya at hh
    have hbc : 1 - 1 / (32 * (n : ℝ)) ≤ ∑ z, Real.sqrt (E.P i z * E.P j z) := by linarith
    have hsmall : 1 / (32 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hbern := one_add_mul_le_pow (a := -(1 / (32 * (n : ℝ)))) (by linarith) n
    have h31 : (31 : ℝ) / 32 ≤ (1 + -(1 / (32 * (n : ℝ)))) ^ n := by
      refine le_trans (le_of_eq ?_) hbern
      field_simp
      ring
    have hpos : 0 ≤ 1 + -(1 / (32 * (n : ℝ))) := by linarith
    have hpow : (31 : ℝ) / 32 ≤ (∑ z, Real.sqrt (E.P i z * E.P j z)) ^ n :=
      h31.trans (pow_le_pow_left₀ hpos (by linarith) n)
    have hb : (15 : ℝ) / 16 ≤
        (∑ x : Fin n → Z, Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x)) ^ 2 := by
      rw [l33_prod_sqrt _ _ (E.mem_simplex i).1 (E.mem_simplex j).1]
      nlinarith
    have htv := l33_tv _ _ (fun x => if a x = c i then (1 : ℝ) else 0) (hp i) (hp j)
      (sp i) (sp j) (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num) hb
    obtain ⟨qnnj, qsumj, -⟩ := l33_q _ (hp j) (sp j) a
    have h1 := hc j (c i)
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {c j, c i})
      (f := fun y => ∑ x, productLaw (E.P j) x * (if a x = y then (1 : ℝ) else 0))
      (fun y _ _ => qnnj y)
    rw [Finset.sum_pair hne] at h3
    linarith

theorem l34_change {Y : Type*} (g : ℕ → Y) (n : ℕ) (h : g 0 ≠ g n) : ∃ j < n, g j ≠ g (j + 1) := by
  induction n with
  | zero => exact absurd rfl h
  | succ n ih =>
    by_cases hn : g 0 = g n
    · exact ⟨n, Nat.lt_succ_self n, by rw [← hn]; exact h⟩
    · obtain ⟨j, hj, hj'⟩ := ih hn
      exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩

theorem l34_main {ι : Type*} {Z : Type} {Y : Type*} [Fintype ι]
    [Fintype Z] [Fintype Y] (E : Experiment ι Z) (Γ : ι → Set Y) (hΓ : ∀ i, (Γ i).Nonempty)
    {β ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : (Fin n → Z) → Ω → Y) (hA : IsValid E Γ β ρ μ A) (w : ℕ → ι) (D : ℕ)
    (hadj : ∀ j < D, (weakGraph E (1 / Real.sqrt (32 * n))).Adj (w j) (w (j + 1)))
    (hdisj : Γ (w 0) ∩ Γ (w D) = ∅) :
    1 ≤ 2 * (β + ρ) + 8 / 3 * (((D + 1) / 2 : ℕ) : ℝ) * ρ := by
  classical
  obtain ⟨hprob, hmeas, hval⟩ := hA
  haveI := hprob
  haveI : Nonempty Y := ⟨(hΓ (w 0)).some⟩
  let cell : Ω → ((Fin n → Z) → Y) := fun ω x => A x ω
  have hcell : ∀ a, MeasurableSet (cell ⁻¹' {a}) := by
    intro a
    have : cell ⁻¹' {a} = ⋂ x, {ω | A x ω = a x} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq, cell]
      exact funext_iff
    rw [this]
    exact MeasurableSet.iInter fun x => hmeas x (a x)
  set ν : ((Fin n → Z) → Y) → ℝ := fun a => μ.real (cell ⁻¹' {a}) with hν
  have hν0 : ∀ a, 0 ≤ ν a := fun a => measureReal_nonneg
  have hν1 : ∑ a, ν a = 1 := by
    have := l33_push μ cell hcell Set.univ
    simp only [Set.mem_univ, if_true, mul_one, Set.setOf_true] at this
    rw [← this]; simp
  have hex : ∀ (a : (Fin n → Z) → Y) (j : ι), ∃ y0, ∀ y,
      ∑ x, productLaw (E.P j) x * (if a x = y then (1 : ℝ) else 0) ≤
      ∑ x, productLaw (E.P j) x * (if a x = y0 then (1 : ℝ) else 0) := fun a j =>
    Finite.exists_max _
  choose c hc using hex
  have herr : ∀ i, err E Γ μ A i = ∑ a, ν a * l34_eD E Γ a i := by
    intro i
    unfold err l34_eD
    have h1 : ∀ x, μ.real {ω | A x ω ∉ Γ i} = ∑ a, ν a * (if a x ∉ Γ i then (1 : ℝ) else 0) :=
      fun x => l33_push μ cell hcell {a | a x ∉ Γ i}
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
  have hrep : ∀ i, rep E μ A i = ∑ a, ν a * l34_rD E a i := by
    intro i
    unfold rep l34_rD
    have h1 : ∀ x x', μ.real {ω | A x ω ≠ A x' ω} =
        ∑ a, ν a * (if a x ≠ a x' then (1 : ℝ) else 0) :=
      fun x x' => l33_push μ cell hcell {a | a x ≠ a x'}
    simp_rw [h1, Finset.mul_sum]
    calc ∑ x, ∑ x', ∑ a, productLaw (E.P i) x * productLaw (E.P i) x' *
          (ν a * (if a x ≠ a x' then (1 : ℝ) else 0))
        = ∑ x, ∑ a, ∑ x', productLaw (E.P i) x * productLaw (E.P i) x' *
          (ν a * (if a x ≠ a x' then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a, ∑ x, ∑ x', productLaw (E.P i) x * productLaw (E.P i) x' *
          (ν a * (if a x ≠ a x' then (1 : ℝ) else 0)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun x' _ => by ring
  set k := (D + 1) / 2 with hk
  have hdet : ∀ a : (Fin n → Z) → Y, 1 ≤ l34_eD E Γ a (w 0) + l34_rD E a (w 0) + (l34_eD E Γ a (w D) + l34_rD E a (w D))
      + ∑ q ∈ Finset.range k, 8 / 3 * l34_rD E a (w (2 * q + 1)) := by
    intro a
    have n0 := l34_nn E Γ a (w 0)
    have nD := l34_nn E Γ a (w D)
    have hsnn : ∀ q ∈ Finset.range k, 0 ≤ 8 / 3 * l34_rD E a (w (2 * q + 1)) :=
      fun q _ => mul_nonneg (by norm_num) (l34_nn E Γ a _).2
    have hS := Finset.sum_nonneg hsnn
    by_cases h0 : c a (w 0) ∈ Γ (w 0)
    · by_cases hD : c a (w D) ∈ Γ (w D)
      · have hne : c a (w 0) ≠ c a (w D) := by
          intro h
          have : c a (w 0) ∈ Γ (w 0) ∩ Γ (w D) := ⟨h0, h ▸ hD⟩
          rw [hdisj] at this
          exact this
        obtain ⟨j, hj, hne'⟩ := l34_change (fun m => c a (w m)) D hne
        rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
        · have h1 := l34_bd E hn a (c a) (hc a) (w (2 * r + 1)) (w (2 * r)) (hadj _ hj).symm hne'
          have h2 := Finset.single_le_sum hsnn (Finset.mem_range.mpr (by omega : r < k))
          linarith [n0.1, n0.2, nD.1, nD.2]
        · have h1 := l34_bd E hn a (c a) (hc a) (w (2 * r + 1)) (w (2 * r + 1 + 1)) (hadj _ hj)
            (Ne.symm hne')
          have h2 := Finset.single_le_sum hsnn (Finset.mem_range.mpr (by omega : r < k))
          linarith [n0.1, n0.2, nD.1, nD.2]
      · have := l34_wrong E Γ a (c a) (hc a) (w D) hD
        linarith [n0.1, n0.2]
    · have := l34_wrong E Γ a (c a) (hc a) (w 0) h0
      linarith [nD.1, nD.2]
  have hsumq : ∑ a, ν a * ∑ q ∈ Finset.range k, 8 / 3 * l34_rD E a (w (2 * q + 1)) =
      ∑ q ∈ Finset.range k, 8 / 3 * rep E μ A (w (2 * q + 1)) := by
    simp_rw [hrep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => by ring
  have hmain : (1 : ℝ) ≤ err E Γ μ A (w 0) + rep E μ A (w 0) + (err E Γ μ A (w D) + rep E μ A (w D))
      + ∑ q ∈ Finset.range k, 8 / 3 * rep E μ A (w (2 * q + 1)) := by
    calc (1 : ℝ) = ∑ a, ν a * 1 := by simp [hν1]
      _ ≤ ∑ a, ν a * (l34_eD E Γ a (w 0) + l34_rD E a (w 0) +
            (l34_eD E Γ a (w D) + l34_rD E a (w D))
            + ∑ q ∈ Finset.range k, 8 / 3 * l34_rD E a (w (2 * q + 1))) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hdet a) (hν0 a)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [hsumq, herr, herr, hrep, hrep]
  have hq : ∑ q ∈ Finset.range k, 8 / 3 * rep E μ A (w (2 * q + 1)) ≤
      ∑ q ∈ Finset.range k, 8 / 3 * ρ :=
    Finset.sum_le_sum fun q _ => by linarith [(hval (w (2 * q + 1))).2]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hq
  linarith [(hval (w 0)).1, (hval (w 0)).2, (hval (w D)).1, (hval (w D)).2]

theorem solution {ι : Type*} {Z : Type} {Y : Type*} [Fintype ι]
    [Fintype Z] [Fintype Y] (E : Experiment ι Z) (Γ : ι → Set Y) (hΓ : ∀ i, (Γ i).Nonempty)
    {β ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : (Fin n → Z) → Ω → Y) (hA : IsValid E Γ β ρ μ A) :
    (∀ (a b : ι) (p : (weakGraph E (1 / Real.sqrt (32 * n))).Walk a b), p.IsPath →
        Γ a ∩ Γ b = ∅ →
        1 ≤ 2 * (β + ρ) + 8 / 3 * (⌈(p.length : ℝ) / 2⌉₊ : ℝ) * ρ) ∧
      (Nat.card Y = 2 → 0 < ρ → ∀ y₀ y₁ : Y, y₀ ≠ y₁ → ∀ D : ℕ,
        forcedDist (weakGraph E (1 / Real.sqrt (32 * n))) Γ y₀ y₁ = D →
        3 * (1 - 2 * β - 2 * ρ) / (8 * ρ) ≤ (⌈(D : ℝ) / 2⌉₊ : ℝ)) := by
  have hwalk : ∀ (a b : ι) (p : (weakGraph E (1 / Real.sqrt (32 * n))).Walk a b),
      Γ a ∩ Γ b = ∅ →
        1 ≤ 2 * (β + ρ) + 8 / 3 * (⌈(p.length : ℝ) / 2⌉₊ : ℝ) * ρ := by
    intro a b p hdisj
    rw [t32_ceil]
    refine l34_main E Γ hΓ hn μ A hA p.getVert p.length (fun j hj => p.adj_getVert_succ hj) ?_
    rw [p.getVert_zero, p.getVert_length]
    exact hdisj
  refine ⟨fun a b p _ hdisj => hwalk a b p hdisj, ?_⟩
  intro _ hρ y₀ y₁ hy D hD
  set G := weakGraph E (1 / Real.sqrt (32 * n)) with hG
  have hex : ∃ a ∈ forcedClass Γ y₀, ∃ b ∈ forcedClass Γ y₁, G.edist a b ≤ D := by
    by_contra hcon
    push_neg at hcon
    have : (D : ℕ∞) + 1 ≤ forcedDist G Γ y₀ y₁ :=
      le_iInf₂ fun a ha => le_iInf₂ fun b hb =>
        (ENat.add_one_le_iff (ENat.coe_ne_top D)).mpr (hcon a ha b hb)
    rw [hD] at this
    norm_cast at this
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  have hge : forcedDist G Γ y₀ y₁ ≤ G.edist a b := iInf₂_le_of_le a ha (iInf₂_le b hb)
  rw [hD] at hge
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (le_antisymm hab hge)
  have hdisj : Γ a ∩ Γ b = ∅ := by
    rw [show Γ a = {y₀} from ha, show Γ b = {y₁} from hb]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    exact hy h
  have := hwalk a b p hdisj
  rw [hp] at this
  rw [div_le_iff₀ (by linarith)]
  linarith
