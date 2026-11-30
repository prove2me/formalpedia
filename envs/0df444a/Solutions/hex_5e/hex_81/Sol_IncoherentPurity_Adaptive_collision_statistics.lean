-- Prove2me | solution 1 for IncoherentPurity.Adaptive.collision_statistics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:13:38.646069+00:00
-- url     : https://prove2.me/submissions/78f828d7-d005-4898-9be7-adc8db703b2e

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

theorem aux_coll_q_nonneg {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    0 ≤ basisProb ρ.val U i := by
  have h : (star U.val * ρ.val * U.val).PosSemidef := by
    have := ρ.2.1.conjTranspose_mul_mul_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  have := h.diag_nonneg (i := i)
  unfold basisProb
  exact (Complex.nonneg_iff.mp this).1

theorem aux_coll_q_sum {d : ℕ} (ρ : State d) (U : Unitary d) :
    ∑ i, basisProb ρ.val U i = 1 := by
  unfold basisProb
  have h1 : (star U.val * ρ.val * U.val).trace = 1 := by
    have : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, this, Matrix.one_mul]
    exact ρ.2.2
  have := congrArg Complex.re h1
  simpa [Matrix.trace, Complex.re_sum] using this


theorem aux_coll_basisLaw_singleton {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    basisLaw ρ.val U {i} = ENNReal.ofReal (basisProb ρ.val U i) := by
  classical
  simp [basisLaw, Finset.sum_apply, Measure.dirac_apply', Set.indicator]

theorem aux_coll_basisLaw_prob {d : ℕ} (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (basisLaw ρ.val U) := by
  constructor
  rw [← Set.iUnion_of_singleton (α := Fin d) , measure_iUnion]
  · simp only [aux_coll_basisLaw_singleton, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => aux_coll_q_nonneg ρ U i), aux_coll_q_sum]
    simp
  · intro i j hij; simpa using hij
  · intro i; exact MeasurableSet.singleton i

theorem aux_coll_fixed_prob {d s : ℕ} (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (fixedLaw ρ.val U s) := by
  have := aux_coll_basisLaw_prob ρ U
  unfold fixedLaw; infer_instance

theorem aux_coll_integral {d s : ℕ} (ρ : State d) (U : Unitary d) (f : (Fin s → Fin d) → ℝ) :
    ∫ a, f a ∂fixedLaw ρ.val U s = ∑ a, (∏ t, basisProb ρ.val U (a t)) * f a := by
  have := aux_coll_fixed_prob (s := s) ρ U
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul]
  congr 1
  have := aux_coll_basisLaw_prob ρ U
  rw [measureReal_def, fixedLaw, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [aux_coll_basisLaw_singleton, ENNReal.toReal_ofReal (aux_coll_q_nonneg ρ U _)]
def aux_coll_E {d s : ℕ} (q : Fin d → ℝ) (f : (Fin s → Fin d) → ℝ) : ℝ :=
  ∑ a, (∏ t, q (a t)) * f a

def aux_coll_Ind {d s : ℕ} (S : Finset (Fin s)) (i : Fin d) (a : Fin s → Fin d) : ℝ :=
  if ∀ r ∈ S, a r = i then 1 else 0

theorem aux_coll_Ind_prod {d s : ℕ} (S : Finset (Fin s)) (i : Fin d) (a : Fin s → Fin d) :
    aux_coll_Ind S i a = ∏ r, (if r ∈ S then (if a r = i then (1:ℝ) else 0) else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite_zero, aux_coll_Ind]
  simp

theorem aux_coll_E_disj {d s : ℕ} (q : Fin d → ℝ) (hq : ∑ i, q i = 1)
    (S T : Finset (Fin s)) (hST : Disjoint S T) (i j : Fin d) :
    aux_coll_E q (fun a => aux_coll_Ind S i a * aux_coll_Ind T j a) =
      q i ^ S.card * q j ^ T.card := by
  unfold aux_coll_E
  simp_rw [aux_coll_Ind_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r x => q x * ((if r ∈ S then (if x = i then (1:ℝ) else 0) else 1) *
      (if r ∈ T then (if x = j then (1:ℝ) else 0) else 1)))]
  have key : ∀ r, ∑ x, q x * ((if r ∈ S then (if x = i then (1:ℝ) else 0) else 1) *
      (if r ∈ T then (if x = j then (1:ℝ) else 0) else 1)) =
      (if r ∈ S then q i else 1) * (if r ∈ T then q j else 1) := by
    intro r
    by_cases hS : r ∈ S
    · have hT : r ∉ T := Finset.disjoint_left.mp hST hS
      simp [hS, hT]
    · by_cases hT : r ∈ T
      · simp [hS, hT]
      · simp [hS, hT, hq]
  simp only [key, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

theorem aux_coll_E_add {d s : ℕ} (q : Fin d → ℝ) (f g : (Fin s → Fin d) → ℝ) :
    aux_coll_E q (fun a => f a + g a) = aux_coll_E q f + aux_coll_E q g := by
  simp [aux_coll_E, mul_add, Finset.sum_add_distrib]

theorem aux_coll_E_sum {d s : ℕ} {ι : Type*} (q : Fin d → ℝ) (I : Finset ι)
    (f : ι → (Fin s → Fin d) → ℝ) :
    aux_coll_E q (fun a => ∑ k ∈ I, f k a) = ∑ k ∈ I, aux_coll_E q (f k) := by
  simp only [aux_coll_E, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem aux_coll_E_congr {d s : ℕ} (q : Fin d → ℝ) (f g : (Fin s → Fin d) → ℝ)
    (h : ∀ a, f a = g a) : aux_coll_E q f = aux_coll_E q g := by
  simp [aux_coll_E, h]

def aux_coll_p {d s : ℕ} (t t' : Fin s) (a : Fin s → Fin d) : ℝ :=
  if a t = a t' then 1 else 0

/-- intersecting pairs -/
theorem aux_coll_E_int {d s : ℕ} (q : Fin d → ℝ) (hq : ∑ i, q i = 1) (t t' u u' : Fin s)
    (h : t = u ∨ t = u' ∨ t' = u ∨ t' = u') :
    aux_coll_E q (fun a => aux_coll_p t t' a * aux_coll_p u u' a) =
      ∑ i, q i ^ ({t, t', u, u'} : Finset (Fin s)).card := by
  have hpt : ∀ a : Fin s → Fin d, aux_coll_p t t' a * aux_coll_p u u' a =
      ∑ i, (aux_coll_Ind ({t, t', u, u'} : Finset (Fin s)) i a * aux_coll_Ind ∅ i a) := by
    intro a
    rw [Finset.sum_eq_single (a t)]
    · simp only [aux_coll_p, aux_coll_Ind, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        if_true, mul_one]
      by_cases h1 : a t = a t' <;> by_cases h2 : a u = a u' <;> simp [h1, h2] <;> grind
    · intro b _ hb
      simp [aux_coll_Ind, Ne.symm hb]
    · simp
  rw [aux_coll_E_congr q _ _ hpt, aux_coll_E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_coll_E_disj q hq _ _ (Finset.disjoint_empty_right _)]
  simp

theorem aux_coll_E_disjpairs {d s : ℕ} (q : Fin d → ℝ) (hq : ∑ i, q i = 1) (t t' u u' : Fin s)
    (htt : t ≠ t') (huu : u ≠ u') (h1 : t ≠ u) (h2 : t ≠ u') (h3 : t' ≠ u) (h4 : t' ≠ u') :
    aux_coll_E q (fun a => aux_coll_p t t' a * aux_coll_p u u' a) =
      (∑ i, q i ^ 2) ^ 2 := by
  have hpt : ∀ a : Fin s → Fin d, aux_coll_p t t' a * aux_coll_p u u' a =
      ∑ i, ∑ j, (aux_coll_Ind ({t, t'} : Finset (Fin s)) i a *
        aux_coll_Ind ({u, u'} : Finset (Fin s)) j a) := by
    intro a
    have e1 : aux_coll_p t t' a = ∑ i, aux_coll_Ind ({t, t'} : Finset (Fin s)) i a := by
      rw [aux_coll_p, Finset.sum_eq_single (a t)]
      · simp only [aux_coll_Ind, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
          forall_eq, true_and]
        simp only [eq_comm]
      · intro b _ hb; simp [aux_coll_Ind, Ne.symm hb]
      · simp
    have e2 : aux_coll_p u u' a = ∑ j, aux_coll_Ind ({u, u'} : Finset (Fin s)) j a := by
      rw [aux_coll_p, Finset.sum_eq_single (a u)]
      · simp only [aux_coll_Ind, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
          forall_eq, true_and]
        simp only [eq_comm]
      · intro b _ hb; simp [aux_coll_Ind, Ne.symm hb]
      · simp
    rw [e1, e2, Finset.sum_mul_sum]
  rw [aux_coll_E_congr q _ _ hpt, aux_coll_E_sum]
  simp_rw [aux_coll_E_sum]
  have hd : Disjoint ({t, t'} : Finset (Fin s)) {u, u'} := by
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
  simp_rw [aux_coll_E_disj q hq _ _ hd]
  rw [Finset.card_pair htt, Finset.card_pair huu, sq (∑ i, q i ^ 2), Finset.sum_mul_sum]

theorem aux_coll_card3 {s : ℕ} (x y z : Fin s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (Fin s)).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩

theorem aux_coll_c {d s : ℕ} (q : Fin d → ℝ) (hq : ∑ i, q i = 1) (t t' u u' : Fin s)
    (htt : t ≠ t') (huu : u ≠ u') :
    aux_coll_E q (fun a => aux_coll_p t t' a * aux_coll_p u u' a) =
      (∑ i, q i ^ 2) ^ 2 + ((∑ i, q i ^ 3) - (∑ i, q i ^ 2) ^ 2) *
        ((if u = t then 1 else 0) + (if u = t' then 1 else 0) + (if u' = t then 1 else 0) +
          (if u' = t' then 1 else 0)) +
      ((∑ i, q i ^ 2) + (∑ i, q i ^ 2) ^ 2 - 2 * (∑ i, q i ^ 3)) *
        ((if u = t ∧ u' = t' then 1 else 0) + (if u = t' ∧ u' = t then 1 else 0)) := by
  by_cases h1 : u = t
  · rw [aux_coll_E_int q hq _ _ _ _ (Or.inl h1.symm)]
    subst u
    by_cases h4 : u' = t'
    · subst u'
      have : ({t, t', t, t'} : Finset (Fin s)) = {t, t'} := by ext r; simp <;> tauto
      rw [this, Finset.card_pair htt]; simp only [htt, htt.symm, htt, Ne.symm htt, if_true, if_false, and_true, true_and, and_false, false_and, eq_self_iff_true]; ring
    · have : ({t, t', t, u'} : Finset (Fin s)) = {t, t', u'} := by ext r; simp <;> tauto
      rw [this, aux_coll_card3 _ _ _ htt huu (Ne.symm h4)]
      simp only [htt, htt.symm, huu.symm, h4, htt, Ne.symm htt, if_true, if_false, and_true, true_and, and_false, false_and, eq_self_iff_true]; ring
  by_cases h2 : u = t'
  · rw [aux_coll_E_int q hq _ _ _ _ (Or.inr (Or.inr (Or.inl h2.symm)))]
    subst u
    by_cases h3 : u' = t
    · subst u'
      have : ({t, t', t', t} : Finset (Fin s)) = {t, t'} := by ext r; simp <;> tauto
      rw [this, Finset.card_pair htt]; simp only [htt, htt.symm, htt, Ne.symm htt, if_true, if_false, and_true, true_and, and_false, false_and, eq_self_iff_true]; ring
    · have : ({t, t', t', u'} : Finset (Fin s)) = {t, t', u'} := by ext r; simp <;> tauto
      rw [this, aux_coll_card3 _ _ _ htt (Ne.symm h3) huu]
      simp only [htt, htt.symm, huu.symm, h3, htt, Ne.symm htt, if_true, if_false, and_true, true_and, and_false, false_and, eq_self_iff_true]; ring
  by_cases h3 : u' = t
  · rw [aux_coll_E_int q hq _ _ _ _ (Or.inr (Or.inl h3.symm))]
    subst u'
    have : ({t, t', u, t} : Finset (Fin s)) = {t, t', u} := by ext r; simp <;> tauto
    rw [this, aux_coll_card3 _ _ _ htt (Ne.symm h1) (Ne.symm h2)]
    simp only [h1, h2, htt.symm, htt, Ne.symm htt, if_true, if_false, and_true, true_and, and_false, false_and, eq_self_iff_true]; ring
  by_cases h4 : u' = t'
  · rw [aux_coll_E_int q hq _ _ _ _ (Or.inr (Or.inr (Or.inr h4.symm)))]
    subst u'
    have : ({t, t', u, t'} : Finset (Fin s)) = {t, t', u} := by ext r; simp <;> tauto
    rw [this, aux_coll_card3 _ _ _ htt (Ne.symm h1) (Ne.symm h2)]
    simp only [h1, h2, htt, htt, Ne.symm htt, if_true, if_false, and_true, true_and, and_false, false_and, eq_self_iff_true]; ring
  rw [aux_coll_E_disjpairs q hq _ _ _ _ htt huu (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4)]
  simp [h1, h2, h3, h4]
theorem aux_coll_offdiag {s : ℕ} (F : Fin s → Fin s → ℝ) :
    ∑ u, ∑ u', (if u = u' then 0 else F u u') = ∑ u, ∑ u', F u u' - ∑ u, F u u := by
  have h : ∀ u u', (if u = u' then 0 else F u u') = F u u' - (if u = u' then F u u' else 0) := by
    intro u u'; split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem aux_coll_inner {s : ℕ} (t t' : Fin s) (htt : t ≠ t') (α β γ : ℝ) :
    ∑ u, ∑ u', (if u = u' then 0 else α + β * ((if u = t then 1 else 0) + (if u = t' then 1 else 0) +
        (if u' = t then 1 else 0) + (if u' = t' then 1 else 0)) +
      γ * ((if u = t ∧ u' = t' then 1 else 0) + (if u = t' ∧ u' = t then 1 else 0))) =
    α * ((s:ℝ) * s - s) + β * (4 * s - 4) + 2 * γ := by
  rw [aux_coll_offdiag]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', htt, htt.symm, Finset.sum_const]
  ring

theorem aux_coll_E_ite {d s : ℕ} (q : Fin d → ℝ) (P : Prop) [Decidable P]
    (f : (Fin s → Fin d) → ℝ) :
    aux_coll_E q (fun a => if P then 0 else f a) = if P then 0 else aux_coll_E q f := by
  split_ifs <;> simp [aux_coll_E]

theorem aux_coll_E_div {d s : ℕ} (q : Fin d → ℝ) (f : (Fin s → Fin d) → ℝ) (c : ℝ) :
    aux_coll_E q (fun a => f a / c) = aux_coll_E q f / c := by
  simp [aux_coll_E, Finset.sum_div, mul_div_assoc]

theorem aux_coll_collision_eq {d s : ℕ} (a : Fin s → Fin d) :
    collision a = (∑ t, ∑ t', (if t = t' then 0 else aux_coll_p t t' a)) /
      ((s : ℝ) * ((s : ℝ) - 1)) := by
  unfold collision
  congr 1
  rw [aux_coll_offdiag]
  have hp : ∀ t t', aux_coll_p t t' a =
      ∑ i, (if a t = i then (1:ℝ) else 0) * (if a t' = i then (1:ℝ) else 0) := by
    intro t t'
    unfold aux_coll_p
    rw [Finset.sum_eq_single (a t)]
    · simp [eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sub,
    mul_one, Finset.sum_sub_distrib, Finset.sum_mul_sum]
  congr 1
  · simp_rw [hp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    simp [aux_coll_p]

theorem aux_coll_EX {d s : ℕ} (q : Fin d → ℝ) (hq : ∑ i, q i = 1) :
    aux_coll_E q (fun a => ∑ t : Fin s, ∑ t', (if t = t' then 0 else aux_coll_p t t' a)) =
      ((s : ℝ) * s - s) * ∑ i, q i ^ 2 := by
  rw [aux_coll_E_sum]
  simp_rw [aux_coll_E_sum, aux_coll_E_ite]
  have h : ∀ t t' : Fin s, t ≠ t' → aux_coll_E q (aux_coll_p t t') = ∑ i, q i ^ 2 := by
    intro t t' htt
    have e : ∀ a : Fin s → Fin d,
        aux_coll_p t t' a = aux_coll_p t t' a * aux_coll_p t t' a := by
      intro a; unfold aux_coll_p; split_ifs <;> simp
    rw [aux_coll_E_congr q _ _ e, aux_coll_c q hq t t' t t' htt htt]
    simp [htt, Ne.symm htt]; ring
  have h2 : ∀ t t' : Fin s, (if t = t' then 0 else aux_coll_E q (aux_coll_p t t')) =
      (if t = t' then 0 else ∑ i, q i ^ 2) := by
    intro t t'; split_ifs with ht
    · rfl
    · exact h t t' ht
  simp_rw [h2]
  rw [aux_coll_offdiag]
  simp [Finset.sum_const]; ring

theorem aux_coll_EX2 {d s : ℕ} (q : Fin d → ℝ) (hq : ∑ i, q i = 1) :
    aux_coll_E q (fun a => (∑ t : Fin s, ∑ t', (if t = t' then 0 else aux_coll_p t t' a)) ^ 2) =
      ((s : ℝ) * s - s) * ((∑ i, q i ^ 2) ^ 2 * ((s : ℝ) * s - s) +
        ((∑ i, q i ^ 3) - (∑ i, q i ^ 2) ^ 2) * (4 * s - 4) +
        2 * ((∑ i, q i ^ 2) + (∑ i, q i ^ 2) ^ 2 - 2 * (∑ i, q i ^ 3))) := by
  have e : ∀ a : Fin s → Fin d,
      (∑ t : Fin s, ∑ t', (if t = t' then 0 else aux_coll_p t t' a)) ^ 2 =
      ∑ t : Fin s, ∑ t', (if t = t' then 0 else ∑ u : Fin s, ∑ u',
        (if u = u' then 0 else aux_coll_p t t' a * aux_coll_p u u' a)) := by
    intro a
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t' _ => ?_
    split_ifs with ht
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      split_ifs <;> simp
  rw [aux_coll_E_congr q _ _ e]
  simp only [aux_coll_E_sum, aux_coll_E_ite]
  have h2 : ∀ t t' : Fin s, (if t = t' then 0 else ∑ u : Fin s, ∑ u' : Fin s,
      (if u = u' then 0 else aux_coll_E q (fun a => aux_coll_p t t' a * aux_coll_p u u' a))) =
      (if t = t' then 0 else ((∑ i, q i ^ 2) ^ 2 * ((s : ℝ) * s - s) +
        ((∑ i, q i ^ 3) - (∑ i, q i ^ 2) ^ 2) * (4 * s - 4) +
        2 * ((∑ i, q i ^ 2) + (∑ i, q i ^ 2) ^ 2 - 2 * (∑ i, q i ^ 3)))) := by
    intro t t'
    by_cases ht : t = t'
    · rw [if_pos ht, if_pos ht]
    · rw [if_neg ht, if_neg ht, ← aux_coll_inner t t' ht]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      by_cases hu : u = u'
      · rw [if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu, aux_coll_c q hq t t' u u' ht hu]
  simp_rw [h2]
  rw [aux_coll_offdiag]
  simp [Finset.sum_const]; ring

theorem solution {d s : ℕ} (hd : 0 < d) (hs : 2 ≤ s) (ρ : State d) (U : Unitary d) :
  MemLp (collision (d:=d) (s:=s)) 2 (fixedLaw ρ.val U s) ∧
  (∫ a, collision a ∂fixedLaw ρ.val U s) = Q ρ.val U 2 ∧
  variance (collision (d:=d) (s:=s)) (fixedLaw ρ.val U s) =
    2 * (Q ρ.val U 2 - (Q ρ.val U 2)^2) / ((s : ℝ) * ((s : ℝ)-1)) +
    4 * ((s : ℝ)-2) * (Q ρ.val U 3 - (Q ρ.val U 2)^2) / ((s : ℝ) * ((s : ℝ)-1)) := by
  have := aux_coll_fixed_prob (s := s) ρ U
  have hq := aux_coll_q_sum ρ U
  have hmem : MemLp (collision (d:=d) (s:=s)) 2 (fixedLaw ρ.val U s) := MemLp.of_discrete
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (s : ℝ) ≠ 0 := by linarith
  have hs1 : (s : ℝ) - 1 ≠ 0 := by linarith
  have hN : (s : ℝ) * ((s : ℝ) - 1) ≠ 0 := mul_ne_zero hs0 hs1
  have hcol : (collision (d:=d) (s:=s)) = fun a =>
      (∑ t, ∑ t', (if t = t' then 0 else aux_coll_p t t' a)) / ((s : ℝ) * ((s : ℝ) - 1)) := by
    funext a; exact aux_coll_collision_eq a
  have hmean : (∫ a, collision a ∂fixedLaw ρ.val U s) = Q ρ.val U 2 := by
    rw [aux_coll_integral, hcol]
    change aux_coll_E (basisProb ρ.val U) (fun a => _ / _) = _
    rw [aux_coll_E_div, aux_coll_EX _ hq, Q]
    field_simp
  refine ⟨hmem, hmean, ?_⟩
  rw [variance_eq_sub hmem, hmean]
  have h2 : (∫ a, (collision (d:=d) (s:=s) ^ 2) a ∂fixedLaw ρ.val U s) =
      aux_coll_E (basisProb ρ.val U) (fun a =>
        (∑ t : Fin s, ∑ t', (if t = t' then 0 else aux_coll_p t t' a)) ^ 2 /
          ((s : ℝ) * ((s : ℝ) - 1)) ^ 2) := by
    rw [aux_coll_integral, hcol]
    simp only [Pi.pow_apply, div_pow]
    rfl
  rw [h2, aux_coll_E_div, aux_coll_EX2 _ hq]
  simp only [Q]
  field_simp
  ring
