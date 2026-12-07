-- Prove2me | solution 1 for HighVarianceRM.approx_le_optimal
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T06:08:09.390477+00:00
-- url     : https://prove2.me/submissions/867ba125-2964-4248-989b-c39d0da68f73

import Mathlib

import Definitions.hex_df.hex_94.Def_HighVarianceRM_PolicyRun

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace HighVarianceRM

noncomputable def capacity_on_slices {R J : Type*} [Fintype J] {T : ℕ} (I : Instance R J T)
    (u : Fin T → J × (J → Bool)) : ℕ → R → ℕ
  | 0 => I.c
  | n+1 =>
    if h : n < T then
      let p := u ⟨n,h⟩
      if p.2 p.1 = true ∧ I.Servable (capacity_on_slices I u n) p.1 then
        I.consume (capacity_on_slices I u n) p.1
      else capacity_on_slices I u n
    else capacity_on_slices I u n

theorem capacity_on_slices_prefix {R J : Type*} [Fintype J] {T : ℕ}
    (I : Instance R J T) (u v : Fin T → J × (J → Bool)) (n : ℕ)
    (h : ∀ k : Fin T, k.val < n → u k = v k) :
    capacity_on_slices I u n = capacity_on_slices I v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    by_cases hn : n < T
    · have hnow := h ⟨n,hn⟩ (Nat.lt_succ_self n)
      simp only [capacity_on_slices, dif_pos hn, hnow, hp]
    · simp only [capacity_on_slices, dif_neg hn, hp]

theorem capacity_on_slices_eq {R J : Type*} [Fintype J] [MeasurableSpace J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (ω : Ω) (n : ℕ) :
    capacity_on_slices I (fun k => (run.req k ω,fun a => run.avail k a ω)) n = run.X ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [capacity_on_slices, PolicyRun.X, ih]

theorem capacity_independent_current {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (t : Fin T) (j0 : J) :
    IndepFun (fun ω => (run.req t ω,fun a => run.avail t a ω)) (fun ω => run.X ω t) P := by
  let S : Finset (Fin T) := {t}
  let U : Finset (Fin T) := Finset.univ.filter (fun k : Fin T => k.val < t.val)
  let slice (k : Fin T) (ω : Ω) : J × (J → Bool) :=
    (run.req k ω,fun a => run.avail k a ω)
  have disjoint : Disjoint S U := by simp [S,U]
  have hslice (k : Fin T) : Measurable (slice k) :=
    (run.measurable_req k).prodMk (measurable_pi_lambda _ (run.measurable_avail k))
  let eval : ((i : S) → J × (J → Bool)) → J × (J → Bool) := fun a => a ⟨t,by simp [S]⟩
  let ext (a : (i : U) → J × (J → Bool)) (k : Fin T) : J × (J → Bool) :=
    if hk : k ∈ U then a ⟨k,hk⟩ else (j0,fun _ => false)
  let endX : ((i : U) → J × (J → Bool)) → R → ℕ :=
    fun a => capacity_on_slices I (ext a) t
  have heval : Measurable eval := measurable_pi_apply _
  have hendX : Measurable endX := measurable_of_countable _
  have base := (run.indep_slices.indepFun_finset S U disjoint hslice).comp heval hendX
  have H (ω : Ω) : endX (fun i => slice i ω) = run.X ω t := by
    rw [← capacity_on_slices_eq I run ω t]
    apply capacity_on_slices_prefix
    intro k hk
    have hu : k ∈ U := by simpa [U] using hk
    simp [endX,ext,hu,slice]
  change IndepFun (fun ω => slice t ω) (fun ω => endX (fun i => slice i ω)) P at base
  simpa only [H] using base

theorem sale_ready_flag {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (t : Fin T) (j : J) :
    ∃ flag : (Fin T → J × (J → Bool)) → Bool,
      (∀ ω, flag (fun k => (run.req k ω,fun a => run.avail k a ω)) = true ↔ run.G t j ω) ∧
      IndepFun (fun ω => (run.req t ω,fun a => run.avail t a ω))
        (fun ω => flag (fun k => (run.req k ω,fun a => run.avail k a ω))) P := by
  let test : (R → ℕ) → Bool := fun x => if I.Servable x j then true else false
  let flag : (Fin T → J × (J → Bool)) → Bool := fun u => test (capacity_on_slices I u t)
  refine ⟨flag,?_,?_⟩
  · intro ω
    simp [flag,test,capacity_on_slices_eq I run ω t,PolicyRun.G]
  · have hm : Measurable test := measurable_of_countable _
    have H := (capacity_independent_current I run t j).comp measurable_id hm
    simpa [Function.comp_def,flag,capacity_on_slices_eq] using H

#print axioms capacity_independent_current
#print axioms sale_ready_flag
end HighVarianceRM

open scoped BigOperators Classical

namespace HighVarianceRM

private theorem telescoping_prefix_bound (N : ℕ) (g v : ℕ → ℝ)
    (step : ∀ t < N, g t + v (t + 1) ≤ v t) :
    (∑ t ∈ Finset.range N, g t) + v N ≤ v 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have h1 := step n (Nat.lt_succ_self n)
    have h2 := ih (fun t ht => step t (Nat.lt_trans ht (Nat.lt_succ_self n)))
    linarith only [h1,h2]

theorem bellman_horizon_reduction {R J : Type*} [Fintype J] {T : ℕ} (I : Instance R J T)
    (reward potential : ℕ → ℝ) (start : potential 0 = I.J1)
    (finish : potential T = 0)
    (step : ∀ t<T, reward t + I.rho t * potential (t + 1) ≤ potential t) :
    (∑ t ∈ Finset.range T, I.surv t * reward t) ≤ I.J1 := by
  have nonneg (t : ℕ) : 0 ≤ I.surv t := by
    exact Finset.sum_nonneg fun k _ => I.pD_nonneg k
  have mono (t : ℕ) : I.surv (t+1) ≤ I.surv t := by
    unfold Instance.surv
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
    · exact fun k _ _ => I.pD_nonneg k
  have link (t : ℕ) : I.surv t * I.rho t = I.surv (t+1) := by
    by_cases h : I.surv t=0
    · have h' : I.surv (t+1)=0 := le_antisymm (h ▸ mono t) (nonneg _)
      simp [h,h']
    · unfold Instance.rho
      field_simp [h]
  have surv0 : I.surv 0 = 1 := by
    simpa [Instance.surv] using I.pD_sum
  have hh (t : ℕ) (ht : t<T) :
      I.surv t * reward t + I.surv (t+1)*potential (t+1) ≤ I.surv t * potential t := by
    have H := mul_le_mul_of_nonneg_left (step t ht) (nonneg t)
    rwa [mul_add, ← mul_assoc, link] at H
  have H := telescoping_prefix_bound T (fun t => I.surv t * reward t)
    (fun t => I.surv t * potential t) hh
  simpa only [finish, mul_zero, add_zero, start, surv0, one_mul] using H

#print axioms bellman_horizon_reduction
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace HighVarianceRM

private theorem factor_real {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} {f : Ω → A} {g : Ω → B} (h : IndepFun f g P)
    {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t) := by
  exact (congrArg ENNReal.toReal (h.measure_inter_preimage_eq_mul s t hs ht)).trans
    ENNReal.toReal_mul

theorem policy_survival_probability {R J : Type*} [Fintype J] [MeasurableSpace J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) (t : Fin T) : P.real {ω | t ≤ run.D ω} = I.surv t := by
  let L : Finset (Fin T) := Finset.univ.filter (fun k : Fin T => t ≤ k)
  let E (k : Fin T) : Set Ω := {ω | run.D ω = k}
  have hE (k : Fin T) : MeasurableSet (E k) :=
    run.measurable_D (measurableSet_singleton k)
  have hDis : Set.PairwiseDisjoint (↑L) E := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (hi.symm.trans hj)
  have hU : {ω | t ≤ run.D ω} = ⋃ k ∈ L, E k := by
    ext ω
    simp [L,E]
  rw [hU, measureReal_biUnion_finset hDis (fun k _ => hE k)]
  unfold Instance.surv
  exact Finset.sum_congr rfl (fun k _ => run.law_D k)

theorem policy_checkout_probability {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} (hy : I.Feasible y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) (t : Fin T) (j : J) :
    P.real {ω | run.avail t j ω = true ∧ run.req t ω = j} = θ * y t j := by
  have H := factor_real ((run.indep_req_avail t).comp measurable_id (measurable_pi_apply j))
    (measurableSet_singleton j) (measurableSet_singleton true)
  change P.real ({ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true}) =
    P.real {ω | run.req t ω = j} * P.real {ω | run.avail t j ω = true} at H
  rw [show {ω | run.avail t j ω = true ∧ run.req t ω = j} =
      {ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true} from by
        ext ω; exact and_comm, H,run.law_req,run.law_avail]
  by_cases hz : I.lam t j = 0
  · have hyz : y t j = 0 := le_antisymm (hz ▸ hy.le_lam t j) (hy.nonneg t j)
    simp [hz,hyz]
  · field_simp

theorem policy_sale_event_properties {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} (hy : I.Feasible y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) (t : Fin T) (j : J)
    (flag : (Fin T → J × (J → Bool)) → Bool)
    (hflag : ∀ ω, flag (fun k => (run.req k ω,fun a => run.avail k a ω)) = true ↔ run.G t j ω)
    (hind : IndepFun (fun ω => (run.req t ω,fun a => run.avail t a ω))
      (fun ω => flag (fun k => (run.req k ω,fun a => run.avail k a ω))) P) :
    MeasurableSet {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω} ∧
    P.real {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω} =
       I.surv t * (θ * y t j) * P.real {ω | run.G t j ω} := by
  let trace (ω : Ω) (k : Fin T) : J × (J → Bool) :=
    (run.req k ω,fun a => run.avail k a ω)
  let B : Set (J × (J → Bool)) := {p | p.2 j = true ∧ p.1 = j}
  let BC : Set (Fin T → J × (J → Bool)) := {p | p t ∈ B ∧ flag p = true}
  have htrace : Measurable trace :=
    measurable_pi_lambda _ (fun k => (run.measurable_req k).prodMk
      (measurable_pi_lambda _ (run.measurable_avail k)))
  have hB : MeasurableSet B := Set.to_countable B |>.measurableSet
  have hBC : MeasurableSet BC := Set.to_countable BC |>.measurableSet
  let E : Set Ω := {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω}
  have hE₁ : E = run.D ⁻¹' Set.Ici t ∩ trace ⁻¹' BC := by
    ext ω
    simp [E, BC, B, trace, hflag, and_assoc]
  have hE₂ : trace ⁻¹' BC = (fun ω => trace ω t) ⁻¹' B ∩ (flag ∘ trace) ⁻¹' {true} := by
    rfl
  change MeasurableSet E ∧ P.real E = _
  refine ⟨?_,?_⟩
  · rw [hE₁]
    exact (run.measurable_D measurableSet_Ici).inter (htrace hBC)
  · have hind' : IndepFun (fun ω => trace ω t) (flag ∘ trace) P := hind
    rw [hE₁, factor_real run.indep_D measurableSet_Ici hBC, hE₂,
      factor_real hind' hB (measurableSet_singleton true)]
    have hG : (flag ∘ trace) ⁻¹' {true} = {ω | run.G t j ω} := by
      ext ω
      exact hflag ω
    rw [hG]
    change P.real {ω | t ≤ run.D ω} *
      (P.real {ω | run.avail t j ω = true ∧ run.req t ω = j} * P.real {ω | run.G t j ω}) = _
    rw [policy_survival_probability I run t, policy_checkout_probability I hy run t j]
    ring

#print axioms policy_survival_probability
#print axioms policy_checkout_probability
#print axioms policy_sale_event_properties
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace HighVarianceRM
variable {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T)
  {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)

private theorem finite_comp_integrable {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (g : Ω → A) (hg : Measurable g) (f : A → ℝ) :
    Integrable (fun ω => f (g ω)) P := by
  apply Integrable.of_bound ((measurable_of_countable f).comp hg).aestronglyMeasurable
    (∑ a : A, ‖f a‖)
  exact ae_of_all _ (fun ω => Finset.single_le_sum (f := fun a => ‖f a‖)
    (fun a _ => norm_nonneg _) (Finset.mem_univ (g ω)))

private def tr (ω : Ω) (k : Fin T) : J × (J → Bool) :=
  (run.req k ω,fun a => run.avail k a ω)

private theorem tr_meas : Measurable (tr I run) :=
  measurable_pi_lambda _ (fun k => (run.measurable_req k).prodMk
    (measurable_pi_lambda _ (run.measurable_avail k)))

private theorem cap_tr (ω : Ω) (n : ℕ) :
    capacity_on_slices I (tr I run ω) n = run.X ω n :=
  capacity_on_slices_eq I run ω n

private noncomputable def pot (n : ℕ) (u : Fin T → J × (J → Bool)) : ℝ :=
  I.Jt n (capacity_on_slices I u n)

private noncomputable def rew (t : Fin T) (u : Fin T → J × (J → Bool)) : ℝ :=
  if (u t).2 (u t).1 = true ∧ I.Servable (capacity_on_slices I u t) (u t).1
  then I.f (u t).1 else 0

private noncomputable def branch (t : Fin T) (x : R → ℕ) (j : J) : ℝ :=
  if I.Servable x j then
    max (I.f j + I.rho t * I.Jt (t+1) (I.consume x j))
      (I.rho t * I.Jt (t+1) x)
  else I.rho t * I.Jt (t+1) x

private theorem pointwise_step (t : Fin T) (ω : Ω) :
    rew I t (tr I run ω) + I.rho t * pot I (t+1) (tr I run ω) ≤
      branch I t (run.X ω t) (run.req t ω) := by
  have ht := t.isLt
  have hX : capacity_on_slices I (tr I run ω) t = run.X ω t :=
    capacity_on_slices_eq I run ω t
  have hX' : capacity_on_slices I (tr I run ω) (t+1) = run.X ω (t+1) :=
    capacity_on_slices_eq I run ω (t+1)
  simp only [rew, pot, hX, hX', tr, branch, PolicyRun.X, dif_pos ht, Fin.eta]
  by_cases hs : I.Servable (run.X ω t) (run.req t ω)
  · by_cases ha : run.avail t (run.req t ω) ω = true
    · simp [hs, ha, le_max_left]
    · simp [hs, ha, le_max_right]
  · simp [hs]

private theorem integral_branch (t : Fin T) :
    (∫ ω, branch I t (run.X ω t) (run.req t ω) ∂P) =
    ∫ ω, pot I t (tr I run ω) ∂P := by
  let indicator (j : J) (a : J) : ℝ := if a = j then 1 else 0
  let b (j : J) (x : R → ℕ) := branch I t x j
  have hi (j : J) : Measurable (indicator j) := measurable_of_countable _
  have hb (j : J) : Measurable (b j) := measurable_of_countable _
  have hx : Measurable (fun ω => run.X ω t) := by
    have H := (measurable_of_countable (capacity_on_slices I · t)).comp (tr_meas I run)
    simpa only [Function.comp_def, cap_tr] using H
  have hj (j : J) :
      IndepFun (fun ω => indicator j (run.req t ω)) (fun ω => b j (run.X ω t)) P := by
    have H := (capacity_independent_current I run t j).comp
      ((hi j).comp measurable_fst) (hb j)
    exact H
  have hmean (j : J) : (∫ ω, indicator j (run.req t ω) ∂P) = I.lam t j := by
    rw [← run.law_req t j]
    have hm : MeasurableSet {ω | run.req t ω = j} :=
      run.measurable_req t (measurableSet_singleton j)
    rw [show (fun ω => indicator j (run.req t ω)) =
      ({ω | run.req t ω = j} : Set Ω).indicator (fun _ => (1 : ℝ)) from by
        funext ω; by_cases h : run.req t ω = j <;> simp [indicator, Set.indicator, h]]
    rw [integral_indicator_const _ hm]
    simp
  have hs (ω : Ω) : branch I t (run.X ω t) (run.req t ω) =
      ∑ j, indicator j (run.req t ω) * b j (run.X ω t) := by
    rw [Finset.sum_eq_single (run.req t ω)]
    · simp [indicator, b]
    · intro j _ hj
      simp [indicator, Ne.symm hj]
    · simp
  have hpot (ω : Ω) : pot I t (tr I run ω) =
      ∑ j, I.lam t j * b j (run.X ω t) := by
    simp only [pot, cap_tr]
    rw [Instance.Jt]
    simp only [dif_pos t.isLt, Fin.eta]
    rfl
  have hbi (j : J) : Integrable (fun ω => b j (run.X ω t)) P := by
    have H := finite_comp_integrable (P := P) (tr I run) (tr_meas I run)
      (fun u => b j (capacity_on_slices I u t))
    simpa only [cap_tr, tr] using H
  have hprod (j : J) : Integrable (fun ω => indicator j (run.req t ω) * b j (run.X ω t)) P := by
    have H := finite_comp_integrable (P := P) (tr I run) (tr_meas I run)
      (fun u => indicator j (u t).1 * b j (capacity_on_slices I u t))
    simpa only [cap_tr, tr] using H
  simp only [hs, hpot]
  rw [integral_finsetSum _ (fun j _ => hprod j),
    integral_finsetSum _ (fun j _ => (hbi j).const_mul (I.lam t j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hj j).integral_fun_mul_eq_mul_integral
      ((hi j).comp (run.measurable_req t)).aestronglyMeasurable
      ((hb j).comp hx).aestronglyMeasurable, hmean, integral_const_mul]

theorem expected_bellman_step (t : Fin T) :
    (∫ ω, rew I t (tr I run ω) ∂P) +
      I.rho t * (∫ ω, pot I (t+1) (tr I run ω) ∂P) ≤
      ∫ ω, pot I t (tr I run ω) ∂P := by
  have hr := finite_comp_integrable (P := P) (tr I run) (tr_meas I run) (rew I t)
  have hp := finite_comp_integrable (P := P) (tr I run) (tr_meas I run) (pot I (t+1))
  have hb := finite_comp_integrable (P := P) (tr I run) (tr_meas I run)
    (fun u => branch I t (capacity_on_slices I u t) (u t).1)
  simp only [cap_tr, tr] at hb
  rw [← integral_branch I run t, ← integral_const_mul, ← integral_add hr (hp.const_mul _)]
  exact integral_mono (hr.add (hp.const_mul _)) hb (pointwise_step I run t)

#print axioms expected_bellman_step
end HighVarianceRM
namespace HighVarianceRM
variable {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T)
  {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)

private noncomputable def live (t d : Fin T) : ℝ := if t ≤ d then 1 else 0

private theorem expected_live (t : Fin T) :
    (∫ ω, live t (run.D ω) ∂P) = I.surv t := by
  rw [← policy_survival_probability I run t]
  have hm : MeasurableSet {ω | t ≤ run.D ω} :=
    run.measurable_D measurableSet_Ici
  rw [show (fun ω => live t (run.D ω)) =
    ({ω | t ≤ run.D ω} : Set Ω).indicator (fun _ => (1 : ℝ)) from by
      funext ω; by_cases h : t ≤ run.D ω <;> simp [live, Set.indicator, h]]
  rw [integral_indicator_const _ hm]
  simp

private theorem revenue_expectation (t : Fin T) :
    (∫ ω, live t (run.D ω) * rew I t (tr I run ω) ∂P) =
      I.surv t * (∫ ω, rew I t (tr I run ω) ∂P) := by
  have hl : Measurable (live t) := measurable_of_countable _
  have hr : Measurable (rew I t) := measurable_of_countable _
  have H := run.indep_D.comp hl hr
  have h : IndepFun (fun ω => live t (run.D ω)) (fun ω => rew I t (tr I run ω)) P := H
  rw [h.integral_fun_mul_eq_mul_integral (hl.comp run.measurable_D).aestronglyMeasurable
    (hr.comp (tr_meas I run)).aestronglyMeasurable, expected_live I run t]

private theorem revenue_integral :
    run.JApp = ∑ t : Fin T, I.surv t * (∫ ω, rew I t (tr I run ω) ∂P) := by
  have hp (ω : Ω) : run.revenue ω =
      ∑ t : Fin T, live t (run.D ω) * rew I t (tr I run ω) := by
    unfold PolicyRun.revenue
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single (run.req t ω)]
    · simp only [rew, live, cap_tr, tr, PolicyRun.G, true_and, and_true]
      by_cases hd : t ≤ run.D ω <;>
        by_cases ha : run.avail t (run.req t ω) ω = true <;>
        by_cases hs : I.Servable (run.X ω t) (run.req t ω) <;>
        simp [hd, ha, hs]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hi (t : Fin T) : Integrable (fun ω => live t (run.D ω) * rew I t (tr I run ω)) P :=
    finite_comp_integrable (P := P) (fun ω => (run.D ω,tr I run ω))
      (run.measurable_D.prodMk (tr_meas I run)) (fun u => live t u.1 * rew I t u.2)
  unfold PolicyRun.JApp
  simp only [hp]
  rw [integral_finsetSum _ (fun t _ => hi t)]
  exact Finset.sum_congr rfl (fun t _ => revenue_expectation I run t)

end HighVarianceRM

namespace HighVarianceRM

/-- **The dynamic program dominates the approximate policy:** `J₁(c) ≥ J_App(c)`. Bai et al.,
*Fluid Approximations for Revenue Management under High-Variance Demand*, Management Science,
doi:10.1287/mnsc.2023.4769, §5, p. 12, and proof of Theorem 5.1, last sentence, p. 23.

**Formalization Note** `J1` is the value of the dynamic program, not a supremum over policies, so
this is a theorem relating a backward recursion to an expectation over a sample path. It holds for
every `θ` and `y`: a run only asks that its probabilities be probabilities. -/
theorem approx_le_optimal {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) :
    run.JApp ≤ I.J1 := by
  let reward (n : ℕ) : ℝ :=
    if h : n < T then ∫ ω, rew I ⟨n,h⟩ (tr I run ω) ∂P else 0
  let potential (n : ℕ) : ℝ := ∫ ω, pot I n (tr I run ω) ∂P
  have start : potential 0 = I.J1 := by
    simp [potential, pot, capacity_on_slices, Instance.J1]
  have finish : potential T = 0 := by
    have h (x : R → ℕ) : I.Jt T x = 0 := by rw [Instance.Jt]; simp
    simp [potential, pot, h]
  have step (n : ℕ) (hn : n < T) :
      reward n + I.rho n * potential (n+1) ≤ potential n := by
    simpa [reward, potential, hn] using expected_bellman_step I run ⟨n,hn⟩
  have H := bellman_horizon_reduction I reward potential start finish step
  rw [revenue_integral I run]
  calc
    (∑ t : Fin T, I.surv t * (∫ ω, rew I t (tr I run ω) ∂P)) =
        ∑ t : Fin T, I.surv (t : ℕ) * reward t := by
      apply Finset.sum_congr rfl
      intro t _
      simp [reward, t.isLt]
    _ = ∑ n ∈ Finset.range T, I.surv n * reward n :=
      Fin.sum_univ_eq_sum_range (fun n : ℕ => I.surv n * reward n) T
    _ ≤ I.J1 := H

#print axioms approx_le_optimal
end HighVarianceRM

open MeasureTheory ProbabilityTheory HighVarianceRM
open scoped Classical

theorem solution {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) :
    run.JApp ≤ I.J1 :=
  approx_le_optimal I run

#print axioms solution
