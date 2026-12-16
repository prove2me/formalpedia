-- Prove2me | solution 1 for CalendarDependentRM.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T17:48:29.733491+00:00
-- url     : https://prove2.me/submissions/dc545f12-aab7-4d7b-af92-13ad6075a5cf

import Mathlib
import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun
import Theorems.hex_dd.hex_b8.Thm_CalendarDependentRM_lemma_J_4
import Theorems.hex_f6.hex_1a.Thm_CalendarDependentRM_lemma_5_1
import Theorems.hex_0e.hex_d2.Thm_CalendarDependentRM_lemma_5_2

open MeasureTheory ProbabilityTheory
open scoped Classical
open CalendarDependentRM

namespace Lemma53Aux

lemma discrete_of_fintype_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : DiscreteMeasurableSpace α :=
  ⟨fun s => s.toFinite.measurableSet⟩

lemma integral_comp_finite {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {f : Ω → α} (hf : Measurable f) (φ : α → ℝ) :
    ∫ ω, φ (f ω) ∂P = ∑ a : α, φ a * P.real {ω | f ω = a} := by
  have hpart : (Set.univ : Set Ω) = ⋃ a ∈ (Finset.univ : Finset α), {ω | f ω = a} := by
    ext ω; simp
  have hmeas : ∀ a : α, MeasurableSet {ω | f ω = a} := fun a =>
    hf (MeasurableSet.of_discrete (s := {a}))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α) : Set α)
      (fun a => {ω | f ω = a}) := fun a₁ _ a₂ _ hne =>
    Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  rw [← setIntegral_univ, hpart,
    integral_biUnion_finset Finset.univ (fun a _ => hmeas a) hdisj]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hcongr : ∫ ω in {ω | f ω = a}, φ (f ω) ∂P = ∫ _ω in {ω | f ω = a}, φ a ∂P :=
      setIntegral_congr_fun (hmeas a) fun ω hω => by change f ω = a at hω; rw [hω]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  · intro a _
    have hcongr : IntegrableOn (fun ω => φ (f ω)) {ω | f ω = a} P ↔
        IntegrableOn (fun _ => φ a) {ω | f ω = a} P :=
      integrableOn_congr_fun (fun ω hω => by change f ω = a at hω; rw [hω]) (hmeas a)
    rw [hcongr]
    exact integrableOn_const

lemma integral_mul_of_measure_inter {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g)
    (hfac : ∀ a b, P ({ω | f ω = a} ∩ {ω | g ω = b}) = P {ω | f ω = a} * P {ω | g ω = b})
    (φ : α → ℝ) (ψ : β → ℝ) :
    ∫ ω, φ (f ω) * ψ (g ω) ∂P = (∫ ω, φ (f ω) ∂P) * (∫ ω, ψ (g ω) ∂P) := by
  have hprod : ∫ ω, φ (f ω) * ψ (g ω) ∂P =
      ∑ p : α × β, (φ p.1 * ψ p.2) * P.real {ω | (f ω, g ω) = p} :=
    integral_comp_finite (hf.prodMk hg) (fun p => φ p.1 * ψ p.2)
  rw [hprod, integral_comp_finite hf φ, integral_comp_finite hg ψ, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hset : {ω | (f ω, g ω) = (a, b)} = {ω | f ω = a} ∩ {ω | g ω = b} := by
    ext ω; simp [Prod.ext_iff]
  have hmeas_eq : P.real {ω | (f ω, g ω) = (a, b)} =
      P.real {ω | f ω = a} * P.real {ω | g ω = b} := by
    rw [hset]
    unfold Measure.real
    rw [hfac a b, ENNReal.toReal_mul]
  rw [hmeas_eq]
  ring

section PolicyRunHelpers

variable {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

abbrev Slice (J : Type*) (T : ℕ) := J × (J → Fin T → Bool)

def sliceVar (run : PolicyRun I γ x P) (s : Fin K × Fin T) (ω : Ω) : Slice J T :=
  (run.req s.1 s.2 ω, fun j q => run.will s.1 s.2 j q ω)

def Dvec (run : PolicyRun I γ x P) (ω : Ω) : Fin K → Fin T :=
  fun r => run.D r ω

def allSlices (run : PolicyRun I γ x P) (ω : Ω) : (Fin K × Fin T) → Slice J T :=
  fun s => sliceVar run s ω

omit [MeasurableSingletonClass J] in
lemma measurable_sliceVar (run : PolicyRun I γ x P) (s : Fin K × Fin T) :
    Measurable (sliceVar run s) :=
  (run.measurable_req s.1 s.2).prodMk
    (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun q => run.measurable_will s.1 s.2 j q)

omit [MeasurableSingletonClass J] in
lemma measurable_Dvec (run : PolicyRun I γ x P) : Measurable (Dvec run) :=
  measurable_pi_lambda _ fun r => run.measurable_D r

omit [MeasurableSingletonClass J] in
lemma measurable_allSlices (run : PolicyRun I γ x P) : Measurable (allSlices run) :=
  measurable_pi_lambda _ fun s => measurable_sliceVar run s

noncomputable def Nfun (I : Instance R J K T) (i : R) (p : Fin T) (sl : Slice J T) : ℝ :=
  if i ∈ I.A sl.1 ∧ sl.2 sl.1 p = true then 1 else 0

lemma measureReal_req_will (run : PolicyRun I γ x P) (hx : I.Feasible x)
    (ℓ : Fin K) (s p : Fin T) (j : J) :
    P.real ({ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true}) = γ * x ℓ j s p := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  have hpre1 : {ω | run.req ℓ s ω = j} = (run.req ℓ s) ⁻¹' {j} := rfl
  have hpre2 : {ω | run.will ℓ s j p ω = true} =
      (fun ω j' q' => run.will ℓ s j' q' ω) ⁻¹' {w | w j p = true} := rfl
  rw [hpre1, hpre2]
  unfold Measure.real
  rw [(run.indep_req_will ℓ s).measure_inter_preimage_eq_mul _ _
    MeasurableSet.of_discrete MeasurableSet.of_discrete, ENNReal.toReal_mul]
  change P.real {ω | run.req ℓ s ω = j} * P.real {ω | run.will ℓ s j p ω = true} = γ * x ℓ j s p
  rw [run.law_req, run.law_will]
  by_cases hlam : I.lam ℓ s j = 0
  · have hx0 : x ℓ j s p = 0 := le_antisymm (hlam ▸ hx.le_lam ℓ j s p) (hx.nonneg ℓ j s p)
    simp [hlam, hx0]
  · field_simp [hlam]

lemma integral_N (run : PolicyRun I γ x P) (hx : I.Feasible x)
    (i : R) (ℓ : Fin K) (s p : Fin T) :
    ∫ ω, run.N i ℓ s p ω ∂P = I.meanN γ x i ℓ s p := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  let E1 : Set Ω := {ω | run.N i ℓ s p ω = 1}
  have hE1_meas : MeasurableSet E1 := by
    have : E1 = (sliceVar run (ℓ, s)) ⁻¹' {sl | Nfun I i p sl = 1} := rfl
    rw [this]; exact measurable_sliceVar run (ℓ, s) MeasurableSet.of_discrete
  have hN_eq : run.N i ℓ s p = E1.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    unfold PolicyRun.N
    by_cases hc : i ∈ I.A (run.req ℓ s ω) ∧ run.will ℓ s (run.req ℓ s ω) p ω = true
    · have hmem : ω ∈ E1 := by simp [E1, PolicyRun.N, hc]
      rw [if_pos hc, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ E1 := by simp [E1, PolicyRun.N, hc]
      rw [if_neg hc, Set.indicator_of_notMem hnot]
  rw [hN_eq, integral_indicator_const _ hE1_meas, smul_eq_mul, mul_one]
  have hEq : E1 =
      ⋃ j ∈ Finset.univ.filter (fun j : J => i ∈ I.A j),
        ({ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true}) := by
    ext ω
    simp only [E1, Set.mem_setOf_eq, PolicyRun.N, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff]
    constructor
    · intro h
      by_cases hc : i ∈ I.A (run.req ℓ s ω) ∧ run.will ℓ s (run.req ℓ s ω) p ω = true
      · exact ⟨run.req ℓ s ω, hc.1, rfl, hc.2⟩
      · simp [hc] at h
    · rintro ⟨j, hj, hreq, hwill⟩
      rw [hreq, if_pos ⟨hj, hwill⟩]
  rw [hEq, measureReal_biUnion_finset]
  · unfold Instance.meanN Instance.a
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i ∈ I.A j
    · simp [hj, measureReal_req_will run hx ℓ s p j]
    · simp [hj]
  · intro j₁ _ j₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.1.symm.trans h2.1)
  · intro j _
    exact (run.measurable_req ℓ s (MeasurableSet.of_discrete (s := {j}))).inter
      (run.measurable_will ℓ s j p (MeasurableSet.of_discrete (s := {true})))

lemma integral_prod_slices (run : PolicyRun I γ x P)
    (S : Finset (Fin K × Fin T)) (g : Fin K × Fin T → Slice J T → ℝ) :
    ∫ ω, ∏ u ∈ S, g u (sliceVar run u ω) ∂P =
      ∏ u ∈ S, ∫ ω, g u (sliceVar run u ω) ∂P := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj : Disjoint ({a} : Finset (Fin K × Fin T)) S := by simp [ha]
    have hind_raw := run.indep_slices.indepFun_finset {a} S hdisj
      (fun u => measurable_sliceVar run u)
    let f₁ : ({u : Fin K × Fin T // u ∈ ({a} : Finset _)} → Slice J T) → Slice J T :=
      fun h => h ⟨a, Finset.mem_singleton_self a⟩
    have hind : IndepFun (sliceVar run a) (fun ω (u : {u // u ∈ S}) => sliceVar run u.1 ω) P :=
      hind_raw.comp (measurable_of_finite f₁) (measurable_of_finite id)
    have hmeas1 : Measurable (sliceVar run a) := measurable_sliceVar run a
    have hmeas2 : Measurable (fun ω (u : {u // u ∈ S}) => sliceVar run u.1 ω) :=
      measurable_pi_lambda _ fun u => measurable_sliceVar run u.1
    let ψ : ({u : Fin K × Fin T // u ∈ S} → Slice J T) → ℝ :=
      fun h => ∏ u : {u // u ∈ S}, g u.1 (h u)
    have hprod_eq : ∀ ω, ∏ u ∈ S, g u (sliceVar run u ω) =
        ψ (fun u : {u // u ∈ S} => sliceVar run u.1 ω) := fun ω =>
      (Finset.prod_coe_sort S (fun u => g u (sliceVar run u ω))).symm
    simp_rw [hprod_eq]
    rw [integral_mul_of_measure_inter hmeas1 hmeas2
      (fun x1 x2 => hind.measure_inter_preimage_eq_mul {x1} {x2}
        MeasurableSet.of_discrete MeasurableSet.of_discrete) (g a) ψ]
    simp_rw [← hprod_eq]
    rw [ih]

/-- Step (b'): MGF bound for the stage-`k` centered sum using Lemma J.4. -/
lemma mgf_stage_k_centered (run : PolicyRun I γ x P) (hx : I.Feasible x)
    (i : R) (k : Fin K) (t q : Fin T) {lamb : ℝ} (hl : lamb ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, Real.exp (lamb * ∑ s ∈ Finset.Iic t, (run.N i k s q ω - I.meanN γ x i k s q)) ∂P ≤
      Real.exp (γ * (I.c i : ℝ) * lamb ^ 2) := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  let S : Finset (Fin K × Fin T) := (Finset.Iic t).map
    ⟨fun s => (k, s), fun s₁ s₂ h => by simpa using h⟩
  let g : Fin K × Fin T → Slice J T → ℝ := fun u sl =>
    Real.exp (lamb * (Nfun I i q sl - I.meanN γ x i u.1 u.2 q))
  have hprod : ∀ ω, Real.exp (lamb * ∑ s ∈ Finset.Iic t, (run.N i k s q ω - I.meanN γ x i k s q)) =
      ∏ u ∈ S, g u (sliceVar run u ω) := fun ω => by
    rw [Finset.mul_sum, Real.exp_sum]
    dsimp [S]
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun s _ => rfl
  simp_rw [hprod]
  rw [integral_prod_slices run S g]
  have hle : ∏ u ∈ S, ∫ ω, g u (sliceVar run u ω) ∂P ≤
      ∏ u ∈ S, Real.exp (I.meanN γ x i u.1 u.2 q * lamb ^ 2) := by
    refine Finset.prod_le_prod (fun u _ => integral_nonneg fun ω => le_of_lt (Real.exp_pos _))
      fun u _ => ?_
    have hZm : Measurable (run.N i u.1 u.2 q) :=
      (measurable_of_finite (Nfun I i q)).comp (measurable_sliceVar run u)
    have hZ : ∀ᵐ ω ∂P, run.N i u.1 u.2 q ω = 0 ∨ run.N i u.1 u.2 q ω = 1 :=
      Filter.Eventually.of_forall fun ω => by unfold PolicyRun.N; split_ifs <;> simp
    have hμ : ∫ ω, run.N i u.1 u.2 q ω ∂P = I.meanN γ x i u.1 u.2 q :=
      integral_N run hx i u.1 u.2 q
    exact CalendarDependentRM.lemma_J_4 hZm hZ hμ hl
  calc ∏ u ∈ S, ∫ ω, g u (sliceVar run u ω) ∂P
      ≤ ∏ u ∈ S, Real.exp (I.meanN γ x i u.1 u.2 q * lamb ^ 2) := hle
    _ = Real.exp (∑ u ∈ S, I.meanN γ x i u.1 u.2 q * lamb ^ 2) := (Real.exp_sum _ _).symm
    _ = Real.exp ((∑ s ∈ Finset.Iic t, I.meanN γ x i k s q) * lamb ^ 2) := by
        congr 1; dsimp [S]; rw [Finset.sum_map, ← Finset.sum_mul]; rfl
    _ ≤ Real.exp (γ * (I.c i : ℝ) * lamb ^ 2) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (sq_nonneg lamb))
        have hcap := hx.capacity i k t q
        have hprev_nn : 0 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) * x ℓ j s p := by
          refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun s _ =>
            Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => ?_
          have hprob_nn : ∀ E, 0 ≤ I.chain.prob E := fun E =>
            Finset.sum_nonneg fun d _ => by
              split_ifs
              · exact Finset.prod_nonneg fun r _ => I.chain.trans_nonneg r _ _
              · exact le_rfl
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (hprob_nn _) (hprob_nn _))) (hx.nonneg ℓ j s p)
        have hcur_le : ∑ s ∈ Finset.Iic t, ∑ j : J, (I.a i j : ℝ) * x k j s q ≤ (I.c i : ℝ) := by
          linarith
        have hmean_eq : ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q =
            γ * ∑ s ∈ Finset.Iic t, ∑ j : J, (I.a i j : ℝ) * x k j s q := by
          unfold Instance.meanN
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmean_eq]
        exact mul_le_mul_of_nonneg_left hcur_le run.gamma_mem.1

/-- Independence of `(D, slices before stage k)` from `slices at stage k`. -/
lemma indep_factor_stage_k (run : PolicyRun I γ x P)
    (i : R) (k : Fin K) (t q : Fin T) (lamb : ℝ) (hE_ne : P {ω | run.Dprev k ω = q} ≠ 0) :
    ∫ ω, Real.exp (lamb * (run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω))
        ∂(ProbabilityTheory.cond P {ω | run.Dprev k ω = q}) =
      (∫ ω, Real.exp (lamb * ∑ s ∈ Finset.Iic t, (run.N i k s q ω - I.meanN γ x i k s q)) ∂P) *
      (∫ ω, Real.exp (lamb * (run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q))
        ∂(ProbabilityTheory.cond P {ω | run.Dprev k ω = q})) := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  set E : Set Ω := {ω | run.Dprev k ω = q}
  have hE_meas : MeasurableSet E := by
    have : E = (Dvec run) ⁻¹' {d | I.chain.prev d k = q} := rfl
    rw [this]; exact measurable_Dvec run MeasurableSet.of_discrete
  set μ_cur : ℝ := ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q
  let S_prev : Finset (Fin K × Fin T) := Finset.univ.filter (fun u : Fin K × Fin T => (u.1 : ℕ) < (k : ℕ))
  let S_curr : Finset (Fin K × Fin T) := Finset.univ.filter (fun u : Fin K × Fin T => u.1 = k)
  have hdisj : Disjoint S_prev S_curr := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [S_prev, S_curr, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    rw [hu2] at hu1
    exact lt_irrefl _ hu1
  let X_sl_prev : Ω → ({u // u ∈ S_prev} → Slice J T) := fun ω u => sliceVar run u.1 ω
  let X_sl_curr : Ω → ({u // u ∈ S_curr} → Slice J T) := fun ω u => sliceVar run u.1 ω
  let X_prev : Ω → (Fin K → Fin T) × ({u // u ∈ S_prev} → Slice J T) :=
    fun ω => (Dvec run ω, X_sl_prev ω)
  have hmeas_sl_prev : Measurable X_sl_prev :=
    measurable_pi_lambda _ fun u => measurable_sliceVar run u.1
  have hmeas_sl_curr : Measurable X_sl_curr :=
    measurable_pi_lambda _ fun u => measurable_sliceVar run u.1
  have hmeas_prev : Measurable X_prev := (measurable_Dvec run).prodMk hmeas_sl_prev
  have hind_slices := run.indep_slices.indepFun_finset S_prev S_curr hdisj
    (fun u => measurable_sliceVar run u)
  have hfac : ∀ (p : (Fin K → Fin T) × ({u // u ∈ S_prev} → Slice J T))
      (b : {u // u ∈ S_curr} → Slice J T),
      P ({ω | X_prev ω = p} ∩ {ω | X_sl_curr ω = b}) =
        P {ω | X_prev ω = p} * P {ω | X_sl_curr ω = b} := by
    rintro ⟨d, a⟩ b
    have h1 : {ω | X_prev ω = (d, a)} ∩ {ω | X_sl_curr ω = b} =
        (Dvec run) ⁻¹' {d} ∩ (allSlices run) ⁻¹'
          {sl | (fun u : {u // u ∈ S_prev} => sl u.1) = a ∧ (fun u : {u // u ∈ S_curr} => sl u.1) = b} := by
      ext ω; simp [X_prev, X_sl_prev, X_sl_curr, allSlices, Prod.ext_iff, and_assoc]
    have h2 : (allSlices run) ⁻¹'
          {sl | (fun u : {u // u ∈ S_prev} => sl u.1) = a ∧ (fun u : {u // u ∈ S_curr} => sl u.1) = b} =
        X_sl_prev ⁻¹' {a} ∩ X_sl_curr ⁻¹' {b} := by
      ext ω; simp [X_sl_prev, X_sl_curr, allSlices]
    have h3 : {ω | X_prev ω = (d, a)} =
        (Dvec run) ⁻¹' {d} ∩ (allSlices run) ⁻¹' {sl | (fun u : {u // u ∈ S_prev} => sl u.1) = a} := by
      ext ω; simp [X_prev, X_sl_prev, allSlices, Prod.ext_iff]
    have hind_D : IndepFun (Dvec run) (allSlices run) P := run.indep_D
    have hind_sl : IndepFun X_sl_prev X_sl_curr P := hind_slices
    rw [h1, hind_D.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete,
        h2, hind_sl.measure_inter_preimage_eq_mul {a} {b} MeasurableSet.of_discrete MeasurableSet.of_discrete,
        ← mul_assoc]
    rw [h3, hind_D.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete]
    rfl
  let U_fun : (Fin K → Fin T) × ({u // u ∈ S_prev} → Slice J T) → ℝ := fun p =>
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∑ s : Fin T, ∑ p' : Fin T,
      if h : (ℓ : ℕ) < (k : ℕ) then
        if I.chain.reach ℓ s p' p.1 then
          Nfun I i p' (p.2 ⟨(ℓ, s), by simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and]; exact h⟩)
        else 0
      else 0
  let S_fun : ({u // u ∈ S_curr} → Slice J T) → ℝ := fun b =>
    ∑ s ∈ Finset.Iic t, Nfun I i q (b ⟨(k, s), by simp [S_curr]⟩)
  have hU_eq : ∀ ω, run.U i (k : ℕ) ω = U_fun (X_prev ω) := fun ω => by
    unfold PolicyRun.U
    dsimp [U_fun, X_prev, X_sl_prev]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p' _ => ?_
    rw [if_pos hℓ]
    have hmem : ω ∈ run.Psi ℓ s p' ↔ I.chain.reach ℓ s p' (Dvec run ω) := Iff.rfl
    have hN : run.N i ℓ s p' ω = Nfun I i p' (sliceVar run (ℓ, s) ω) := rfl
    by_cases h1 : I.chain.reach ℓ s p' (Dvec run ω)
    · rw [if_pos (hmem.mpr h1), if_pos h1, hN]
    · rw [if_neg (fun h => h1 (hmem.mp h)), if_neg h1]
  have hS_eq : ∀ ω, (∑ s ∈ Finset.Iic t, run.N i k s q ω) = S_fun (X_sl_curr ω) := fun ω => by
    dsimp [S_fun, X_sl_curr]
    refine Finset.sum_congr rfl fun s _ => rfl
  let φ : (Fin K → Fin T) × ({u // u ∈ S_prev} → Slice J T) → ℝ := fun p =>
    (if I.chain.prev p.1 k = q then (1 : ℝ) else 0) * Real.exp (lamb * (U_fun p + μ_cur))
  let ψ : ({u // u ∈ S_curr} → Slice J T) → ℝ := fun b =>
    Real.exp (lamb * (S_fun b - μ_cur))
  have hcond : ProbabilityTheory.cond P E = (P E)⁻¹ • P.restrict E := rfl
  rw [hcond, integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, smul_eq_mul]
  have hLHS : ∫ ω in E, Real.exp (lamb * (run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω)) ∂P =
      ∫ ω, φ (X_prev ω) * ψ (X_sl_curr ω) ∂P := by
    rw [← integral_indicator hE_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp [φ, ψ]
    rw [← hU_eq ω, ← hS_eq ω]
    by_cases hE : ω ∈ E
    · have hprev : I.chain.prev (Dvec run ω) k = q := hE
      rw [Set.indicator_of_mem hE, if_pos hprev, one_mul, ← Real.exp_add]
      congr 1; ring
    · have hprev : ¬ I.chain.prev (Dvec run ω) k = q := hE
      rw [Set.indicator_of_notMem hE, if_neg hprev, zero_mul, zero_mul]
  have hRHS1 : ∫ ω, ψ (X_sl_curr ω) ∂P =
      ∫ ω, Real.exp (lamb * ∑ s ∈ Finset.Iic t, (run.N i k s q ω - I.meanN γ x i k s q)) ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp [ψ]
    rw [← hS_eq ω, Finset.sum_sub_distrib]
  have hRHS2 : ∫ ω, φ (X_prev ω) ∂P =
      ∫ ω in E, Real.exp (lamb * (run.U i (k : ℕ) ω + μ_cur)) ∂P := by
    rw [← integral_indicator hE_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp [φ]
    rw [← hU_eq ω]
    by_cases hE : ω ∈ E
    · have hprev : I.chain.prev (Dvec run ω) k = q := hE
      rw [Set.indicator_of_mem hE, if_pos hprev, one_mul]
    · have hprev : ¬ I.chain.prev (Dvec run ω) k = q := hE
      rw [Set.indicator_of_notMem hE, if_neg hprev, zero_mul]
  rw [hLHS, integral_mul_of_measure_inter hmeas_prev hmeas_sl_curr hfac φ ψ, hRHS1, hRHS2]
  ring

lemma ae_M_one_eq_V (run : PolicyRun I γ x P) (i : R) (m : ℕ) :
    ∀ᵐ ω ∂P, run.M i m 1 ω = run.V i m ω := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  have hgood : ∀ᵐ ω ∂P, 0 < I.chain.pathProb (Dvec run ω) := by
    rw [ae_iff]
    have hsub : {ω | ¬ 0 < I.chain.pathProb (Dvec run ω)} ⊆
        ⋃ d ∈ Finset.univ.filter (fun d : Fin K → Fin T => I.chain.pathProb d = 0),
          {ω | Dvec run ω = d} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, not_lt] at hω
      have hnn : 0 ≤ I.chain.pathProb (Dvec run ω) :=
        Finset.prod_nonneg fun r _ => I.chain.trans_nonneg r _ _
      have h0 : I.chain.pathProb (Dvec run ω) = 0 := le_antisymm hω hnn
      simp [h0]
    refine measure_mono_null hsub ?_
    rw [measure_biUnion_finset]
    · simp only [Finset.sum_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hd
      have hreal : P.real {ω | Dvec run ω = d} = 0 := by
        have hset : {ω | Dvec run ω = d} = {ω | ∀ r, run.D r ω = d r} := by
          ext ω; simp [Dvec, funext_iff]
        rw [hset, run.law_D d, hd]
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top P _)
    · intro d₁ _ d₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
    · intro d _
      exact measurable_Dvec run (MeasurableSet.of_discrete (s := {d}))
  filter_upwards [hgood] with ω hωpos
  unfold PolicyRun.M
  set F : Set Ω := {ω' | ∀ r : Fin K, 1 ≤ (r : ℕ) + 1 → (r : ℕ) + 1 ≤ m → run.D r ω' = run.D r ω}
  have hF_meas : MeasurableSet F := by
    have : F = (Dvec run) ⁻¹' {d | ∀ r : Fin K, 1 ≤ (r : ℕ) + 1 → (r : ℕ) + 1 ≤ m → d r = Dvec run ω r} := rfl
    rw [this]; exact measurable_Dvec run MeasurableSet.of_discrete
  have hF_pos : 0 < P.real F := by
    have hsub : {ω' | ∀ r, run.D r ω' = Dvec run ω r} ⊆ F := fun ω' hω' r _ _ => hω' r
    calc (0 : ℝ) < I.chain.pathProb (Dvec run ω) := hωpos
      _ = P.real {ω' | ∀ r, run.D r ω' = Dvec run ω r} := (run.law_D (Dvec run ω)).symm
      _ ≤ P.real F := measureReal_mono hsub
  have hV_const : ∀ ω' ∈ F, run.V i m ω' = run.V i m ω := fun ω' hω' => by
    unfold PolicyRun.V
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
    have hDℓ : run.D ℓ ω' = run.D ℓ ω := hω' ℓ (by omega) (by omega)
    have hDprev : run.Dprev ℓ ω' = run.Dprev ℓ ω := by
      unfold PolicyRun.Dprev DemandChain.prev
      split_ifs with h0
      · rfl
      · exact hω' ⟨(ℓ : ℕ) - 1, by omega⟩ (by omega) (by show (ℓ : ℕ) - 1 + 1 ≤ m; omega)
    have hmem : ω' ∈ run.Psi ℓ s p ↔ ω ∈ run.Psi ℓ s p := by
      unfold PolicyRun.Psi
      simp only [Set.mem_setOf_eq, hDℓ, hDprev]
    simp [hmem]
  have hcond : ProbabilityTheory.cond P F = (P F)⁻¹ • P.restrict F := rfl
  rw [hcond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [setIntegral_congr_fun hF_meas hV_const, setIntegral_const, smul_eq_mul]
  change (P.real F)⁻¹ * (P.real F * run.V i m ω) = run.V i m ω
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hF_pos), one_mul]

end PolicyRunHelpers

end Lemma53Aux

theorem solution {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {K T : ℕ} {I : Instance R J K T} {ε : ℝ} (hε : 0 < ε) (hmin : I.chain.Minorized ε) {γ : ℝ}
    {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.Feasible x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) (k : Fin K) (i : R) (t q : Fin T)
    {lamb : ℝ} (hl : lamb ∈ Set.Icc (0 : ℝ) 1) :
    (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) ≤
      Real.exp (((I.c i : ℝ) + (3 / ε ^ 6) * ((k : ℕ) : ℝ)) * lamb ^ 2 -
        (1 - γ) * (I.c i : ℝ) * lamb) := by
  have : DiscreteMeasurableSpace J := Lemma53Aux.discrete_of_fintype_singleton
  set E : Set Ω := {ω | run.Dprev k ω = q}
  set Q := ProbabilityTheory.cond P E
  by_cases hE0 : P E = 0
  · have hQ0 : Q = 0 := by
      simp [Q, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hE0]
    rw [hQ0]
    simp only [Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
    exact le_of_lt (Real.exp_pos _)
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hE0
  -- Measurability and integrability of exp(lamb * Z) under Q
  let Z : Ω → ℝ := fun ω => run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω
  have hZ_finite : ∃ f : (Fin K → Fin T) × ((Fin K × Fin T) → Lemma53Aux.Slice J T) → ℝ,
      ∀ ω, Z ω = f (Lemma53Aux.Dvec run ω, Lemma53Aux.allSlices run ω) := by
    refine ⟨fun p =>
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∑ s : Fin T, ∑ p' : Fin T,
        if I.chain.reach ℓ s p' p.1 then Lemma53Aux.Nfun I i p' (p.2 (ℓ, s)) else 0) +
      (∑ s ∈ Finset.Iic t, Lemma53Aux.Nfun I i q (p.2 (k, s))), fun _ => rfl⟩
  rcases hZ_finite with ⟨fZ, hfZ⟩
  have hmeas_pair : Measurable (fun ω => (Lemma53Aux.Dvec run ω, Lemma53Aux.allSlices run ω)) :=
    (Lemma53Aux.measurable_Dvec run).prodMk (Lemma53Aux.measurable_allSlices run)
  have hmeas_Z : Measurable Z := by
    have : Z = fun ω => fZ (Lemma53Aux.Dvec run ω, Lemma53Aux.allSlices run ω) := funext hfZ
    rw [this]
    exact (measurable_of_finite fZ).comp hmeas_pair
  have hmeas_OB : MeasurableSet (run.overBudget i k t q) := by
    have : run.overBudget i k t q = Z ⁻¹' Set.Ici (I.c i : ℝ) := rfl
    rw [this]; exact hmeas_Z measurableSet_Ici
  have hint_expZ : Integrable (fun ω => Real.exp (lamb * Z ω)) Q := by
    let B : ℝ := ∑ p, Real.exp (lamb * fZ p)
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_Z)).aestronglyMeasurable) B ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), hfZ ω]
    exact Finset.single_le_sum (f := fun p => Real.exp (lamb * fZ p))
      (fun p _ => le_of_lt (Real.exp_pos _))
      (Finset.mem_univ (Lemma53Aux.Dvec run ω, Lemma53Aux.allSlices run ω))
  -- Step (a): Exponential Markov inequality under Q
  have hmarkov : Q.real (run.overBudget i k t q) ≤
      Real.exp (-(lamb * (I.c i : ℝ))) * ∫ ω, Real.exp (lamb * Z ω) ∂Q := by
    have h1 : Real.exp (lamb * (I.c i : ℝ)) * Q.real (run.overBudget i k t q) ≤
        ∫ ω, Real.exp (lamb * Z ω) ∂Q := by
      calc Real.exp (lamb * (I.c i : ℝ)) * Q.real (run.overBudget i k t q)
          = ∫ ω, (run.overBudget i k t q).indicator (fun _ => Real.exp (lamb * (I.c i : ℝ))) ω ∂Q := by
            rw [integral_indicator_const _ hmeas_OB, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, Real.exp (lamb * Z ω) ∂Q := by
            refine integral_mono ((integrable_const _).indicator hmeas_OB) hint_expZ fun ω => ?_
            by_cases hmem : ω ∈ run.overBudget i k t q
            · rw [Set.indicator_of_mem hmem]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem hl.1)
            · rw [Set.indicator_of_notMem hmem]
              exact le_of_lt (Real.exp_pos _)
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(lamb * (I.c i : ℝ)))))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  -- Step (b): Independence factorization and Lemma J.4 bound
  have hfac := Lemma53Aux.indep_factor_stage_k run i k t q lamb hE0
  have hcur := Lemma53Aux.mgf_stage_k_centered run hx i k t q hl
  set μ_cur : ℝ := ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q
  have hstep_b : ∫ ω, Real.exp (lamb * Z ω) ∂Q ≤
      Real.exp (γ * (I.c i : ℝ) * lamb ^ 2) *
        ∫ ω, Real.exp (lamb * (run.U i (k : ℕ) ω + μ_cur)) ∂Q := by
    change ∫ ω, Real.exp (lamb * (run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω)) ∂Q ≤ _
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hcur (integral_nonneg fun ω => le_of_lt (Real.exp_pos _))
  -- Split on k = 0 vs k > 0
  by_cases hk0 : (k : ℕ) = 0
  · -- Base case: U i 0 = 0
    have hU0 : ∀ ω, run.U i (k : ℕ) ω = 0 := fun ω => by
      unfold PolicyRun.U
      rw [hk0]
      simp
    have hcap_cur : μ_cur ≤ γ * (I.c i : ℝ) := by
      have hcap := hx.capacity i k t q
      have hprev0 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
          (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) * x ℓ j s p = 0 := by
        refine Finset.sum_eq_zero fun ℓ hℓ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        have : (ℓ : ℕ) < (k : ℕ) := hℓ
        omega
      rw [hprev0, zero_add] at hcap
      have hmean_eq : μ_cur = γ * ∑ s ∈ Finset.Iic t, ∑ j : J, (I.a i j : ℝ) * x k j s q := by
        dsimp [μ_cur]; unfold Instance.meanN
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmean_eq]
      exact mul_le_mul_of_nonneg_left hcap run.gamma_mem.1
    have hint_base : ∫ ω, Real.exp (lamb * (run.U i (k : ℕ) ω + μ_cur)) ∂Q ≤
        Real.exp (γ * (I.c i : ℝ) * lamb) := by
      simp_rw [hU0, zero_add]
      rw [integral_const, probReal_univ, one_smul]
      exact Real.exp_le_exp.mpr (by nlinarith [hl.1])
    calc Q.real (run.overBudget i k t q)
        ≤ Real.exp (-(lamb * (I.c i : ℝ))) * ∫ ω, Real.exp (lamb * Z ω) ∂Q := hmarkov
      _ ≤ Real.exp (-(lamb * (I.c i : ℝ))) *
            (Real.exp (γ * (I.c i : ℝ) * lamb ^ 2) * Real.exp (γ * (I.c i : ℝ) * lamb)) := by
          refine mul_le_mul_of_nonneg_left (le_trans hstep_b ?_) (le_of_lt (Real.exp_pos _))
          exact mul_le_mul_of_nonneg_left hint_base (le_of_lt (Real.exp_pos _))
      _ = Real.exp (γ * (I.c i : ℝ) * lamb ^ 2 - (1 - γ) * (I.c i : ℝ) * lamb) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (((I.c i : ℝ) + (3 / ε ^ 6) * ((k : ℕ) : ℝ)) * lamb ^ 2 -
            (1 - γ) * (I.c i : ℝ) * lamb) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hk0]
          simp only [Nat.cast_zero, mul_zero, add_zero]
          have hc_nn : (0 : ℝ) ≤ (I.c i : ℝ) := Nat.cast_nonneg _
          have hγ1 : γ ≤ 1 := run.gamma_mem.2
          have hl2 : 0 ≤ lamb ^ 2 := sq_nonneg lamb
          have hγc : γ * (I.c i : ℝ) ≤ (I.c i : ℝ) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right hγc hl2
          linarith
  · -- Inductive case: k > 0, apply Lemma 5.1 and Lemma 5.2
    have hTeps : (T : ℝ) * ε ≤ 1 := by
      have h := hmin k hk0 I.chain.D0
      calc (T : ℝ) * ε = ∑ _p : Fin T, ε := by simp
        _ ≤ ∑ p : Fin T, I.chain.trans k I.chain.D0 p := Finset.sum_le_sum fun p _ => h p
        _ = 1 := I.chain.trans_sum k I.chain.D0
    have hε1 : ε ≤ 1 := by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by
        have : 1 ≤ T := q.pos
        exact_mod_cast this
      nlinarith
    let k' : Fin K := ⟨(k : ℕ) - 1, by omega⟩
    have hk'_succ : (k' : ℕ) + 1 = (k : ℕ) := by dsimp [k']; omega
    have hE_eq : E = {ω | run.D k' ω = q} := by
      ext ω
      change (if (k : ℕ) = 0 then I.chain.D0 else run.D k' ω) = q ↔ run.D k' ω = q
      rw [if_neg hk0]
    -- Step (c): Apply Lemma 5.1
    have hstep_c : ∫ ω, Real.exp (lamb * (run.U i (k : ℕ) ω + μ_cur)) ∂Q ≤
        Real.exp ((1 / (2 * ε)) * ((k : ℕ) : ℝ) * lamb ^ 2) *
          ∫ ω, Real.exp (lamb * (run.V i (k : ℕ) ω + μ_cur)) ∂Q := by
      have hpullU : ∀ ω, Real.exp (lamb * (run.U i (k : ℕ) ω + μ_cur)) =
          Real.exp (lamb * μ_cur) * Real.exp (lamb * run.U i ((k' : ℕ) + 1) ω) := fun ω => by
        rw [hk'_succ, ← Real.exp_add]; congr 1; ring
      have hpullV : ∀ ω, Real.exp (lamb * (run.V i (k : ℕ) ω + μ_cur)) =
          Real.exp (lamb * μ_cur) * Real.exp (lamb * run.V i ((k' : ℕ) + 1) ω) := fun ω => by
        rw [hk'_succ, ← Real.exp_add]; congr 1; ring
      simp_rw [hpullU, hpullV]
      rw [integral_const_mul, integral_const_mul]
      have h51 := CalendarDependentRM.lemma_5_1 hε hTeps hx run k' i q hl.1
      have hQ_eq : Q = ProbabilityTheory.cond P {ω | run.D k' ω = q} := by
        dsimp [Q]; rw [hE_eq]
      rw [← hQ_eq] at h51
      have hk_cast : (((k' : ℕ) : ℝ) + 1) = ((k : ℕ) : ℝ) := by
        exact_mod_cast hk'_succ
      rw [hk_cast] at h51
      calc Real.exp (lamb * μ_cur) * ∫ ω, Real.exp (lamb * run.U i ((k' : ℕ) + 1) ω) ∂Q
          ≤ Real.exp (lamb * μ_cur) *
              (Real.exp ((1 / (2 * ε)) * ((k : ℕ) : ℝ) * lamb ^ 2) *
                ∫ ω, Real.exp (lamb * run.V i ((k' : ℕ) + 1) ω) ∂Q) :=
            mul_le_mul_of_nonneg_left h51 (le_of_lt (Real.exp_pos _))
        _ = Real.exp ((1 / (2 * ε)) * ((k : ℕ) : ℝ) * lamb ^ 2) *
              (Real.exp (lamb * μ_cur) * ∫ ω, Real.exp (lamb * run.V i ((k' : ℕ) + 1) ω) ∂Q) := by
            ring
    -- Step (d): Replace V with M(1) a.e. under Q and apply Lemma 5.2
    have hV_eq_M : ∫ ω, Real.exp (lamb * (run.V i (k : ℕ) ω + μ_cur)) ∂Q =
        ∫ ω, Real.exp (lamb * (run.M i (k : ℕ) 1 ω + μ_cur)) ∂Q := by
      have hae_P : ∀ᵐ ω ∂P, run.M i (k : ℕ) 1 ω = run.V i (k : ℕ) ω :=
        Lemma53Aux.ae_M_one_eq_V run i (k : ℕ)
      have hae_Q : ∀ᵐ ω ∂Q, run.M i (k : ℕ) 1 ω = run.V i (k : ℕ) ω := by
        have hnull : P {ω | ¬ run.M i (k : ℕ) 1 ω = run.V i (k : ℕ) ω} = 0 := ae_iff.mp hae_P
        rw [ae_iff]
        have hQ_def : Q = (P E)⁻¹ • P.restrict E := rfl
        rw [hQ_def, Measure.smul_apply]
        have hres0 : P.restrict E {ω | ¬ run.M i (k : ℕ) 1 ω = run.V i (k : ℕ) ω} = 0 :=
          le_antisymm (le_trans (Measure.restrict_apply_le _ _) (le_of_eq hnull)) bot_le
        rw [hres0, smul_zero]
      refine integral_congr_ae ?_
      filter_upwards [hae_Q] with ω hω
      rw [hω]
    have h52 := CalendarDependentRM.lemma_5_2 hε hmin hx run k i 1 (by omega) t q hl.1
    have hstep_d : ∫ ω, Real.exp (lamb * (run.V i (k : ℕ) ω + μ_cur)) ∂Q ≤
        Real.exp ((2 / ε ^ 6) * (((k : ℕ) : ℝ) - 1) * lamb ^ 2 + γ * (I.c i : ℝ) * lamb) := by
      rw [hV_eq_M]
      simpa [μ_cur, Q] using h52
    -- Combine (a), (b), (c), (d) and simplify exponent
    calc Q.real (run.overBudget i k t q)
        ≤ Real.exp (-(lamb * (I.c i : ℝ))) * ∫ ω, Real.exp (lamb * Z ω) ∂Q := hmarkov
      _ ≤ Real.exp (-(lamb * (I.c i : ℝ))) *
            (Real.exp (γ * (I.c i : ℝ) * lamb ^ 2) *
              (Real.exp ((1 / (2 * ε)) * ((k : ℕ) : ℝ) * lamb ^ 2) *
                Real.exp ((2 / ε ^ 6) * (((k : ℕ) : ℝ) - 1) * lamb ^ 2 + γ * (I.c i : ℝ) * lamb))) := by
          refine mul_le_mul_of_nonneg_left (le_trans hstep_b ?_) (le_of_lt (Real.exp_pos _))
          refine mul_le_mul_of_nonneg_left (le_trans hstep_c ?_) (le_of_lt (Real.exp_pos _))
          exact mul_le_mul_of_nonneg_left hstep_d (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((γ * (I.c i : ℝ) + (1 / (2 * ε)) * ((k : ℕ) : ℝ) +
              (2 / ε ^ 6) * (((k : ℕ) : ℝ) - 1)) * lamb ^ 2 -
            (1 - γ) * (I.c i : ℝ) * lamb) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (((I.c i : ℝ) + (3 / ε ^ 6) * ((k : ℕ) : ℝ)) * lamb ^ 2 -
            (1 - γ) * (I.c i : ℝ) * lamb) := by
          refine Real.exp_le_exp.mpr ?_
          have hε6 : ε ^ 6 ≤ ε := by
            have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ (le_of_lt hε) hε1
            calc ε ^ 6 = ε ^ 5 * ε := by ring
              _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h5 (le_of_lt hε)
              _ = ε := one_mul ε
          have h12 : 1 / (2 * ε) ≤ 1 / ε ^ 6 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have hk_nn : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
          have hcoef : γ * (I.c i : ℝ) + (1 / (2 * ε)) * ((k : ℕ) : ℝ) +
                (2 / ε ^ 6) * (((k : ℕ) : ℝ) - 1) ≤
              (I.c i : ℝ) + (3 / ε ^ 6) * ((k : ℕ) : ℝ) := by
            have hγc : γ * (I.c i : ℝ) ≤ (I.c i : ℝ) := by
              nlinarith [run.gamma_mem.2, Nat.cast_nonneg (α := ℝ) (I.c i)]
            have hterm1 : (1 / (2 * ε)) * ((k : ℕ) : ℝ) ≤ (1 / ε ^ 6) * ((k : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h12 hk_nn
            have hterm2 : (2 / ε ^ 6) * (((k : ℕ) : ℝ) - 1) ≤ (2 / ε ^ 6) * ((k : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h3 : (1 / ε ^ 6) * ((k : ℕ) : ℝ) + (2 / ε ^ 6) * ((k : ℕ) : ℝ) =
                (3 / ε ^ 6) * ((k : ℕ) : ℝ) := by ring
            linarith
          have hl2 : 0 ≤ lamb ^ 2 := sq_nonneg lamb
          nlinarith
