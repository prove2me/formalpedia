-- Prove2me | solution 1 for HighVarianceRM.availability_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:59:52.740667+00:00
-- url     : https://prove2.me/submissions/82e2203f-0dc3-4645-8c69-612706dde42a

import Mathlib

import Definitions.hex_df.hex_94.Def_HighVarianceRM_PolicyRun

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace HighVarianceRM

theorem bernoulli_mgf_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : Ω→ℕ) (hm : Measurable N)
    (h01 : ∀ ω, N ω=0 ∨ N ω=1) (t : ℝ) :
    mgf (fun ω => (N ω:ℝ)) P t = 1+(Real.exp t-1)*P.real {ω | N ω=1} := by
  let S : Set Ω := {ω | N ω=1}
  have hS : MeasurableSet S := (measurableSet_singleton (1:ℕ)).preimage hm
  let f := S.indicator (fun _ => Real.exp t-1)
  have E : (fun ω => Real.exp (t*(N ω:ℝ))) = fun ω => 1+f ω := by
    funext ω
    rcases h01 ω with h | h <;> simp [h,f,S]
  have hi : Integrable f P := (integrable_const (Real.exp t-1)).integrableOn.integrable_indicator hS
  unfold mgf
  rw [E,integral_add (integrable_const _) hi]
  dsimp only [f]
  rw [integral_indicator_const _ hS]
  simp [S,smul_eq_mul,mul_comm]

theorem bernoulli_sum_chernoff {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : Fin T→Ω→ℕ) (hm : ∀ i, Measurable (N i))
    (hind : iIndepFun N P) (h01 : ∀ i ω,N i ω=0 ∨ N i ω=1)
    (cap : ℕ) (t : ℝ) (ht : 0≤t) :
    P.real {ω | cap ≤ ∑ i,N i ω} ≤
      Real.exp (-t*(cap:ℝ)+(Real.exp t-1)*∑ i,P.real {ω | N i ω=1}) := by
  let X (i : Fin T) (ω : Ω) : ℝ := N i ω
  let p (i : Fin T) : ℝ := P.real {ω | N i ω=1}
  have hX (i) : Measurable (X i) := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hm i)
  have hi : iIndepFun X P := hind.comp (fun (_ : Fin T) (n : ℕ) => (n:ℝ)) (fun _ => measurable_of_countable _)
  have hI (i : Fin T) : Integrable (fun ω => Real.exp (t*X i ω)) P := by
    refine Integrable.of_mem_Icc 1 (Real.exp t) ((measurable_const.mul (hX i)).exp.aemeasurable) ?_
    apply Filter.Eventually.of_forall
    intro ω
    have hh : 1≤Real.exp t := by simpa using Real.exp_le_exp.mpr ht
    rcases h01 i ω with h | h <;> simp [X,h,hh]
  have hsum : Integrable (fun ω => Real.exp (t*(∑ i,X i) ω)) P :=
    hi.integrable_exp_mul_sum hX (fun i (_ : i∈Finset.univ) => hI i)
  have Hset : {ω | cap≤∑ i,N i ω} = {ω | (cap:ℝ)≤(∑ i,X i) ω} := by
    ext ω
    simp only [Set.mem_setOf_eq,Finset.sum_apply,X,← Nat.cast_sum,Nat.cast_le]
  have HM : mgf (∑ i,X i) P t ≤ Real.exp ((Real.exp t-1)*∑ i,p i) := by
    rw [hi.mgf_sum hX,Finset.mul_sum,Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
    change mgf (fun ω => (N i ω:ℝ)) P t≤Real.exp ((Real.exp t-1)*p i)
    rw [bernoulli_mgf_exact (N i) (hm i) (h01 i)]
    linarith only [Real.add_one_le_exp ((Real.exp t-1)*p i)]
  rw [Hset]
  calc
    _ ≤ Real.exp (-t*(cap:ℝ))*mgf (∑ i,X i) P t := measure_ge_le_exp_mul_mgf _ ht hsum
    _ ≤ Real.exp (-t*(cap:ℝ))*Real.exp ((Real.exp t-1)*∑ i,p i) :=
      mul_le_mul_of_nonneg_left HM (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem log_rational_bernstein (θ : ℝ) (h0 : 0<θ) (h1 : θ≤1) :
    (3/2)*(1-θ)^2/(2*θ+1) ≤ -Real.log θ-1+θ := by
  let f (x : ℝ) := -Real.log x-1+x-(3/2)*(1-x)^2/(2*x+1)
  have H (x : ℝ) (hx : x∈Set.Icc θ 1) :
      HasDerivAt f (-((1-x)^3/(x*(2*x+1)^2))) x := by
    have hxp := h0.trans_le hx.1
    have hn : 2*x+1≠0 := by positivity
    have hxid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have ha := ((Real.hasDerivAt_log hxp.ne').neg.sub_const 1).add hxid
    have hb := (((hasDerivAt_const x (1:ℝ)).sub hxid).pow 2).const_mul (3/2)
    have hc := (hxid.const_mul 2).add_const 1
    have hd := ha.sub (hb.div hc hn)
    convert hd using 1 <;> first | rfl | (simp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hxp.ne',hn] <;> ring)
  have hp : AntitoneOn f (Set.Icc θ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc θ 1)
      (fun x hx => (H x hx).continuousAt.continuousWithinAt)
      (fun x hx => (H x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hmem := interior_subset hx
        rw [(H x hmem).deriv]
        exact neg_nonpos.mpr (div_nonneg (pow_nonneg (sub_nonneg.mpr hmem.2) _) (by
          exact mul_nonneg (h0.le.trans hmem.1) (sq_nonneg _))))
  have E := hp ⟨le_rfl,h1⟩ ⟨h1,le_rfl⟩ h1
  have F : f 1=0 := by dsimp [f]; norm_num
  rw [F] at E
  exact sub_nonneg.mp E

theorem b1_full {R J : Type*} [Fintype R] [Nonempty R] [Fintype J] {T : ℕ} (I : Instance R J T)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {y : Fin T → J → ℝ} (hy : I.Feasible y) (i : R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : Fin T → Ω → ℕ) (hNm : ∀ t, Measurable (N t)) (hind : iIndepFun N P)
    (hN01 : ∀ t ω, N t ω = 0 ∨ N t ω = 1)
    (hNp : ∀ t, P.real {ω | N t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) :
    P.real {ω | I.c i ≤ ∑ t, N t ω} ≤
      Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) := by
  have hmin : I.cmin≤(I.c i:ℝ) := by
    unfold Instance.cmin
    exact_mod_cast Finset.inf'_le I.c (Finset.mem_univ i)
  have hsum : (∑ t,P.real {ω | N t ω=1})≤θ*(I.c i:ℝ) := by
    simp_rw [hNp]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hy.capacity i) hθ0
  by_cases h : θ=0
  · have H := bernoulli_sum_chernoff N hNm hind hN01 (I.c i) (3/2) (by norm_num)
    refine H.trans (Real.exp_le_exp.mpr ?_)
    rw [h] at hsum ⊢
    have U := mul_nonpos_of_nonneg_of_nonpos (show 0≤Real.exp (3/2)-1 by
      exact sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr (by norm_num : (0:ℝ)≤3/2))) (by simpa using hsum)
    simp only [sub_zero,one_pow,mul_one,zero_mul,zero_add,div_one]
    linarith only [hmin,U]
  · have hθ : 0<θ := lt_of_le_of_ne hθ0 (Ne.symm h)
    let t := -Real.log θ
    have ht : 0≤t := neg_nonneg.mpr (Real.log_nonpos hθ.le hθ1)
    have hE : Real.exp t=1/θ := by dsimp [t]; rw [Real.exp_neg,Real.exp_log hθ,one_div]
    have Hp : 0≤Real.exp t-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr ht)
    refine (bernoulli_sum_chernoff N hNm hind hN01 (I.c i) t ht).trans (Real.exp_le_exp.mpr ?_)
    have HB := log_rational_bernstein θ hθ hθ1
    let B : ℝ := (3/2)*(1-θ)^2/(2*θ+1)
    have hB : 0≤B := by dsimp [B]; positivity
    calc
      _ ≤ -t*(I.c i:ℝ)+(Real.exp t-1)*(θ*(I.c i:ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum Hp) _
      _ = -(-Real.log θ-1+θ)*(I.c i:ℝ) := by rw [hE]; dsimp [t]; field_simp [hθ.ne']; ring
      _ ≤ -B*(I.c i:ℝ) := mul_le_mul_of_nonneg_right (neg_le_neg HB) (Nat.cast_nonneg _)
      _ ≤ -B*I.cmin := mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hB)
      _ = _ := by dsimp [B]; ring

#print axioms b1_full
end HighVarianceRM

open MeasureTheory ProbabilityTheory

namespace HighVarianceRM

theorem availability_from_demand_and_tail {R J : Type*} [Fintype R] [Nonempty R] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    (hθ0 : 0≤θ) (hθ1 : θ≤1) {y : Fin T→J→ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (t : Fin T) (j : J) (hN : ∀ i k, Measurable (run.N i k))
    (hD : P.real {ω | ∀ i ∈ I.A j, ∑ k,run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω})
    (hTail : ∀ i, P.real {ω | I.c i ≤ ∑ k,run.N i k ω} ≤
      Real.exp (-((3/2)*(1-θ)^2*I.cmin/(2*θ+1)))) :
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} ∧
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} =
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ≤
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) ≤
      1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((1 - θ) ^ 2 * I.cmin / 2)) ≤
      1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) := by
  classical
  let S (i : R) : Set Ω := {ω | I.c i ≤ ∑ k,run.N i k ω}
  let U : Set Ω := ⋃ i ∈ I.A j,S i
  have E : U = {ω | ∃ i∈I.A j,I.c i ≤ ∑ k,run.N i k ω} := by
    ext ω
    simp [U,S]
  have C : Uᶜ = {ω | ∀ i ∈ I.A j,∑ k,run.N i k ω < I.c i} := by
    rw [E]
    ext ω
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,not_exists,not_and,not_le]
  have hS (i : R) : MeasurableSet (S i) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ => hN i k)
  have hU : MeasurableSet U := by
    dsimp [U]
    exact MeasurableSet.biUnion (I.A j).countable_toSet (fun i _ => hS i)
  have q : 0≤I.cmin := Nat.cast_nonneg _
  have hL : 0≤I.L := Nat.cast_nonneg _
  have Lcard : ((I.A j).card:ℝ)≤I.L := by
    unfold Instance.L
    exact_mod_cast Finset.le_sup (f := fun j => (I.A j).card) (Finset.mem_univ j)
  let A := (1-θ)^2*I.cmin
  let B := (3/2)*(1-θ)^2*I.cmin/(2*θ+1)
  have hA : 0≤A := mul_nonneg (sq_nonneg _) q
  refine ⟨hD,?_,?_,?_,?_⟩
  · rw [← C,← E,measureReal_compl hU]
    simp
  · rw [← E]
    exact sub_le_sub_left (measureReal_biUnion_finset_le (μ := P) (I.A j) S) _
  · apply sub_le_sub_left
    calc
      _ ≤ ∑ _i ∈ I.A j,Real.exp (-B) := Finset.sum_le_sum (fun i _ => hTail i)
      _ = ((I.A j).card:ℝ)*Real.exp (-B) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right Lcard (Real.exp_pos (-B)).le
  · apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ hL
    apply Real.exp_le_exp.mpr
    change -B ≤ -(A/2)
    apply neg_le_neg
    suffices H : A / 2 ≤ (3/2)*A/(2*θ+1) by
      simpa only [B, A, mul_assoc] using H
    apply (le_div_iff₀ (show 0<2*θ+1 by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left (show 2*θ+1≤3 by linarith) (show 0≤A/2 by positivity)
    linarith only [H]

#print axioms availability_from_demand_and_tail
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace HighVarianceRM

private theorem dom_path {R J : Type*} [Fintype J] [MeasurableSpace J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (ω : Ω) (i : R) (n : ℕ) (hn : n ≤ T) :
    I.c i ≤ run.X ω n i + ∑ k : Fin T, if k.val < n then run.N i k ω else 0 := by
  classical
  induction n with
  | zero => simp [PolicyRun.X]
  | succ n ih =>
    have h : n < T := by omega
    let t : Fin T := ⟨n,h⟩
    have hs : (∑ k : Fin T, if k.val < n+1 then run.N i k ω else 0) =
        (∑ k : Fin T, if k.val < n then run.N i k ω else 0) + run.N i t ω := by
      have hsingle : (∑ k : Fin T, if k = t then run.N i k ω else 0) = run.N i t ω := by
        rw [Finset.sum_eq_single t (by intro k hk hkt; simp [hkt]) (by simp)]
        simp
      rw [← hsingle]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hkt : k = t
      · subst k
        simp [t]
      · have hv : k.val ≠ n := fun he => hkt (Fin.ext he)
        by_cases hk : k.val < n
        · have hk' : k.val < n+1 := by omega
          simp [hk,hk',hkt]
        · have hk' : ¬ k.val < n+1 := by omega
          simp [hk,hk',hkt]
    have hstep : run.X ω n i ≤ run.X ω (n+1) i + run.N i t ω := by
      rw [PolicyRun.X]
      simp only [dif_pos h]
      by_cases ha : run.avail t (run.req t ω) ω = true ∧ I.Servable (run.X ω n) (run.req t ω)
      · rw [if_pos ha]
        by_cases hi : i ∈ I.A (run.req t ω)
        · simp [Instance.consume,PolicyRun.N,hi,ha.1,t] at *
          omega
        · have hi' : i ∉ I.A (run.req ⟨n,h⟩ ω) := hi
          simp [Instance.consume,hi']
      · rw [if_neg ha]
        omega
    rw [hs]
    have hh := ih (by omega)
    omega

#print axioms dom_path
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace HighVarianceRM

private theorem dom_indicators {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (i : R) :
    (∀ t, Measurable (run.N i t)) ∧ iIndepFun (run.N i) P ∧
      (∀ t ω, run.N i t ω = 0 ∨ run.N i t ω = 1) ∧
      ∀ t, P.real {ω | run.N i t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0 := by
  classical
  let g : J × (J → Bool) → ℕ := fun p => if i ∈ I.A p.1 ∧ p.2 p.1 = true then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  have hslice (t : Fin T) : Measurable (fun ω => (run.req t ω, fun j => run.avail t j ω)) :=
    (run.measurable_req t).prodMk (measurable_pi_lambda _ (run.measurable_avail t))
  refine ⟨fun t => hg.comp (hslice t), run.indep_slices.comp (fun _ => g) (fun _ => hg), ?_, ?_⟩
  · intro t ω
    unfold PolicyRun.N
    split <;> simp
  · intro t
    let E (j : J) : Set Ω := if i ∈ I.A j then
      {ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true} else ∅
    have hE (j : J) : MeasurableSet (E j) := by
      by_cases hj : i ∈ I.A j
      · simp only [E,if_pos hj]
        exact ((run.measurable_req t) (measurableSet_singleton j)).inter
          ((run.measurable_avail t j) (measurableSet_singleton true))
      · simp [E,hj]
    have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) E := by
      intro a _ b _ hab
      apply Set.disjoint_left.mpr
      intro ω ha hb
      by_cases hia : i ∈ I.A a <;> by_cases hib : i ∈ I.A b <;>
        simp [E,hia,hib] at ha hb
      exact hab (ha.1.symm.trans hb.1)
    have hUnion : {ω | run.N i t ω = 1} = ⋃ j ∈ (Finset.univ : Finset J), E j := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_univ]
      unfold PolicyRun.N
      constructor
      · intro hh
        split at hh
        · rename_i h
          exact ⟨run.req t ω, by simp [E,h.1,h.2]⟩
        · omega
      · rintro ⟨j,hj⟩
        by_cases hi : i ∈ I.A j
        · simp [E,hi] at hj
          simp [hj.1,hi,hj.2]
        · simp [E,hi] at hj
    have hm (j : J) : P.real (E j) = θ * (if i ∈ I.A j then y t j else 0) := by
      by_cases hi : i ∈ I.A j
      · have hind := (run.indep_req_avail t).comp measurable_id (measurable_pi_apply j)
        have hprod := hind.measure_inter_preimage_eq_mul {j} {true}
          (measurableSet_singleton j) (measurableSet_singleton true)
        have hr : P.real ({ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true}) =
            P.real {ω | run.req t ω = j} * P.real {ω | run.avail t j ω = true} := by
          exact (congrArg ENNReal.toReal hprod).trans ENNReal.toReal_mul
        rw [show E j = _ from if_pos hi,hr,run.law_req,run.law_avail,if_pos hi]
        by_cases hz : I.lam t j = 0
        · have hyz : y t j = 0 := le_antisymm (hz ▸ hy.le_lam t j) (hy.nonneg t j)
          simp [hz,hyz]
        · field_simp
      · simp [E,hi]
    rw [hUnion,measureReal_biUnion_finset hdis (fun j _ => hE j),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hm j)

#print axioms dom_indicators
end HighVarianceRM

namespace HighVarianceRM

/-- **Demand dominates capacity consumption.** Bai et al., *Fluid Approximations for Revenue
Management under High-Variance Demand*, Management Science, doi:10.1287/mnsc.2023.4769, App. B,
display before Lemma B.1, p. 22.

For every resource `i`, the demand indicators `(N_it)_t` are measurable, independent and
`{0, 1}`-valued, with `P{N_it = 1} = θ ∑_j 1(i ∈ A_j) y_jt`; and for all `t`, `j`,
`P{∑_k N_ik < c_i ∀ i ∈ A_j} ≤ P{G_jt = 1}`.

**Formalization Note** The sum in the event runs over all `T` periods, as printed. `θ` ranges over
`[0, 1]` (the paper: `(0, 1)`) and `y` over feasible solutions (the paper: an optimal one).
Measurability is stated so that Lemma B.1 applies to `N`. -/
theorem demand_dominates_capacity {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (run : PolicyRun I θ y P) :
    (∀ i : R, (∀ t, Measurable (run.N i t)) ∧ iIndepFun (run.N i) P ∧
      (∀ t ω, run.N i t ω = 0 ∨ run.N i t ω = 1) ∧
      ∀ t, P.real {ω | run.N i t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) ∧
    ∀ (t : Fin T) (j : J),
      P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} := by
  classical
  refine ⟨dom_indicators I hy run, ?_⟩
  intro t j
  apply measureReal_mono (h₂ := by finiteness)
  intro ω hω
  change I.Servable (run.X ω t) j
  intro i hi
  have hp := dom_path I run ω i t.val t.isLt.le
  have hsum : (∑ k : Fin T, if k.val < t.val then run.N i k ω else 0) ≤
      ∑ k : Fin T, run.N i k ω := by
    apply Finset.sum_le_sum
    intro k _
    split <;> omega
  have hlt : (∑ k, run.N i k ω) < I.c i := hω i hi
  omega

#print axioms demand_dominates_capacity
end HighVarianceRM

open MeasureTheory ProbabilityTheory

namespace HighVarianceRM

/-- **Lower bound on the availability probability.** Bai et al., *Fluid Approximations for Revenue
Management under High-Variance Demand*, Management Science, doi:10.1287/mnsc.2023.4769, proof of
Theorem 5.1, first display, p. 23, the whole chain:
`P{G_jt = 1} ≥ P{∑_k N_ik < c_i ∀ i ∈ A_j} = 1 - P{∃ i ∈ A_j, ∑_k N_ik ≥ c_i}
≥ 1 - ∑_{i ∈ A_j} P{∑_k N_ik ≥ c_i} ≥ 1 - L exp(-(3/2)(1 - θ)² c_min / (2θ + 1))
≥ 1 - L exp(-(1 - θ)² c_min / 2)`.

**Formalization Note** The links are the five conjuncts, in the printed order; the last two compare
the bounds. `N` is the demand indicator of the run. `θ` ranges over `[0, 1]` (the paper: `(0, 1)`)
and `y` over feasible solutions (the paper: an optimal one). -/
theorem availability_lower_bound_proof {R J : Type*} [Fintype R] [Nonempty R] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (t : Fin T) (j : J) :
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} ∧
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} =
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ≤
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) ≤
      1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((1 - θ) ^ 2 * I.cmin / 2)) ≤
      1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) := by
  obtain ⟨hlaw, hpath⟩ := demand_dominates_capacity I hθ0 hθ1 hy run
  refine availability_from_demand_and_tail I hθ0 hθ1 run t j
    (fun i => (hlaw i).1) (hpath t j) ?_
  intro i
  obtain ⟨hm, hi, h01, hp⟩ := hlaw i
  exact b1_full I hθ0 hθ1 hy i (run.N i) hm hi h01 hp


end HighVarianceRM



open MeasureTheory ProbabilityTheory HighVarianceRM
open scoped Classical

theorem solution {R J : Type*} [Fintype R] [Nonempty R] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (t : Fin T) (j : J) :
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} ∧
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} =
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ≤
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) ≤
      1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((1 - θ) ^ 2 * I.cmin / 2)) ≤
      1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) :=
  availability_lower_bound_proof I hθ0 hθ1 hy run t j

#print axioms solution
