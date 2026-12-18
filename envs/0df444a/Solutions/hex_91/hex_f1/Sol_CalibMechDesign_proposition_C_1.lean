-- Prove2me | solution 1 for CalibMechDesign.proposition_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:27:47.790769+00:00
-- url     : https://prove2.me/submissions/f088f287-32cc-41de-9ae2-96516a40476c

import Theorems.hex_4d.hex_ea.Thm_CalibMechDesign_quotaOccupationAccounting
import Theorems.hex_f6.hex_ce.Thm_CalibMechDesign_growingBlockQuotas
import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Theorems.hex_88.hex_f3.Thm_CalibMechDesign_activeCouplingPayoff
import Theorems.hex_99.hex_b5.Thm_CalibMechDesign_vanishingQuotaAdjustment
import Definitions.hex_10.hex_84.Def_CalibMechDesign_QuotaPlay
import Theorems.hex_ea.hex_41.Thm_CalibMechDesign_trueTypePathLaw
import Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix
open CalibMechDesign CalibMechDesign.QuotaPlay ProbabilityTheory MeasureTheory Finset Filter Topology Classical
open scoped ENNReal
private theorem takeLaw {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (n t : ℕ) (ht : n ≤ t) :
    (playLaw ρ f a0 φ st t).map (fun x => (x.1,fun i : Fin n => x.2 (i.castLE ht))) = playLaw ρ f a0 φ st n := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction t,ht using Nat.le_induction with
  | base => simpa using Measure.map_id (μ := playLaw ρ f a0 φ st n)
  | succ t h ih =>
    rw [← ih,← playLawPrefix ρ f hf a0 φ hφ st hs t,Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
private theorem playMass {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (r : Rec Θ M A) :
    playLaw ρ f a0 φ st (t+1) {(s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} =
      playLaw ρ f a0 φ st t {(s,h)} * stepLaw f a0 φ st t (s,h) {r} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype]
  rw [sum_eq_single (s,h)]
  · rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = {r} := by
      ext r'; simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,true_and]
      constructor
      · intro eq; simpa using congrFun eq (Fin.last t)
      · rintro rfl; rfl
    rw [he,mul_comm]
  · rintro ⟨s',h'⟩ _ hn
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s',Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r' hr
      change (s', Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r') = (s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r) at hr
      have he := congrArg (fun x : S × (Fin (t+1) → Rec Θ M A) => (x.1,Fin.init x.2)) hr
      exact hn (by simpa using he)
    simp [he]
  · simp

private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]

private theorem stepPoint {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (θ : Θ) (m : M ⊕ Unit) (a : A) :
    stepLaw f a0 φ st t (s,h) {(θ,m,a)} = ENNReal.ofReal (f θ) *
      m.elim (fun j => ENNReal.ofReal (st.p t (h,θ)) * ((st.σ t (h,θ)) {j} * φ.κ t (s,pubHist h,j) {a}))
        (fun _ => if a = a0 then ENNReal.ofReal (1-st.p t (h,θ)) else 0) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply, Set.mem_singleton_iff,Prod.mk.injEq,Pi.one_apply]
  have he (j : Θ) (b : M) : (fun v : A => (j,Sum.inl b,v)) ⁻¹' {(θ,m,a)} =
      if j = θ ∧ Sum.inl b = m then {a} else ∅ := by
    by_cases h : j = θ ∧ Sum.inl b = m
    · rw [if_pos h]; ext v; simp [h.1,h.2]
    · rw [if_neg h]; apply Set.eq_empty_iff_forall_notMem.mpr; intro v hv
      change (j,Sum.inl b,v) = (θ,m,a) at hv
      exact h ⟨congrArg Prod.fst hv,congrArg (fun x : Rec Θ M A => x.2.1) hv⟩
  simp_rw [he]
  rw [sum_eq_single θ]
  · simp only [true_and,eq_self_iff_true]
    cases m with
    | inl m =>
      simp only [Sum.inl.injEq,Sum.inr_ne_inl,false_and,if_false,mul_zero,add_zero,Sum.elim_inl]
      rw [sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · simp
    | inr j =>
      cases j
      simp only [Sum.inl_ne_inr,if_false,measure_empty,zero_mul,sum_const_zero,mul_zero,zero_add,Sum.elim_inr]
      by_cases h : a = a0
      · simp [h]
      · simp [h,Ne.symm h]
  · intro j _ hj
    simp [hj]
  · simp

section
variable {Θ A : Type*} [Fintype Θ] [Fintype A] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (a0 : A) (φ : DynMech Unit Θ A) (hφ : φ.IsMarkov)

private theorem validTruth : (truthful : AgentStrategy Θ Θ A).IsValid :=
  fun _ => ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,by dsimp [truthful]; infer_instance⟩

include hf hφ in
private theorem pureTrue (n : ℕ) (G : (Fin n → Rec Θ Θ A) → ℝ) (g : (Fin n → Θ) → ℝ)
    (hev : ∀ x : Fin n → Rec Θ Θ A, (∀ i, (x i).2.1 = Sum.inl (x i).1) → G x = g (fun i => (x i).1)) :
    (∫ x, G x.2 ∂playLaw (Measure.dirac ()) f a0 φ truthful n) =
      ∑ y : Fin n → Θ, (∏ i, f (y i)) * g y := by
  classical
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw (Measure.dirac ()) f a0 φ (truthful : AgentStrategy Θ Θ A)
  have hP (t) : IsProbabilityMeasure (P t) := playProb _ _ hf _ _ hφ _ validTruth t
  have hsup (t : ℕ) (h : Fin t → Rec Θ Θ A) (hn : P t {((),h)} ≠ 0) : ∀ i, (h i).2.1 = Sum.inl (h i).1 := by
    induction t with
    | zero => intro i; exact i.elim0
    | succ t ih =>
      have eq := Fin.snoc_init_self h
      have hp := playMass (Measure.dirac ()) f a0 φ truthful t () (Fin.init h) (h (Fin.last t))
      rw [eq] at hp; change P (t+1) _ = P t _ * _ at hp
      rw [hp] at hn
      have hfirst := ih (Fin.init h) (left_ne_zero_of_mul hn)
      have hlast := right_ne_zero_of_mul hn
      have hl : (h (Fin.last t)).2.1 = Sum.inl (h (Fin.last t)).1 := by
        rcases er : h (Fin.last t) with ⟨θ,m,a⟩
        rw [er,stepPoint] at hlast
        cases m with
        | inr k => simp [truthful] at hlast
        | inl j =>
          by_contra! neq
          simp [truthful,Kernel.deterministic_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,
            Set.indicator_apply] at hlast
          exact neq (congrArg Sum.inl hlast.1.symm)
      exact fun i => Fin.lastCases hl (fun l => hfirst l) i
  let types (x : Unit × (Fin n → Rec Θ Θ A)) := fun i => (x.2 i).1
  have hh : (∫ x, G x.2 ∂P n) = ∫ x, g (types x) ∂P n := by
    rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite]
    apply sum_congr rfl; rintro ⟨⟨⟩,h⟩ _
    by_cases h0 : P n {((),h)} = 0
    · simp [measureReal_def,h0]
    · rw [hev h (hsup _ _ h0)]
  rw [hh,← integral_map (Measurable.of_discrete (f := types)).aemeasurable (Measurable.of_discrete (f := g)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply sum_congr rfl; intro y _
  rw [measureReal_def,Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hs : types ⁻¹' {y} = {x | x.1 = () ∧ ∀ i, (x.2 i).1 = y i} := by ext; simp [types,funext_iff]
  rw [hs,show P n _ = _ from trueTypePathLaw (Measure.dirac ()) f a0 φ hφ truthful validTruth n () y]
  simp [ENNReal.toReal_prod,ENNReal.toReal_ofReal (hf.1 _)]

include hf hφ in
private theorem trueMean (G : (n : ℕ) → (Fin n → Rec Θ Θ A) → Rec Θ Θ A → ℝ)
    (g : (n : ℕ) → (Fin (n+1) → Θ) → ℝ)
    (h : ∀ n (x : Fin (n+1) → Rec Θ Θ A), (∀ i, (x i).2.1 = Sum.inl (x i).1) →
      G n (Fin.init x) (x (Fin.last n)) = g n (fun i => (x i).1)) (T : ℕ) :
    QuotaPlay.mean f a0 φ truthful G T = (1/(T:ℝ)) * ∑ i : Fin T, ∑ y : Fin (i.val+1) → Θ,
      (∏ j, f (y j)) * g i.val y := by
  classical
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw (Measure.dirac ()) f a0 φ (truthful : AgentStrategy Θ Θ A)
  have hP (t) : IsProbabilityMeasure (P t) := playProb _ _ hf _ _ hφ _ validTruth t
  unfold QuotaPlay.mean; congr 1
  change (∫ x, _ ∂P T) = _
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl; intro i _
  let first (x : Unit × (Fin T → Rec Θ Θ A)) := (x.1,fun l : Fin (i.val+1) => x.2 (l.castLE i.isLt))
  let F (x : Unit × (Fin (i.val+1) → Rec Θ Θ A)) := G i.val (Fin.init x.2) (x.2 (Fin.last _))
  change (∫ x, F (first x) ∂P T) = _
  rw [← integral_map (Measurable.of_discrete (f := first)).aemeasurable (Measurable.of_discrete (f := F)).aestronglyMeasurable,
    show (P T).map first = _ from takeLaw _ f hf a0 φ hφ truthful validTruth _ _ i.isLt]
  exact pureTrue f hf a0 φ hφ _ _ (g _) (h _)
end

private theorem truthfulQuota {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq Θ] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (a0 : A) (φ : DynMech Unit Θ A) (hφ : φ.IsMarkov) (z : Θ)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (hD : ∀ n x, D n x ∈ stdSimplex ℝ Θ)
    (hgood : ∀ (x : ℕ → Θ) (k i : ℕ), i < 2*k+1 →
        (∀ j, (∑ l ∈ range (i+1), if x (k*k+l) = j then (1:ℝ) else 0) ≤ (2*k+1:ℕ) * f j) →
        ∀ j, D (k*k+i) (fun l => x l.val) j = if x (k*k+i) = j then 1 else 0) :
    ∀ t j : Θ, Tendsto (fun T => QuotaPlay.mean f a0 φ truthful (fun n h r =>
        if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0) T) atTop (𝓝 (if t = j then f t else 0)) := by
  classical
  intro t j
  let P (n : ℕ) (x : Fin n → Θ) := ∏ i, f (x i)
  have hp (n) : ∑ x, P n x = 1 := by simpa [P,hf.2] using (prod_univ_sum (fun _ : Fin n => (univ : Finset Θ)) (fun _ => f)).symm
  let B (n : ℕ) (x : Fin (n+1) → Θ) := if x (Fin.last n) = t then D n x j else 0
  let B0 (n : ℕ) (x : Fin (n+1) → Θ) := if x (Fin.last n) = t ∧ t = j then (1:ℝ) else 0
  let E (n : ℕ) := ∑ x : Fin (n+1) → Θ, P _ x * (1 - D n x (x (Fin.last n)))
  let V (T : ℕ) := QuotaPlay.mean f a0 φ truthful (fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0) T
  let J := if t = j then f t else 0
  have hbase (n : ℕ) : ∑ x, P (n+1) x * B0 n x = J := by
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Θ)).sum_comp,Fintype.sum_prod_type]
    change (∑ m, ∑ y : Fin n → Θ, P _ (Fin.snoc y m) * B0 n (Fin.snoc y m)) = _
    have he (m : Θ) (y : Fin n → Θ) : P _ (Fin.snoc (α := fun _ : Fin (n+1) => Θ) y m) = P _ y * f m := by simp [P,Fin.prod_univ_castSucc]
    simp only [he,B0,Fin.snoc_last,mul_assoc,← sum_mul,hp,one_mul]
    by_cases e : t = j <;> simp [J,e,mul_ite]
  have hV T : V T = (1/(T:ℝ)) * ∑ i : Fin T, ∑ x, P _ x * B i.val x := by
    apply trueMean _ hf _ _ hφ _ B
    intro n x hx
    have hl : Live (pubHist (Fin.init x)) := fun i => by change (x i.castSucc).2.1 ≠ Sum.inr (); rw [hx]; simp
    have he : Fin.snoc (α := fun _ : Fin (n+1) => Θ)
        (fun l => ((pubHist (Fin.init x) l).1).elim id (fun _ => z)) (x (Fin.last n)).1 = fun i => (x i).1 := by
      funext i; refine Fin.lastCases ?_ (fun l => ?_) i
      · simp
      · simp [Fin.init,pubHist,hx]
    simp [B,weight,hl,hx,he]
  have hdiff n (x : Fin (n+1) → Θ) : |B n x - B0 n x| ≤ 1 - D n x (x (Fin.last n)) := by
    let m := x (Fin.last n)
    have hm : 0 ≤ 1-D n x m := sub_nonneg.mpr ((stdSimplex_subset_Icc ℝ (hD _ _)).2 m)
    by_cases e : x (Fin.last n) = t
    · by_cases ej : t = j
      · simp only [B,B0,e,ej,if_true,and_self]
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show D n x j ≤ 1 from (stdSimplex_subset_Icc ℝ (hD n x)).2 j))]
      · have hle : D n x t + D n x j ≤ 1 := by
          rw [← (hD n x).2]
          calc
            _ = ∑ k ∈ ({t,j} : Finset Θ), D n x k := by simp [ej]
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => (hD _ _).1 k)
        simp [B,B0,e,ej,abs_of_nonneg ((hD _ _).1 _)]; linarith
    · simpa [B,B0,e,m] using hm
  have hb (n) : |(∑ x, P _ x * B n x)-J| ≤ E n := by
    rw [← hbase n,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro x _; have hpos : 0 ≤ P (n+1) x := prod_nonneg fun l _ => hf.1 _
    rw [← mul_sub,abs_mul,abs_of_nonneg hpos]; exact mul_le_mul_of_nonneg_left (hdiff n x) hpos
  have he := vanishingQuotaAdjustment f hf D hD hgood
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T ht
  change |V T - J| ≤ (∑ n ∈ range T, E n)/T
  rw [hV,← Fin.sum_univ_eq_sum_range]
  have hz : (1/(T:ℝ))*(∑ _ : Fin T, J) = J := by simp [ht.ne']
  conv_lhs => rhs; rw [← hz]
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(T:ℝ))]
  simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum (s := (univ : Finset (Fin T))) fun i _ => hb i.val)) (show 0 ≤ 1/(T:ℝ) by positivity)

private theorem sqrtRate :
    Tendsto (fun n : ℕ => (1/(n:ℝ))*(2*(n.sqrt:ℝ)+2)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => 2 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hb : Tendsto (fun n : ℕ => 2 / (n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by simpa using ha.add hb)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change _ ≤ 2/Real.sqrt (n:ℝ)+2/n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq := Real.sqrt_pos.mpr hp
  have he : (1/(n:ℝ))*(2*Real.sqrt n+2) = 2/Real.sqrt n + 2/n := by
    field_simp; nlinarith [Real.sq_sqrt hp.le]
  rw [← he]; gcongr; exact Real.nat_sqrt_le_real_sqrt

private abbrev CouplingSpace (Θ : Type*) := Set.Icc (0:ℝ) 1 × (Θ → Θ → Set.Icc (0:ℝ) 2)

private theorem limitingPayoff {Θ A : Type*} [Fintype Θ] [Fintype A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (v : A → Θ → ℝ) (a0 : A)
    (R : Θ → A → ℝ) (hdev : LacksPUD f v R) (hir : ExAnteIR f v a0 R)
    (B : ℕ → Θ → Θ → ℝ) (c X : ℕ → ℝ)
    (h : ∀ T : ℕ, 0 < T →
      c T ∈ Set.Icc (0:ℝ) 1 ∧ (∀ t j, 0 ≤ B T t j) ∧
      (∀ t, |(∑ j, B T t j)-c T*f t| ≤ 1/(T:ℝ)) ∧
      (∀ j, |(∑ t, B T t j)-c T*f j| ≤ (1/(T:ℝ))*(2*(T.sqrt:ℝ)+2)) ∧
      X T = (∑ t, f t*v a0 t) + ∑ t, ∑ j, B T t j * (∑ a, R j a*v a t - v a0 t)) :
    limsup X atTop ≤ ∑ t, f t * ∑ a, R t a*v a t := by
  classical
  let O := ∑ t, f t * v a0 t
  let J (z : CouplingSpace Θ) := O + ∑ t, ∑ j, (z.2 t j).val * (∑ a, R j a*v a t - v a0 t)
  have hJ : Continuous J := by dsimp [J]; fun_prop
  have hsub (n t j) : B (n+1) t j ∈ Set.Icc (0:ℝ) 2 := by
    obtain ⟨hc,hB,hr,-,-⟩ := h (n+1) (Nat.zero_lt_succ _)
    have ht := (abs_le.mp (hr t)).2
    have hcell := single_le_sum (s := univ) (fun j _ => hB t j) (mem_univ j)
    have hft : f t ≤ 1 := (stdSimplex_subset_Icc ℝ hf).2 t
    have hcf := mul_le_mul hc.2 hft (hf.1 t) zero_le_one
    have hdiv : 1/((n+1:ℕ):ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    exact ⟨hB _ _,by linarith⟩
  let Z (n : ℕ) : CouplingSpace Θ := (⟨c (n+1),(h (n+1) (by omega)).1⟩,fun t j => ⟨_,hsub n t j⟩)
  have he (n) : X (n+1) = J (Z n) := (h (n+1) (by omega)).2.2.2.2
  rw [← limsup_nat_add X 1]
  let Y := fun n => X (n+1)
  have hcpt := isCompact_range hJ
  obtain ⟨lo,hlo⟩ := hcpt.bddBelow
  obtain ⟨hi,hhi⟩ := hcpt.bddAbove
  have hl : atTop.IsBoundedUnder (· ≥ ·) Y := ⟨lo,show ∀ᶠ n : ℕ in atTop, lo ≤ Y n from Eventually.of_forall fun n => hlo ⟨Z n,(he n).symm⟩⟩
  have hr : atTop.IsBoundedUnder (· ≤ ·) Y := ⟨hi,show ∀ᶠ n : ℕ in atTop, Y n ≤ hi from Eventually.of_forall fun n => hhi ⟨Z n,(he n).symm⟩⟩
  obtain ⟨k,hlim,hk⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hr
  obtain ⟨z,l,hstrict,hz⟩ := CompactSpace.tendsto_subseq (Z ∘ k)
  let T (n) := k (l n)+1
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ _) (hk.comp hstrict.tendsto_atTop)
  have hB (t j) : Tendsto (fun n => B (T n) t j) atTop (𝓝 (z.2 t j).val) := by
    have hproj : Continuous (fun a : CouplingSpace Θ => (a.2 t j).val) := by fun_prop
    exact (hproj.tendsto z).comp hz
  have hc : Tendsto (fun n => c (T n)) atTop (𝓝 z.1.val) := by
    have hproj : Continuous (fun a : CouplingSpace Θ => a.1.val) := by fun_prop
    exact (hproj.tendsto z).comp hz
  have hrow (t) : ∑ j, (z.2 t j).val = z.1.val * f t := by
    have h0 := (tendsto_finsetSum univ (fun j _ => hB t j)).sub (hc.mul_const (f t))
    have ha : Tendsto (fun n => 1 / (T n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hT)
    have hh := le_of_tendsto_of_tendsto' h0.abs ha (fun n => (h (T n) (Nat.zero_lt_succ _)).2.2.1 t)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  have hcol (j) : ∑ t, (z.2 t j).val = z.1.val * f j := by
    have h0 := (tendsto_finsetSum univ (fun t _ => hB t j)).sub (hc.mul_const (f j))
    have hh := le_of_tendsto_of_tendsto' h0.abs (sqrtRate.comp hT) (fun n => (h (T n) (Nat.zero_lt_succ _)).2.2.2.1 j)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  have e : limsup Y atTop = J z := by
    apply tendsto_nhds_unique (hlim.comp hstrict.tendsto_atTop)
    simpa only [Function.comp_def,Y,he] using hJ.continuousAt.tendsto.comp hz
  change limsup Y atTop ≤ _
  rw [e]
  have hh := activeCouplingPayoff f hf v R a0 hdev hir z.1 z.1.property (fun t j => (z.2 t j).val)
    (fun t j => (z.2 t j).property.1) hrow hcol
  dsimp [J,O]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hrow,mul_assoc,← mul_sum]
  linarith

theorem solution {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (v : A → Θ → ℝ) (a0 : A) (R : Θ → A → ℝ)
    (hR : ∀ θ, R θ ∈ stdSimplex ℝ A) (hdev : LacksPUD f v R) (hir : ExAnteIR f v a0 R) :
    ∃ ϕ : DynMech Unit Θ A, DynImplements (Measure.dirac ()) f (fun a θ _ => v a θ)
      a0 ϕ (fun a θ _ => f θ * R θ a) := by
  classical
  have hn : Nonempty Θ := by by_contra! h; letI : IsEmpty Θ := h; simpa using hf.2
  let z := Classical.choice hn
  obtain ⟨D,hD,hd,hgood⟩ := growingBlockQuotas f hf
  let φ := mechanism z a0 D R
  have haccount := quotaOccupationAccounting f hf z a0 D hD hd R hR
  have hφ : φ.IsMarkov := haccount.1
  let B (st : AgentStrategy Θ Θ A) (T : ℕ) (t j : Θ) := QuotaPlay.mean f a0 φ st
    (fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0) T
  let c (st : AgentStrategy Θ Θ A) (T : ℕ) := QuotaPlay.mean f a0 φ st (fun _ h _ => if Live (pubHist h) then 1 else 0) T
  have hB (t j) : Tendsto (fun n => B truthful n t j) atTop (𝓝 (if t = j then f t else 0)) :=
    truthfulQuota f hf a0 φ hφ z D hD hgood t j
  have hval (g : A → Θ → ℝ) : Tendsto (fun T => avgPayoff (Measure.dirac ()) f a0 (fun a t _ => g a t) φ truthful T)
      atTop (𝓝 (∑ t, f t * ∑ a, R t a * g a t)) := by
    let U (t j) := (∑ a, R j a * g a t) - g a0 t
    have hh : Tendsto (fun T => (∑ t, f t * g a0 t) + ∑ t, ∑ j, B truthful T t j * U t j) atTop
        (𝓝 ((∑ t, f t * g a0 t) + ∑ t, ∑ j, (if t = j then f t else 0)*U t j)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun j _ => (hB t j).mul_const _)
    have ht := hh.congr' (f₂ := fun T => avgPayoff (Measure.dirac ()) f a0 (fun a t _ => g a t) φ truthful T) (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
      exact ((haccount.2 truthful validTruth T hT).2.2.2.2 g).symm)
    simpa [U,ite_mul,mul_sub,sum_sub_distrib] using ht
  refine ⟨φ,hφ,truthful,⟨validTruth,fun st hs => ?_⟩,?_⟩
  · rw [(hval v).liminf_eq]
    apply limitingPayoff f hf v a0 R hdev hir (B st) (c st)
    intro T ht
    obtain ⟨hc,hb,hr,hc',he⟩ := haccount.2 st hs T ht
    exact ⟨hc,hb,hr,hc',he v⟩
  · intro a t ω
    have hh := hval (fun a' t' => if a' = a ∧ t' = t then 1 else 0)
    simpa [payoffOccupationIdentity (Measure.dirac ()) f hf a0 _ φ hφ truthful validTruth,mul_ite,ite_and,sum_ite_irrel] using hh
