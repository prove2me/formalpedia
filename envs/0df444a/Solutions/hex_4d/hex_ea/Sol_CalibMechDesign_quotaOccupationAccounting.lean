-- Prove2me | solution 1 for CalibMechDesign.quotaOccupationAccounting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:21:40.512761+00:00
-- url     : https://prove2.me/submissions/612179fd-4e22-485f-b04e-1c32b2a09ed0

import Definitions.hex_10.hex_84.Def_CalibMechDesign_QuotaPlay
import Theorems.hex_39.hex_ac.Thm_CalibMechDesign_prefixStatisticExpectation
open CalibMechDesign CalibMechDesign.QuotaPlay MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped ENNReal
private theorem stepProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
  classical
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
private theorem stepType {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (θ : Θ) :
    stepLaw f a0 φ st t (s,h) {r | r.1 = θ} = ENNReal.ofReal (f θ) := by
  classical
  have : IsMarkovKernel (φ.κ t) := hφ t
  have : IsMarkovKernel (st.σ t) := (hs t).2.2
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply]
  have he (j : Θ) (m : M) : (fun a : A => (j, Sum.inl m, a)) ⁻¹' {r : Rec Θ M A | r.1 = θ} =
      if j = θ then Set.univ else ∅ := by by_cases h : j = θ <;> ext <;> simp [h]
  simp only [he]; rw [sum_eq_single θ]
  · simp only [ite_true,measure_univ,lintegral_one,mul_one,if_pos rfl]
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]; simp
  · intro j _ hj; simp [hj]
  · simp

open Classical
section
variable {Θ A : Type*} [Fintype Θ] [Fintype A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (a0 : A) (φ : DynMech Unit Θ A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ Θ A) (hs : st.IsValid)

private abbrev Stat (Θ A : Type*) := (n : ℕ) → (Fin n → Rec Θ Θ A) → Rec Θ Θ A → ℝ

private noncomputable def meanL (T : ℕ) : Stat Θ A →ₗ[ℝ] ℝ where
  toFun G := QuotaPlay.mean f a0 φ st G T
  map_add' G H := by
    classical
    have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
    have := playProb (Measure.dirac ()) f hf a0 φ hφ st hs T
    simp [QuotaPlay.mean,Pi.add_apply,sum_add_distrib,integral_add Integrable.of_finite Integrable.of_finite,mul_add]
  map_smul' c G := by
    classical
    simp [QuotaPlay.mean,← mul_sum,integral_const_mul,mul_left_comm]

include hf hφ hs
private theorem meanCon (T : ℕ) (G H : Stat Θ A)
    (he : ∀ n h, ∑ r : Rec Θ Θ A, (stepLaw f a0 φ st n ((),h) {r}).toReal * G n h r =
                 ∑ r : Rec Θ Θ A, (stepLaw f a0 φ st n ((),h) {r}).toReal * H n h r) :
    QuotaPlay.mean f a0 φ st G T = QuotaPlay.mean f a0 φ st H T := by
  classical
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have := playProb (Measure.dirac ()) f hf a0 φ hφ st hs T
  unfold QuotaPlay.mean; congr 1
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl; intro i _
  rw [prefixStatisticExpectation _ f hf a0 φ hφ st hs T i (fun _ => G i.val),
      prefixStatisticExpectation _ f hf a0 φ hφ st hs T i (fun _ => H i.val)]
  apply integral_congr_ae; filter_upwards with x; exact he _ _

private theorem meanOne (T : ℕ) (ht : 0 < T) :
    QuotaPlay.mean f a0 φ st (fun _ _ _ => 1) T = 1 := by
  have := playProb (Measure.dirac ()) f hf a0 φ hφ st hs T
  simp [QuotaPlay.mean,ht.ne']

private theorem meanNonneg (T : ℕ) (G : Stat Θ A) (hg : ∀ n h r, 0 ≤ G n h r) :
    0 ≤ QuotaPlay.mean f a0 φ st G T := by
  exact mul_nonneg (by positivity) (integral_nonneg fun x => sum_nonneg fun i _ => hg ..)

private theorem pathBound (T : ℕ) (G : Stat Θ A) (b : ℝ)
    (he : ∀ (x : Fin T → Rec Θ Θ A), ∑ i : Fin T, G i.val (fun l => x (l.castLE i.isLt.le)) (x i) ≤ b) :
    QuotaPlay.mean f a0 φ st G T ≤ (1/(T:ℝ))*b := by
  classical
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have := playProb (Measure.dirac ()) f hf a0 φ hφ st hs T
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using integral_mono (μ := playLaw (Measure.dirac ()) f a0 φ st T) Integrable.of_finite (integrable_const b) (fun x => he x.2)

private theorem condType (T : ℕ) (H : (n : ℕ) → (Fin n → Rec Θ Θ A) → ℝ) (t : Θ) :
    QuotaPlay.mean f a0 φ st (fun n h r => if r.1 = t then H n h else 0) T =
      f t * QuotaPlay.mean f a0 φ st (fun n h _ => H n h) T := by
  classical
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let L := meanL f hf a0 φ hφ st hs T
  let V : Stat Θ A := fun n h _ => H n h
  change _ = f t • L V
  rw [← map_smul]
  apply meanCon _ hf _ _ hφ _ hs
  intro n h
  have hQ := stepProb f hf a0 φ hφ st hs n ((),h)
  let Q := stepLaw f a0 φ st n ((),h)
  have ht : ∑ r : Rec Θ Θ A, (if r.1 = t then (Q {r}).toReal else 0) = f t := by
    have he : {r : Rec Θ Θ A | r.1 = t} = ↑(univ.filter (fun r : Rec Θ Θ A => r.1 = t)) := by ext; simp
    rw [← sum_filter,← ENNReal.toReal_sum (fun r _ => measure_ne_top Q {r}),sum_measure_singleton,← he]
    change (stepLaw f a0 φ st n ((),h) _).toReal = _
    rw [stepType _ _ _ hφ _ hs,ENNReal.toReal_ofReal (hf.1 _)]
  have hall : ∑ r : Rec Θ Θ A, (Q {r}).toReal = 1 := by
    simp [← ENNReal.toReal_sum (fun r _ => measure_ne_top Q {r}),Q]
  change (∑ r, (Q {r}).toReal * (if r.1 = t then H n h else 0)) =
      ∑ r, (Q {r}).toReal * ((f t) * H n h)
  have e (r : Rec Θ Θ A) : (Q {r}).toReal * (if r.1 = t then H n h else 0) = (if r.1 = t then (Q {r}).toReal else 0)*H n h := by split_ifs <;> simp
  simp only [e,← sum_mul,ht,hall,one_mul]
end

section
variable {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (z : Θ) (a0 : A)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (hD : ∀ n x, D n x ∈ stdSimplex ℝ Θ)
    (R : Θ → A → ℝ) (hR : ∀ j, R j ∈ stdSimplex ℝ A)

include hD
private theorem weightPos (n h m j) : 0 ≤ @weight Θ A z D n h m j := by
  classical
  by_cases e : Live h <;> cases m <;> simp [weight,e,fun x => (hD n x).1 j]

private theorem weightSum (n h m) :
    ∑ j, @weight Θ A z D n h m j = if Live h ∧ m ≠ Sum.inr () then 1 else 0 := by
  classical
  by_cases e : Live h <;> cases m <;> simp [weight,e,fun x => (hD n x).2]

include hR
private theorem ruleProb (n h m) : rule z a0 D R n h m ∈ stdSimplex ℝ A := by
  classical
  by_cases e : Live h
  · refine ⟨fun a => ?_,?_⟩
    · simp only [rule,if_pos e]; exact sum_nonneg fun j _ => mul_nonneg (weightPos z D hD ..) ((hR j).1 a)
    · simp only [rule,if_pos e]; rw [sum_comm]
      simp only [← mul_sum,fun j => (hR j).2,mul_one,weightSum z D hD]; simp [e]
  · exact ⟨fun a => by simp [rule,e]; split_ifs <;> norm_num,by simp [rule,e]⟩

private theorem qMarkov : (mechanism z a0 D R).IsMarkov := by
  classical
  intro n; constructor; intro x; constructor
  change (∑ a, ENNReal.ofReal (rule z a0 D R n x.2.1 x.2.2 a) • Measure.dirac a) Set.univ = 1
  have hr := ruleProb z a0 D hD R hR n x.2.1 x.2.2
  simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun a _ => hr.1 a),hr.2]

omit hD hR in
private theorem qPoint (n) (x : Unit × (Fin n → (Θ ⊕ Unit) × A) × Θ) (a : A) :
    (mechanism z a0 D R).κ n x {a} = ENNReal.ofReal (rule z a0 D R n x.2.1 x.2.2 a) := by
  classical
  change (∑ a', ENNReal.ofReal (rule z a0 D R n x.2.1 x.2.2 a') • Measure.dirac a') {a} = _
  simp [Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite]

include hf
private theorem quotaPay (st : AgentStrategy Θ Θ A) (hs : st.IsValid) (T : ℕ) (hT : 0 < T) (g : A → Θ → ℝ) :
    let φ := mechanism z a0 D R
    let B (t j : Θ) := QuotaPlay.mean f a0 φ st (fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0) T
    avgPayoff (Measure.dirac ()) f a0 (fun a t _ => g a t) φ st T =
      (∑ t, f t * g a0 t) + ∑ t, ∑ j, B t j * (∑ a, R j a * g a t - g a0 t) := by
  classical
  intro φ B
  have hφ : φ.IsMarkov := qMarkov z a0 D hD R hR
  let L := meanL f hf a0 φ hφ st hs T
  let V (t) : Stat Θ A := fun _ _ r => if r.1 = t then 1 else 0
  let W (t j) : Stat Θ A := fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0
  let G : Stat Θ A := fun _ _ r => g r.2.2 r.1
  let profit (t j) := ∑ a, R j a * g a t - g a0 t
  let H : Stat Θ A := (∑ t, (g a0 t) • V t) + ∑ t, ∑ j, (profit t j) • W t j
  have hV t : L (V t) = f t := by
    change QuotaPlay.mean _ _ _ _ _ _ = _
    rw [show QuotaPlay.mean f a0 φ st (V t) T = _ from condType f hf a0 φ hφ st hs T (fun _ _ => 1) t,meanOne _ hf _ _ hφ _ hs T hT,mul_one]
  have hH n h (rec : Rec Θ Θ A) : H n h rec =
      g a0 rec.1 + ∑ j, weight z D n (pubHist h) rec.2.1 j * profit rec.1 j := by
    simp [H,V,W,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,mul_ite,sum_ite_irrel,mul_comm]
  have calcH n h : ∑ r, (stepLaw f a0 φ st n ((),h) {r}).toReal * G n h r =
      ∑ r, (stepLaw f a0 φ st n ((),h) {r}).toReal * H n h r := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl; intro θ _
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl; intro m _
    simp only [stepPoint,qPoint,ENNReal.toReal_mul,hH,G]
    cases m with
    | inr j =>
      simp only [Sum.elim_inr,apply_ite ENNReal.toReal,ENNReal.toReal_zero,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
      by_cases e : Live (pubHist h) <;> simp [weight,e]
    | inl m =>
      have hr := ruleProb z a0 D hD R hR n (pubHist h) m
      have pr (a) : (φ.κ n ((),pubHist h,m) {a}).toReal = rule z a0 D R n (pubHist h) m a := by
        rw [show φ.κ n ((),pubHist h,m) {a} = _ from qPoint z a0 D R n _ a,ENNReal.toReal_ofReal (hr.1 _)]
      simp only [Sum.elim_inl,ENNReal.toReal_mul,pr,mul_assoc,← mul_sum,← sum_mul,hr.2,one_mul]
      congr 1; congr 1; congr 1
      by_cases e : Live (pubHist h)
      · have hsum := weightSum z D hD n (pubHist h) (Sum.inl m)
        rw [if_pos ⟨e,Sum.inl_ne_inr⟩] at hsum
        simp only [rule,if_pos e,sum_mul]; rw [sum_comm]
        simp only [profit,mul_sub,sum_sub_distrib,← sum_mul,hsum,one_mul,mul_assoc,mul_sum]; ring
      · simp [rule,weight,e,ite_mul]
  have havg : avgPayoff (Measure.dirac ()) f a0 (fun a t _ => g a t) φ st T = L G := by
    simp [L,meanL,QuotaPlay.mean,G,avgPayoff,integral_const_mul]
  rw [havg,show L G = L H from meanCon f hf a0 φ hφ st hs T G H calcH]
  simp only [H,map_add,map_sum,map_smul,smul_eq_mul,hV]
  simp [B,W,L,meanL,profit,mul_comm]
end

private theorem stopped {X : Type*} [Fintype X] (f : X → ℝ) (hf : f ∈ stdSimplex ℝ X)
    (D : (t : ℕ) → (Fin (t+1) → X) → X → ℝ)
    (hD : ∀ (x : ℕ → X) (n : ℕ) (j : X),
      |(∑ t ∈ range n, D t (fun i => x i.val) j) - n*f j| ≤ 2*(n.sqrt:ℝ)+1)
    (x : ℕ → X) (quit : ℕ → Prop) [DecidablePred quit] (T : ℕ) :
    let live (i : ℕ) := ∀ l : Fin i, ¬ quit l.val
    let c := ∑ i ∈ range T, if live i then (1:ℝ) else 0
    (∑ i ∈ range T, if live i ∧ quit i then (1:ℝ) else 0) ≤ 1 ∧
    ∀ j, |(∑ i ∈ range T, if live i ∧ ¬ quit i then D i (fun l => x l.val) j else 0) - c*f j| ≤
      2*(T.sqrt:ℝ)+2 := by
  classical
  intro live c
  let Q := ∃ i, i < T ∧ quit i
  let L := if h : Q then Nat.find h else T
  have hL : L ≤ T := by
    dsimp [L]; split_ifs with h
    · exact (Nat.find_spec h).1.le
    · exact le_rfl
  have first (i : ℕ) (hi : i < T) : (live i ∧ ¬ quit i) ↔ i < L := by
    by_cases h : Q
    · simp only [L,dif_pos h]; constructor
      · rintro ⟨hp,hq⟩; by_contra! hn
        rcases lt_or_eq_of_le hn with hl|hl
        · exact hp ⟨_,hl⟩ (Nat.find_spec h).2
        · exact hq (hl ▸ (Nat.find_spec h).2)
      · intro hl
        have hh (k) (hk : k ≤ i) : ¬ quit k := fun e =>
          Nat.find_min h (hk.trans_lt hl) ⟨hk.trans_lt hi,e⟩
        exact ⟨fun k => hh _ k.isLt.le,hh _ le_rfl⟩
    · have hn (k) (hk : k < T) : ¬ quit k := fun hq => h ⟨k,hk,hq⟩
      exact ⟨fun _ => by simpa [L,h],fun _ => ⟨fun l => hn _ (l.isLt.trans hi),hn _ hi⟩⟩
  have eqL (i : ℕ) (hi : i < T) (hl : live i ∧ quit i) : i = L := by
    have h : Q := ⟨i,hi,hl.2⟩
    dsimp [L]; rw [dif_pos h]; apply le_antisymm _ (Nat.find_min' h ⟨hi,hl.2⟩)
    by_contra! lt; exact hl.1 ⟨_,lt⟩ (Nat.find_spec h).2
  have once : (∑ i ∈ range T, if live i ∧ quit i then (1:ℝ) else 0) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range T, if i = L then (1:ℝ) else 0 := by
        apply sum_le_sum; intro i hi; by_cases e : live i ∧ quit i
        · rw [if_pos e,if_pos (eqL i (mem_range.mp hi) e)]
        · simp [e]; split_ifs <;> norm_num
      _ ≤ _ := by simp; split_ifs <;> norm_num
  have trunc (g : ℕ → ℝ) : ∑ i ∈ range T, (if live i ∧ ¬ quit i then g i else 0) = ∑ i ∈ range L, g i := by
    rw [← sum_filter]
    congr 1; ext i; simp only [mem_filter,mem_range]
    exact ⟨fun h => (first i h.1).mp h.2,fun h => ⟨h.trans_le hL,(first i (h.trans_le hL)).mpr h⟩⟩
  have htime : c = L + ∑ i ∈ range T, if live i ∧ quit i then (1:ℝ) else 0 := by
    have he (i) : (if live i then (1:ℝ) else 0) =
        (if live i ∧ ¬ quit i then 1 else 0)+(if live i ∧ quit i then 1 else 0) := by
      by_cases hl : live i <;> by_cases hq : quit i <;> simp [hl,hq]
    simp only [c,he,sum_add_distrib,trunc,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine ⟨once,fun j => ?_⟩
  rw [trunc]
  have hz : 0 ≤ ∑ i ∈ range T, if live i ∧ quit i then (1:ℝ) else 0 := sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hb := abs_le.mp (hD x L j)
  have hw := (stdSimplex_subset_Icc ℝ hf).2 j
  change f j ≤ 1 at hw
  have hsmall : (L.sqrt:ℝ) ≤ T.sqrt := by exact_mod_cast Nat.sqrt_le_sqrt hL
  rw [htime,add_mul]; apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hz (hf.1 j),mul_le_mul once hw (hf.1 j) zero_le_one]

private theorem pathQuota {Θ A : Type*} [Fintype Θ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (z : Θ) (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ)
    (hd : ∀ (x : ℕ → Θ) (n : ℕ) (j : Θ), |(∑ t ∈ range n, D t (fun i => x i.val) j)-n*f j| ≤ 2*(n.sqrt:ℝ)+1)
    (T : ℕ) (x : Fin T → Rec Θ Θ A) :
    let pub (i : Fin T) := pubHist (fun l : Fin i.val => x (l.castLE i.isLt.le))
    (∑ i : Fin T, if Live (pub i) ∧ (x i).2.1 = Sum.inr () then (1:ℝ) else 0) ≤ 1 ∧
    ∀ j, |(∑ i : Fin T, weight z D i.val (pub i) (x i).2.1 j) -
      (∑ i : Fin T, if Live (pub i) then (1:ℝ) else 0)*f j| ≤ 2*(T.sqrt:ℝ)+2 := by
  classical
  intro pub
  let raw (n : ℕ) : Θ ⊕ Unit := if h : n < T then (x ⟨n,h⟩).2.1 else Sum.inr ()
  let q (n) := raw n = Sum.inr ()
  let reports (n) := (raw n).elim id (fun _ => z)
  let live (i : ℕ) := ∀ l : Fin i, ¬ q l.val
  have hr (i : Fin T) : raw i.val = (x i).2.1 := dif_pos i.isLt
  have hl (i : Fin T) : Live (pub i) ↔ live i.val := by
    change (∀ l : Fin i.val, (x (l.castLE i.isLt.le)).2.1 ≠ Sum.inr ()) ↔ ∀ l : Fin i.val, raw l.val ≠ Sum.inr ()
    simp [raw,fun l : Fin i.val => l.isLt.trans i.isLt]; rfl
  have hw (i : Fin T) (j) : weight z D i.val (pub i) (x i).2.1 j =
      if live i.val ∧ ¬ q i.val then D i.val (fun l => reports l.val) j else 0 := by
    have hx (m : Θ) (hm : (x i).2.1 = Sum.inl m) :
        Fin.snoc (α := fun _ : Fin (i.val+1) => Θ) (fun l => ((pub i l).1).elim id (fun _ => z)) m =
        (fun l => reports l.val) := by
      funext l; refine Fin.lastCases ?_ (fun k => ?_) l
      · simp [reports,hr i,hm]
      · simp [reports,raw,k.isLt.trans i.isLt,pub,pubHist]; rfl
    cases e : (x i).2.1 with
    | inl m => by_cases h : Live (pub i) <;> simp [weight,h,← hl,q,hr,e,hx m e]
    | inr m => by_cases h : Live (pub i) <;> simp [weight,h,← hl,q,hr,e]
  obtain ⟨hz,hc⟩ := stopped f hf D hd reports q T
  change (∑ i ∈ range T, if live i ∧ q i then (1:ℝ) else 0) ≤ 1 at hz
  change ∀ j, |(∑ i ∈ range T, if live i ∧ ¬ q i then D i (fun l => reports l.val) j else 0) -
      (∑ i ∈ range T, if live i then (1:ℝ) else 0)*f j| ≤ _ at hc
  constructor
  · rw [← Fin.sum_univ_eq_sum_range] at hz
    simpa only [hl,q,hr] using hz
  · intro j
    have h := hc j
    rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
    simpa only [hw,hl] using h

section
variable {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
private theorem quotaMargins
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (z : Θ) (a0 : A)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (hD : ∀ n x, D n x ∈ stdSimplex ℝ Θ)
    (hd : ∀ (x : ℕ → Θ) (n : ℕ) (j : Θ), |(∑ t ∈ range n, D t (fun i => x i.val) j)-n*f j| ≤ 2*(n.sqrt:ℝ)+1)
    (R : Θ → A → ℝ) (hR : ∀ j, R j ∈ stdSimplex ℝ A)
    (st : AgentStrategy Θ Θ A) (hs : st.IsValid) (T : ℕ) (hT : 0 < T) :
    let φ := mechanism z a0 D R
    let B (t j : Θ) := QuotaPlay.mean f a0 φ st (fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0) T
    let c := QuotaPlay.mean f a0 φ st (fun _ h _ => if Live (pubHist h) then 1 else 0) T
    c ∈ Set.Icc (0:ℝ) 1 ∧ (∀ t j, 0 ≤ B t j) ∧
      (∀ t, |∑ j, B t j - c*f t| ≤ 1/(T:ℝ)) ∧
      ∀ j, |∑ t, B t j - c*f j| ≤ (1/(T:ℝ))*(2*(T.sqrt:ℝ)+2) := by
  classical
  intro φ B c
  have hφ : φ.IsMarkov := qMarkov z a0 D hD R hR
  let L := meanL f hf a0 φ hφ st hs T
  let U : Stat Θ A := fun _ h _ => if Live (pubHist h) then 1 else 0
  let V (t) : Stat Θ A := fun n h r => if r.1 = t then U n h r else 0
  let W (t j) : Stat Θ A := fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0
  let X (t) : Stat Θ A := fun _ h r => if Live (pubHist h) ∧ r.2.1 = Sum.inr () ∧ r.1 = t then 1 else 0
  have hV t : L (V t) = c*f t := (condType f hf a0 φ hφ st hs T (fun _ h => if Live (pubHist h) then 1 else 0) t).trans (mul_comm ..)
  have path (x : Fin T → Rec Θ Θ A) := pathQuota f hf z D hd T x
  have hx (t) : L (X t) ≤ 1/(T:ℝ) := by
    apply le_trans (pathBound f hf a0 φ hφ st hs T (X t) 1 ?_) (by simp)
    intro x
    refine le_trans (sum_le_sum (g := fun i : Fin T => if Live (pubHist (fun l : Fin i.val => x (l.castLE i.isLt.le))) ∧ (x i).2.1 = Sum.inr () then (1:ℝ) else 0) ?_) (path x).1
    intro i _; dsimp [X]; split_ifs <;> simp_all
  have hx0 t : 0 ≤ L (X t) := meanNonneg f hf a0 φ hφ st hs _ _ (fun n h r => by dsimp [X]; split_ifs <;> norm_num)
  have hu0 : 0 ≤ L U := meanNonneg f hf a0 φ hφ st hs _ _ (fun n h r => by dsimp [U]; split_ifs <;> norm_num)
  have hu : L U ≤ 1 := by
    apply le_trans (pathBound f hf a0 φ hφ st hs T U (T:ℝ) ?_) (by simp [hT.ne'])
    intro x
    simpa using sum_le_sum (s := (univ : Finset (Fin T))) (g := fun _ => (1:ℝ)) (fun i _ => show U i.val (fun l => x (l.castLE i.isLt.le)) (x i) ≤ 1 by dsimp [U]; split_ifs <;> norm_num)
  refine ⟨⟨hu0,hu⟩,fun t j => ?_,fun t => ?_,fun j => ?_⟩
  · apply meanNonneg f hf a0 φ hφ st hs
    intro n h r; split_ifs <;> first | exact weightPos z D hD .. | rfl
  · have eq : (∑ j, W t j) = V t - X t := by
      funext n h r
      by_cases eql : r.1 = t <;> by_cases e : Live (pubHist h) <;> by_cases ej : r.2.1 = Sum.inr () <;>
        simp [Finset.sum_apply,W,V,X,U,eql,e,ej,weightSum z D hD]
    change |(∑ j, L (W t j)) - c*f t| ≤ _
    rw [← map_sum,eq,map_sub,hV]; simp only [sub_sub_cancel_left,abs_neg,abs_of_nonneg (hx0 t)]
    exact hx t
  · let Y : Stat Θ A := (∑ t, W t j) - (f j) • U
    have hY (n h r) : Y n h r = weight z D n (pubHist h) r.2.1 j -
        (if Live (pubHist h) then 1 else 0)*f j := by
      simp [Y,W,U,Finset.sum_apply,mul_comm]
    have hp (x : Fin T → Rec Θ Θ A) : |∑ i : Fin T, Y i.val (fun l => x (l.castLE i.isLt.le)) (x i)| ≤ 2*(T.sqrt:ℝ)+2 := by
      simpa only [hY,sum_sub_distrib,← sum_mul] using (path x).2 j
    have up := pathBound f hf a0 φ hφ st hs T Y _ (fun x => (abs_le.mp (hp x)).2)
    have lo := pathBound f hf a0 φ hφ st hs T (-Y) (2*(T.sqrt:ℝ)+2) (fun x => by
      simp only [Pi.neg_apply,sum_neg_distrib]; linarith [(abs_le.mp (hp x)).1])
    change L (-Y) ≤ _ at lo; change L Y ≤ _ at up; rw [map_neg] at lo
    have hab : |L Y| ≤ (1/(T:ℝ))*(2*(T.sqrt:ℝ)+2) := abs_le.mpr ⟨by linarith,up⟩
    change |(∑ t, L (W t j)) - c*f j| ≤ _
    simpa only [Y,map_sub,map_sum,map_smul,smul_eq_mul,show L U = c from rfl,mul_comm (f j) c] using hab
end
theorem solution {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (z : Θ) (a0 : A)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (hD : ∀ n x, D n x ∈ stdSimplex ℝ Θ)
    (hd : ∀ (x : ℕ → Θ) (n : ℕ) (j : Θ), |(∑ t ∈ range n, D t (fun i => x i.val) j)-n*f j| ≤ 2*(n.sqrt:ℝ)+1)
    (R : Θ → A → ℝ) (hR : ∀ j, R j ∈ stdSimplex ℝ A) :
    let φ := mechanism z a0 D R
    φ.IsMarkov ∧ ∀ (st : AgentStrategy Θ Θ A), st.IsValid → ∀ T : ℕ, 0 < T →
      let B (t j : Θ) := QuotaPlay.mean f a0 φ st (fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0) T
      let c := QuotaPlay.mean f a0 φ st (fun _ h _ => if Live (pubHist h) then 1 else 0) T
      c ∈ Set.Icc (0:ℝ) 1 ∧ (∀ t j, 0 ≤ B t j) ∧ (∀ t, |(∑ j, B t j) - c*f t| ≤ 1/(T:ℝ)) ∧
      (∀ j, |(∑ t, B t j) - c*f j| ≤ (1/(T:ℝ))*(2*(T.sqrt:ℝ)+2)) ∧
      ∀ g : A → Θ → ℝ, avgPayoff (Measure.dirac ()) f a0 (fun a t _ => g a t) φ st T =
        (∑ t, f t * g a0 t) + ∑ t, ∑ j, B t j * (∑ a, R j a * g a t - g a0 t) := by
  classical
  refine ⟨qMarkov z a0 D hD R hR,?_⟩
  intro st hs T ht
  obtain ⟨hc,hb,hr,hl⟩ := quotaMargins f hf z a0 D hD hd R hR st hs T ht
  exact ⟨hc,hb,hr,hl,quotaPay f hf z a0 D hD R hR st hs T ht⟩
