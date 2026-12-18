-- Prove2me | solution 1 for CalibMechDesign.finiteDynamicRevelation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:47:12.571316+00:00
-- url     : https://prove2.me/submissions/37769488-9356-4ab5-9701-89759ddd5fe7

import Theorems.hex_a4.hex_f5.Thm_CalibMechDesign_finiteChannelMarginal
import Definitions.hex_f1.hex_3b.Def_CalibMechDesign_FinitePlayTable
open CalibMechDesign CalibMechDesign.PlayTable MeasureTheory ProbabilityTheory Finset Filter Topology Classical
open scoped ENNReal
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


section
variable {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]

private theorem decisionProb (st : AgentStrategy Θ M A) (hs : st.IsValid) (n t m a θ) :
    decision st n t m a θ ∈ stdSimplex ℝ (Act M) := by
  classical
  have : IsMarkovKernel (st.σ n) := (hs n).2.2
  let x := (hist t m a,θ)
  have hp := (hs n).2.1 x
  have hm : ∑ i : M, ((st.σ n x) {i}).toReal = 1 := by simp [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  constructor
  · rintro (i|i)
    exacts [mul_nonneg hp.1 ENNReal.toReal_nonneg,sub_nonneg.mpr hp.2]
  · change ∑ i : M ⊕ Unit, _ = _
    rw [Fintype.sum_sum_type]; simp only [decision,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    change (∑ i : M, st.p n x * ((st.σ n x) {i}).toReal) + (1-st.p n x) = 1
    rw [← mul_sum,hm]; ring

private theorem chanceProb (φ : DynMech S M A) (hφ : φ.IsMarkov) (a0 : A) (n s m a j) :
    chance φ a0 n s m a j ∈ stdSimplex ℝ A := by
  classical
  cases j with
  | inl j =>
    have : IsMarkovKernel (φ.κ n) := hφ n
    exact ⟨fun _ => ENNReal.toReal_nonneg,by simp [chance,← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]⟩
  | inr j => exact ⟨fun y => by dsimp [chance]; split_ifs <;> norm_num,by simp [chance]⟩

private theorem realizeChance (a0 : A) (Q : Chance S M A) (hQ : ∀ n s m a j, Q n s m a j ∈ stdSimplex ℝ A)
    (hn : ∀ n s m a y, Q n s m a (Sum.inr ()) y = if y = a0 then 1 else 0) :
    ∃ φ : DynMech S M A, φ.IsMarkov ∧ chance φ a0 = Q := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let φ : DynMech S M A := ⟨fun n => Kernel.ofFunOfCountable (fun x =>
    ∑ a, ENNReal.ofReal (Q n x.1 (fun i => (x.2.1 i).1) (fun i => (x.2.1 i).2) (Sum.inl x.2.2) a) • Measure.dirac a)⟩
  refine ⟨φ,?_,?_⟩
  · intro n; constructor; intro x; constructor
    let q := Q n x.1 (fun i => (x.2.1 i).1) (fun i => (x.2.1 i).2) (Sum.inl x.2.2)
    have hq : q ∈ stdSimplex ℝ A := hQ ..
    change (∑ a, ENNReal.ofReal (q a) • Measure.dirac a) Set.univ = 1
    simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun a _ => hq.1 a),hq.2]
  · funext n s m a j y
    cases j with
    | inl j =>
      change ((∑ b, ENNReal.ofReal (Q n s m a (Sum.inl j) b) • Measure.dirac b) {y}).toReal = _
      simp [Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite,ENNReal.toReal_ofReal ((hQ ..).1 y)]
    | inr j => exact (hn n s m a y).symm

private theorem realizeDecision (m0 : M) (P : Policy Θ M A) (hP : ∀ n t m a θ, P n t m a θ ∈ stdSimplex ℝ (Act M)) :
    ∃ st : AgentStrategy Θ M A, st.IsValid ∧ decision st = P := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let q (n) (x : (Fin n → Rec Θ M A) × Θ) := P n (fun i => (x.1 i).1) (fun i => (x.1 i).2.1) (fun i => (x.1 i).2.2) x.2
  let mass (n) (x : (Fin n → Rec Θ M A) × Θ) := ∑ j : M, q n x (Sum.inl j)
  have hq n x : q n x ∈ stdSimplex ℝ _ := hP ..
  have ht n x : mass n x + q n x (Sum.inr ()) = 1 := by
    have h := (hq n x).2
    change ∑ i : M ⊕ Unit, q n x i = 1 at h; simpa only [Fintype.sum_sum_type,Fintype.sum_unique] using h
  have hpos n x : 0 ≤ mass n x := sum_nonneg fun j _ => (hq n x).1 _
  let s n x j := if mass n x = 0 then (if j = m0 then 1 else 0) else q n x (Sum.inl j) / mass n x
  have hdist n x : s n x ∈ stdSimplex ℝ M := by
    by_cases e : mass n x = 0
    · exact ⟨fun j => by simp [s,e]; split_ifs <;> norm_num,by simp [s,e]⟩
    · exact ⟨fun j => by simpa only [s,if_neg e] using div_nonneg ((hq n x).1 _) (hpos n x),
        by simp only [s,if_neg e,← sum_div]; exact div_self e⟩
  let st : AgentStrategy Θ M A := ⟨mass,fun n => Kernel.ofFunOfCountable (fun x => ∑ j, ENNReal.ofReal (s n x j) • Measure.dirac j)⟩
  refine ⟨st,?_,?_⟩
  · intro n
    refine ⟨Measurable.of_discrete,fun x => ⟨hpos n x,by change mass n x ≤ 1; linarith [ht n x,(hq n x).1 (Sum.inr ())]⟩,?_⟩
    constructor; intro x; constructor
    change (∑ j, ENNReal.ofReal (s n x j) • Measure.dirac j) Set.univ = 1
    simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun j _ => (hdist n x).1 j),(hdist n x).2]
  · funext n t m a θ j
    let x := (hist t m a,θ)
    change decision st n t m a θ j = q n x j
    cases j with
    | inr j => change 1-mass n x = _; linarith [ht n x]
    | inl j =>
      change mass n x * ((∑ j, ENNReal.ofReal (s n x j) • Measure.dirac j) {j}).toReal = _
      simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,ENNReal.toReal_ofReal ((hdist n x).1 j)]
      by_cases e : mass n x = 0
      · rw [e,zero_mul]; exact le_antisymm ((hq n x).1 _) ((single_le_sum (s := univ) (f := fun j => q n x (Sum.inl j)) (fun j _ => (hq n x).1 _) (mem_univ j)).trans_eq e)
      · simp [s,e]; field_simp
end

section
variable {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]

private theorem stepReal (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (a0 : A)
    (φ : DynMech S M A) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (n s t m a θ j y) :
    (stepLaw f a0 φ st n (s,hist t m a) {(θ,j,y)}).toReal =
      f θ * (decision st n t m a θ j * chance φ a0 n s m a j y) := by
  classical
  rw [stepPoint]; cases j with
  | inl j =>
    rw [show pubHist (hist t m a) = publicHist m a from rfl]
    simp [decision,chance,ENNReal.toReal_ofReal (hf.1 θ),ENNReal.toReal_ofReal ((hs n).2.1 (hist t m a,θ)).1,mul_assoc]
  | inr j =>
    by_cases e : y = a0 <;> simp [decision,chance,e,ENNReal.toReal_ofReal (hf.1 θ),ENNReal.toReal_ofReal (sub_nonneg.mpr ((hs n).2.1 (hist t m a,θ)).2)]

private theorem realPath (ρ : Measure S) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (a0 : A)
    (φ : DynMech S M A) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T s t m a) :
    (playLaw ρ f a0 φ st T {(s,hist t m a)}).toReal =
      (ρ {s}).toReal * (∏ i, f (t i)) *
        (agentMass (decision st) t m a * chanceMass (chance φ a0) s m a) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction T with
  | zero =>
    rw [playLaw,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    simp [agentMass,chanceMass,Set.preimage,funext_iff,hist,Set.setOf_eq_eq_singleton]
  | succ T ih =>
    let i := Fin.last T
    have he : hist t m a = Fin.snoc (α := fun _ : Fin (T+1) => Rec Θ M A) (hist (Fin.init t) (Fin.init m) (Fin.init a)) (t i,m i,a i) := (Fin.snoc_init_self (hist t m a)).symm
    rw [he,playMass,ENNReal.toReal_mul,ih,stepReal f hf _ _ _ hs]
    simp only [agentMass,chanceMass,Fin.prod_univ_castSucc]
    change _ = (ρ {s}).toReal * ((∏ j : Fin T, f ((Fin.init t) j)) * f (t i)) *
      ((agentMass (decision st) (Fin.init t) (Fin.init m) (Fin.init a) * decision st T (Fin.init t) (Fin.init m) (Fin.init a) (t i) (m i)) *
       (chanceMass (chance φ a0) s (Fin.init m) (Fin.init a) * chance φ a0 T s (Fin.init m) (Fin.init a) (m i) (a i)))
    dsimp only [agentMass,chanceMass,pre,Fin.init,i]; ring

private theorem outcomeMass (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) (s : S) (t : Fin T → Θ) (a : Fin T → A) :
    (((playLaw ρ f a0 φ st T).map outcomePath) {(s,fun i => (t i,a i))}).toReal =
      (ρ {s}).toReal * (∏ i, f (t i)) * ∑ m, agentMass (decision st) t m a * chanceMass (chance φ a0) s m a := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st T
  have hP : IsProbabilityMeasure P := playProb _ _ hf _ _ hφ _ hs T
  let F (m : Fin T → Act M) : S × (Fin T → Rec Θ M A) := (s,hist t m a)
  have he : (outcomePath (M := M)) ⁻¹' {(s,fun i => (t i,a i))} = ↑(univ.image F) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Finset.mem_coe,mem_image,mem_univ,true_and]
    constructor
    · intro h
      have h' := congrArg Prod.snd h
      refine ⟨fun i => (x.2 i).2.1,Prod.ext (congrArg Prod.fst h).symm ?_⟩
      funext i; have e := congrFun h' i
      exact Prod.ext (congrArg Prod.fst e).symm (Prod.ext rfl (congrArg Prod.snd e).symm)
    · rintro ⟨m,rfl⟩; rfl
  change ((P.map outcomePath) _).toReal = _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,he,← sum_measure_singleton,
    ENNReal.toReal_sum (fun x _ => measure_ne_top P {x}),sum_image,mul_sum]
  · apply sum_congr rfl; intro m _; exact realPath ρ f hf a0 φ st hs T s t m a
  · intro i _ j _ e; funext l; exact congrArg (fun x : S × (Fin T → Rec Θ M A) => (x.2 l).2.1) e

private theorem payoffFromPath (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (u : A → Θ → S → ℝ)
    (φ : DynMech S M A) (st : AgentStrategy Θ M A) (T : ℕ) :
    avgPayoff ρ f a0 u φ st T = ∫ x : S × (Fin T → Θ × A), (1/(T:ℝ))*∑ i, u (x.2 i).2 (x.2 i).1 x.1
      ∂(playLaw ρ f a0 φ st T).map outcomePath := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]; rfl
end

theorem solution {Ω Θ M A : Type*} [Fintype Ω] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (m0 : M) (φ : DynMech Ω M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hbr : IsBestResponse ρ f a0 u φ st) :
    ∃ ψ : DynMech Ω Θ A, ψ.IsMarkov ∧ IsFullParticipation a0 ψ ∧ IsBestResponse ρ f a0 u ψ truthful ∧
      ∀ T, (playLaw ρ f a0 φ st T).map outcomePath = (playLaw ρ f a0 ψ truthful T).map outcomePath := by
  classical
  have hn : Nonempty Θ := by by_contra! h; letI : IsEmpty Θ := h; simpa using hf.2
  let z := Classical.choice hn
  let val (q : Act Θ) := q.elim id (fun _ => z)
  let stop (n : ℕ) (y : Fin n → Act Θ) (r : Act Θ) := r = Sum.inr () ∨ ∃ i, y i = Sum.inr ()
  let F (n : ℕ) (y : Fin n → Act Θ) (a : Fin n → A) (m : Fin n → Act M) (r : Act Θ) (j : Act M) :=
    if stop n y r then (if j = Sum.inr () then 1 else 0) else decision st n (val ∘ y) m a (val r) j
  have hF n y a m r : F n y a m r ∈ stdSimplex ℝ (Act M) := by
    by_cases e : stop n y r
    · exact ⟨fun j => by simp [F,e]; split_ifs <;> norm_num,by simp [F,e]⟩
    · simpa only [F,if_neg e] using decisionProb st hbr.1 n (val ∘ y) m a (val r)
  let Z (n : ℕ) (y : Fin n → Act Θ) (a : Fin n → A) (m : Fin n → Act M) :=
    ∏ i, F i.val (pre y i) (pre a i) (pre m i) (y i) (m i)
  let Q := chance φ a0
  let K (s : Ω) (n : ℕ) (y : Fin n → Act Θ) (_ : Fin n → Unit) (a : Fin n → A) (m : Fin n → Act M)
      (r : Act Θ) (b : A) (j : Act M) := F n y a m r j * Q n s m a j b
  have hK s n y h a m r : (fun p : A × Act M => K s n y h a m r p.1 p.2) ∈ stdSimplex ℝ _ := by
    refine ⟨fun p => mul_nonneg ((hF ..).1 _) ((chanceProb φ hφ ..).1 _),?_⟩
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [K,← mul_sum,show ∀ j, ∑ b, Q n s m a j b = 1 from fun j => (chanceProb φ hφ a0 n s m a j).2,mul_one,(hF ..).2]
  choose k hk he hforce using fun s => finiteChannelMarginal a0 (K s) (hK s)
  let Q' : Chance Ω Θ A := fun n s y a r b => k s n y (fun _ => ()) a r b
  have hdet n s y a r (h : stop n y r) b : Q' n s y a r b = if b = a0 then 1 else 0 := by
    have hh := hforce s n y (fun _ => ()) a r (by
      intro m y' j hj; by_cases ej : j = Sum.inr ()
      · subst j; simp [K,F,h,Q,chance,hj]
      · simp [K,F,h,ej]) b
    by_cases eb : b = a0 <;> simpa [Q',eb] using hh
  obtain ⟨ψ,hψ,eqψ⟩ := realizeChance a0 Q' (fun n s m a j => hk ..) (fun n s m a b => hdet n s m a (Sum.inr ()) (Or.inl rfl) b)
  have hfull : IsFullParticipation a0 ψ := by
    intro n s h θ hbad
    have : IsMarkovKernel (ψ.κ n) := hψ n
    apply Measure.ext_of_singleton; intro b
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have e := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun eqψ n) s) (fun i => (h i).1)) (fun i => (h i).2)) (Sum.inl θ)) b
    have hpub : publicHist (fun i => (h i).1) (fun i => (h i).2) = h := by funext i; rfl
    rw [hdet _ _ _ _ _ (Or.inr hbad) b] at e
    by_cases hb : b = a0 <;> simpa [chance,hpub,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,hb,Ne.symm,eq_comm] using e
  have hmixed T s (y : Fin T → Act Θ) (a : Fin T → A) : chanceMass (chance ψ a0) s y a =
      ∑ m : Fin T → Act M, Z T y a m * chanceMass Q s m a := by
    rw [eqψ]
    have hh := he s T y (fun _ => ()) a
    simp only [K,prod_mul_distrib] at hh
    convert! hh using 1
  have truthValid : (truthful : AgentStrategy Θ Θ A).IsValid :=
    fun _ => ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,by dsimp [truthful]; infer_instance⟩
  let tr (n : ℕ) (t : Fin n → Θ) (i : Fin n) : Act Θ := Sum.inl (t i)
  have htr (T t y a) : agentMass (decision (truthful : AgentStrategy Θ Θ A)) t y a = if y = tr T t then 1 else 0 := by
    have hstep n (t : Fin n → Θ) m a θ j : decision (truthful : AgentStrategy Θ Θ A) n t m a θ j = if j = Sum.inl θ then 1 else 0 := by
      cases j with
      | inl v => by_cases e : θ = v <;> simp [decision,truthful,Kernel.deterministic_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,e,eq_comm]
      | inr v => simp [decision,truthful]
    by_cases e : y = tr T t
    · subst y; simp [agentMass,hstep,tr]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      rw [if_neg e]; apply prod_eq_zero (mem_univ i); simp [hstep,show y i ≠ Sum.inl (t i) from hi]
  have hZ T t a m : Z T (tr T t) a m = agentMass (decision st) t m a := by
    unfold Z agentMass; apply prod_congr rfl; intro i _
    have hno : ¬ stop i.val (pre (tr T t) i) (tr T t i) := by simp [stop,tr,pre]
    simp only [F,if_neg hno]; rfl
  have pathEq (σ : AgentStrategy Θ Θ A) (hs : σ.IsValid) (σ' : AgentStrategy Θ M A) (hs' : σ'.IsValid)
      (hmass : ∀ T s (t : Fin T → Θ) (a : Fin T → A),
        (∑ y, agentMass (decision σ) t y a * chanceMass (chance ψ a0) s y a) =
        ∑ m, agentMass (decision σ') t m a * chanceMass Q s m a) (T : ℕ) :
      (playLaw ρ f a0 ψ σ T).map outcomePath = (playLaw ρ f a0 φ σ' T).map outcomePath := by
    have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
    have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
    have := playProb ρ f hf a0 φ hφ σ' hs' T; have := playProb ρ f hf a0 ψ hψ σ hs T
    have : IsProbabilityMeasure ((playLaw ρ f a0 ψ σ T).map outcomePath) := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
    have : IsProbabilityMeasure ((playLaw ρ f a0 φ σ' T).map outcomePath) := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
    apply Measure.ext_of_singleton; rintro ⟨s,h⟩
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    let t (i) := (h i).1; let a (i) := (h i).2
    change (((playLaw ρ f a0 ψ σ T).map outcomePath) {(s,fun i => (t i,a i))}).toReal = (((playLaw ρ f a0 φ σ' T).map outcomePath) {(s,fun i => (t i,a i))}).toReal
    rw [outcomeMass ρ f hf a0 ψ hψ σ hs,outcomeMass ρ f hf a0 φ hφ σ' hs',hmass]
  have htruth T := pathEq truthful truthValid st hbr.1 (fun T s t a => by
    simp only [htr,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,if_true,hmixed,hZ]) T
  refine ⟨ψ,hψ,hfull,⟨truthValid,?_⟩,fun T => (htruth T).symm⟩
  intro σ hs
  let P := decision σ
  let K' (n : ℕ) (t : Fin n → Θ) (a : Fin n → A) (m : Fin n → Act M) (y : Fin n → Act Θ)
      (θ : Θ) (j : Act M) (r : Act Θ) := P n t y a θ r * F n y a m r j
  have hK' n t a m y θ : (fun q : Act M × Act Θ => K' n t a m y θ q.1 q.2) ∈ stdSimplex ℝ _ := by
    refine ⟨fun q => mul_nonneg ((decisionProb σ hs ..).1 _) ((hF ..).1 _),?_⟩
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [K',← mul_sum,fun r => (hF n y a m r).2,mul_one]; exact (decisionProb σ hs ..).2
  obtain ⟨p',hp',hem,-⟩ := finiteChannelMarginal (Sum.inr ()) K' hK'
  obtain ⟨σ',hs',eqσ⟩ := realizeDecision m0 (fun n t m a => p' n t a m) (fun n t m a θ => hp' n t a m θ)
  have hsim := pathEq σ hs σ' hs' (fun T s t a => by
    have ham (m : Fin T → Act M) : agentMass (decision σ') t m a = ∑ y, agentMass P t y a * Z T y a m := by
      rw [eqσ]; have hh := hem T t a m
      simp only [K',prod_mul_distrib] at hh
      convert! hh using 1
    simp only [hmixed,ham,mul_sum,sum_mul,mul_assoc]; rw [sum_comm])
  let test (T : ℕ) (μ : Measure (Ω × (Fin T → Θ × A))) := ∫ x, (1/(T:ℝ))*∑ i, u (x.2 i).2 (x.2 i).1 x.1 ∂μ
  have e1 T : avgPayoff ρ f a0 u ψ σ T = avgPayoff ρ f a0 u φ σ' T := by simpa only [payoffFromPath] using congrArg (test T) (hsim T)
  have e2 T : avgPayoff ρ f a0 u ψ truthful T = avgPayoff ρ f a0 u φ st T := by simpa only [payoffFromPath] using congrArg (test T) (htruth T)
  simp_rw [e1,e2]; exact hbr.2 σ' hs'
