-- Prove2me | solution 1 for CalibMechDesign.repeatedOccupationFactor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:30.251485+00:00
-- url     : https://prove2.me/submissions/1715b301-c7a8-45e9-a7de-e29c283ea147

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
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


private theorem cellHist {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure (Ω × E)) (f : Θ → ℝ) (a0 : A) (φ : M → Ω × E → A → ℝ)
    (st : AgentStrategy Θ M A) (s s' : Ω × E) (hφ : ∀ m, φ m s = φ m s') (T : ℕ)
    (h : Fin T → Rec Θ M A) :
    playLaw ρ f a0 (repeatedAsDyn φ) st T {(s,h)} =
      ρ {s} * playLaw (Measure.dirac s') f a0 (repeatedAsDyn φ) st T {(s',h)} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have hstep (t) (h : Fin t → Rec Θ M A) :
      stepLaw f a0 (repeatedAsDyn φ) st t (s,h) = stepLaw f a0 (repeatedAsDyn φ) st t (s',h) := by
    have eq (m : M) : (repeatedAsDyn φ).κ t (s,pubHist h,m) = (repeatedAsDyn φ).κ t (s',pubHist h,m) := by
      change (∑ a, ENNReal.ofReal (φ m s a) • Measure.dirac a) = _
      rw [hφ m]; rfl
    unfold stepLaw
    simp only [eq]
  induction T with
  | zero =>
    have he (b : Ω × E) : (fun x : Ω × E => (x,fun i : Fin 0 => (Fin.elim0 i : Rec Θ M A))) ⁻¹' {(b,h)} = {b} := by
      ext x; simp [Prod.ext_iff,Subsingleton.elim (fun i : Fin 0 => (Fin.elim0 i : Rec Θ M A)) h]
    simp [playLaw,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,he,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [Subsingleton.elim (fun i : Fin 0 => (Fin.elim0 i : Rec Θ M A)) h]
  | succ t ih =>
    rw [← Fin.snoc_init_self h]
    rw [playMass,playMass,ih,hstep,mul_assoc]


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

private theorem playPrefix {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) :
    (playLaw ρ f a0 φ st (t+1)).map (fun x => (x.1, Fin.init x.2)) = playLaw ρ f a0 φ st t := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have hstep := stepProb f hf a0 φ hφ st hs t
  ext B hB
  rw [Measure.map_apply Measurable.of_discrete hB,playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ x, B.indicator 1 x ∂playLaw ρ f a0 φ st t := by
      apply lintegral_congr
      intro x
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      by_cases hx : x ∈ B
      · have e : (fun r : Rec Θ M A => (x.1, Fin.snoc x.2 r)) ⁻¹' ((fun y : S × (Fin (t+1) → Rec Θ M A) => (y.1, Fin.init y.2)) ⁻¹' B) = Set.univ := by
          ext r; simp [hx]
        rw [e,measure_univ,Set.indicator_of_mem hx]; rfl
      · have e : (fun r : Rec Θ M A => (x.1, Fin.snoc x.2 r)) ⁻¹' ((fun y : S × (Fin (t+1) → Rec Θ M A) => (y.1, Fin.init y.2)) ⁻¹' B) = ∅ := by
          ext r; simp [hx]
        rw [e,measure_empty,Set.indicator_of_notMem hx]
    _ = _ := by simp [lintegral_indicator hB]

private theorem recordMass {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) (i : Fin T) (s : S) (r : Rec Θ M A) :
    playLaw ρ f a0 φ st T {x | x.1 = s ∧ x.2 i = r} =
      ∑ h : (Fin i.val → Rec Θ M A), playLaw ρ f a0 φ st i.val {(s,h)} * stepLaw f a0 φ st i.val (s,h) {r} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction T with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,Fintype.sum_prod_type]
      rw [sum_eq_single s]
      · apply sum_congr rfl; intro h _
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,mul_comm]
        congr 2
        ext x; simp
      · intro b _ hb
        apply sum_eq_zero; intro h _
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        have he : (fun x : Rec Θ M A => (b, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h x)) ⁻¹' {y | y.1 = s ∧ y.2 (Fin.last t) = r} = ∅ := by ext; simp [hb]
        simp [he]
      · simp
    · have hp := congrArg (fun (m : Measure (S × (Fin t → Rec Θ M A))) => m {x | x.1 = s ∧ x.2 j = r})
          (playPrefix ρ f hf a0 φ hφ st hs t)
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hp
      exact hp.trans (ih j)


private theorem repStep {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : M → Ω × E → A → ℝ) (st : AgentStrategy Θ M A) (hst : IsRepStrategy st)
    (t : ℕ) (s : Ω × E) (h : Fin t → Rec Θ M A) (θ : Θ) (m : M) (a : A) :
    stepLaw f a0 (repeatedAsDyn φ) st t (s,h) {(θ,Sum.inl m,a)} =
      ENNReal.ofReal (f θ) * ((st.σ t (h,θ)) {m} * ENNReal.ofReal (φ m s a)) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [hst.2, sub_self,ENNReal.ofReal_zero,ENNReal.ofReal_one,one_smul,zero_smul,add_zero,
    Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,repeatedAsDyn,
    Kernel.comap_apply,Kernel.ofFunOfCountable,Measure.finsetSum_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,Set.mem_preimage,
    Set.mem_singleton_iff, Prod.mk.injEq,Sum.inl.injEq,Pi.one_apply]
  simp [mul_ite,ite_mul,Finset.mul_sum, ← ite_and, and_assoc,Finset.sum_ite_irrel, mul_comm]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Sum.inl.injEq, Pi.one_apply, ite_and, mul_ite, mul_one, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, ite_mul, zero_mul]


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

private theorem repMarkov {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A) : (repeatedAsDyn φ).IsMarkov := by
  intro t; constructor; intro x
  constructor
  change (∑ a, ENNReal.ofReal (φ x.2.2 x.1 a) • Measure.dirac a) Set.univ = 1
  simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hφ x.2.2 x.1).1 a),(hφ x.2.2 x.1).2]

theorem solution {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure (Ω × E)) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A)
    (st : AgentStrategy Θ M A) (hs : IsRepStrategy st) (T : ℕ) (hT : 0 < T) :
    ∃ b : (Ω × E) → Θ → M → ℝ, (∀ s θ, b s θ ∈ stdSimplex ℝ M) ∧
      (∀ s s', (∀ m, φ m s = φ m s') → b s = b s') ∧
      (∀ s θ m (c : ℝ), (∀ t (h : Fin t → Rec Θ M A), ((st.σ t (h,θ)) {m}).toReal = c) → b s θ m = c) ∧
      ∀ a θ m s, occupationMsg ρ f a0 (repeatedAsDyn φ) st T a θ m s =
        (ρ {s}).toReal * f θ * b s θ m * φ m s a := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have hm := repMarkov φ hφ
  let H (s : Ω × E) (t : ℕ) (h : Fin t → Rec Θ M A) :=
    playLaw (Measure.dirac s) f a0 (repeatedAsDyn φ) st t {(s,h)}
  let b (s : Ω × E) (θ : Θ) (m : M) := (1 / (T : ℝ)) * ∑ t : Fin T, ∑ h : Fin t.val → Rec Θ M A,
    (H s t h).toReal * ((st.σ t (h,θ)) {m}).toReal
  have hprob (s : Ω × E) (t : ℕ) : IsProbabilityMeasure (playLaw (Measure.dirac s) f a0 (repeatedAsDyn φ) st t) :=
    playProb _ _ hf _ _ hm _ hs.1 _
  have hsum (s : Ω × E) (t : ℕ) : ∑ h, (H s t h).toReal = 1 := by
    let P := playLaw (Measure.dirac s) f a0 (repeatedAsDyn φ) st t
    have hsum' : ∑ x : (Ω × E) × (Fin t → Rec Θ M A), (P {x}).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      simp [P]
    rw [Fintype.sum_prod_type,sum_eq_single s] at hsum'
    · exact hsum'
    · intro s' _ hn
      apply sum_eq_zero; intro h _
      have he := cellHist (Measure.dirac s) f a0 φ st s' s' (fun _ => rfl) t h
      dsimp [P]; rw [he]; simp [hn,Ne.symm hn,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply]
    · simp
  refine ⟨b,?_,?_,?_,?_⟩
  · intro s θ
    refine ⟨fun m => by dsimp [b]; positivity, ?_⟩
    dsimp [b]
    rw [← mul_sum,sum_comm]
    have : IsMarkovKernel (st.σ (0 : ℕ)) := (hs.1 0).2.2
    have hσ (t) (h : Fin t → Rec Θ M A) : ∑ m, ((st.σ t (h,θ)) {m}).toReal = 1 := by
      have : IsMarkovKernel (st.σ t) := (hs.1 t).2.2
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      simp
    have hh (t : Fin T) : (∑ m, ∑ h : Fin t.val → Rec Θ M A, (H s t h).toReal * ((st.σ t (h,θ)) {m}).toReal) = 1 := by
      rw [sum_comm]; simp [← mul_sum,hσ,hsum]
    simp [hh, Nat.ne_of_gt hT]
  · intro s s' heq
    have he (t) (h : Fin t → Rec Θ M A) : H s t h = H s' t h := by
      simpa [H] using cellHist (Measure.dirac s) f a0 φ st s s' heq t h
    funext θ m; simp only [b,he]
  · intro s θ m c hc
    simp [b,hc,← sum_mul,hsum,Nat.ne_of_gt hT]
  · intro a θ m s
    have he (t : Fin T) : (playLaw ρ f a0 (repeatedAsDyn φ) st T {x | x.1 = s ∧ x.2 t = (θ,Sum.inl m,a)}).toReal =
        (ρ {s}).toReal * f θ * (∑ h : Fin t.val → Rec Θ M A, (H s t h).toReal * ((st.σ t (h,θ)) {m}).toReal) * φ m s a := by
      rw [recordMass ρ f hf a0 _ hm st hs.1 T t s (θ,Sum.inl m,a)]
      simp_rw [repStep f a0 φ st hs _ _ _ θ m a,cellHist ρ f a0 φ st s s (fun _ => rfl)]
      have : IsMarkovKernel (st.σ t) := (hs.1 t).2.2
      rw [ENNReal.toReal_sum (fun h _ => by finiteness)]
      simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hf.1 θ),ENNReal.toReal_ofReal ((hφ m s).1 a),
        mul_sum,sum_mul,H]
      apply sum_congr rfl; intro h _; ring
    unfold occupationMsg
    simp_rw [he]
    dsimp [b]
    simp only [mul_sum,sum_mul]; ring_nf
    apply sum_congr rfl; intro t _; apply sum_congr rfl; intro h _; ring
