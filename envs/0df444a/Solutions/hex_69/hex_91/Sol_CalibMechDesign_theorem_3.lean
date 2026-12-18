-- Prove2me | solution 1 for CalibMechDesign.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:37:44.680488+00:00
-- url     : https://prove2.me/submissions/59c0c290-4321-456e-835e-2ad854e4089c

import Theorems.hex_1f.hex_f5.Thm_CalibMechDesign_lemma_C_4
import Theorems.hex_5f.hex_68.Thm_CalibMechDesign_limitRepeatedOccupationFactor
import Theorems.hex_ef.hex_f9.Thm_CalibMechDesign_twoStageToRepeated
import Theorems.hex_3c.hex_28.Thm_CalibMechDesign_poolFiniteBeliefs
import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign MeasureTheory ProbabilityTheory Finset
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

private theorem msgMarg {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : IsRepStrategy st)
    (T : ℕ) (s : S) (θ : Θ) (a : A) :
    occupation ρ f a0 φ st T a θ s = ∑ m, occupationMsg ρ f a0 φ st T a θ m s := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st T
  have : IsProbabilityMeasure P := playProb _ _ hf _ _ hφ _ hs.1 T
  have hnone (t : Fin T) : P {x | x.1 = s ∧ x.2 t = (θ,Sum.inr (),a)} = 0 := by
    rw [show P = _ from rfl,recordMass ρ f hf a0 φ hφ st hs.1 T t s (θ,Sum.inr (),a)]
    apply sum_eq_zero; intro h _
    suffices stepLaw f a0 φ st t (s,h) {(θ,Sum.inr (),a)} = 0 by simp [this]
    unfold stepLaw
    simp only [hs.2,sub_self,ENNReal.ofReal_zero,ENNReal.ofReal_one,one_smul,zero_smul,add_zero,
      Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    apply sum_eq_zero; intro θ' _
    suffices (∀ m : M, (fun b : A => (θ',Sum.inl m,b)) ⁻¹' {(θ,(Sum.inr () : M ⊕ Unit),a)} = ∅) by simp [this]
    intro m; ext x; simp
  have eq (t : Fin T) : (P {x | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a}).toReal =
      ∑ m : M, (P {x | x.1 = s ∧ x.2 t = (θ,Sum.inl m,a)}).toReal := by
    let B (m : M ⊕ Unit) := {x : S × (Fin T → Rec Θ M A) | x.1 = s ∧ x.2 t = (θ,m,a)}
    have hu : {x : S × (Fin T → Rec Θ M A) | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a} = ⋃ m, B m := by
      ext x; simp [B,Prod.ext_iff]
    have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro x ⟨_,hi⟩ ⟨_,hj⟩
      exact hij (congrArg (fun r : Rec Θ M A => r.2.1) (hi.symm.trans hj))
    rw [hu,measure_iUnion hd (fun _ => MeasurableSet.of_discrete),tsum_fintype,
      ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),Fintype.sum_sum_type]
    simp [B,hnone]
  unfold occupation occupationMsg
  change _ * ∑ t, (P _).toReal = _
  simp_rw [eq,← mul_sum]
  rw [sum_comm]

private theorem repMarkov {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A) : (repeatedAsDyn φ).IsMarkov := by
  intro t; constructor; intro x
  constructor
  change (∑ a, ENNReal.ofReal (φ x.2.2 x.1 a) • Measure.dirac a) Set.univ = 1
  simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hφ x.2.2 x.1).1 a),(hφ x.2.2 x.1).2]


private theorem cellAvg {S L : Type*} [Fintype S] [DecidableEq L] (π : S → L)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (g : S → ℝ) :
    (∑ s, w s * ∑ t ∈ univ.filter (fun t => π t = π s),
      (w t / ∑ j ∈ univ.filter (fun j => π j = π s), w j) * g t) = ∑ s, w s * g s := by
  classical
  let W (l : L) := ∑ j ∈ univ.filter (fun j => π j = l), w j
  change (∑ s, w s * ∑ t ∈ _, w t / W (π s) * g t) = _
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  calc
    _ = ∑ s ∈ univ.filter (fun s => π s = π t), w s * (w t / W (π t) * g t) := by
      rw [sum_filter]; apply sum_congr rfl; intro s _
      by_cases h : π s = π t <;> simp [h,Ne.symm,eq_comm]
    _ = W (π t) * (w t / W (π t) * g t) := by rw [← sum_mul]
    _ = _ := by
      have he : w t ≤ W (π t) := single_le_sum (s := univ.filter (fun s => π s = π t))
        (fun i _ => hw i) (by simp)
      by_cases h : W (π t) = 0
      · have h0 : w t = 0 := le_antisymm (he.trans h.le) (hw t)
        simp [h,h0]
      · field_simp

private theorem cellPosterior {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
    [DecidableEq Ω] [DecidableEq E] [DecidableEq M] [DecidableEq A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (w : Ω × E → ℝ) (hw : ∀ s, 0 ≤ w s)
    (φ : M → Ω × E → A → ℝ) :
    ∃ μ : Ω × E → Belief Ω,
    (∀ s s', (∀ m, φ m s = φ m s') → μ s = μ s') ∧
    (∀ s, 0 < w s → ∀ g : Ω → ℝ,
      (∑ ω, (μ s).val ω * g ω) =
      ∑ j ∈ cell φ s, (w j / ∑ k ∈ cell φ s, w k) * g j.1) ∧
    (∀ (G : Ω × E → ℝ), (∀ s s', (∀ m, φ m s = φ m s') → G s = G s') →
      ∀ ω, (∑ s, w s * ((μ s).val ω * G s)) = ∑ e, w (ω,e) * G (ω,e)) := by
  classical
  let L (s : Ω × E) := fun m => φ m s
  have hcell (s) : cell φ s = univ.filter (fun j => L j = L s) := by
    ext j; simp only [cell,mem_filter,mem_univ,true_and]; exact ⟨fun h => funext fun m => funext (h m),fun h m a => congrFun (congrFun h m) a⟩
  let W s := ∑ j ∈ cell φ s, w j
  have hW (s) : w s ≤ W s := single_le_sum (fun j _ => hw j) (by simp [cell])
  let q s ω := ∑ j ∈ cell φ s, if j.1 = ω then w j / W s else 0
  have hq (s) (h : 0 < W s) : q s ∈ stdSimplex ℝ Ω := by
    refine ⟨fun ω => sum_nonneg fun j _ => by split_ifs <;> first | exact div_nonneg (hw j) h.le | rfl,?_⟩
    simp only [q]; rw [sum_comm]; simp [← sum_div,show (∑ j ∈ cell φ s, w j) = W s from rfl,h.ne']
  let μ (s) : Belief Ω := if h : 0 < W s then ⟨q s,hq s h⟩ else ⟨p,hp⟩
  have hcond (s) (h : 0 < w s) (g : Ω → ℝ) :
      (∑ ω, (μ s).val ω * g ω) = ∑ j ∈ cell φ s, w j / W s * g j.1 := by
    simp only [μ,dif_pos (h.trans_le (hW s)),q,sum_mul]; rw [sum_comm]; simp [ite_mul]
  refine ⟨μ,?_,hcond,?_⟩
  · intro s j hj
    have he : L s = L j := funext hj
    have hc : cell φ s = cell φ j := by simp only [hcell,he]
    apply Subtype.ext; dsimp [μ]; simp only [W,q,hc]
  · intro G hG ω
    let g (s : Ω × E) := if s.1 = ω then G s else 0
    have eq (s : Ω × E) : w s * ((μ s).val ω * G s) =
        w s * ∑ j ∈ cell φ s, w j / W s * g j := by
      by_cases h : 0 < w s
      · have hc := hcond s h (fun o => if o = ω then G s else 0)
        simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true] at hc
        rw [hc]; congr 1; apply sum_congr rfl; intro j hj
        have he := (mem_filter.mp (hcell s ▸ hj)).2
        simp [g,hG j s (fun m => congrFun he m),mul_ite]
      · simp [le_antisymm (le_of_not_gt h) (hw s)]
    simp_rw [eq]
    change (∑ s, w s * ∑ j ∈ cell φ s, w j / (∑ k ∈ cell φ s, w k) * g j) = _
    simp_rw [hcell]; rw [cellAvg L w hw g,Fintype.sum_prod_type]; simp [g,mul_ite,← sum_ite_irrel]
    rw [sum_comm]; simp

private theorem optimalRows {Ω Θ A M : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [Fintype M]
    [DecidableEq A] (u : A → Θ → Ω → ℝ) (a0 : A) (μ : Belief Ω) (f : Θ → ℝ)
    (m0 : M) (φ : M → A → ℝ) (hφ : ∀ m, φ m ∈ stdSimplex ℝ A)
    (h0 : ∀ a, φ m0 a = if a = a0 then 1 else 0)
    (b : Θ → M → ℝ) (hb : ∀ t, b t ∈ stdSimplex ℝ M)
    (hopt : ∀ t, 0 < f t →
       (∑ m, b t m * ∑ a, φ m a * payoffAt u μ.val a t) = ⨆ m, ∑ a, φ m a * payoffAt u μ.val a t) :
    ∃ r : Θ → A → ℝ, (∀ t, r t ∈ stdSimplex ℝ A) ∧ ICBelief u μ.val r ∧ IRBelief u a0 μ.val r ∧
      ∀ t, 0 < f t → ∀ a, r t a = ∑ m, b t m * φ m a := by
  classical
  letI : Nonempty M := ⟨m0⟩
  let U t m := ∑ a, φ m a * payoffAt u μ.val a t
  have hmax (t) : ∃ m, ∀ j, U t j ≤ U t m := by
    obtain ⟨m,_,hm⟩ := exists_max_image univ (U t) univ_nonempty
    exact ⟨m,fun j => hm j (mem_univ _)⟩
  choose best hbest using hmax
  let c t m := if 0 < f t then b t m else if m = best t then 1 else 0
  have hc (t) : c t ∈ stdSimplex ℝ M := by
    by_cases h : 0 < f t
    · simpa [c,h] using hb t
    · exact ⟨fun m => by dsimp [c]; split_ifs <;> first | positivity | exact (hb t).1 m,by simp [c,h]⟩
  let r t a := ∑ m, c t m * φ m a
  have hr (t) : r t ∈ stdSimplex ℝ A := by
    refine ⟨fun a => sum_nonneg (fun m _ => mul_nonneg ((hc t).1 m) ((hφ m).1 a)),?_⟩
    simp only [r]; rw [sum_comm]; simpa only [← mul_sum,fun m => (hφ m).2,mul_one] using (hc t).2
  have hU (j t) : (∑ a, r j a * payoffAt u μ.val a t) = ∑ m, c j m * U t m := by
    simp only [r,sum_mul,U,mul_sum]; rw [sum_comm]; simp only [mul_assoc]
  have htrue (t) : (∑ m, c t m * U t m) = U t (best t) := by
    by_cases h : 0 < f t
    · simp only [c,if_pos h]; rw [show (∑ m, b t m * U t m) = ⨆ m, U t m from hopt t h]
      exact le_antisymm (ciSup_le (hbest t)) (le_ciSup (Set.finite_range _).bddAbove _)
    · simp [c,h,ite_mul]
  refine ⟨r,hr,?_,?_,fun t h a => by simp [r,c,h]⟩
  · intro t j; rw [hU,hU,htrue]
    calc
      _ ≤ ∑ m, c j m * U t (best t) := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hbest _ _) ((hc j).1 _)
      _ = _ := by rw [← sum_mul,(hc j).2,one_mul]
  · intro t; rw [hU,htrue]; simpa [U,h0,ite_mul] using hbest t m0

private theorem optimalToTwoStage {Ω Θ A E M : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [Fintype E] [Fintype M]
    [DecidableEq Ω] [DecidableEq E] [DecidableEq M] [DecidableEq A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (η : E → ℝ) (m0 : M) (φ : M → Ω × E → A → ℝ)
    (hφ : IsRepeatedMech a0 η m0 φ) (b : Ω × E → Θ → M → ℝ)
    (hb : ∀ s θ, b s θ ∈ stdSimplex ℝ M)
    (hbe : ∀ s s', (∀ m, φ m s = φ m s') → b s = b s')
    (hval : (∑ s : Ω × E, ∑ t, ∑ a, (∑ m, p s.1 * η s.2 * f t * b s t m * φ m s a) * u a t s.1) =
      payoffCalibrated p η f u φ) :
    TwoStageImplementableWith p (fun _ => f)
      (fun μ r => ICBelief u μ.val r ∧ IRBelief u a0 μ.val r)
      (fun a t ω => ∑ e, ∑ m, p ω * η e * f t * b (ω,e) t m * φ m (ω,e) a) := by
  classical
  have : Nonempty M := ⟨m0⟩
  let w (s : Ω × E) := p s.1 * η s.2
  have hw : w ∈ stdSimplex ℝ (Ω × E) :=
    ⟨fun s => mul_nonneg (hp.1 _) (hφ.1.1 _),by simp [w,Fintype.sum_prod_type,← mul_sum,hφ.1.2,hp.2]⟩
  obtain ⟨μ,he,hcond,hdis⟩ := cellPosterior p hp w hw.1 φ
  let U s t m := ∑ a, φ m s a * payoffAt u (μ s).val a t
  let V s t := ∑ m, b s t m * U s t m
  let H s t := ⨆ m, U s t m
  have hVH (s t) : V s t ≤ H s t := by
    calc
      _ ≤ ∑ m, b s t m * H s t := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove m) ((hb s t).1 _)
      _ = _ := by rw [← sum_mul,(hb s t).2,one_mul]
  have hlearn : payoffCalibrated p η f u φ = ∑ s, w s * ∑ t, f t * H s t := by
    unfold payoffCalibrated
    apply sum_congr rfl; intro s _
    by_cases h : 0 < w s
    · congr 1; apply sum_congr rfl; intro t _
      congr 1; apply iSup_congr; intro m
      change (∑ j ∈ cell φ s, w j / _ * _) = U s t m
      have huv (a : A) : payoffAt u (μ s).val a t = ∑ j ∈ cell φ s, (w j / ∑ k ∈ cell φ s, w k) * u a t j.1 := hcond s h (u a t)
      simp only [U,huv,mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro j hj
      have heq m : φ m j = φ m s := funext ((mem_filter.mp hj).2 m)
      simp [heq,w,mul_sum,mul_left_comm]
    · have h0 : w s = 0 := le_antisymm (le_of_not_gt h) (hw.1 s)
      change w s * _ = w s * _; simp [h0]
  let G (ω : Ω) (s : Ω × E) := ∑ t, f t * ∑ m, b s t m * ∑ a, φ m s a * u a t ω
  have hV (s) : (∑ t, f t * V s t) = ∑ ω, (μ s).val ω * G ω s := by
    simp only [G,V,U,payoffAt,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro t _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro m _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro ω _; ring
  have hGb (ω) (s j : Ω × E) (h : ∀ m, φ m s = φ m j) : G ω s = G ω j := by simp only [G,hbe s j h,h]
  have hsum : (∑ s, w s * ∑ t, f t * V s t) = ∑ s, w s * ∑ t, f t * H s t := by
    rw [← hlearn,← hval,Fintype.sum_prod_type (f := fun s : Ω × E => ∑ t, ∑ a, (∑ m, p s.1 * η s.2 * f t * b s t m * φ m s a) * u a t s.1)]
    simp_rw [hV,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro ω _
    rw [show ∑ s, w s * ((μ s).val ω * G ω s) = _ from hdis _ (hGb ω) ω]
    apply sum_congr rfl; intro e _
    simp only [G,w,mul_sum,sum_mul]
    apply sum_congr rfl; intro t _
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro m _; ring
  have ht s t (hs : 0 < w s) (ht : 0 < f t) : V s t = H s t := by
    have ht' s : (∑ t, f t * V s t) ≤ ∑ t, f t * H s t := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hVH s t) (hf.1 _)
    have heq := (sum_eq_sum_iff_of_le (fun s _ => mul_le_mul_of_nonneg_left (ht' s) (hw.1 s))).mp hsum s (mem_univ _)
    have heq' := (sum_eq_sum_iff_of_le (fun t _ => mul_le_mul_of_nonneg_left (hVH s t) (hf.1 t))).mp (mul_left_cancel₀ hs.ne' heq) t (mem_univ _)
    exact mul_left_cancel₀ ht.ne' heq'
  let r0 (s : Ω × E) (t : Θ) (a : A) := ∑ m, b s t m * φ m s a
  have hrows (s) : ∃ r : Θ → A → ℝ, (∀ t, r t ∈ stdSimplex ℝ A) ∧
      (0 < w s → ICBelief u (μ s).val r ∧ IRBelief u a0 (μ s).val r ∧ ∀ t, 0 < f t → ∀ a, r t a = r0 s t a) := by
    by_cases hs : 0 < w s
    · obtain ⟨r,hr,hi,hi',he⟩ := optimalRows u a0 (μ s) f m0 (fun m => φ m s) (fun m => hφ.2.1 m s) (hφ.2.2 s)
        (b s) (hb s) (fun t h => ht s t hs h)
      exact ⟨r,hr,fun _ => ⟨hi,hi',he⟩⟩
    · exact ⟨fun _ => φ m0 s,fun _ => hφ.2.1 _ _,fun h => (hs h).elim⟩
  choose r hr hgood using hrows
  have convexC (q : Belief Ω) : Convex ℝ {r | ICBelief u q.val r ∧ IRBelief u a0 q.val r} := by
    intro x hx y hy c d hc hd hcd
    have hlin (j t) : (∑ a, (c • x + d • y) j a * payoffAt u q.val a t) =
        c * ∑ a, x j a * payoffAt u q.val a t + d * ∑ a, y j a * payoffAt u q.val a t := by
      simp [Pi.add_apply,Pi.smul_apply,add_mul,mul_assoc,sum_add_distrib,mul_sum]
    constructor
    · intro t j; rw [hlin,hlin]; exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 _ _) hc) (mul_le_mul_of_nonneg_left (hy.1 _ _) hd)
    · intro t; rw [hlin]; calc
        _ = c * payoffAt u q.val a0 t + d * payoffAt u q.val a0 t := by rw [← add_mul,hcd,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 _) hc) (mul_le_mul_of_nonneg_left (hy.2 _) hd)
  have hprior (ω) : ∑ s, w s * (μ s).val ω = p ω := by
    simpa [w,← mul_sum,hφ.1.2] using hdis (fun _ => 1) (fun _ _ _ => rfl) ω
  have hpool := poolFiniteBeliefs p hp (fun _ => f) a0 _ convexC w hw μ r hr (fun s h => ⟨(hgood s h).1,(hgood s h).2.1⟩) hprior
  convert hpool using 1
  funext a t ω
  by_cases ht : 0 < f t
  · have hd := hdis (fun s => r0 s t a) (fun s j h => by simp only [r0,hbe s j h,h]) ω
    have hs : ∑ s, w s * ((μ s).val ω * r s t a) = ∑ s, w s * ((μ s).val ω * r0 s t a) := by
      apply sum_congr rfl; intro s _
      by_cases h : 0 < w s
      · rw [(hgood s h).2.2 t ht a]
      · simp [le_antisymm (le_of_not_gt h) (hw.1 s)]
    rw [hs,hd]; simp only [r0,w,mul_sum]; apply sum_congr rfl; intro e _
    apply sum_congr rfl; intro m _; ring
  · simp [le_antisymm (le_of_not_gt ht) (hf.1 t)]

open Filter Topology

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) :
    RepImplementable p f u a0 v ↔ TwoStageImplementableWith p (fun _ => f)
      (fun μ r => ICBelief u μ.val r ∧ IRBelief u a0 μ.val r) v := by
  classical
  refine ⟨?_,twoStageToRepeated p hp f hf u a0 v⟩
  rintro ⟨nM,nE,η,m0,φ,st,ν,hφ,hbr,hν,hv⟩
  let ρ := priorTilde p η
  have hmass (s : Ω × Fin nE) : ρ {s} = ENNReal.ofReal (p s.1 * η s.2) := by
    simp [ρ,priorTilde,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite]
  have : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,priorTilde,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,Fintype.sum_prod_type]
    simp_rw [ENNReal.ofReal_mul (hp.1 _),← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun j _ => hφ.1.1 j),hφ.1.2,ENNReal.ofReal_one,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp.1 j),hp.2,ENNReal.ofReal_one]
  obtain ⟨b,hb,hbe,hfactor⟩ := limitRepeatedOccupationFactor ρ f hf a0 φ hφ.2.1 st hbr.1 ν hν
  simp only [hmass,fun s : Ω × Fin nE => ENNReal.toReal_ofReal (mul_nonneg (hp.1 s.1) (hφ.1.1 s.2))] at hfactor
  let U := ∑ s, ∑ θ, ∑ a, (∑ m, ν a θ m s) * u a θ s.1
  have hmark := repMarkov φ hφ.2.1
  have hlim : Tendsto (fun T => avgPayoff ρ f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ) st T) atTop (𝓝 U) := by
    simp_rw [payoffOccupationIdentity ρ f hf a0 (fun a θ s => u a θ s.1) _ hmark st hbr.1.1,
      msgMarg ρ f hf a0 _ hmark st hbr.1]
    apply tendsto_finsetSum; intro s _
    apply tendsto_finsetSum; intro θ _
    apply tendsto_finsetSum; intro a _
    exact (tendsto_finsetSum _ fun m _ => hν a θ m s).mul_const _
  have hval := (hlim.liminf_eq.symm).trans (lemma_C_4 p hp f hf u a0 η m0 φ hφ st hbr)
  simp only [U,hfactor] at hval
  have imp := optimalToTwoStage p hp f hf u a0 η m0 φ hφ b hb hbe hval
  convert imp using 1
  funext a θ ω; simp [hv,hfactor]
