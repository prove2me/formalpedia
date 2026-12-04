-- Prove2me | solution 1 for NodeStableProj.Main.lemma_3_3_stability
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:43:20.474829+00:00
-- url     : https://prove2.me/submissions/433db02c-b44e-4e12-a1d2-534d2697d05d

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_9b.hex_f5.Def_NodeStableProj_Main_Stability
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Theorems.hex_ea.hex_cc.Thm_NodeStableProj_Main_eq_3

section
open MeasureTheory Set

namespace NodeStableProj.Dev.Lap
open PrivLearn.Generic

lemma lap_Ici (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Ici t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  unfold laplace
  rw [withDensity_apply _ measurableSet_Ici]
  have e : ∀ x ∈ Ici t, ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) =
      ENNReal.ofReal (Real.exp ((-(1/b)) * x) / (2 * b)) := by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx)]; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ici e]
  have hneg : -(1/b) < 0 := by rw [neg_lt_zero]; positivity
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_mul_Ioi hneg]
    congr 1
    have : (-(1/b)) * t = -t / b := by ring
    rw [this]
    field_simp
  · exact (integrableOn_exp_mul_Ioi hneg t).div_const _
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma lap_Iic (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Iic (-t)) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  rw [← lap_Ici b t hb ht]
  unfold laplace
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ici]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) (Ici t)
  simp only [abs_neg] at this
  rw [← this]
  congr 2
  ext x; simp

lemma lap_prob (b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (laplace b) := by
  constructor
  have h1 : (Iio (0:ℝ)) ∪ Ici 0 = univ := Iio_union_Ici
  rw [← h1, measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
  have h2 : laplace b (Iio 0) = laplace b (Iic (-0)) := by
    rw [neg_zero]
    have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, lap_Iic b 0 hb le_rfl, lap_Ici b 0 hb le_rfl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp
  norm_num

end NodeStableProj.Dev.Lap
end

section
open MeasureTheory

namespace NodeStableProj.Dev.Stab
open NodeStableProj.Main PrivLearn.Generic

/-- A function with finite range and measurable fibres. -/
def FM {X α : Type*} [MeasurableSpace X] (f : X → α) : Prop :=
  (Set.range f).Finite ∧ ∀ y, MeasurableSet (f ⁻¹' {y})

lemma FM.preimage {X α : Type*} [MeasurableSpace X] {f : X → α} (hf : FM f) (S : Set α) :
    MeasurableSet (f ⁻¹' S) := by
  have : f ⁻¹' S = ⋃ y ∈ S ∩ Set.range f, f ⁻¹' {y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨f x, ⟨h, x, rfl⟩, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy.1⟩
  rw [this]
  exact MeasurableSet.biUnion (hf.1.inter_of_right S).countable fun y _ => hf.2 y

lemma FM.const {X α : Type*} [MeasurableSpace X] (a : α) : FM (fun _ : X => a) :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => MeasurableSet.const _⟩

lemma FM.bind {X α β : Type*} [MeasurableSpace X] {f : X → α} (hf : FM f) {g : α → X → β}
    (hg : ∀ a, FM (g a)) : FM (fun x => g (f x) x) := by
  constructor
  · refine (hf.1.biUnion fun a _ => (hg a).1).subset ?_
    rintro _ ⟨x, rfl⟩
    exact Set.mem_biUnion (Set.mem_range_self x) (Set.mem_range_self x)
  · intro y
    have : (fun x => g (f x) x) ⁻¹' {y} = ⋃ a ∈ Set.range f, f ⁻¹' {a} ∩ g a ⁻¹' {y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        exists_prop]
      constructor
      · intro h; exact ⟨f x, ⟨x, rfl⟩, rfl, h⟩
      · rintro ⟨a, _, rfl, h⟩; exact h
    rw [this]
    exact MeasurableSet.biUnion hf.1.countable fun a _ => (hf.2 a).inter ((hg a).2 y)

lemma FM.comp {X α β : Type*} [MeasurableSpace X] {f : X → α} (hf : FM f) (g : α → β) :
    FM (fun x => g (f x)) :=
  hf.bind (g := fun a _ => g a) fun a => FM.const (g a)

lemma FM.measurable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α] {f : X → α}
    (hf : FM f) : Measurable f := fun S _ => hf.preimage S

lemma FM.decide {X : Type*} [MeasurableSpace X] {p : X → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : FM (fun x => decide (p x)) := by
  refine ⟨Set.toFinite _, fun b => ?_⟩
  cases b
  · have : (fun x => Decidable.decide (p x)) ⁻¹' {false} = {x | p x}ᶜ := by ext x; simp
    rw [this]; exact hp.compl
  · have : (fun x => Decidable.decide (p x)) ⁻¹' {true} = {x | p x} := by ext x; simp
    rw [this]; exact hp

def incB (b : ℝ) (d : Detector) (c : Bool) : Detector :=
  if d.flag then { d with calls := d.calls + 1 }
  else { count := d.count + b, flag := c, calls := d.calls + 1 }

lemma increment_eq (τ : ℝ) (noise : ℕ → ℝ) (b : ℝ) (d : Detector) :
    d.increment τ noise b =
      incB b d (decide (τ + noise 0 < d.count + b + noise (d.calls + 1))) := rfl

section
variable {X : Type*} [MeasurableSpace X] (D Dhat : ℕ) (G : Graph) (N : X → ℕ → ℕ → ℝ)

lemma FM_step (hN : ∀ u j, Measurable (fun x => N x u j)) (st : Alg1State) (p : ℕ × ℕ) :
    FM (fun x => alg1Step D Dhat G (N x) st p) := by
  have key : ∀ (w : ℕ) (a : ℝ) (d : Detector),
      FM (fun x => d.increment (((D : ℝ) + Dhat) / 2) (N x w) a) := by
    intro w a d
    simp only [increment_eq]
    refine (FM.decide ?_).comp (incB a d)
    exact measurableSet_lt (measurable_const.add (hN _ _)) (measurable_const.add (hN _ _))
  let add : Bool := decide (s(p.1, p.2) ∈ G.E) && !(st.det p.1).flag && !(st.det p.2).flag
  let a : ℝ := if add then 1 else 0
  exact (key p.1 a (st.det p.1)).bind
    (g := fun du x =>
      let dv := (st.det p.2).increment (((D : ℝ) + Dhat) / 2) (N x p.2) a
      ({ det := Function.update (Function.update st.det p.1 du) p.2 dv
         H := if add then insert s(p.1, p.2) st.H else st.H
         bad := st.bad || badStep D Dhat (st.det p.1) du || badStep D Dhat (st.det p.2) dv }
        : Alg1State))
    (fun du => (key p.2 a (st.det p.2)).comp (fun dv =>
      ({ det := Function.update (Function.update st.det p.1 du) p.2 dv
         H := if add then insert s(p.1, p.2) st.H else st.H
         bad := st.bad || badStep D Dhat (st.det p.1) du || badStep D Dhat (st.det p.2) dv }
        : Alg1State)))

lemma FM_foldl (hN : ∀ u j, Measurable (fun x => N x u j)) (l : List (ℕ × ℕ)) :
    ∀ f : X → Alg1State, FM f → FM (fun x => l.foldl (alg1Step D Dhat G (N x)) (f x)) := by
  induction l with
  | nil => intro f hf; exact hf
  | cons p l ih =>
    intro f hf
    exact ih _ (hf.bind (g := fun st x => alg1Step D Dhat G (N x) st p)
      fun st => FM_step D Dhat G N hN st p)

lemma FM_scanl (hN : ∀ u j, Measurable (fun x => N x u j)) (l : List (ℕ × ℕ)) :
    ∀ f : X → Alg1State, FM f → FM (fun x => l.scanl (alg1Step D Dhat G (N x)) (f x)) := by
  induction l with
  | nil =>
    intro f hf
    simp only [List.scanl_nil]
    exact hf.comp (fun a => [a])
  | cons p l ih =>
    intro f hf
    simp only [List.scanl_cons]
    have h := ih _ (hf.bind (g := fun st x => alg1Step D Dhat G (N x) st p)
      fun st => FM_step D Dhat G N hN st p)
    exact hf.bind (g := fun a x => a :: l.scanl (alg1Step D Dhat G (N x))
      (alg1Step D Dhat G (N x) (f x) p)) fun a => h.comp (List.cons a)

lemma FM_final (hN : ∀ u j, Measurable (fun x => N x u j)) :
    FM (fun x => alg1Final D Dhat G (N x)) :=
  FM_foldl D Dhat G N hN _ _ (FM.const _)

lemma FM_states (hN : ∀ u j, Measurable (fun x => N x u j)) :
    FM (fun x => alg1States D Dhat G (N x)) :=
  FM_scanl D Dhat G N hN _ _ (FM.const _)

end

lemma meas_ext (V : Finset ℕ) (u j : ℕ) :
    Measurable (fun ν : ↥V → Fin V.card → ℝ => extendNoise ν u j) := by
  unfold extendNoise
  by_cases h : u ∈ V
  · by_cases hj : j < V.card
    · simp only [h, hj, dif_pos]
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · simp only [h, hj, dif_pos, dif_neg, not_false_eq_true]
      exact measurable_const
  · simp only [h, dif_neg, not_false_eq_true]
    exact measurable_const

lemma meas_upd (V : Finset ℕ) (v : ℕ) (ω : ℕ → ℝ) (u j : ℕ) :
    Measurable (fun ν : ↥V → Fin V.card → ℝ => Function.update (extendNoise ν) v ω u j) := by
  by_cases h : u = v
  · subst h; simp only [Function.update_self]; exact measurable_const
  · simp only [Function.update_of_ne h]; exact meas_ext V u j

/-- Replacing one coordinate of an i.i.d.-coordinate product by that of an independent copy
preserves the product law. -/
lemma mp_replace {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (i : ι) :
    MeasurePreserving (fun q : (∀ i, α i) × (∀ i, α i) => Function.update q.2 i (q.1 i))
      ((Measure.pi ρ).prod (Measure.pi ρ)) (Measure.pi ρ) := by
  have hm : Measurable (fun q : (∀ i, α i) × (∀ i, α i) => Function.update q.2 i (q.1 i)) := by
    refine measurable_pi_lambda _ fun u => ?_
    by_cases h : u = i
    · subst h; simp only [Function.update_self]
      exact (measurable_pi_apply u).comp measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply u).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun q : (∀ i, α i) × (∀ i, α i) => Function.update q.2 i (q.1 i)) ⁻¹' Set.univ.pi s
      = (Set.univ.pi (Function.update (fun _ => Set.univ) i (s i))) ×ˢ
        (Set.univ.pi (Function.update s i Set.univ)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro u
        by_cases hu : u = i
        · subst hu; simpa using h u
        · simp [Function.update_of_ne hu]
      · intro u
        by_cases hu : u = i
        · subst hu; simp
        · simpa [Function.update_of_ne hu] using h u
    · rintro ⟨h1, h2⟩ u
      by_cases hu : u = i
      · subst hu; simpa using h1 u
      · simpa [Function.update_of_ne hu] using h2 u
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases hu : u = i
  · subst hu; simp
  · simp [Function.update_of_ne hu]

lemma ext_update (V : Finset ℕ) (v : ℕ) (hv : v ∈ V) (ν ν' : ↥V → Fin V.card → ℝ) :
    extendNoise (Function.update ν' ⟨v, hv⟩ (ν ⟨v, hv⟩)) =
      Function.update (extendNoise ν') v (extendNoise ν v) := by
  funext u j
  by_cases h : u = v
  · subst h
    simp [extendNoise, hv]
  · rw [Function.update_of_ne h]
    unfold extendNoise
    by_cases hu : u ∈ V
    · have : (⟨u, hu⟩ : ↥V) ≠ ⟨v, hv⟩ := fun e => h (congrArg Subtype.val e)
      simp [hu, Function.update_of_ne this]
    · simp [hu]

lemma noise_prob (εt : ℝ) (hεt : 0 < εt) (V : Finset ℕ) :
    IsProbabilityMeasure (noiseLaw εt V) := by
  have : ∀ j : Fin V.card, IsProbabilityMeasure
      (laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) := fun j =>
    NodeStableProj.Dev.Lap.lap_prob _ (by split <;> positivity)
  unfold noiseLaw
  infer_instance

/-- The mixture over `Good` noise of `v` of the laws `P_ω`. -/
noncomputable def Mix (D Dhat : ℕ) (εt : ℝ) (v : ℕ) (V : Finset ℕ) (H : Graph) (O : Set Graph) :
    ENNReal :=
  ∫⁻ ν, Set.indicator {ν | Good (((Dhat : ℝ) - D) / 2) V.card (extendNoise ν v)}
    (fun ν => projTildeLawFixing D Dhat εt H v (extendNoise ν v) O) ν ∂(noiseLaw εt V)

lemma meas_good (V : Finset ℕ) (k : ℝ) (n v : ℕ) :
    MeasurableSet {ν : ↥V → Fin V.card → ℝ | Good k n (extendNoise ν v)} := by
  unfold Good
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt (meas_ext V _ _).abs measurable_const).inter ?_
  refine MeasurableSet.iInter fun ℓ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (meas_ext V _ _).abs measurable_const

lemma mix_eq (D Dhat : ℕ) (εt : ℝ) (hεt : 0 < εt) (H : Graph) (v : ℕ) (hv : v ∈ H.V)
    (O : Set Graph) :
    Mix D Dhat εt v H.V H O =
      noiseLaw εt H.V ({ν | Good (((Dhat : ℝ) - D) / 2) H.V.card (extendNoise ν v)} ∩
        {ν | (projTilde D Dhat H (extendNoise ν)).deleteVertex v ∈ O}) := by
  have hprob := noise_prob εt hεt H.V
  set T : Set (↥H.V → Fin H.V.card → ℝ) :=
    {ν | Good (((Dhat : ℝ) - D) / 2) H.V.card (extendNoise ν v)} with hT
  set E : Set (↥H.V → Fin H.V.card → ℝ) :=
    {ν | (projTilde D Dhat H (extendNoise ν)).deleteVertex v ∈ O} with hE
  have hTm : MeasurableSet T := meas_good _ _ _ _
  have hEm : MeasurableSet E :=
    (FM_final D Dhat H _ (meas_ext H.V)).preimage
      {st | (H.withEdges st.H).deleteVertex v ∈ O}
  have mp : MeasurePreserving
      (fun q : (↥H.V → Fin H.V.card → ℝ) × (↥H.V → Fin H.V.card → ℝ) =>
        Function.update q.2 ⟨v, hv⟩ (q.1 ⟨v, hv⟩))
      ((noiseLaw εt H.V).prod (noiseLaw εt H.V)) (noiseLaw εt H.V) := by
    have : ∀ j : Fin H.V.card, IsProbabilityMeasure
        (laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) := fun j =>
      NodeStableProj.Dev.Lap.lap_prob _ (by split <;> positivity)
    exact mp_replace (fun _ : ↥H.V => Measure.pi fun j : Fin H.V.card =>
      laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) ⟨v, hv⟩
  rw [← mp.measure_preimage (hTm.inter hEm).nullMeasurableSet,
    Measure.prod_apply (mp.measurable (hTm.inter hEm))]
  unfold Mix
  refine lintegral_congr fun ν => ?_
  have hTiff : ∀ ν' : ↥H.V → Fin H.V.card → ℝ,
      Function.update ν' ⟨v, hv⟩ (ν ⟨v, hv⟩) ∈ T ↔ ν ∈ T := by
    intro ν'
    simp only [hT, Set.mem_ofPred_eq, ext_update, Function.update_self]
  by_cases h : ν ∈ T
  · rw [Set.indicator_of_mem h]
    unfold projTildeLawFixing
    have hm : Measurable (fun ν' : ↥H.V → Fin H.V.card → ℝ =>
        (projTilde D Dhat H (Function.update (extendNoise ν') v (extendNoise ν v))).deleteVertex
          v) :=
      ((FM_final D Dhat H _ (meas_upd H.V v (extendNoise ν v))).comp
        (fun st => (H.withEdges st.H).deleteVertex v)).measurable
    rw [Measure.map_apply hm (show MeasurableSet O from trivial)]
    congr 1
    ext ν'
    simp only [Set.mem_preimage, Set.mem_inter_iff, hTiff, h, true_and]
    simp only [hE, Set.mem_ofPred_eq, ext_update]
  · rw [Set.indicator_of_notMem h]
    symm
    convert measure_empty (μ := noiseLaw εt H.V)
    ext ν'
    simp only [Set.mem_preimage, Set.mem_inter_iff, hTiff, h, false_and, Set.mem_empty_iff_false]

lemma foldl_bad (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (k : ℝ)
    (hk : 2 * k ≤ (Dhat : ℝ) - D) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 < p.2 ∧ p.1 ∈ G.V ∧ p.2 ∈ G.V) :
    ∀ st : Alg1State, st.bad = false →
      (∀ s ∈ l.scanl (alg1Step D Dhat G ν) st, ∀ u ∈ G.V,
        ((s.det u).count < ((D : ℝ) + Dhat) / 2 - k → (s.det u).flag = false) ∧
        (((D : ℝ) + Dhat) / 2 + k ≤ (s.det u).count → (s.det u).flag = true)) →
      (l.foldl (alg1Step D Dhat G ν) st).bad = false := by
  induction l with
  | nil => intro st h _; exact h
  | cons p l ih =>
    intro st hst hall
    rw [List.foldl_cons]
    obtain ⟨hlt, h1, h2⟩ := hl p (by simp)
    rw [List.scanl_cons] at hall
    refine ih (fun q hq => hl q (by simp [hq])) _ ?_
      (fun s hs => hall s (List.mem_cons_of_mem _ hs))
    have hnext := hall (alg1Step D Dhat G ν st p)
      (List.mem_cons_of_mem _ (by cases l <;> simp [List.scanl_cons]))
    have nb : ∀ (old new : Detector),
        (new.count < ((D : ℝ) + Dhat) / 2 - k → new.flag = false) →
        (((D : ℝ) + Dhat) / 2 + k ≤ new.count → new.flag = true) →
        badStep D Dhat old new = false := by
      intro old new a b
      unfold badStep
      rw [decide_eq_false_iff_not]
      rintro (⟨_, hf, hc⟩ | ⟨hc, hf⟩)
      · have : new.count < ((D : ℝ) + Dhat) / 2 - k := by linarith
        rw [a this] at hf
        exact Bool.false_ne_true hf
      · have : ((D : ℝ) + Dhat) / 2 + k ≤ new.count := by linarith
        rw [b this] at hf
        exact Bool.false_ne_true hf.symm
    have e1 : (alg1Step D Dhat G ν st p).det p.1 = (st.det p.1).increment (((D : ℝ) + Dhat) / 2)
        (ν p.1) (if (decide (s(p.1, p.2) ∈ G.E) && !(st.det p.1).flag && !(st.det p.2).flag)
          then 1 else 0) := by
      show Function.update (Function.update st.det p.1 _) p.2 _ p.1 = _
      rw [Function.update_of_ne hlt.ne, Function.update_self]
    have e2 : (alg1Step D Dhat G ν st p).det p.2 = (st.det p.2).increment (((D : ℝ) + Dhat) / 2)
        (ν p.2) (if (decide (s(p.1, p.2) ∈ G.E) && !(st.det p.1).flag && !(st.det p.2).flag)
          then 1 else 0) := by
      show Function.update (Function.update st.det p.1 _) p.2 _ p.2 = _
      rw [Function.update_self]
    have n1 := hnext p.1 h1
    have n2 := hnext p.2 h2
    rw [e1] at n1
    rw [e2] at n2
    have b1 := nb (st.det p.1) _ n1.1 n1.2
    have b2 := nb (st.det p.2) _ n2.1 n2.2
    show (st.bad || badStep D Dhat (st.det p.1) _ || badStep D Dhat (st.det p.2) _) = false
    rw [hst, b1, b2]
    rfl

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) :
    p.1 < p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := hp
  exact ⟨huv, hu, hv⟩

lemma keyH (c1 : ℝ) (hacc : SVTAccuracy c1) (D Dhat : ℕ) (εt : ℝ) (hD : 0 < D) (hDD : D < Dhat)
    (hεt : 0 < εt) (F : Graph → Graph) (β : ℝ) (hβ : 0 < β) (hβ2 : β < 1 / 2) (n : ℕ)
    (hgap : 2 * (c1 * Real.log (n / β) / εt) ≤ (Dhat : ℝ) - D)
    (H : Graph) (hn : H.V.card = n) (v : ℕ) (hv : v ∈ H.V) (O : Set Graph) :
    ((alg1Law D Dhat εt F H).map (fun K => K.deleteVertex v)) O ≤
        ENNReal.ofReal β + Mix D Dhat εt v H.V H O ∧
    Mix D Dhat εt v H.V H O ≤
        ((alg1Law D Dhat εt F H).map (fun K => K.deleteVertex v)) O + ENNReal.ofReal β := by
  have hprob := noise_prob εt hεt H.V
  set k : ℝ := c1 * Real.log (n / β) / εt with hk
  set A : Set (↥H.V → Fin H.V.card → ℝ) := {ν |
    (∀ u ∈ H.V, |extendNoise ν u 0| < k / 2 ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ H.V.card - 1 → |extendNoise ν u ℓ| < k / 2) ∧
    (∀ st ∈ alg1States D Dhat H (extendNoise ν), ∀ u ∈ H.V,
      ((st.det u).count < ((D : ℝ) + Dhat) / 2 - k → (st.det u).flag = false) ∧
      (((D : ℝ) + Dhat) / 2 + k ≤ (st.det u).count → (st.det u).flag = true))} with hA
  have hAp : ENNReal.ofReal (1 - β) ≤ noiseLaw εt H.V A :=
    hacc n H β D Dhat εt hn.le hβ hβ2 hD hDD hεt
  clear_value k
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · simp only [Set.ofPred_forall, Set.ofPred_and]
      refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => ?_
      refine (measurableSet_lt (meas_ext H.V _ _).abs measurable_const).inter ?_
      refine MeasurableSet.iInter fun ℓ => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => ?_
      exact measurableSet_lt (meas_ext H.V _ _).abs measurable_const
    · exact (FM_states D Dhat H _ (meas_ext H.V)).preimage
        {l | ∀ st ∈ l, ∀ u ∈ H.V,
          ((st.det u).count < ((D : ℝ) + Dhat) / 2 - k → (st.det u).flag = false) ∧
          (((D : ℝ) + Dhat) / 2 + k ≤ (st.det u).count → (st.det u).flag = true)}
  have hAc : noiseLaw εt H.V Aᶜ ≤ ENNReal.ofReal β := by
    rw [prob_compl_eq_one_sub hAm]
    refine tsub_le_iff_right.2 ?_
    refine le_trans ?_ (add_le_add le_rfl hAp)
    rw [← ENNReal.ofReal_add hβ.le (by linarith)]
    rw [add_sub_cancel, ENNReal.ofReal_one]
  have hmo : Measurable (fun ν : ↥H.V → Fin H.V.card → ℝ => alg1Out D Dhat F H (extendNoise ν)) :=
    ((FM_final D Dhat H _ (meas_ext H.V)).comp
      (fun st => if st.bad then F H else H.withEdges st.H)).measurable
  have hdel : Measurable (fun K : Graph => K.deleteVertex v) := fun _ _ => trivial
  have hP : ((alg1Law D Dhat εt F H).map (fun K => K.deleteVertex v)) O =
      noiseLaw εt H.V {ν | (alg1Out D Dhat F H (extendNoise ν)).deleteVertex v ∈ O} := by
    unfold alg1Law
    rw [Measure.map_map hdel hmo,
      Measure.map_apply (hdel.comp hmo) (show MeasurableSet O from trivial)]
    rfl
  have hout : ∀ ν ∈ A, alg1Out D Dhat F H (extendNoise ν) = projTilde D Dhat H (extendNoise ν) := by
    intro ν hν
    have hb : (alg1Final D Dhat H (extendNoise ν)).bad = false :=
      foldl_bad D Dhat H (extendNoise ν) k hgap (lexPairs H.V) (lexPairs_lt H.V)
        Alg1State.init rfl hν.2
    unfold alg1Out
    rw [hb]
    rfl
  have hgood : ∀ ν ∈ A, Good (((Dhat : ℝ) - D) / 2) H.V.card (extendNoise ν v) := by
    intro ν hν
    have h := hν.1 v hv
    have hle : k / 2 ≤ ((Dhat : ℝ) - D) / 2 / 2 := by linarith
    exact ⟨h.1.trans_le hle, fun ℓ a b => (h.2 ℓ a b).trans_le hle⟩
  rw [hP, mix_eq D Dhat εt hεt H v hv O]
  constructor
  · refine le_trans (measure_mono (t := Aᶜ ∪
        ({ν | Good (((Dhat : ℝ) - D) / 2) H.V.card (extendNoise ν v)} ∩
        {ν | (projTilde D Dhat H (extendNoise ν)).deleteVertex v ∈ O})) ?_)
      ((measure_union_le _ _).trans (add_le_add hAc le_rfl))
    intro ν hν
    by_cases h : ν ∈ A
    · refine Or.inr ⟨hgood ν h, ?_⟩
      change _ ∈ O at hν
      rwa [hout ν h] at hν
    · exact Or.inl h
  · refine le_trans (measure_mono (t :=
        {ν | (alg1Out D Dhat F H (extendNoise ν)).deleteVertex v ∈ O} ∪ Aᶜ) ?_)
      ((measure_union_le _ _).trans (add_le_add le_rfl hAc))
    intro ν hν
    by_cases h : ν ∈ A
    · refine Or.inl ?_
      show _ ∈ O
      rw [hout ν h]
      exact hν.2
    · exact Or.inr h

lemma combine (P P' M M' : ENNReal) (e β d δ : ℝ) (he : 0 ≤ e) (he3 : e ≤ 3) (hβ : 0 ≤ β)
    (hd : 0 ≤ d) (hsum : β + e * β + d ≤ δ)
    (h1 : P ≤ ENNReal.ofReal β + M) (h2 : M ≤ ENNReal.ofReal e * M' + ENNReal.ofReal d)
    (h3 : M' ≤ P' + ENNReal.ofReal β) :
    P ≤ ENNReal.ofReal e * P' + ENNReal.ofReal δ := by
  calc P ≤ ENNReal.ofReal β + (ENNReal.ofReal e * (P' + ENNReal.ofReal β) + ENNReal.ofReal d) :=
        h1.trans (add_le_add le_rfl (h2.trans (add_le_add (mul_le_mul_right h3 _) le_rfl)))
    _ = ENNReal.ofReal e * P' + ENNReal.ofReal (β + e * β + d) := by
        rw [ENNReal.ofReal_add (add_nonneg hβ (mul_nonneg he hβ)) hd,
          ENNReal.ofReal_add hβ (mul_nonneg he hβ), ENNReal.ofReal_mul he]
        ring
    _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum)

lemma mix_le (D Dhat : ℕ) (εt : ℝ) (hεt : 0 < εt) (v : ℕ) (V : Finset ℕ) (H H' : Graph)
    (O : Set Graph) (c d : ENNReal) (hc : c ≠ ⊤)
    (h : ∀ ω, Good (((Dhat : ℝ) - D) / 2) V.card ω →
      projTildeLawFixing D Dhat εt H v ω O ≤ c * projTildeLawFixing D Dhat εt H' v ω O + d) :
    Mix D Dhat εt v V H O ≤ c * Mix D Dhat εt v V H' O + d := by
  have hprob := noise_prob εt hεt V
  unfold Mix
  rw [← lintegral_const_mul' c _ hc]
  have hd : ∫⁻ _, d ∂(noiseLaw εt V) = d := by rw [lintegral_const, measure_univ, mul_one]
  conv_rhs => arg 2; rw [← hd]
  rw [← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun ν => ?_
  by_cases hν : ν ∈ {ν : ↥V → Fin V.card → ℝ |
      Good (((Dhat : ℝ) - D) / 2) V.card (extendNoise ν v)}
  · simp only [Set.indicator_of_mem hν]
    exact h _ hν
  · simp only [Set.indicator_of_notMem hν]
    exact zero_le

theorem chk_lemma_3_3_stability (c1 : ℝ) (hc1 : 0 < c1) (hacc : SVTAccuracy c1)
    (D Dhat : ℕ) (εt : ℝ) (hD : 0 < D) (hDD : D < Dhat) (hεt : 0 < εt)
    (F : Graph → Graph) (hF : IsFallbackRule Dhat F)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ)
    (hgap : 2 * c1 * Real.log (9 * n / δ) / εt ≤ (Dhat : ℝ) - D)
    (hε : stabEps Dhat εt δ ≤ 1) :
    IsDistNodeStableOn n (alg1Law D Dhat εt F) (stabEps Dhat εt δ) δ := by
  intro G G' v hn hGG' O _
  have hv : v ∈ G.V := hGG'.2.1
  have hV : G'.V = G.V := hGG'.1.symm
  have hβ : (0 : ℝ) < δ / 9 := by positivity
  have hβ2 : δ / 9 < 1 / 2 := by linarith
  have hgap' : 2 * (c1 * Real.log (n / (δ / 9)) / εt) ≤ (Dhat : ℝ) - D := by
    have : (n : ℝ) / (δ / 9) = 9 * n / δ := by rw [div_div_eq_mul_div, mul_comm]
    rw [this]
    refine le_of_eq_of_le ?_ hgap
    ring
  have k1 := keyH c1 hacc D Dhat εt hD hDD hεt F _ hβ hβ2 n hgap' G hn v hv O
  have k2 := keyH c1 hacc D Dhat εt hD hDD hεt F _ hβ hβ2 n hgap' G'
    (by rw [hV]; exact hn) v (by rw [hV]; exact hv) O
  rw [hV] at k2
  have hlog : Real.log (1 / (δ / 3)) = Real.log (3 / δ) := by rw [one_div_div]
  have hδ3 : (0 : ℝ) < δ / 3 := by positivity
  have hind : ∀ ω, Good (((Dhat : ℝ) - D) / 2) G.V.card ω →
      PFRelease.Indist (projTildeLawFixing D Dhat εt G v ω)
        (projTildeLawFixing D Dhat εt G' v ω) (stabEps Dhat εt δ) (δ / 3) := by
    intro ω hω
    rcases hGG'.2.2.2 with hiso | hiso
    · have h := NodeStableProj.Main.eq_3 D Dhat εt hD hDD hεt G G' v hGG' hiso ω hω _ hδ3
      rw [hlog] at h
      exact h
    · have hsymm : FixedVertexNeighbors G' G v :=
        ⟨hV, by rw [hV]; exact hv, hGG'.2.2.1.symm, Or.inl hiso⟩
      have h := NodeStableProj.Main.eq_3 D Dhat εt hD hDD hεt G' G v hsymm hiso ω
        (by rw [hV]; exact hω) _ hδ3
      rw [hlog] at h
      exact fun S hS => ⟨(h S hS).2, (h S hS).1⟩
  have m1 := mix_le D Dhat εt hεt v G.V G G' O _ _ ENNReal.ofReal_ne_top
    fun ω hω => (hind ω hω O trivial).1
  have m2 := mix_le D Dhat εt hεt v G.V G' G O _ _ ENNReal.ofReal_ne_top
    fun ω hω => (hind ω hω O trivial).2
  have he3 : Real.exp (stabEps Dhat εt δ) ≤ 3 :=
    (Real.exp_le_exp.2 hε).trans Real.exp_one_lt_three.le
  have hsum : δ / 9 + Real.exp (stabEps Dhat εt δ) * (δ / 9) + δ / 3 ≤ δ := by
    have := mul_le_mul_of_nonneg_right he3 hβ.le
    linarith
  exact ⟨combine _ _ _ _ _ _ _ _ (Real.exp_pos _).le he3 hβ.le hδ3.le hsum k1.1 m1 k2.2,
    combine _ _ _ _ _ _ _ _ (Real.exp_pos _).le he3 hβ.le hδ3.le hsum k2.1 m2 k1.2⟩

end NodeStableProj.Dev.Stab
end

theorem solution : type_of% @NodeStableProj.Dev.Stab.chk_lemma_3_3_stability := @NodeStableProj.Dev.Stab.chk_lemma_3_3_stability
