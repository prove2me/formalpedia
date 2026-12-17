-- Prove2me | solution 1 for CCProphetSec.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:24:35.804976+00:00
-- url     : https://prove2.me/submissions/2911a2ed-da30-4bfe-b336-7dad682095b6

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral
import Definitions.hex_36.hex_ca.Def_CCProphetSec_value
import Definitions.hex_0b.hex_87.Def_CCProphetSec_expectedOpt
import Definitions.hex_b7.hex_91.Def_CCProphetSec_IsBlind
import Definitions.hex_1d.hex_77.Def_CCProphetSec_IsSingleThreshold
import Definitions.hex_04.hex_f3.Def_CCProphetSec_alpha41
import Definitions.hex_0b.hex_55.Def_CCProphetSec_IsActivation
import Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
import Definitions.hex_9c.hex_29.Def_CCProphetSec_IsTimeThreshold
import Theorems.hex_ea.hex_52.Thm_CCProphetSec_lemma_4_2


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

instance unif01_isProb : IsProbabilityMeasure unif01 := by
  unfold unif01; constructor; simp

lemma unif01_Iic (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : unif01 (Set.Iic θ) = ENNReal.ofReal θ := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Iic]
  rw [show Set.Iic θ ∩ Set.Icc 0 1 = Set.Icc 0 θ by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor <;> intro h <;>
      refine ⟨?_, ?_⟩ <;> try linarith [h.1, h.2]
    · exact ⟨h.1, h.2.trans h1⟩]
  simp

lemma unif01_Ioi (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : unif01 (Set.Ioi θ) = ENNReal.ofReal (1 - θ) := by
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), unif01_Iic θ h0 h1,
    measure_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]

/-- law of one coordinate `(t, V, U)` -/
noncomputable def coordLaw (G : Measure ℝ≥0) : Measure (ℝ × ℝ≥0 × ℝ) := unif01.prod (G.prod unif01)

instance coordLaw_isProb (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (coordLaw G) := by
  unfold coordLaw; infer_instance

lemma inputLaw_eq (n k : ℕ) (F : Fin n → Measure ℝ≥0) :
    inputLaw n k F = Measure.pi fun e : Fin n × Fin k => coordLaw (F e.1) := rfl

lemma inputLaw_isProb (n k : ℕ) (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i)) :
    IsProbabilityMeasure (inputLaw n k F) := by
  rw [inputLaw_eq]; infer_instance

lemma inputLaw_box (n k : ℕ) (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (S : Fin n × Fin k → Set (ℝ × ℝ≥0 × ℝ)) :
    inputLaw n k F (Set.univ.pi S) = ∏ e, coordLaw (F e.1) (S e) := by
  rw [inputLaw_eq]; exact Measure.pi_pi _ _

/-- reward is zero when every accepted reward has value zero -/
lemma reward_eq_zero {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ)
    (h : ∀ e, D e x = true → (x e).2.1 = 0) : reward D x = 0 := by
  classical
  unfold reward
  apply le_antisymm _ zero_le
  apply Finset.sup_le
  intro e he
  simp only [Finset.mem_filter] at he
  exact (h e he.2.1).le

lemma reward_le {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (c : ℝ≥0)
    (h : ∀ e, (x e).2.1 ≤ c) : reward D x ≤ c := by
  classical
  unfold reward
  exact Finset.sup_le fun e _ => h e

lemma stopTime_le {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (e : Fin n × Fin k)
    (he : D e x = true) : stopTime D x ≤ (x e).1 := by
  classical
  unfold stopTime
  have hne : (Finset.univ.filter fun e => D e x = true).Nonempty := ⟨e, by simp [he]⟩
  rw [dif_pos hne]
  exact Finset.inf'_le _ (by simp [he])

lemma le_stopTime {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (e : Fin n × Fin k)
    (he : D e x = true) : ∃ e', D e' x = true ∧ (x e').1 = stopTime D x := by
  classical
  unfold stopTime
  have hne : (Finset.univ.filter fun e => D e x = true).Nonempty := ⟨e, by simp [he]⟩
  rw [dif_pos hne]
  obtain ⟨e', he', h⟩ := Finset.exists_mem_eq_inf' hne fun e => (x e).1
  exact ⟨e', by simpa using he', h.symm⟩

/-- if some reward is accepted and all accepted rewards at the stopping time have value `v`,
the reward is `v` -/
lemma reward_eq_of {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (v : ℝ≥0)
    (e0 : Fin n × Fin k) (he0 : D e0 x = true)
    (h : ∀ e, D e x = true → (x e).1 = stopTime D x → (x e).2.1 = v) : reward D x = v := by
  classical
  obtain ⟨e', he', ht⟩ := le_stopTime D x e0 he0
  unfold reward
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact (h e he.1 he.2).le
  · rw [← h e' he' ht]
    exact Finset.le_sup (f := fun e => (x e).2.1) (by simp [he', ht])

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

lemma measurable_finset_sup {ι X : Type*} [MeasurableSpace X] (s : Finset ι) (f : ι → X → ℝ≥0)
    (hf : ∀ i, Measurable (f i)) : Measurable fun x => s.sup fun i => f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (hf a).sup ih

lemma measurable_finset_inf' {ι X : Type*} [MeasurableSpace X] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) : Measurable fun x => s.inf' hs fun i => f i x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s ha hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf a).inf ih

/-- stopping time with a fixed acceptance pattern -/
noncomputable def stopPat {n k : ℕ} (b : Fin n × Fin k → Bool) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) : ℝ :=
  if h : (Finset.univ.filter fun e => b e = true).Nonempty then
    (Finset.univ.filter fun e => b e = true).inf' h fun e => (x e).1
  else 1

noncomputable def rewardPat {n k : ℕ} (b : Fin n × Fin k → Bool) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :
    ℝ≥0 :=
  Finset.univ.sup fun e => if b e = true ∧ (x e).1 = stopPat b x then (x e).2.1 else 0

lemma measurable_stopPat {n k : ℕ} (b : Fin n × Fin k → Bool) : Measurable (stopPat (n := n) (k := k) b) := by
  unfold stopPat
  split_ifs with h
  · exact measurable_finset_inf' _ h _ fun e => (measurable_pi_apply e).fst
  · exact measurable_const

lemma measurable_rewardPat {n k : ℕ} (b : Fin n × Fin k → Bool) :
    Measurable (rewardPat (n := n) (k := k) b) := by
  unfold rewardPat
  apply measurable_finset_sup
  intro e
  by_cases hb : b e = true
  · simp only [hb, true_and]
    refine Measurable.ite ?_ ((measurable_pi_apply e).snd.fst) measurable_const
    exact measurableSet_eq_fun (measurable_pi_apply e).fst (measurable_stopPat b)
  · simp [hb]

lemma reward_eq_rewardPat {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :
    reward D x = rewardPat (fun e => D e x) x := by
  classical
  have hst : stopTime D x = stopPat (fun e => D e x) x := rfl
  unfold reward rewardPat
  rw [← hst]
  apply le_antisymm
  · apply Finset.sup_le; intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact le_trans (by simp [he]) (Finset.le_sup (f := fun e =>
      if D e x = true ∧ (x e).1 = stopTime D x then (x e).2.1 else 0) (Finset.mem_univ e))
  · apply Finset.sup_le; intro e _
    split_ifs with h
    · exact Finset.le_sup (f := fun e => (x e).2.1) (by simp [h])
    · exact zero_le

lemma measurable_reward {n k : ℕ} (D : Rule n k) (hD : ∀ e, Measurable (D e)) :
    Measurable (reward D) := by
  classical
  have : reward D = fun x => ∑ b : Fin n × Fin k → Bool,
      if (fun e => D e x) = b then rewardPat b x else 0 := by
    funext x
    rw [Finset.sum_ite_eq (Finset.univ) (fun e => D e x) (fun b => rewardPat b x)]
    simp [reward_eq_rewardPat]
  rw [this]
  apply Finset.measurable_sum
  intro b _
  refine Measurable.ite ?_ (measurable_rewardPat b) measurable_const
  have : {x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ | (fun e => D e x) = b} = ⋂ e, {x | D e x = b e} := by
    ext x; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun e => hD e (measurableSet_singleton _)

/-- if some reward is accepted before `s`, and every reward accepted before `s` exceeds `v`,
the reward exceeds `v` -/
lemma lt_reward_of {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (v : ℝ) (s : ℝ)
    (h0 : ∃ e, D e x = true ∧ (x e).1 < s)
    (h : ∀ e, D e x = true → (x e).1 < s → v < (x e).2.1) : v < (reward D x : ℝ) := by
  classical
  obtain ⟨e, he, hs⟩ := h0
  obtain ⟨e', he', ht⟩ := le_stopTime D x e he
  have hle := stopTime_le D x e he
  have h1 : v < (x e').2.1 := h e' he' (by linarith)
  have : (x e').2.1 ≤ reward D x := by
    unfold reward
    exact Finset.le_sup (f := fun e => (x e).2.1) (by simp [he', ht])
  exact lt_of_lt_of_le h1 (by exact_mod_cast this)

/-- if `e` is accepted and every other accepted reward arrives strictly later, the reward is
`V_e` -/
lemma reward_eq_first {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ)
    (e : Fin n × Fin k) (he : D e x = true)
    (h : ∀ e', e' ≠ e → D e' x = true → (x e).1 < (x e').1) : reward D x = (x e).2.1 := by
  apply reward_eq_of D x _ e he
  intro e' he' ht
  by_cases hee : e' = e
  · rw [hee]
  · exfalso
    have h1 := h e' hee he'
    have h2 := stopTime_le D x e he
    linarith

lemma measurable_opt {n : ℕ} : Measurable fun w : Fin n → ℝ≥0 => Finset.univ.sup w := by
  have := measurable_finset_sup (X := Fin n → ℝ≥0) Finset.univ (fun i w => w i)
    (fun i => measurable_pi_apply i)
  simpa using this

/-- layer-cake reduction: tail domination implies value domination -/
lemma value_ge_of_tail {n k : ℕ} (F : Fin n → Measure ℝ≥0) (D : Rule n k)
    (hD : ∀ e, Measurable (D e)) (c : ℝ)
    (h : ∀ v : ℝ, 0 < v → ENNReal.ofReal c * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤
      inputLaw n k F {x | v < (reward D x : ℝ)}) :
    ENNReal.ofReal c * expectedOpt F ≤ value n k F D := by
  unfold expectedOpt value
  have e1 : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0), Measurable f →
      ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ t in Set.Ioi 0, μ {x | t < (f x : ℝ)} := by
    intro X _ μ f hf
    have := lintegral_eq_lintegral_meas_lt μ (f := fun x => ((f x : ℝ≥0) : ℝ))
      (Filter.Eventually.of_forall fun x => (f x).2) hf.coe_nnreal_real.aemeasurable
    simp only [ENNReal.ofReal_coe_nnreal] at this
    exact this
  rw [e1 _ _ _ measurable_opt, e1 _ _ _ (measurable_reward D hD)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact h t ht

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- one-coordinate Fubini for a product of probability measures -/
lemma pi_slice {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (e : ι) (A : Set α) (hA : MeasurableSet A)
    (C : ι → Set (α × α)) (hC : ∀ i, MeasurableSet (C i)) :
    Measure.pi μ {x | x e ∈ A ∧ ∀ j, j ≠ e → (x e, x j) ∈ C j} =
      ∫⁻ y in A, ∏ j ∈ Finset.univ.erase e, μ j {z | (y, z) ∈ C j} ∂(μ e) := by
  let p : ι → Prop := fun j => j = e
  have hΦ := measurePreserving_piEquivPiSubtypeProd μ p
  set S := {x : ι → α | x e ∈ A ∧ ∀ j, j ≠ e → (x e, x j) ∈ C j} with hSdef
  have hS : MeasurableSet S := by
    have : S = (fun x : ι → α => x e) ⁻¹' A ∩ ⋂ j, {x | j ≠ e → (x e, x j) ∈ C j} := by
      ext x; simp [hSdef]
    rw [this]
    refine (measurable_pi_apply e hA).inter (MeasurableSet.iInter fun j => ?_)
    by_cases hj : j = e
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_const]
      exact ((measurable_pi_apply e).prodMk (measurable_pi_apply j)) (hC j)
  rw [← (hΦ.symm _).measure_preimage_equiv S]
  rw [Measure.prod_apply ((MeasurableEquiv.measurable _) hS)]
  set g : α → ℝ≥0∞ := fun y => ∏ j : {j // ¬ p j}, μ j {z | (y, z) ∈ C j} with hg
  have hgm : Measurable g := by
    apply Finset.measurable_prod
    intro j _
    exact measurable_measure_prodMk_left (hC j)
  have hslice : ∀ f : (∀ i : Subtype p, α),
      (Measure.pi fun i : {i // ¬ p i} => μ i)
        (Prod.mk f ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p).symm ⁻¹' S)) =
        A.indicator g (f ⟨e, rfl⟩) := by
    intro f
    by_cases hf : f ⟨e, rfl⟩ ∈ A
    · rw [Set.indicator_of_mem hf]
      have : Prod.mk f ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p).symm ⁻¹' S) =
          Set.univ.pi fun j : {j // ¬ p j} => {z | (f ⟨e, rfl⟩, z) ∈ C j} := by
        ext z
        simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hf]
        constructor
        · intro h a b
          simpa [dif_neg b] using h a b
        · intro h j hj
          simpa [dif_neg hj] using h j hj
      rw [this, Measure.pi_pi]
    · rw [Set.indicator_of_notMem hf]
      have : Prod.mk f ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p).symm ⁻¹' S) = ∅ := by
        ext z
        simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hf]
      rw [this, measure_empty]
  simp_rw [hslice]
  have hev := measurePreserving_eval (fun i : Subtype p => μ i) ⟨e, rfl⟩
  have h2 := hev.lintegral_comp (hgm.indicator hA)
  simp only [Function.eval] at h2
  trans ∫⁻ b, A.indicator g b ∂(μ e)
  · convert h2
  rw [lintegral_indicator hA]
  apply setLIntegral_congr_fun hA
  intro y _
  simp only [hg]
  rw [Finset.prod_subtype (Finset.univ.erase e) (p := fun j => ¬ p j)]
  intro j; simp [p]

end CCProphetSec

namespace CCProphetSec

/-- the rule whose decision on reward `e` depends only on `x e` -/
def localRule {n k : ℕ} (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) : Rule n k := fun e x => d e (x e)

lemma measurableSet_notBefore {n k : ℕ} (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool)
    (hd : ∀ e, Measurable (d e)) (j : Fin n × Fin k) :
    MeasurableSet {p : (ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ) | ¬ (p.2.1 ≤ p.1.1 ∧ d j p.2 = true)} := by
  have h1 : MeasurableSet {p : (ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ) | p.2.1 ≤ p.1.1} :=
    measurableSet_le (measurable_snd.fst) (measurable_fst.fst)
  have h2 : MeasurableSet {p : (ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ) | d j p.2 = true} :=
    (hd j).comp measurable_snd (measurableSet_singleton true)
  exact (h1.inter h2).compl

/-- The engine: the events "`e` is accepted with value above `v` and no other reward is accepted
before it" are disjoint, contained in `{reward > v}`, and computed by one-coordinate Fubini. -/
lemma engine {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) (hd : ∀ e, Measurable (d e)) (v : ℝ)
    (A : Fin n × Fin k → Set (ℝ × ℝ≥0 × ℝ)) (hA : ∀ e, MeasurableSet (A e))
    (hAd : ∀ e y, y ∈ A e → d e y = true ∧ v < (y.2.1 : ℝ)) :
    ∑ e, ∫⁻ y in A e, ∏ j ∈ Finset.univ.erase e,
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} ∂(coordLaw (F e.1)) ≤
      inputLaw n k F {x | v < (reward (localRule d) x : ℝ)} := by
  classical
  haveI : ∀ e : Fin n × Fin k, IsProbabilityMeasure (coordLaw (F e.1)) := fun e => by
    haveI := hF e.1; infer_instance
  set C : Fin n × Fin k → Set ((ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ)) :=
    fun j => {p | ¬ (p.2.1 ≤ p.1.1 ∧ d j p.2 = true)} with hCdef
  set E : Fin n × Fin k → Set (Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :=
    fun e => {x | x e ∈ A e ∧ ∀ j, j ≠ e → (x e, x j) ∈ C j} with hEdef
  have hEm : ∀ e, inputLaw n k F (E e) = ∫⁻ y in A e, ∏ j ∈ Finset.univ.erase e,
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} ∂(coordLaw (F e.1)) := by
    intro e
    rw [inputLaw_eq]
    exact pi_slice (fun e : Fin n × Fin k => coordLaw (F e.1)) e (A e) (hA e) C
      (fun j => measurableSet_notBefore d hd j)
  have hEmeas : ∀ e, MeasurableSet (E e) := by
    intro e
    have : E e = (fun x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ => x e) ⁻¹' A e ∩
        ⋂ j, {x | j ≠ e → (x e, x j) ∈ C j} := by
      ext x; simp [hEdef]
    rw [this]
    refine (measurable_pi_apply e (hA e)).inter (MeasurableSet.iInter fun j => ?_)
    by_cases hj : j = e
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_const]
      exact ((measurable_pi_apply e).prodMk (measurable_pi_apply j))
        (measurableSet_notBefore d hd j)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n × Fin k))) E := by
    intro e _ f _ hef
    rw [Function.onFun, Set.disjoint_left]
    intro x hxe hxf
    have h1 := hxe.2 f (Ne.symm hef)
    have h2 := hxf.2 e hef
    have hdf := (hAd f (x f) hxf.1).1
    have hde := (hAd e (x e) hxe.1).1
    simp only [hCdef, Set.mem_ofPred_eq, not_and, not_le] at h1 h2
    rcases le_total (x f).1 (x e).1 with h | h
    · have := h1 h; simp [hdf] at this
    · have := h2 h; simp [hde] at this
  have hsub : (⋃ e ∈ (Finset.univ : Finset (Fin n × Fin k)), E e) ⊆
      {x | v < (reward (localRule d) x : ℝ)} := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx
    obtain ⟨e, hxe⟩ := hx
    have hAx := hAd e (x e) hxe.1
    have hr : reward (localRule d) x = (x e).2.1 := by
      apply reward_eq_first (localRule d) x e hAx.1
      intro e' hne he'
      have := hxe.2 e' hne
      simp only [hCdef, Set.mem_ofPred_eq] at this
      unfold localRule at he'
      by_contra hc
      exact this ⟨not_lt.mp hc, he'⟩
    simp only [Set.mem_ofPred_eq, hr]
    exact hAx.2
  calc ∑ e, ∫⁻ y in A e, ∏ j ∈ Finset.univ.erase e,
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} ∂(coordLaw (F e.1))
      = ∑ e, inputLaw n k F (E e) := by simp_rw [hEm]
    _ = inputLaw n k F (⋃ e ∈ (Finset.univ : Finset (Fin n × Fin k)), E e) :=
        (measure_biUnion_finset hdisj (fun e _ => hEmeas e)).symm
    _ ≤ _ := measure_mono hsub

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

lemma unif01_Icc0 (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : unif01 (Set.Icc 0 r) = ENNReal.ofReal r := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl h1), Real.volume_Icc, sub_zero]

lemma unif01_Iio0 : unif01 (Set.Iio 0) = 0 := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio (0:ℝ) ∩ Set.Icc 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and, not_le]; intro h1 h2; linarith
  rw [this, measure_empty]

/-- probability that a coordinate arrives before `s` and is accepted, as a time integral -/
lemma coord_time_integral (G : Measure ℝ≥0) [IsProbabilityMeasure G] (d : ℝ × ℝ≥0 × ℝ → Bool)
    (hd : Measurable d) (s : ℝ) :
    coordLaw G {z | z.1 < s ∧ d z = true} =
      ∫⁻ r in Set.Iio s, (G.prod unif01) {w | d (r, w) = true} ∂unif01 := by
  unfold coordLaw
  have hm : MeasurableSet {z : ℝ × ℝ≥0 × ℝ | z.1 < s ∧ d z = true} :=
    (measurableSet_lt measurable_fst measurable_const).inter (hd (measurableSet_singleton true))
  rw [Measure.prod_apply hm, ← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr
  intro r
  by_cases hr : r < s
  · rw [Set.indicator_of_mem (by exact hr)]
    congr 1; ext w; simp [hr]
  · rw [Set.indicator_of_notMem (by exact hr)]
    have : Prod.mk r ⁻¹' {z : ℝ × ℝ≥0 × ℝ | z.1 < s ∧ d z = true} = ∅ := by
      ext w; simp [hr]
    rw [this, measure_empty]

/-- The "box" bound: if every reward accepted before time `s` has value above `v`, then
`P(reward > v) ≥ 1 - ∏_e P(e is not accepted before s)`. -/
lemma box_bound {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) (hd : ∀ e, Measurable (d e)) (v s : ℝ)
    (h : ∀ e y, y.1 < s → d e y = true → v < (y.2.1 : ℝ)) :
    1 - ∏ e, coordLaw (F e.1) {z | ¬ (z.1 < s ∧ d e z = true)} ≤
      inputLaw n k F {x | v < (reward (localRule d) x : ℝ)} := by
  classical
  haveI := inputLaw_isProb n k F hF
  set B := Set.univ.pi fun e : Fin n × Fin k => {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 < s ∧ d e z = true)}
  have hBm : MeasurableSet B := by
    apply MeasurableSet.univ_pi
    intro e
    exact ((measurableSet_lt measurable_fst measurable_const).inter
      ((hd e) (measurableSet_singleton true))).compl
  have hB : inputLaw n k F B = ∏ e, coordLaw (F e.1) {z | ¬ (z.1 < s ∧ d e z = true)} :=
    inputLaw_box n k F hF _
  rw [← hB, ← prob_compl_eq_one_sub hBm]
  apply measure_mono
  intro x hx
  simp only [B, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
    not_forall, not_not] at hx
  obtain ⟨e, he1, he2⟩ := hx
  apply lt_reward_of (localRule d) x v s ⟨e, he2, he1⟩
  intro e' h1 h2
  exact h e' (x e') h2 h1

/-- Constant-acceptance engine: if on `[0, s)` every decision `d e (r, w)` equals `d0 e w`,
then `P(reward > v) ≥ Σ_e a_e ∫_0^s ∏_j (1 - r c_j) dr`. -/
lemma engine_const {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) (hd : ∀ e, Measurable (d e)) (v s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (d0 : Fin n × Fin k → ℝ≥0 × ℝ → Bool) (hd0 : ∀ e, Measurable (d0 e))
    (hc : ∀ e r w, r ∈ Set.Ico 0 s → d e (r, w) = d0 e w) :
    ∑ e, (F e.1).prod unif01 {w | d0 e w = true ∧ v < (w.1 : ℝ)} *
        ∫⁻ r in Set.Ico 0 s, ∏ j, (1 - ENNReal.ofReal r * (F j.1).prod unif01 {w | d0 j w = true}) ≤
      inputLaw n k F {x | v < (reward (localRule d) x : ℝ)} := by
  classical
  haveI : ∀ e : Fin n × Fin k, IsProbabilityMeasure (coordLaw (F e.1)) := fun e => by
    haveI := hF e.1; infer_instance
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  set a : Fin n × Fin k → Set (ℝ≥0 × ℝ) := fun e => {w | d0 e w = true ∧ v < (w.1 : ℝ)} with ha
  have ham : ∀ e, MeasurableSet (a e) := fun e =>
    ((hd0 e) (measurableSet_singleton true)).inter
      (measurableSet_lt measurable_const measurable_fst.coe_nnreal_real)
  set A : Fin n × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e => Set.Ico 0 s ×ˢ a e with hAdef
  have hAm : ∀ e, MeasurableSet (A e) := fun e => measurableSet_Ico.prod (ham e)
  have hAd : ∀ e y, y ∈ A e → d e y = true ∧ v < (y.2.1 : ℝ) := by
    intro e y hy
    simp only [hAdef, Set.mem_prod, ha, Set.mem_ofPred_eq] at hy
    refine ⟨?_, hy.2.2⟩
    have := hc e y.1 y.2 hy.1
    rw [show y = (y.1, y.2) from rfl, this]; exact hy.2.1
  refine le_trans ?_ (engine F hF d hd v A hAm hAd)
  apply Finset.sum_le_sum
  intro e _
  set PP : ℝ → ℝ≥0∞ := fun r => ∏ j, (1 - ENNReal.ofReal r * (F j.1).prod unif01 {w | d0 j w = true})
    with hPP
  have hPPm : Measurable PP := by
    apply Finset.measurable_prod; intro j _
    exact measurable_const.sub (ENNReal.measurable_ofReal.mul_const _)
  -- pointwise bound of the slice product
  have hpt : ∀ y ∈ A e, PP y.1 ≤ ∏ j ∈ Finset.univ.erase e,
      coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} := by
    intro y hy
    have hy1 : y.1 ∈ Set.Ico 0 s := hy.1
    have hfac : ∀ j, 1 - ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true} ≤
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} := by
      intro j
      have hmj : MeasurableSet {z : ℝ × ℝ≥0 × ℝ | z.1 ≤ y.1 ∧ d j z = true} :=
        (measurableSet_le measurable_fst measurable_const).inter ((hd j) (measurableSet_singleton true))
      have : {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 ≤ y.1 ∧ d j z = true)} =
          {z | z.1 ≤ y.1 ∧ d j z = true}ᶜ := rfl
      rw [this, prob_compl_eq_one_sub hmj]
      refine tsub_le_tsub_left ?_ 1
      have hsub : {z : ℝ × ℝ≥0 × ℝ | z.1 ≤ y.1 ∧ d j z = true} ⊆
          (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.Icc 0 y.1 ×ˢ {w | d0 j w = true}) := by
        intro z hz
        by_cases hz0 : z.1 < 0
        · left; exact ⟨hz0, trivial⟩
        · right
          push_neg at hz0
          refine ⟨⟨hz0, hz.1⟩, ?_⟩
          have := hc j z.1 z.2 ⟨hz0, lt_of_le_of_lt hz.1 hy1.2⟩
          simp only [Set.mem_ofPred_eq]
          rw [← this]; exact hz.2
      calc coordLaw (F j.1) {z | z.1 ≤ y.1 ∧ d j z = true}
          ≤ coordLaw (F j.1) ((Set.Iio 0 ×ˢ Set.univ) ∪ (Set.Icc 0 y.1 ×ˢ {w | d0 j w = true})) :=
            measure_mono hsub
        _ ≤ coordLaw (F j.1) (Set.Iio 0 ×ˢ Set.univ) +
            coordLaw (F j.1) (Set.Icc 0 y.1 ×ˢ {w | d0 j w = true}) := measure_union_le _ _
        _ = ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true} := by
            unfold coordLaw
            rw [Measure.prod_prod, Measure.prod_prod, unif01_Iio0, zero_mul, zero_add,
              unif01_Icc0 y.1 hy1.1 (le_trans hy1.2.le hs1)]
    calc PP y.1 = ∏ j, (1 - ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true}) := rfl
      _ ≤ ∏ j ∈ Finset.univ.erase e, (1 - ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true}) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
          exact mul_le_of_le_one_left' tsub_le_self
      _ ≤ _ := Finset.prod_le_prod' fun j _ => hfac j
  calc (F e.1).prod unif01 (a e) * ∫⁻ r in Set.Ico 0 s, PP r
      = ∫⁻ y in A e, PP y.1 ∂(coordLaw (F e.1)) := by
        rw [← lintegral_indicator (hAm e)]
        have : ∀ y : ℝ × ℝ≥0 × ℝ, (A e).indicator (fun y => PP y.1) y =
            (Set.Ico 0 s).indicator PP y.1 * (a e).indicator 1 y.2 := by
          intro y
          by_cases h1 : y.1 ∈ Set.Ico 0 s <;> by_cases h2 : y.2 ∈ a e <;>
            simp [hAdef, Set.indicator, h1, h2]
        simp_rw [this]
        unfold coordLaw
        rw [lintegral_prod_mul (f := (Set.Ico 0 s).indicator PP) (g := (a e).indicator 1)
          ((hPPm.indicator measurableSet_Ico).aemeasurable)
          ((measurable_one.indicator (ham e)).aemeasurable)]
        rw [lintegral_indicator measurableSet_Ico, lintegral_indicator_one (ham e), mul_comm]
        congr 1
        unfold unif01
        rw [Measure.restrict_restrict measurableSet_Ico,
          Set.inter_eq_left.mpr (show Set.Ico (0:ℝ) s ⊆ Set.Icc 0 1 from
            fun r hr => ⟨hr.1, le_trans hr.2.le hs1⟩)]
    _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hAm e)] with y hy
        exact hpt y hy

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace CCProphetSec

/-- per-coordinate lexicographic cdf: `P((V, U) ≤lex (x, u))` -/
noncomputable def Gl (G : Measure ℝ≥0) (x : ℝ≥0) (u : ℝ) : ℝ≥0∞ :=
  (G.prod unif01) {w | toLex w ≤ toLex (x, u)}

lemma measurableSet_lexle (x : ℝ≥0) (u : ℝ) :
    MeasurableSet {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} := by
  have : {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} = (Set.Iio x ×ˢ Set.univ) ∪ ({x} ×ˢ Set.Iic u) := by
    ext w; simp [Prod.Lex.toLex_le_toLex]
  rw [this]
  exact (measurableSet_Iio.prod MeasurableSet.univ).union
    ((measurableSet_singleton x).prod measurableSet_Iic)

lemma Gl_eq (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : Gl G x u = G (Set.Iio x) + G {x} * ENNReal.ofReal u := by
  unfold Gl
  have : {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} = (Set.Iio x ×ˢ Set.univ) ∪ ({x} ×ˢ Set.Iic u) := by
    ext w; simp [Prod.Lex.toLex_le_toLex]
  rw [this, measure_union _ ((measurableSet_singleton x).prod measurableSet_Iic)]
  · rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, unif01_Iic u hu0 hu1]
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_singleton_iff] at h1 h2
    rw [h2.1] at h1; exact lt_irrefl _ h1.1

lemma Gl_one (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) :
    Gl G x 1 = G (Set.Iic x) := by
  have hd : Disjoint (Set.Iio x) ({x} : Set ℝ≥0) := Set.disjoint_singleton_right.mpr (by simp)
  rw [Gl_eq G x 1 zero_le_one le_rfl, ENNReal.ofReal_one, mul_one, ← Set.Iio_union_right,
    measure_union hd (measurableSet_singleton x)]

lemma Gl_zero (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) :
    Gl G x 0 = G (Set.Iio x) := by
  rw [Gl_eq G x 0 le_rfl zero_le_one]; simp

lemma Gl_mono (G : Measure ℝ≥0) {x x' : ℝ≥0} {u u' : ℝ} (h : toLex (x, u) ≤ toLex (x', u')) :
    Gl G x u ≤ Gl G x' u' :=
  measure_mono fun _ hw => le_trans hw h

lemma Gl_le_one (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) (u : ℝ) : Gl G x u ≤ 1 := by
  unfold Gl; exact prob_le_one

lemma lexCdf_eq {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (u : ℝ) : lexCdf F x u = ∏ i, (Gl (F i) x u).toReal := by
  unfold lexCdf
  have : {w : Fin n → ℝ≥0 × ℝ | ∀ i, toLex (w i) ≤ toLex (x, u)} =
      Set.univ.pi fun _ => {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} := by
    ext w; simp
  rw [this, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

lemma lexCdf_mono {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    {x x' : ℝ≥0} {u u' : ℝ} (h : toLex (x, u) ≤ toLex (x', u')) :
    lexCdf F x u ≤ lexCdf F x' u' := by
  rw [lexCdf_eq F hF, lexCdf_eq F hF]
  apply Finset.prod_le_prod (fun i _ => ENNReal.toReal_nonneg)
  intro i _
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (by
    haveI := hF i; exact Gl_le_one _ _ _)) (Gl_mono _ h)

lemma lexCdf_nonneg {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (u : ℝ) : 0 ≤ lexCdf F x u := by
  rw [lexCdf_eq F hF]; exact Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg

/-- the polynomial in `u` that equals `lexCdf F x u` on `[0, 1]` -/
lemma lexCdf_poly {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    lexCdf F x u = ∏ i, ((F i (Set.Iio x)).toReal + (F i {x}).toReal * u) := by
  rw [lexCdf_eq F hF]
  apply Finset.prod_congr rfl
  intro i _
  haveI := hF i
  rw [Gl_eq _ x u hu0 hu1, ENNReal.toReal_add (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hu0]

lemma lexCdf_one {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) : lexCdf F x 1 = ∏ i, (F i (Set.Iic x)).toReal := by
  rw [lexCdf_eq F hF]
  apply Finset.prod_congr rfl
  intro i _; haveI := hF i; rw [Gl_one]

lemma lexCdf_zero {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) : lexCdf F x 0 = ∏ i, (F i (Set.Iio x)).toReal := by
  rw [lexCdf_eq F hF]
  apply Finset.prod_congr rfl
  intro i _; haveI := hF i; rw [Gl_zero]

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace CCProphetSec

lemma tendsto_prod_toReal {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (s : ℕ → Set ℝ≥0) (S : Set ℝ≥0)
    (h : ∀ i, Tendsto (fun m => F i (s m)) atTop (𝓝 (F i S))) :
    Tendsto (fun m => ∏ i, (F i (s m)).toReal) atTop (𝓝 (∏ i, (F i S).toReal)) := by
  apply tendsto_finset_prod
  intro i _
  haveI := hF i
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h i)

lemma exists_cdf_gt {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha : a < 1) : ∃ x : ℝ≥0, a < lexCdf F x 1 := by
  have hU : (⋃ m : ℕ, Set.Iic (m : ℝ≥0)) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge y
  have ht := tendsto_prod_toReal F hF (fun m : ℕ => Set.Iic (m : ℝ≥0)) Set.univ (fun i => by
    rw [← hU]
    exact tendsto_measure_iUnion_atTop (fun m m' h => Set.Iic_subset_Iic.mpr (by exact_mod_cast h)))
  have h1 : ∏ i, (F i Set.univ).toReal = 1 := by
    apply Finset.prod_eq_one; intro i _; haveI := hF i; simp
  rw [h1] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (lt_mem_nhds ha)).exists
  exact ⟨m, by rw [lexCdf_one F hF]; exact hm⟩

lemma blindTau_set_nonempty {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha : a < 1) : ({x : ℝ≥0 | a < lexCdf F x 1}).Nonempty :=
  exists_cdf_gt F hF a ha

lemma cdf_ge_at_tau {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha : a < 1) : a ≤ lexCdf F (blindTau F a) 1 := by
  set τ := blindTau F a with hτ
  have hne := blindTau_set_nonempty F hF a ha
  set s : ℕ → Set ℝ≥0 := fun m => Set.Iic (τ + 1 / ((m : ℝ≥0) + 1)) with hs
  have hI : (⋂ m, s m) = Set.Iic τ := by
    ext y; simp only [hs, Set.mem_iInter, Set.mem_Iic]
    constructor
    · intro h
      by_contra hy; push_neg at hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hy)
      have := h m
      have h2 : τ + 1 / ((m : ℝ≥0) + 1) < y := by
        calc τ + 1 / ((m : ℝ≥0) + 1) < τ + (y - τ) := by gcongr
          _ = y := add_tsub_cancel_of_le hy.le
      exact absurd this (not_le.mpr h2)
    · intro h m; exact le_trans h le_self_add
  have ht := tendsto_prod_toReal F hF s (Set.Iic τ) (fun i => by
    haveI := hF i
    rw [← hI]
    refine tendsto_measure_iInter_atTop (fun m => measurableSet_Iic.nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro m m' hmm'
    apply Set.Iic_subset_Iic.mpr
    gcongr)
  rw [lexCdf_one F hF]
  apply ge_of_tendsto' ht
  intro m
  rw [← lexCdf_one F hF]
  have hlt : τ < τ + 1 / ((m : ℝ≥0) + 1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨y, hy, hylt⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).mp hlt
  exact le_of_lt (lt_of_lt_of_le hy (lexCdf_mono F hF (Prod.Lex.toLex_le_toLex.mpr
    (Or.inl hylt))))

lemma cdf_le_of_lt_blindTau {n : ℕ} (F : Fin n → Measure ℝ≥0) (a : ℝ) (x : ℝ≥0)
    (h : x < blindTau F a) : lexCdf F x 1 ≤ a := by
  by_contra h'; push_neg at h'
  have : blindTau F a ≤ x := csInf_le (OrderBot.bddBelow {x : ℝ≥0 | a < lexCdf F x 1}) h'
  exact absurd this (not_le.mpr h)

lemma cdf0_le_at_tau {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (a : ℝ) (ha0 : 0 ≤ a) : lexCdf F (blindTau F a) 0 ≤ a := by
  set τ := blindTau F a with hτ
  rw [lexCdf_zero F hF]
  rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ τ) with h0 | h0
  · rw [← h0]
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)]
    exact ha0
  set s : ℕ → Set ℝ≥0 := fun m => Set.Iic (τ - 1 / ((m : ℝ≥0) + 1)) with hs
  have hU : (⋃ m, s m) = Set.Iio τ := by
    ext y; simp only [hs, Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨m, hm⟩
      exact lt_of_le_of_lt hm (tsub_lt_self h0 (by positivity))
    · intro hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hy)
      refine ⟨m, ?_⟩
      apply le_tsub_of_add_le_right
      calc y + 1 / ((m : ℝ≥0) + 1) ≤ y + (τ - y) := by gcongr
        _ = τ := add_tsub_cancel_of_le hy.le
  have ht := tendsto_prod_toReal F hF s (Set.Iio τ) (fun i => by
    rw [← hU]
    refine tendsto_measure_iUnion_atTop ?_
    intro m m' hmm'
    apply Set.Iic_subset_Iic.mpr
    apply tsub_le_tsub_left
    gcongr)
  apply le_of_tendsto' ht
  intro m
  rw [← lexCdf_one F hF]
  apply cdf_le_of_lt_blindTau
  exact tsub_lt_self h0 (by positivity)

end CCProphetSec

namespace CCProphetSec

/-- the polynomial extension of `u ↦ lexCdf F x u` -/
noncomputable def lexPoly {n : ℕ} (F : Fin n → Measure ℝ≥0) (x : ℝ≥0) (u : ℝ) : ℝ :=
  ∏ i, ((F i (Set.Iio x)).toReal + (F i {x}).toReal * u)

lemma continuous_lexPoly {n : ℕ} (F : Fin n → Measure ℝ≥0) (x : ℝ≥0) :
    Continuous (lexPoly F x) := by
  unfold lexPoly
  exact continuous_finset_prod _ fun i _ => continuous_const.add (continuous_const.mul continuous_id)

lemma tieSet_closed {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (a : ℝ) : IsClosed {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F x u ≤ a} := by
  have : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F x u ≤ a} =
      Set.Icc 0 1 ∩ {u | lexPoly F x u ≤ a} := by
    ext u; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [lexPoly, ← lexCdf_poly F hF x u h1.1 h1.2]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [lexCdf_poly F hF x u h1.1 h1.2]; exact h2⟩
  rw [this]
  exact isClosed_Icc.inter (isClosed_le (continuous_lexPoly F x) continuous_const)

/-- the blind threshold is exact: `P(OPT ≤lex θ(a)) = a` -/
theorem blind_prop {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    blindTie F a ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a) (blindTie F a) = a := by
  set τ := blindTau F a with hτ
  set T := {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F τ u ≤ a} with hT
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, cdf0_le_at_tau F hF hn a ha0⟩
  have hbdd : BddAbove T := ⟨1, fun u hu => hu.1.2⟩
  have hmem : sSup T ∈ T := (tieSet_closed F hF τ a).csSup_mem ⟨0, h0T⟩ hbdd
  have htie : blindTie F a = sSup T := rfl
  rw [htie]
  refine ⟨hmem.1, le_antisymm hmem.2 ?_⟩
  rcases eq_or_lt_of_le hmem.1.2 with h1 | h1
  · rw [h1]; exact cdf_ge_at_tau F hF a ha1
  · -- for u ∈ (sSup T, 1], lexCdf > a; pass to the limit
    have hev : ∀ᶠ u in 𝓝[>] (sSup T), a < lexPoly F τ u := by
      filter_upwards [Ioo_mem_nhdsGT h1] with u hu
      have hu0 : 0 ≤ u := le_trans hmem.1.1 hu.1.le
      have hnot : u ∉ T := notMem_of_csSup_lt hu.1 hbdd
      simp only [hT, Set.mem_setOf_eq, not_and, not_le] at hnot
      have := hnot ⟨hu0, hu.2.le⟩
      rwa [lexCdf_poly F hF τ u hu0 hu.2.le] at this
    have hlim : Tendsto (lexPoly F τ) (𝓝[>] (sSup T)) (𝓝 (lexPoly F τ (sSup T))) :=
      ((continuous_lexPoly F τ).tendsto _).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim (hev.mono fun u hu => hu.le)
    rwa [lexPoly, ← lexCdf_poly F hF τ _ hmem.1.1 hmem.1.2] at this

lemma lt_blindTau {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha1 : a < 1) (x : ℝ≥0) (h : lexCdf F x 1 < a) : x < blindTau F a := by
  by_contra h'; push_neg at h'
  have h1 := cdf_ge_at_tau F hF a ha1
  have h2 := lexCdf_mono F hF (x := blindTau F a) (x' := x) (u := 1) (u' := 1)
    (Prod.Lex.toLex_le_toLex'.mpr ⟨h', fun _ => le_rfl⟩)
  linarith

lemma blindTau_mono {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    {a a' : ℝ} (ha' : a' < 1) (h : a ≤ a') : blindTau F a ≤ blindTau F a' := by
  apply csInf_le_csInf (OrderBot.bddBelow _) (blindTau_set_nonempty F hF a' ha')
  intro x hx; exact lt_of_le_of_lt h hx

lemma blind_lex_mono {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) {a a' : ℝ} (ha0 : 0 ≤ a) (ha' : a' < 1) (h : a ≤ a') :
    toLex (blindTau F a, blindTie F a) ≤ toLex (blindTau F a', blindTie F a') := by
  rcases lt_or_eq_of_le (blindTau_mono F hF ha' h) with hlt | heq
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
  · refine Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨heq, ?_⟩)
    have hT' : BddAbove {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a') u ≤ a'} :=
      ⟨1, fun u hu => hu.1.2⟩
    have h0 : (0:ℝ) ∈ {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a) u ≤ a} :=
      ⟨⟨le_rfl, zero_le_one⟩, cdf0_le_at_tau F hF hn a ha0⟩
    unfold blindTie
    rw [← heq]
    apply csSup_le_csSup (by rw [← heq] at hT'; exact hT') ⟨0, h0⟩
    intro u hu
    exact ⟨hu.1, le_trans hu.2 h⟩

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

lemma integral_exp_neg_mul (c s : ℝ) (hc : c ≠ 0) :
    ∫ x in (0:ℝ)..s, Real.exp (-c * x) = (1 - Real.exp (-c * s)) / c := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := s) Real.exp (c := -c) (neg_ne_zero.mpr hc)
  rw [h, integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

lemma lintegral_exp_ge (k : ℕ) (hk : 2 ≤ k) :
    ENNReal.ofReal (1 / k) ≤ ∫⁻ r in Set.Ico 0 (2 / (k:ℝ)), ENNReal.ofReal (Real.exp (-(k * Real.log 2) * r)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : (k:ℝ) * Real.log 2 ≠ 0 := by positivity
  have hs : (0:ℝ) ≤ 2 / k := by positivity
  rw [setLIntegral_congr (Ico_ae_eq_Ioc), ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hs, integral_exp_neg_mul _ _ hc]
    apply ENNReal.ofReal_le_ofReal
    have e1 : -(k * Real.log 2) * (2 / k) = -(2 * Real.log 2) := by field_simp
    rw [e1, show -(2 * Real.log 2) = Real.log (1/4) by
      rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring]
    rw [Real.exp_log (by norm_num)]
    have := Real.log_two_lt_d9
    rw [div_le_div_iff₀ hk0 (by positivity)]
    nlinarith
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun r => (Real.exp_pos _).le

/-- union bound for the prophet -/
lemma opt_tail_le {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i)) (v : ℝ) (hv : 0 ≤ v) :
    (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤ ∑ i, F i {x | v < (x : ℝ)} := by
  have hsub : {w : Fin n → ℝ≥0 | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ⊆
      ⋃ i, (fun w => w i) ⁻¹' {x | v < (x : ℝ)} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq]
    by_contra h; push_neg at h
    have : ((Finset.univ.sup w : ℝ≥0) : ℝ) ≤ v := by
      have : Finset.univ.sup w ≤ ⟨v, hv⟩ := Finset.sup_le fun i _ => by
        have := h i; exact_mod_cast this
      exact_mod_cast this
    linarith
  calc (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
      ≤ (Measure.pi F) (⋃ i, (fun w => w i) ⁻¹' {x | v < (x : ℝ)}) := measure_mono hsub
    _ ≤ ∑ i, (Measure.pi F) ((fun w => w i) ⁻¹' {x | v < (x : ℝ)}) := measure_iUnion_fintype_le _ _
    _ = ∑ i, F i {x | v < (x : ℝ)} := by
        apply Finset.sum_congr rfl; intro i _
        exact (measurePreserving_eval F i).measure_preimage
          (measurableSet_lt measurable_const measurable_coe_nnreal_real).nullMeasurableSet

end CCProphetSec

namespace CCProphetSec

lemma prod_ge_exp {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg0 : ∀ e, 0 ≤ g e) (hg1 : ∀ e, g e ≤ 1)
    (P : ℝ) (hP0 : 0 < P) (hP : P ≤ ∏ e, g e) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp (Real.log P * r) ≤ ∏ e, (1 - r * (1 - g e)) := by
  rw [← Real.rpow_def_of_pos hP0]
  calc P ^ r ≤ (∏ e, g e) ^ r := Real.rpow_le_rpow hP0.le hP hr0
    _ = ∏ e, g e ^ r := (Real.finsetProd_rpow _ _ (fun e _ => hg0 e) r).symm
    _ ≤ ∏ e, (1 - r * (1 - g e)) := by
        apply Finset.prod_le_prod (fun e _ => Real.rpow_nonneg (hg0 e) _)
        intro e _
        have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - r) (w₂ := r) (p₁ := 1) (p₂ := g e)
          (by linarith) hr0 zero_le_one (hg0 e) (by ring)
        rw [Real.one_rpow, one_mul] at this
        linarith

lemma ennreal_factor (r g : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    1 - ENNReal.ofReal r * (1 - ENNReal.ofReal g) = ENNReal.ofReal (1 - r * (1 - g)) := by
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal g = ENNReal.ofReal (1 - g) := by
    rw [ENNReal.ofReal_sub _ hg0, ENNReal.ofReal_one]
  rw [h1, ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (mul_nonneg hr0 (by linarith))]

/-- Case A: below-threshold values are all accepted on the constant-threshold window `[0, 2/k)`. -/
theorem caseA {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hk : 2 ≤ k) (d : ℝ × ℝ≥0 × ℝ → Bool) (hd : Measurable d) (τ0 : ℝ≥0) (u0 : ℝ)
    (hconst : ∀ r ∈ Set.Ico 0 (2 / (k:ℝ)), ∀ w, d (r, w) = d (0, w))
    (hG : ∀ i, (F i).prod unif01 {w | d (0, w) = false} = Gl (F i) τ0 u0)
    (hhalf : 1 / 2 ≤ lexCdf F τ0 u0) (v : ℝ) (hv0 : 0 ≤ v)
    (hacc : ∀ i, (F i).prod unif01 {w | d (0, w) = true ∧ v < (w.1 : ℝ)} = F i {x | v < (x : ℝ)}) :
    (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤
      inputLaw n k F {x | v < (reward (localRule fun _ => d) x : ℝ)} := by
  classical
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs0 : (0:ℝ) ≤ 2 / k := by positivity
  have hs1 : 2 / (k:ℝ) ≤ 1 := by
    rw [div_le_one hk0]; exact_mod_cast hk
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  have hdm0 : Measurable fun w : ℝ≥0 × ℝ => d (0, w) := hd.comp (measurable_const.prodMk measurable_id)
  have E := engine_const (k := k) F hF (fun _ => d) (fun _ => hd) v (2 / k) hs0 hs1 (fun _ w => d (0, w))
    (fun _ => hdm0) (fun _ r w hr => hconst r hr w)
  refine le_trans ?_ E
  simp only [hacc]
  -- acceptance probabilities
  have hT : ∀ i, (F i).prod unif01 {w | d (0, w) = true} = 1 - Gl (F i) τ0 u0 := by
    intro i
    have hm : MeasurableSet {w : ℝ≥0 × ℝ | d (0, w) = false} := hdm0 (measurableSet_singleton false)
    rw [← hG i, ← prob_compl_eq_one_sub hm]
    congr 1; ext w; simp
  simp only [hT]
  set g : Fin n → ℝ := fun i => (Gl (F i) τ0 u0).toReal with hgdef
  have hg0 : ∀ i, 0 ≤ g i := fun i => ENNReal.toReal_nonneg
  have hg1 : ∀ i, g i ≤ 1 := fun i => by
    haveI := hF i
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact Gl_le_one _ _ _)
  have hGl : ∀ i, Gl (F i) τ0 u0 = ENNReal.ofReal (g i) := fun i => by
    haveI := hF i
    rw [hgdef, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))]
  have hprod : (1/2 : ℝ) ^ k ≤ ∏ e : Fin n × Fin k, g e.1 := by
    rw [Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_pow]
    apply pow_le_pow_left₀ (by norm_num)
    rw [← lexCdf_eq F hF]; exact hhalf
  have hint : ENNReal.ofReal (1 / k) ≤ ∫⁻ r in Set.Ico 0 (2 / (k:ℝ)),
      ∏ j : Fin n × Fin k, (1 - ENNReal.ofReal r * (1 - Gl (F j.1) τ0 u0)) := by
    refine le_trans (lintegral_exp_ge k hk) ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := le_trans hr.2.le hs1
    simp only [hGl]
    rw [Finset.prod_congr rfl (fun j _ => ennreal_factor r (g j.1) hr0 hr1 (hg0 _) (hg1 _)),
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ => by
        have := hg0 j.1; have := hg1 j.1; nlinarith)]
    apply ENNReal.ofReal_le_ofReal
    have := prod_ge_exp (fun e : Fin n × Fin k => g e.1) (fun e => hg0 _) (fun e => hg1 _)
      ((1/2:ℝ)^k) (by positivity) hprod r hr0 hr1
    convert this using 2
    rw [Real.log_pow, show Real.log (1/2) = - Real.log 2 by
      rw [one_div, Real.log_inv]]
    ring
  calc (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
      ≤ ∑ i, F i {x | v < (x : ℝ)} := opt_tail_le F hF v hv0
    _ = ∑ e : Fin n × Fin k, F e.1 {x | v < (x : ℝ)} * ENNReal.ofReal (1 / k) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_comm, mul_assoc]
        have : ENNReal.ofReal (1 / k) * (k : ℝ≥0∞) = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div,
            inv_mul_cancel₀ hk0.ne', ENNReal.ofReal_one]
        rw [this, mul_one]
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro e _
        gcongr

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

/-- the per-coordinate decision of `timeRule τ u` -/
noncomputable def tdec (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) : Bool := by
  classical
  exact decide (τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2))

lemma timeRule_eq_local {n k : ℕ} (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) :
    timeRule (n := n) (k := k) τ u = localRule fun _ => tdec τ u := rfl

lemma tdec_true (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) :
    tdec τ u y = true ↔ (τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)) := by
  unfold tdec; simp

lemma tdec_false (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) :
    tdec τ u y = false ↔ toLex y.2 ≤ toLex (τ y.1, u y.1) := by
  rw [Prod.Lex.toLex_le_toLex]
  unfold tdec
  simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 h⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨h.le, fun h' => absurd h' (ne_of_lt h)⟩
    · exact ⟨h1.le, fun _ => h2⟩

lemma measurable_tdec (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (hτ : Measurable τ) (hu : Measurable u) :
    Measurable (tdec τ u) := by
  apply measurable_to_countable'
  intro b
  have h1 : MeasurableSet {y : ℝ × ℝ≥0 × ℝ | τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)} := by
    refine (measurableSet_lt (hτ.comp measurable_fst) measurable_snd.fst).union
      ((measurableSet_eq_fun measurable_snd.fst (hτ.comp measurable_fst)).inter
        (measurableSet_lt (hu.comp measurable_fst) measurable_snd.snd))
  cases b
  · have : tdec τ u ⁻¹' {false} = {y | τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)}ᶜ := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_setOf_eq]; rw [← tdec_true]; simp
    rw [this]; exact h1.compl
  · have : tdec τ u ⁻¹' {true} = {y | τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]; rw [tdec_true]
    rw [this]; exact h1

lemma tdec_G (G : Measure ℝ≥0) (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (r : ℝ) :
    (G.prod unif01) {w | tdec τ u (r, w) = false} = Gl G (τ r) (u r) := by
  unfold Gl; congr 1; ext w; simp only [Set.mem_setOf_eq]; rw [tdec_false]

lemma tdec_acc (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (r v : ℝ)
    (hv : (τ r : ℝ) ≤ v) :
    (G.prod unif01) {w | tdec τ u (r, w) = true ∧ v < (w.1 : ℝ)} = G {x | v < (x : ℝ)} := by
  have : {w : ℝ≥0 × ℝ | tdec τ u (r, w) = true ∧ v < (w.1 : ℝ)} = {x : ℝ≥0 | v < (x : ℝ)} ×ˢ Set.univ := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨(tdec_true _ _ _).mpr (Or.inl ?_), h⟩
      have : (τ r : ℝ) < w.1 := lt_of_le_of_lt hv h
      exact_mod_cast this
  rw [this, Measure.prod_prod, measure_univ, mul_one]

lemma expectedOpt_zero (F : Fin 0 → Measure ℝ≥0) : expectedOpt F = 0 := by
  unfold expectedOpt; simp

lemma unif01_Ici1 : unif01 (Set.Ici 1) = 0 := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici (1:ℝ) ∩ Set.Icc 0 1 = {1} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, _, h3⟩; linarith
    · rintro rfl; norm_num
  rw [this]; simp

/-- Upper bound of Theorem 3.1: the blind single-threshold rule with `α ≡ 1/2` reaches
`(1 - ε)·E[OPT]` on `k ≥ 2` copies once `2^{-k} ≤ ε`. -/
theorem blind_half_value {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hk : 2 ≤ k) (ε : ℝ) (hε : (1/2 : ℝ) ^ k ≤ ε) :
    ENNReal.ofReal (1 - ε) * expectedOpt F ≤ value n k F (blindRule F fun _ => (1/2 : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [expectedOpt_zero, mul_zero]; exact zero_le
  set τ0 := blindTau F (1/2 : ℝ) with hτ0
  set u0 := blindTie F (1/2 : ℝ) with hu0
  obtain ⟨hu01, hcdf⟩ := blind_prop F hF hn (1/2) (by norm_num) (by norm_num)
  have hD : blindRule (n := n) (k := k) F (fun _ => (1/2 : ℝ)) =
      localRule fun _ => tdec (fun _ => τ0) (fun _ => u0) := rfl
  have hdm : Measurable (tdec (fun _ => τ0) (fun _ => u0)) :=
    measurable_tdec _ _ measurable_const measurable_const
  rw [hD]
  apply value_ge_of_tail F _ (fun e => hdm.comp (measurable_pi_apply e))
  intro v hv
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  have hP1 : (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤ 1 := prob_le_one
  rcases le_or_gt (τ0 : ℝ) v with hvτ | hvτ
  · -- Case A
    have := caseA F hF hk (tdec (fun _ => τ0) (fun _ => u0)) hdm τ0 u0
      (fun r _ w => rfl) (fun i => tdec_G _ _ _ 0) (by rw [hcdf]) v hv.le
      (fun i => by haveI := hF i; exact tdec_acc _ _ _ 0 v hvτ)
    refine le_trans ?_ this
    calc ENNReal.ofReal (1 - ε) * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
        ≤ 1 * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} := by
          gcongr; rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
          have : (0:ℝ) ≤ (1/2)^k := by positivity
          linarith
      _ = _ := one_mul _
  · -- Case B: box bound on [0,1)
    have hbox := box_bound (k := k) F hF (fun _ => tdec (fun _ => τ0) (fun _ => u0)) (fun _ => hdm) v 1
      (fun e y _ hy => by
        rw [tdec_true] at hy
        rcases hy with h | ⟨h, _⟩
        · have : (τ0 : ℝ) < y.2.1 := by exact_mod_cast h
          linarith
        · have : (y.2.1 : ℝ) = τ0 := by exact_mod_cast h
          linarith)
    refine le_trans ?_ hbox
    have hfac : ∀ e : Fin n × Fin k, coordLaw (F e.1)
        {z | ¬ (z.1 < 1 ∧ tdec (fun _ => τ0) (fun _ => u0) z = true)} ≤ Gl (F e.1) τ0 u0 := by
      intro e
      have hsub : {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 < 1 ∧ tdec (fun _ => τ0) (fun _ => u0) z = true)} ⊆
          (Set.Ici 1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ {w | tdec (fun _ => τ0) (fun _ => u0) (0, w) = false}) := by
        intro z hz
        simp only [Set.mem_setOf_eq, not_and] at hz
        by_cases h1 : z.1 < 1
        · right
          refine ⟨trivial, ?_⟩
          have := hz h1
          simp only [Set.mem_setOf_eq, Bool.not_eq_true] at this ⊢
          exact this
        · left; exact ⟨not_lt.mp h1, trivial⟩
      calc _ ≤ coordLaw (F e.1) ((Set.Ici 1 ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {w | tdec (fun _ => τ0) (fun _ => u0) (0, w) = false})) := measure_mono hsub
        _ ≤ coordLaw (F e.1) (Set.Ici 1 ×ˢ Set.univ) + coordLaw (F e.1)
            (Set.univ ×ˢ {w | tdec (fun _ => τ0) (fun _ => u0) (0, w) = false}) := measure_union_le _ _
        _ = Gl (F e.1) τ0 u0 := by
          unfold coordLaw
          rw [Measure.prod_prod, Measure.prod_prod, unif01_Ici1, zero_mul, zero_add, measure_univ,
            one_mul, tdec_G]
    have hprodG : ∏ e : Fin n × Fin k, Gl (F e.1) τ0 u0 = ENNReal.ofReal ((1/2 : ℝ) ^ k) := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow, ENNReal.ofReal_pow (by norm_num), ← hcdf, lexCdf_eq F hF,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      congr 1
      apply Finset.prod_congr rfl; intro i _
      haveI := hF i
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))]
    calc ENNReal.ofReal (1 - ε) * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
        ≤ ENNReal.ofReal (1 - ε) * 1 := by gcongr
      _ = 1 - ENNReal.ofReal ε := by
          rw [mul_one, ← ENNReal.ofReal_one]
          rcases le_or_gt 0 ε with h0 | h0
          · rw [ENNReal.ofReal_sub _ h0]
          · exfalso; have : (0:ℝ) < (1/2)^k := by positivity
            linarith
      _ ≤ 1 - ∏ e : Fin n × Fin k, Gl (F e.1) τ0 u0 := by
          rw [hprodG]; gcongr
      _ ≤ 1 - ∏ e : Fin n × Fin k, coordLaw (F e.1)
            {z | ¬ (z.1 < 1 ∧ tdec (fun _ => τ0) (fun _ => u0) z = true)} := by
          gcongr with e; exact hfac e

end CCProphetSec



open MeasureTheory Real intervalIntegral

namespace CCProphetSec

/-- Chebyshev's integral inequality for two non-increasing functions on `[0, s]`. -/
lemma anti_ii {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc 0 s)) :
    IntervalIntegrable f volume 0 s :=
  AntitoneOn.intervalIntegrable (by rwa [Set.uIcc_of_le hs])

lemma antitoneOn_mul (s : ℝ) (f h : ℝ → ℝ) (hf : AntitoneOn f (Set.Icc 0 s))
    (hh : AntitoneOn h (Set.Icc 0 s)) (hf0 : ∀ r ∈ Set.Icc 0 s, 0 ≤ f r)
    (hh0 : ∀ r ∈ Set.Icc 0 s, 0 ≤ h r) : AntitoneOn (fun r => f r * h r) (Set.Icc 0 s) := by
  intro x hx y hy hxy
  exact mul_le_mul (hf hx hy hxy) (hh hx hy hxy) (hh0 y hy) (hf0 x hx)

lemma cheb_two (s : ℝ) (hs : 0 < s) (f h : ℝ → ℝ) (hf : AntitoneOn f (Set.Icc 0 s))
    (hh : AntitoneOn h (Set.Icc 0 s)) (hf0 : ∀ r ∈ Set.Icc 0 s, 0 ≤ f r)
    (hh0 : ∀ r ∈ Set.Icc 0 s, 0 ≤ h r) :
    (∫ r in (0:ℝ)..s, f r) * (∫ r in (0:ℝ)..s, h r) ≤ s * ∫ r in (0:ℝ)..s, f r * h r := by
  have hfi : IntervalIntegrable f volume 0 s := anti_ii hs.le hf
  have hhi : IntervalIntegrable h volume 0 s := anti_ii hs.le hh
  set c := (∫ r in (0:ℝ)..s, h r) / s with hc
  set S := {r : ℝ | r ∈ Set.Icc 0 s ∧ c ≤ h r} ∪ {0} with hS
  have hSb : BddAbove S := ⟨s, by
    rintro r (⟨hr, _⟩ | hr)
    · exact hr.2
    · rw [Set.mem_singleton_iff.mp hr]; exact hs.le⟩
  have h0S : (0:ℝ) ∈ S := Or.inr rfl
  set r0 := sSup S with hr0
  have hr00 : 0 ≤ r0 := le_csSup hSb h0S
  have hr0s : r0 ≤ s := csSup_le ⟨0, h0S⟩ (by
    rintro r (⟨hr, _⟩ | hr)
    · exact hr.2
    · rw [Set.mem_singleton_iff.mp hr]; exact hs.le)
  have hr0m : r0 ∈ Set.Icc 0 s := ⟨hr00, hr0s⟩
  -- pointwise inequality
  have hpt : ∀ r ∈ Set.Icc 0 s, 0 ≤ (f r - f r0) * (h r - c) := by
    intro r hr
    rcases lt_trichotomy r r0 with hlt | heq | hgt
    · obtain ⟨r', hr'S, hrr'⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
      rcases hr'S with ⟨hr'm, hr'c⟩ | hr'0
      · have h1 : c ≤ h r := le_trans hr'c (hh hr hr'm hrr'.le)
        have h2 : f r0 ≤ f r := hf hr hr0m hlt.le
        exact mul_nonneg (by linarith) (by linarith)
      · rw [Set.mem_singleton_iff.mp hr'0] at hrr'
        exact absurd hr.1 (not_le.mpr hrr')
    · rw [heq]; simp
    · have hnot : r ∉ S := notMem_of_csSup_lt hgt hSb
      have h1 : h r < c := by
        by_contra hcon; push_neg at hcon
        exact hnot (Or.inl ⟨hr, hcon⟩)
      have h2 : f r ≤ f r0 := hf hr0m hr hgt.le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hint : 0 ≤ ∫ r in (0:ℝ)..s, (f r - f r0) * (h r - c) :=
    intervalIntegral.integral_nonneg hs.le hpt
  have hfh : IntervalIntegrable (fun r => f r * h r) volume 0 s :=
    anti_ii hs.le (antitoneOn_mul s f h hf hh hf0 hh0)
  have e : ∫ r in (0:ℝ)..s, (f r - f r0) * (h r - c) =
      (∫ r in (0:ℝ)..s, f r * h r) - c * (∫ r in (0:ℝ)..s, f r) - f r0 * (∫ r in (0:ℝ)..s, h r)
        + f r0 * c * s := by
    have : (fun r => (f r - f r0) * (h r - c)) =
        fun r => (f r * h r - c * f r) - (f r0 * h r - f r0 * c) := by funext r; ring
    rw [this, intervalIntegral.integral_sub (hfh.sub (hfi.const_mul c))
      ((hhi.const_mul _).sub intervalIntegrable_const), intervalIntegral.integral_sub hfh
      (hfi.const_mul c), intervalIntegral.integral_sub (hhi.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hcs : (∫ r in (0:ℝ)..s, h r) = c * s := by rw [hc]; field_simp
  rw [e, hcs] at hint
  have : c * (∫ r in (0:ℝ)..s, f r) ≤ ∫ r in (0:ℝ)..s, f r * h r := by nlinarith
  calc (∫ r in (0:ℝ)..s, f r) * (∫ r in (0:ℝ)..s, h r) = s * (c * ∫ r in (0:ℝ)..s, f r) := by
        rw [hcs]; ring
    _ ≤ s * ∫ r in (0:ℝ)..s, f r * h r := by gcongr

lemma antitoneOn_prod (s : ℝ) : ∀ (m : ℕ) (g : Fin m → ℝ → ℝ),
    (∀ i, AntitoneOn (g i) (Set.Icc 0 s)) → (∀ i, ∀ r ∈ Set.Icc 0 s, 0 ≤ g i r) →
    AntitoneOn (fun r => ∏ i, g i r) (Set.Icc 0 s) ∧ ∀ r ∈ Set.Icc 0 s, 0 ≤ ∏ i, g i r
  | 0, g, _, _ => by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one⟩
  | m + 1, g, hg, hg0 => by
    obtain ⟨ih1, ih2⟩ := antitoneOn_prod s m (fun i => g i.succ) (fun i => hg i.succ) (fun i => hg0 i.succ)
    simp only [Fin.prod_univ_succ]
    exact ⟨antitoneOn_mul s _ _ (hg 0) ih1 (hg0 0) ih2, fun r hr => mul_nonneg (hg0 0 r hr) (ih2 r hr)⟩

lemma integral_le_s {s : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Icc 0 s))
    (hf1 : ∀ r ∈ Set.Icc 0 s, f r ≤ 1) : ∫ r in (0:ℝ)..s, f r ≤ s := by
  have := intervalIntegral.integral_mono_on hs (anti_ii hs hf) intervalIntegrable_const hf1
  simpa using this

lemma integral_nonneg_s {s : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ)
    (hf0 : ∀ r ∈ Set.Icc 0 s, 0 ≤ f r) : 0 ≤ ∫ r in (0:ℝ)..s, f r :=
  intervalIntegral.integral_nonneg hs hf0

/-- Lemma 2.1-type product inequality: for non-increasing `[0,1]`-valued `g_i` on `[0, s]`,
`∏_i (1 - s + ∫_0^s g_i) ≤ 1 - s + ∫_0^s ∏_i g_i`. -/
lemma cheb_prod (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ∀ (m : ℕ) (g : Fin m → ℝ → ℝ),
    (∀ i, AntitoneOn (g i) (Set.Icc 0 s)) → (∀ i, ∀ r ∈ Set.Icc 0 s, 0 ≤ g i r) →
    (∀ i, ∀ r ∈ Set.Icc 0 s, g i r ≤ 1) →
    ∏ i, (1 - s + ∫ r in (0:ℝ)..s, g i r) ≤ 1 - s + ∫ r in (0:ℝ)..s, ∏ i, g i r
  | 0, g, _, _, _ => by simp
  | m + 1, g, hg, hg0, hg1 => by
    have ih := cheb_prod s hs0 hs1 m (fun i => g i.succ) (fun i => hg i.succ) (fun i => hg0 i.succ)
      (fun i => hg1 i.succ)
    obtain ⟨hA, hA0⟩ := antitoneOn_prod s m (fun i => g i.succ) (fun i => hg i.succ)
      (fun i => hg0 i.succ)
    have hA1 : ∀ r ∈ Set.Icc 0 s, ∏ i : Fin m, g i.succ r ≤ 1 := fun r hr =>
      Finset.prod_le_one (fun i _ => hg0 i.succ r hr) (fun i _ => hg1 i.succ r hr)
    simp only [Fin.prod_univ_succ]
    set a := ∫ r in (0:ℝ)..s, g 0 r
    set b := ∫ r in (0:ℝ)..s, ∏ i : Fin m, g i.succ r
    set I := ∫ r in (0:ℝ)..s, g 0 r * ∏ i : Fin m, g i.succ r
    have ha0 : 0 ≤ a := integral_nonneg_s hs0 _ (hg0 0)
    have has : a ≤ s := integral_le_s hs0 _ (hg 0) (hg1 0)
    have hb0 : 0 ≤ b := integral_nonneg_s hs0 _ hA0
    have hbs : b ≤ s := integral_le_s hs0 _ hA hA1
    calc (1 - s + a) * ∏ i : Fin m, (1 - s + ∫ r in (0:ℝ)..s, g i.succ r)
        ≤ (1 - s + a) * (1 - s + b) := by
          apply mul_le_mul_of_nonneg_left ih; linarith
      _ ≤ 1 - s + I := by
          rcases eq_or_lt_of_le hs0 with h0 | h0
          · have : a = 0 := le_antisymm (h0 ▸ has) ha0
            have hb : b = 0 := le_antisymm (h0 ▸ hbs) hb0
            have hI : I = 0 := by simp [I, ← h0]
            rw [this, hb, hI, ← h0]; norm_num
          · have hch := cheb_two s h0 (g 0) (fun r => ∏ i : Fin m, g i.succ r) (hg 0) hA (hg0 0) hA0
            have key : s * ((1 - s + a) * (1 - s + b)) =
                s * (1 - s) + a * b - (1 - s) * (s - a) * (s - b) := by ring
            have hpos : 0 ≤ (1 - s) * (s - a) * (s - b) :=
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
            have : s * ((1 - s + a) * (1 - s + b)) ≤ s * (1 - s + I) := by
              rw [key]; nlinarith
            exact le_of_mul_le_mul_left this h0

end CCProphetSec



open MeasureTheory Real intervalIntegral

namespace CCProphetSec

lemma alpha41_antitone (k : ℕ) (hk : 0 < k) : Antitone (alpha41 k) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  intro a b hab
  unfold alpha41
  have h2k : 0 < 2 / (k:ℝ) := by positivity
  by_cases hb : b ≤ 2 / (k:ℝ)
  · have ha : a ≤ 2 / (k:ℝ) := le_trans hab hb
    rw [if_pos hb, if_pos ha]
  · push_neg at hb
    have hbk : 0 < b * k := by
      have : 0 < b := lt_trans h2k hb
      positivity
    rw [if_neg (not_le.mpr hb)]
    by_cases ha : a ≤ 2 / (k:ℝ)
    · rw [if_pos ha, div_le_div_iff₀ hbk (by norm_num)]
      have : 2 / (k:ℝ) * k = 2 := by field_simp
      nlinarith
    · push_neg at ha
      rw [if_neg (not_le.mpr ha)]
      have hak : 0 < a * k := by
        have : 0 < a := lt_trans h2k ha
        positivity
      apply one_div_le_one_div_of_le hak
      exact mul_le_mul_of_nonneg_right hab hk0.le

lemma alpha41_pos (k : ℕ) (hk : 0 < k) (t : ℝ) : 0 < alpha41 k t := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  unfold alpha41
  split_ifs with h
  · norm_num
  · push_neg at h
    have : 0 < 2 / (k:ℝ) := by positivity
    have : 0 < t := by linarith
    positivity

lemma alpha41_le_half (k : ℕ) (hk : 0 < k) (t : ℝ) : alpha41 k t ≤ 1 / 2 := by
  have := alpha41_antitone k hk (show min t 0 ≤ t from min_le_left _ _)
  have h0 : alpha41 k (min t 0) = 1/2 := by
    unfold alpha41; rw [if_pos]
    have : 0 ≤ 2 / (k:ℝ) := by positivity
    linarith [min_le_right t 0]
  linarith

lemma alpha41_ge (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : t ≤ 1) (hk2 : 2 ≤ k) : 1 / k ≤ alpha41 k t := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have := alpha41_antitone k hk ht
  refine le_trans ?_ this
  unfold alpha41
  split_ifs with h
  · rw [div_le_div_iff₀ hk0 (by norm_num)]
    have : (2:ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  · simp

lemma measurable_alpha41 (k : ℕ) : Measurable (alpha41 k) := by
  unfold alpha41
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.div (measurable_id.mul measurable_const))

/-- `∫_0^s α = (1 + ln(sk/2))/k` for `2/k ≤ s`. -/
lemma integral_alpha41 (k : ℕ) (hk : 0 < k) (s : ℝ) (hs : 2 / (k:ℝ) ≤ s) :
    ∫ r in (0:ℝ)..s, alpha41 k r = (1 + Real.log (s * k / 2)) / k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have h2k : 0 < 2 / (k:ℝ) := by positivity
  have hii : ∀ a b, IntervalIntegrable (alpha41 k) volume a b := fun a b =>
    (alpha41_antitone k hk).intervalIntegrable
  rw [← integral_add_adjacent_intervals (hii 0 (2 / k)) (hii (2 / k) s)]
  have e1 : ∫ r in (0:ℝ)..(2 / k), alpha41 k r = ∫ r in (0:ℝ)..(2 / k), (1/2 : ℝ) := by
    apply integral_congr
    intro r hr
    rw [Set.uIcc_of_le h2k.le] at hr
    unfold alpha41; rw [if_pos hr.2]
  have e2 : ∫ r in (2 / (k:ℝ))..s, alpha41 k r = ∫ r in (2 / (k:ℝ))..s, (k:ℝ)⁻¹ * r⁻¹ := by
    apply integral_congr
    intro r hr
    rw [Set.uIcc_of_le hs] at hr
    unfold alpha41
    split_ifs with h
    · have : r = 2 / k := le_antisymm h hr.1
      rw [this]; field_simp
    · have : 0 < r := lt_of_lt_of_le h2k hr.1
      field_simp
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos h2k (lt_of_lt_of_le h2k hs)]
  simp only [sub_zero, smul_eq_mul]
  have : s / (2 / k) = s * k / 2 := by field_simp
  rw [this]
  field_simp

/-- Case 2 numeric bound: `(1 - s + (1 + ln(sk/2))/k)^k ≤ 1/(sk)` when `2 ≤ sk` and `s ≤ 1`. -/
lemma case2_numeric (k : ℕ) (hk : 0 < k) (s : ℝ) (hs1 : s ≤ 1) (hy : 2 ≤ s * k) :
    0 ≤ 1 - s + (1 + Real.log (s * k / 2)) / k ∧
    (1 - s + (1 + Real.log (s * k / 2)) / k) ^ k ≤ 1 / (s * k) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set y := s * k with hydef
  have hlog : 0 ≤ Real.log (y / 2) := Real.log_nonneg (by linarith)
  have hB0 : 0 ≤ 1 - s + (1 + Real.log (y / 2)) / k := by
    have : 0 ≤ (1 + Real.log (y / 2)) / k := by positivity
    linarith
  refine ⟨hB0, ?_⟩
  set x := (1 - y + Real.log (y / 2)) / k with hx
  have hB : 1 - s + (1 + Real.log (y / 2)) / k = x + 1 := by
    rw [hx, hydef]; field_simp; ring
  rw [hB]
  calc (x + 1) ^ k ≤ (Real.exp x) ^ k := pow_le_pow_left₀ (by rw [← hB]; exact hB0) (add_one_le_exp x) k
    _ = Real.exp (1 - y + Real.log (y / 2)) := by
        rw [← Real.exp_nat_mul, hx]; congr 1; field_simp
    _ = Real.exp (1 - y) * (y / 2) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ 1 / y := by
        have hz : 0 ≤ y - 1 - 0 := by linarith
        have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y - 1 by linarith)
        have hey : Real.exp (1 - y) * Real.exp (y - 1) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos : 0 < Real.exp (1 - y) := Real.exp_pos _
        rw [le_div_iff₀ (by linarith)]
        -- e^{1-y} * y²/2 ≤ 1  ⟸  y² ≤ 2 e^{y-1}
        have hy2 : y ^ 2 ≤ 2 * Real.exp (y - 1) := by nlinarith
        nlinarith

lemma one_add_log_le_sqrt (k : ℝ) (hk : 16 ≤ k) : 1 + Real.log (k / 2) ≤ Real.sqrt k := by
  have hk0 : 0 < k := by linarith
  have hsq : 4 ≤ Real.sqrt k := by
    rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hk
  have hs0 : 0 < Real.sqrt k := by linarith
  have hlk : Real.log k = 2 * Real.log (Real.sqrt k) := by
    rw [Real.log_sqrt hk0.le]; ring
  have h1 : Real.log (Real.sqrt k / 4) ≤ Real.sqrt k / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  rw [Real.log_div hk0.ne' (by norm_num), hlk]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  rw [hl4] at h1
  nlinarith

/-- Case 3 numeric bound. -/
lemma case3_numeric (k : ℕ) (hk : 16 ≤ k) (L : ℝ) (hL : L ≤ (k / 2 : ℝ) * Real.log k) :
    0 ≤ (1 + Real.log ((k:ℝ) / 2)) / k ∧ ((1 + Real.log ((k:ℝ) / 2)) / k) ^ k ≤ Real.exp (-L) := by
  have hkr : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hlog : 0 ≤ Real.log ((k:ℝ) / 2) := Real.log_nonneg (by linarith)
  have hB0 : 0 ≤ (1 + Real.log ((k:ℝ) / 2)) / k := by positivity
  refine ⟨hB0, ?_⟩
  have hs0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hB : (1 + Real.log ((k:ℝ) / 2)) / k ≤ (Real.sqrt k)⁻¹ := by
    rw [div_le_iff₀ hk0]
    have := one_add_log_le_sqrt k hkr
    calc 1 + Real.log ((k:ℝ) / 2) ≤ Real.sqrt k := this
      _ = (Real.sqrt k)⁻¹ * k := by
          field_simp; rw [Real.sq_sqrt hk0.le]
  calc ((1 + Real.log ((k:ℝ) / 2)) / k) ^ k ≤ ((Real.sqrt k)⁻¹) ^ k := pow_le_pow_left₀ hB0 hB k
    _ = Real.exp (-((k / 2 : ℝ) * Real.log k)) := by
        rw [Real.exp_neg, ← Real.rpow_natCast, Real.inv_rpow hs0.le]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk0.le, Real.rpow_def_of_pos hk0]
        ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

/-- clamp into `[0, 1/2]` -/
noncomputable def clampH (a : ℝ) : ℝ := max 0 (min a (1/2))

lemma clampH_mono : Monotone clampH := fun a b h => max_le_max le_rfl (min_le_min h le_rfl)

lemma clampH_mem (a : ℝ) : clampH a ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma clampH_eq (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1/2) : clampH a = a := by
  unfold clampH; rw [min_eq_left h1, max_eq_right h0]

lemma measurable_cdf_Iio (G : Measure ℝ≥0) : Measurable fun x : ℝ≥0 => G (Set.Iio x) :=
  Monotone.measurable fun _ _ h => measure_mono (Set.Iio_subset_Iio h)

lemma measurable_cdf_Iic (G : Measure ℝ≥0) : Measurable fun x : ℝ≥0 => G (Set.Iic x) :=
  Monotone.measurable fun _ _ h => measure_mono (Set.Iic_subset_Iic.mpr h)

lemma measurable_lexCdf_x {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Measurable fun x : ℝ≥0 => lexCdf F x c := by
  have : (fun x : ℝ≥0 => lexCdf F x c) =
      fun x => ∏ i, ((F i (Set.Iio x)).toReal + (F i (Set.Iic x) - F i (Set.Iio x)).toReal * c) := by
    funext x
    rw [lexCdf_poly F hF x c hc0 hc1]
    apply Finset.prod_congr rfl; intro i _
    haveI := hF i
    congr 3
    have hd : Disjoint (Set.Iio x) ({x} : Set ℝ≥0) := Set.disjoint_singleton_right.mpr (by simp)
    rw [← Set.Iio_union_right, measure_union hd (measurableSet_singleton x),
      ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  rw [this]
  apply Finset.measurable_prod; intro i _
  exact ((measurable_cdf_Iio _).ennreal_toReal).add
    ((((measurable_cdf_Iic _).sub (measurable_cdf_Iio _)).ennreal_toReal).mul measurable_const)

lemma tie_ge_iff {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c ≤ blindTie F a ↔ lexCdf F (blindTau F a) c ≤ a := by
  set T := {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a) u ≤ a} with hT
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, cdf0_le_at_tau F hF hn a ha0⟩
  have hbdd : BddAbove T := ⟨1, fun u hu => hu.1.2⟩
  have hmem : sSup T ∈ T := (tieSet_closed F hF _ a).csSup_mem ⟨0, h0T⟩ hbdd
  have htie : blindTie F a = sSup T := rfl
  rw [htie]
  constructor
  · intro h
    refine le_trans (lexCdf_mono F hF (x := blindTau F a) (x' := blindTau F a) (u := c)
      (u' := sSup T) (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, h⟩))) hmem.2
  · intro h
    exact le_csSup hbdd ⟨⟨hc0, hc1⟩, h⟩

/-- measurability of the blind thresholds along a measurable quantile function with values in
`[0, 1/2]` -/
lemma measurable_blind {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (α : ℝ → ℝ) (hα : Measurable α) (hα0 : ∀ t, 0 ≤ α t) (hα1 : ∀ t, α t ≤ 1/2) :
    Measurable (fun t => blindTau F (α t)) ∧ Measurable (fun t => blindTie F (α t)) := by
  set M : ℝ → ℝ≥0 := fun a => blindTau F (clampH a) with hM
  have hMm : Measurable M := Monotone.measurable fun a b h =>
    blindTau_mono F hF (lt_of_le_of_lt (clampH_mem b).2 (by norm_num)) (clampH_mono h)
  set N : ℝ → ℝ := fun a => blindTie F (clampH a) with hN
  have hNm : Measurable N := by
    apply measurable_of_Ici
    intro c
    rcases le_or_gt c 0 with hc | hc
    · have : N ⁻¹' Set.Ici c = Set.univ := by
        ext a
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
        have := (blind_prop F hF hn (clampH a) (clampH_mem a).1
          (lt_of_le_of_lt (clampH_mem a).2 (by norm_num))).1
        linarith [this.1]
      rw [this]; exact MeasurableSet.univ
    rcases le_or_gt c 1 with hc1 | hc1
    · have : N ⁻¹' Set.Ici c = {a | lexCdf F (M a) c ≤ clampH a} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, hN, hM]
        exact tie_ge_iff F hF hn _ (clampH_mem a).1 (lt_of_le_of_lt (clampH_mem a).2 (by norm_num))
          c hc.le hc1
      rw [this]
      exact measurableSet_le ((measurable_lexCdf_x F hF c hc.le hc1).comp hMm)
        (clampH_mono.measurable)
    · have : N ⁻¹' Set.Ici c = ∅ := by
        ext a
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_le]
        have := (blind_prop F hF hn (clampH a) (clampH_mem a).1
          (lt_of_le_of_lt (clampH_mem a).2 (by norm_num))).1
        linarith [this.2]
      rw [this]; exact MeasurableSet.empty
  have e : ∀ t, clampH (α t) = α t := fun t => clampH_eq _ (hα0 t) (hα1 t)
  refine ⟨?_, ?_⟩
  · have : (fun t => blindTau F (α t)) = M ∘ α := by funext t; simp [hM, e]
    rw [this]; exact hMm.comp hα
  · have : (fun t => blindTie F (α t)) = N ∘ α := by funext t; simp [hN, e]
    rw [this]; exact hNm.comp hα

lemma tdec_congr (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (r r' : ℝ) (w : ℝ≥0 × ℝ) (h1 : τ r = τ r')
    (h2 : u r = u r') : tdec τ u (r, w) = tdec τ u (r', w) := by
  unfold tdec; simp only [h1, h2]

/-- the prophet's tail is `1 - P(OPT ≤ v)` -/
lemma opt_tail_eq {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (v : ℝ≥0) :
    (Measure.pi F) {w | (v : ℝ) < ((Finset.univ.sup w : ℝ≥0) : ℝ)} =
      1 - ENNReal.ofReal (lexCdf F v 1) := by
  have hset : {w : Fin n → ℝ≥0 | (v : ℝ) < ((Finset.univ.sup w : ℝ≥0) : ℝ)} =
      (Set.univ.pi fun _ => Set.Iic v)ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Iic, not_forall, not_le, NNReal.coe_lt_coe]
    rw [Finset.lt_sup_iff]; simp
  rw [hset, prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Iic),
    Measure.pi_pi, lexCdf_one F hF, ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  haveI := hF i
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

end CCProphetSec

namespace CCProphetSec

/-- Case B for a blind rule: if every threshold before `s` exceeds `v`, then
`P(ALG > v) ≥ 1 - (1 - s + ∫_0^s α)^k` (Lemma 2.1 / Chebyshev). -/
theorem caseB_blind {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (α : ℝ → ℝ) (hα0 : ∀ t, 0 ≤ α t) (hα1 : ∀ t, α t ≤ 1/2) (hanti : Antitone α)
    (hmτ : Measurable fun t => blindTau F (α t)) (hmu : Measurable fun t => blindTie F (α t))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : ℝ) (hv : ∀ r < s, v < (blindTau F (α r) : ℝ)) :
    1 - ENNReal.ofReal ((1 - s + ∫ r in (0:ℝ)..s, α r) ^ k) ≤
      inputLaw n k F {x | v < (reward (blindRule F α) x : ℝ)} := by
  classical
  set τ : ℝ → ℝ≥0 := fun t => blindTau F (α t) with hτ
  set u : ℝ → ℝ := fun t => blindTie F (α t) with hu
  have hD : blindRule (n := n) (k := k) F α = localRule fun _ => tdec τ u := rfl
  have hdm : Measurable (tdec τ u) := measurable_tdec τ u hmτ hmu
  rw [hD]
  have hbox := box_bound (k := k) F hF (fun _ => tdec τ u) (fun _ => hdm) v s
    (fun e y hy hd => by
      rw [tdec_true] at hd
      have h1 := hv y.1 hy
      rcases hd with h | ⟨h, _⟩
      · have : (τ y.1 : ℝ) < y.2.1 := by exact_mod_cast h
        linarith
      · have : (y.2.1 : ℝ) = τ y.1 := by exact_mod_cast h
        linarith)
  refine le_trans ?_ hbox
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  -- the per-coordinate rejection probabilities
  set g : Fin n → ℝ → ℝ := fun i r => (Gl (F i) (τ r) (u r)).toReal with hg
  have hGl : ∀ i r, Gl (F i) (τ r) (u r) = ENNReal.ofReal (g i r) := fun i r => by
    haveI := hF i
    rw [hg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))]
  have hg0 : ∀ i r, 0 ≤ g i r := fun i r => ENNReal.toReal_nonneg
  have hg1 : ∀ i r, g i r ≤ 1 := fun i r => by
    haveI := hF i
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact Gl_le_one _ _ _)
  have hganti : ∀ i, AntitoneOn (g i) (Set.Icc 0 s) := by
    intro i r _ r' _ hrr'
    haveI := hF i
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))
    apply Gl_mono
    exact blind_lex_mono F hF hn (hα0 r') (lt_of_le_of_lt (hα1 r) (by norm_num)) (hanti hrr')
  have hprodg : ∀ r, ∏ i, g i r = α r := by
    intro r
    rw [← lexCdf_eq F hF]
    exact (blind_prop F hF hn (α r) (hα0 r) (lt_of_le_of_lt (hα1 r) (by norm_num))).2
  -- each factor
  have hfac : ∀ i, coordLaw (F i) {z | ¬ (z.1 < s ∧ tdec τ u z = true)} =
      ENNReal.ofReal (1 - s + ∫ r in (0:ℝ)..s, g i r) := by
    intro i
    haveI := hF i
    have hm : MeasurableSet {z : ℝ × ℝ≥0 × ℝ | z.1 < s ∧ tdec τ u z = true} :=
      (measurableSet_lt measurable_fst measurable_const).inter (hdm (measurableSet_singleton true))
    have hc : {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 < s ∧ tdec τ u z = true)} =
        {z | z.1 < s ∧ tdec τ u z = true}ᶜ := rfl
    rw [hc, prob_compl_eq_one_sub hm, coord_time_integral _ _ hdm]
    have hacc : ∀ r, (F i).prod unif01 {w | tdec τ u (r, w) = true} = ENNReal.ofReal (1 - g i r) := by
      intro r
      have hm2 : MeasurableSet {w : ℝ≥0 × ℝ | tdec τ u (r, w) = false} :=
        (hdm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
      have : {w : ℝ≥0 × ℝ | tdec τ u (r, w) = true} = {w | tdec τ u (r, w) = false}ᶜ := by
        ext w; simp
      rw [this, prob_compl_eq_one_sub hm2, tdec_G, hGl, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (hg0 i r)]
    simp_rw [hacc]
    have hres : unif01.restrict (Set.Iio s) = volume.restrict (Set.Ico 0 s) := by
      unfold unif01
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [hres, setLIntegral_congr Ico_ae_eq_Ioc]
    have hii : IntervalIntegrable (fun r => 1 - g i r) volume 0 s :=
      intervalIntegrable_const.sub (anti_ii hs0 (hganti i))
    rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mp hii)
      (Filter.Eventually.of_forall fun r => by simp only [Pi.zero_apply]; linarith [hg1 i r]),
      ← intervalIntegral.integral_of_le hs0,
      intervalIntegral.integral_sub intervalIntegrable_const (anti_ii hs0 (hganti i)),
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one]
    have hI0 : 0 ≤ ∫ r in (0:ℝ)..s, g i r := integral_nonneg_s hs0 _ (fun r _ => hg0 i r)
    have hIs : ∫ r in (0:ℝ)..s, g i r ≤ s := integral_le_s hs0 _ (hganti i) (fun r _ => hg1 i r)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  have hcheb := cheb_prod s hs0 hs1 n g hganti (fun i r _ => hg0 i r) (fun i r _ => hg1 i r)
  have hcongr : ∫ r in (0:ℝ)..s, ∏ i, g i r = ∫ r in (0:ℝ)..s, α r :=
    intervalIntegral.integral_congr fun r _ => hprodg r
  rw [hcongr] at hcheb
  have hc0 : ∀ i, 0 ≤ 1 - s + ∫ r in (0:ℝ)..s, g i r := fun i => by
    have := integral_nonneg_s hs0 _ (fun r _ => hg0 i r); linarith
  apply tsub_le_tsub_left _ 1
  calc ∏ e : Fin n × Fin k, coordLaw (F e.1) {z | ¬ (z.1 < s ∧ tdec τ u z = true)}
      = ∏ e : Fin n × Fin k, ENNReal.ofReal (1 - s + ∫ r in (0:ℝ)..s, g e.1 r) := by
        apply Finset.prod_congr rfl; intro e _; exact hfac e.1
    _ = ENNReal.ofReal ((∏ i, (1 - s + ∫ r in (0:ℝ)..s, g i r)) ^ k) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => hc0 e.1), Fintype.prod_prod_type]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow]
    _ ≤ ENNReal.ofReal ((1 - s + ∫ r in (0:ℝ)..s, α r) ^ k) := by
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => hc0 i) hcheb k

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

lemma alpha41_zero (k : ℕ) : alpha41 k 0 = 1/2 := by
  unfold alpha41; rw [if_pos (by positivity)]

lemma alpha41_eq_of_le (k : ℕ) (r : ℝ) (hr : r ≤ 2 / (k:ℝ)) : alpha41 k r = 1/2 := by
  unfold alpha41; rw [if_pos hr]

lemma alpha41_eq_of_gt (k : ℕ) (r : ℝ) (hr : 2 / (k:ℝ) < r) : alpha41 k r = 1 / (r * k) := by
  unfold alpha41; rw [if_neg (not_le.mpr hr)]

lemma ofReal_one_sub_le_one (ε : ℝ) (hε : 0 ≤ ε) : ENNReal.ofReal (1 - ε) ≤ 1 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Lemma 4.1 (value form): the blind rule with quantile `α` of Section 4.1 reaches
`(1 - ε) E[OPT]` on `k ≥ 16` copies whenever `ln(1/ε) ≤ (k/2) ln k`. -/
theorem blind41_value {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hk : 16 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hkL : Real.log (1 / ε) ≤ ((k:ℝ) / 2) * Real.log k) :
    ENNReal.ofReal (1 - ε) * expectedOpt F ≤ value n k F (blindRule F (alpha41 k)) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [expectedOpt_zero, mul_zero]; exact zero_le
  have hkpos : 0 < k := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast hkpos
  set α := alpha41 k with hαdef
  have hα0 : ∀ t, 0 ≤ α t := fun t => (alpha41_pos k hkpos t).le
  have hα1 : ∀ t, α t ≤ 1/2 := alpha41_le_half k hkpos
  have hanti : Antitone α := alpha41_antitone k hkpos
  obtain ⟨hmτ, hmu⟩ := measurable_blind F hF hn α (measurable_alpha41 k) hα0 hα1
  set τ : ℝ → ℝ≥0 := fun t => blindTau F (α t) with hτ
  set u : ℝ → ℝ := fun t => blindTie F (α t) with hu
  have hD : blindRule (n := n) (k := k) F α = localRule fun _ => tdec τ u := rfl
  have hdm : Measurable (tdec τ u) := measurable_tdec τ u hmτ hmu
  have hcdf0 : lexCdf F (τ 0) (u 0) = 1/2 := by
    have := (blind_prop F hF hn (α 0) (hα0 0) (lt_of_le_of_lt (hα1 0) (by norm_num))).2
    exact this.trans (alpha41_zero k)
  have hτr : ∀ r ≤ 2 / (k:ℝ), τ r = τ 0 ∧ u r = u 0 := by
    intro r hr
    have : α r = α 0 := by rw [hαdef, alpha41_eq_of_le k r hr, alpha41_zero]
    exact ⟨by simp only [hτ, this], by simp only [hu, this]⟩
  have hεP : ∀ P : ℝ≥0∞, P ≤ 1 → ENNReal.ofReal (1 - ε) * P ≤ P := fun P _ =>
    le_trans (mul_le_mul_of_nonneg_right (ofReal_one_sub_le_one ε hε0.le) zero_le) (by rw [one_mul])
  have hεP' : ∀ P : ℝ≥0∞, P ≤ 1 → ENNReal.ofReal (1 - ε) * P ≤ 1 - ENNReal.ofReal ε := by
    intro P hP
    calc ENNReal.ofReal (1 - ε) * P ≤ ENNReal.ofReal (1 - ε) * 1 := by gcongr
      _ = 1 - ENNReal.ofReal ε := by rw [mul_one, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hε0.le]
  rw [hD]
  apply value_ge_of_tail F _ (fun e => hdm.comp (measurable_pi_apply e))
  intro v hv
  have hP1 : (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤ 1 := prob_le_one
  rcases le_or_gt ((τ 0 : ℝ)) v with hvτ | hvτ
  · -- Case 1
    have hk2 : 2 ≤ k := by omega
    have := caseA F hF hk2 (tdec τ u) hdm (τ 0) (u 0)
      (fun r hr w => tdec_congr τ u r 0 w (hτr r hr.2.le).1 (hτr r hr.2.le).2)
      (fun i => tdec_G _ _ _ 0) (by rw [hcdf0]) v hv.le
      (fun i => by haveI := hF i; exact tdec_acc _ _ _ 0 v hvτ)
    exact le_trans (hεP _ hP1) this
  · -- Cases 2 and 3
    set vN : ℝ≥0 := ⟨v, hv.le⟩ with hvN
    have hvN' : (vN : ℝ) = v := rfl
    set αv := lexCdf F vN 1 with hαv
    have hαv_le : αv ≤ 1/2 := by
      have h := cdf_le_of_lt_blindTau F (1/2) vN (by
        show vN < blindTau F (1/2)
        have : vN < τ 0 := by exact_mod_cast hvτ
        simpa [hτ, hαdef, alpha41_zero] using this)
      exact h
    have hαv0 : 0 ≤ αv := lexCdf_nonneg F hF _ _
    have hPeq : (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} = 1 - ENNReal.ofReal αv :=
      opt_tail_eq F hF vN
    -- thresholds before `s` exceed `v` when `α > αv` there
    have hthr : ∀ r, αv < α r → v < (τ r : ℝ) := by
      intro r hr
      have := lt_blindTau F hF (α r) (lt_of_le_of_lt (hα1 r) (by norm_num)) vN hr
      exact_mod_cast this
    rcases le_or_gt (1 / (k:ℝ)) αv with hcase | hcase
    · -- Case 2: s = 1/(k αv)
      have hαvpos : 0 < αv := lt_of_lt_of_le (by positivity) hcase
      set s := 1 / ((k:ℝ) * αv) with hs
      have hs0 : 0 ≤ s := by positivity
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one (by positivity)]
        rw [div_le_iff₀ hk0] at hcase; linarith
      have hsk : s * k = 1 / αv := by rw [hs]; field_simp
      have hs2 : 2 / (k:ℝ) ≤ s := by
        rw [hs, div_le_div_iff₀ hk0 (by positivity)]; nlinarith
      have hvs : ∀ r < s, v < (τ r : ℝ) := by
        intro r hr
        rcases le_or_gt r (2 / (k:ℝ)) with h | h
        · rw [(hτr r h).1]; exact hvτ
        · apply hthr
          have hrpos : 0 < r := lt_trans (by positivity) h
          rw [hαdef, alpha41_eq_of_gt k r h, lt_div_iff₀ (by positivity)]
          have : r * k * αv < s * k * αv := by
            apply mul_lt_mul_of_pos_right _ hαvpos
            exact mul_lt_mul_of_pos_right hr hk0
          rw [hsk, one_div, inv_mul_cancel₀ hαvpos.ne'] at this
          linarith
      have hB := caseB_blind (k := k) F hF hn α hα0 hα1 hanti hmτ hmu s hs0 hs1 v hvs
      rw [hαdef, integral_alpha41 k hkpos s hs2] at hB
      obtain ⟨_, hnum⟩ := case2_numeric k hkpos s hs1 (by rw [hsk, le_div_iff₀ hαvpos]; linarith)
      rw [show 1 / (s * (k:ℝ)) = αv by rw [hsk, one_div_one_div]] at hnum
      refine le_trans (hεP _ hP1) ?_
      rw [hPeq]
      refine le_trans ?_ hB
      gcongr
    · -- Case 3: s = 1
      have hvs : ∀ r < (1:ℝ), v < (τ r : ℝ) := by
        intro r hr
        rcases le_or_gt r (2 / (k:ℝ)) with h | h
        · rw [(hτr r h).1]; exact hvτ
        · apply hthr
          have hrpos : 0 < r := lt_trans (by positivity) h
          rw [hαdef, alpha41_eq_of_gt k r h]
          calc αv < 1 / k := hcase
            _ ≤ 1 / (r * k) := by
              apply one_div_le_one_div_of_le (by positivity)
              nlinarith
      have hB := caseB_blind (k := k) F hF hn α hα0 hα1 hanti hmτ hmu 1 zero_le_one le_rfl v hvs
      have h2k : 2 / (k:ℝ) ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast (show 2 ≤ k by omega)
      rw [hαdef, integral_alpha41 k hkpos 1 h2k] at hB
      obtain ⟨_, hnum⟩ := case3_numeric k hk (Real.log (1 / ε)) hkL
      have hεe : Real.exp (-Real.log (1 / ε)) = ε := by
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
      rw [hεe] at hnum
      have hB' : 1 - ENNReal.ofReal ε ≤ inputLaw n k F {x | v < (reward (localRule fun _ => tdec τ u) x : ℝ)} := by
        refine le_trans ?_ hB
        apply tsub_le_tsub_left _ 1
        apply ENNReal.ofReal_le_ofReal
        convert hnum using 2
        rw [one_mul]; ring
      exact le_trans (hεP' _ hP1) hB'

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

theorem caseB_gen {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (α : ℝ → ℝ) (hα0 : ∀ t, 0 ≤ α t) (hα1 : ∀ t, α t ≤ 1/2) (hanti : Antitone α)
    (d : ℝ × ℝ≥0 × ℝ → Bool) (hdm : Measurable d)
    (hP1 : ∀ y, d y = true → blindTau F (α y.1) ≤ y.2.1)
    (hP2 : ∀ i r, (F i).prod unif01 {w | d (r, w) = false} =
      Gl (F i) (blindTau F (α r)) (blindTie F (α r)))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : ℝ) (hv : ∀ r < s, v < (blindTau F (α r) : ℝ)) :
    1 - ENNReal.ofReal ((1 - s + ∫ r in (0:ℝ)..s, α r) ^ k) ≤
      inputLaw n k F {x | v < (reward (localRule fun _ => d) x : ℝ)} := by
  classical
  set τ : ℝ → ℝ≥0 := fun t => blindTau F (α t) with hτ
  set u : ℝ → ℝ := fun t => blindTie F (α t) with hu
  have hbox := box_bound (k := k) F hF (fun _ => d) (fun _ => hdm) v s
    (fun e y hy hd => by
      have h1 := hv y.1 hy
      have h2 : (blindTau F (α y.1) : ℝ) ≤ y.2.1 := by exact_mod_cast hP1 y hd
      linarith)
  refine le_trans ?_ hbox
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  -- the per-coordinate rejection probabilities
  set g : Fin n → ℝ → ℝ := fun i r => (Gl (F i) (τ r) (u r)).toReal with hg
  have hGl : ∀ i r, Gl (F i) (τ r) (u r) = ENNReal.ofReal (g i r) := fun i r => by
    haveI := hF i
    rw [hg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))]
  have hg0 : ∀ i r, 0 ≤ g i r := fun i r => ENNReal.toReal_nonneg
  have hg1 : ∀ i r, g i r ≤ 1 := fun i r => by
    haveI := hF i
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact Gl_le_one _ _ _)
  have hganti : ∀ i, AntitoneOn (g i) (Set.Icc 0 s) := by
    intro i r _ r' _ hrr'
    haveI := hF i
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))
    apply Gl_mono
    exact blind_lex_mono F hF hn (hα0 r') (lt_of_le_of_lt (hα1 r) (by norm_num)) (hanti hrr')
  have hprodg : ∀ r, ∏ i, g i r = α r := by
    intro r
    rw [← lexCdf_eq F hF]
    exact (blind_prop F hF hn (α r) (hα0 r) (lt_of_le_of_lt (hα1 r) (by norm_num))).2
  -- each factor
  have hfac : ∀ i, coordLaw (F i) {z | ¬ (z.1 < s ∧ d z = true)} =
      ENNReal.ofReal (1 - s + ∫ r in (0:ℝ)..s, g i r) := by
    intro i
    haveI := hF i
    have hm : MeasurableSet {z : ℝ × ℝ≥0 × ℝ | z.1 < s ∧ d z = true} :=
      (measurableSet_lt measurable_fst measurable_const).inter (hdm (measurableSet_singleton true))
    have hc : {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 < s ∧ d z = true)} =
        {z | z.1 < s ∧ d z = true}ᶜ := rfl
    rw [hc, prob_compl_eq_one_sub hm, coord_time_integral _ _ hdm]
    have hacc : ∀ r, (F i).prod unif01 {w | d (r, w) = true} = ENNReal.ofReal (1 - g i r) := by
      intro r
      have hm2 : MeasurableSet {w : ℝ≥0 × ℝ | d (r, w) = false} :=
        (hdm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
      have : {w : ℝ≥0 × ℝ | d (r, w) = true} = {w | d (r, w) = false}ᶜ := by
        ext w; simp
      rw [this, prob_compl_eq_one_sub hm2, hP2, hGl, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (hg0 i r)]
    simp_rw [hacc]
    have hres : unif01.restrict (Set.Iio s) = volume.restrict (Set.Ico 0 s) := by
      unfold unif01
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [hres, setLIntegral_congr Ico_ae_eq_Ioc]
    have hii : IntervalIntegrable (fun r => 1 - g i r) volume 0 s :=
      intervalIntegrable_const.sub (anti_ii hs0 (hganti i))
    rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mp hii)
      (Filter.Eventually.of_forall fun r => by simp only [Pi.zero_apply]; linarith [hg1 i r]),
      ← intervalIntegral.integral_of_le hs0,
      intervalIntegral.integral_sub intervalIntegrable_const (anti_ii hs0 (hganti i)),
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one]
    have hI0 : 0 ≤ ∫ r in (0:ℝ)..s, g i r := integral_nonneg_s hs0 _ (fun r _ => hg0 i r)
    have hIs : ∫ r in (0:ℝ)..s, g i r ≤ s := integral_le_s hs0 _ (hganti i) (fun r _ => hg1 i r)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  have hcheb := cheb_prod s hs0 hs1 n g hganti (fun i r _ => hg0 i r) (fun i r _ => hg1 i r)
  have hcongr : ∫ r in (0:ℝ)..s, ∏ i, g i r = ∫ r in (0:ℝ)..s, α r :=
    intervalIntegral.integral_congr fun r _ => hprodg r
  rw [hcongr] at hcheb
  have hc0 : ∀ i, 0 ≤ 1 - s + ∫ r in (0:ℝ)..s, g i r := fun i => by
    have := integral_nonneg_s hs0 _ (fun r _ => hg0 i r); linarith
  apply tsub_le_tsub_left _ 1
  calc ∏ e : Fin n × Fin k, coordLaw (F e.1) {z | ¬ (z.1 < s ∧ d z = true)}
      = ∏ e : Fin n × Fin k, ENNReal.ofReal (1 - s + ∫ r in (0:ℝ)..s, g e.1 r) := by
        apply Finset.prod_congr rfl; intro e _; exact hfac e.1
    _ = ENNReal.ofReal ((∏ i, (1 - s + ∫ r in (0:ℝ)..s, g i r)) ^ k) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => hc0 e.1), Fintype.prod_prod_type]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow]
    _ ≤ ENNReal.ofReal ((1 - s + ∫ r in (0:ℝ)..s, α r) ^ k) := by
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => hc0 i) hcheb k

theorem value41_gen {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (hk : 16 ≤ k) (ε : ℝ) (hε0 : 0 < ε)
    (hkL : Real.log (1 / ε) ≤ ((k:ℝ) / 2) * Real.log k)
    (d : ℝ × ℝ≥0 × ℝ → Bool) (hdm : Measurable d)
    (hQ0 : ∀ r r' w, alpha41 k r = alpha41 k r' → d (r, w) = d (r', w))
    (hQ1 : ∀ y, d y = true → blindTau F (alpha41 k y.1) ≤ y.2.1)
    (hQ2 : ∀ i r, (F i).prod unif01 {w | d (r, w) = false} =
      Gl (F i) (blindTau F (alpha41 k r)) (blindTie F (alpha41 k r)))
    (hQ3 : ∀ i r v, (blindTau F (alpha41 k r) : ℝ) ≤ v →
      (F i).prod unif01 {w | d (r, w) = true ∧ v < (w.1 : ℝ)} = F i {x | v < (x : ℝ)}) :
    ENNReal.ofReal (1 - ε) * expectedOpt F ≤ value n k F (localRule fun _ => d) := by
  classical
  have hkpos : 0 < k := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast hkpos
  set α := alpha41 k with hαdef
  have hα0 : ∀ t, 0 ≤ α t := fun t => (alpha41_pos k hkpos t).le
  have hα1 : ∀ t, α t ≤ 1/2 := alpha41_le_half k hkpos
  have hanti : Antitone α := alpha41_antitone k hkpos
  set τ : ℝ → ℝ≥0 := fun t => blindTau F (α t) with hτ
  set u : ℝ → ℝ := fun t => blindTie F (α t) with hu
  have hcdf0 : lexCdf F (τ 0) (u 0) = 1/2 := by
    have := (blind_prop F hF hn (α 0) (hα0 0) (lt_of_le_of_lt (hα1 0) (by norm_num))).2
    exact this.trans (alpha41_zero k)
  have hτr : ∀ r ≤ 2 / (k:ℝ), τ r = τ 0 ∧ u r = u 0 := by
    intro r hr
    have : α r = α 0 := by rw [hαdef, alpha41_eq_of_le k r hr, alpha41_zero]
    exact ⟨by simp only [hτ, this], by simp only [hu, this]⟩
  have hεP : ∀ P : ℝ≥0∞, P ≤ 1 → ENNReal.ofReal (1 - ε) * P ≤ P := fun P _ =>
    le_trans (mul_le_mul_of_nonneg_right (ofReal_one_sub_le_one ε hε0.le) zero_le) (by rw [one_mul])
  have hεP' : ∀ P : ℝ≥0∞, P ≤ 1 → ENNReal.ofReal (1 - ε) * P ≤ 1 - ENNReal.ofReal ε := by
    intro P hP
    calc ENNReal.ofReal (1 - ε) * P ≤ ENNReal.ofReal (1 - ε) * 1 := by gcongr
      _ = 1 - ENNReal.ofReal ε := by rw [mul_one, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hε0.le]
  apply value_ge_of_tail F _ (fun e => hdm.comp (measurable_pi_apply e))
  intro v hv
  have hP1 : (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤ 1 := prob_le_one
  rcases le_or_gt ((τ 0 : ℝ)) v with hvτ | hvτ
  · -- Case 1
    have hk2 : 2 ≤ k := by omega
    have := caseA F hF hk2 d hdm (τ 0) (u 0)
      (fun r hr w => hQ0 r 0 w (by rw [hαdef, alpha41_eq_of_le k r hr.2.le, alpha41_zero]))
      (fun i => hQ2 i 0) (by rw [hcdf0]) v hv.le
      (fun i => hQ3 i 0 v hvτ)
    exact le_trans (hεP _ hP1) this
  · -- Cases 2 and 3
    set vN : ℝ≥0 := ⟨v, hv.le⟩ with hvN
    have hvN' : (vN : ℝ) = v := rfl
    set αv := lexCdf F vN 1 with hαv
    have hαv_le : αv ≤ 1/2 := by
      have h := cdf_le_of_lt_blindTau F (1/2) vN (by
        show vN < blindTau F (1/2)
        have : vN < τ 0 := by exact_mod_cast hvτ
        simpa [hτ, hαdef, alpha41_zero] using this)
      exact h
    have hαv0 : 0 ≤ αv := lexCdf_nonneg F hF _ _
    have hPeq : (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} = 1 - ENNReal.ofReal αv :=
      opt_tail_eq F hF vN
    -- thresholds before `s` exceed `v` when `α > αv` there
    have hthr : ∀ r, αv < α r → v < (τ r : ℝ) := by
      intro r hr
      have := lt_blindTau F hF (α r) (lt_of_le_of_lt (hα1 r) (by norm_num)) vN hr
      exact_mod_cast this
    rcases le_or_gt (1 / (k:ℝ)) αv with hcase | hcase
    · -- Case 2: s = 1/(k αv)
      have hαvpos : 0 < αv := lt_of_lt_of_le (by positivity) hcase
      set s := 1 / ((k:ℝ) * αv) with hs
      have hs0 : 0 ≤ s := by positivity
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one (by positivity)]
        rw [div_le_iff₀ hk0] at hcase; linarith
      have hsk : s * k = 1 / αv := by rw [hs]; field_simp
      have hs2 : 2 / (k:ℝ) ≤ s := by
        rw [hs, div_le_div_iff₀ hk0 (by positivity)]; nlinarith
      have hvs : ∀ r < s, v < (τ r : ℝ) := by
        intro r hr
        rcases le_or_gt r (2 / (k:ℝ)) with h | h
        · rw [(hτr r h).1]; exact hvτ
        · apply hthr
          have hrpos : 0 < r := lt_trans (by positivity) h
          rw [hαdef, alpha41_eq_of_gt k r h, lt_div_iff₀ (by positivity)]
          have : r * k * αv < s * k * αv := by
            apply mul_lt_mul_of_pos_right _ hαvpos
            exact mul_lt_mul_of_pos_right hr hk0
          rw [hsk, one_div, inv_mul_cancel₀ hαvpos.ne'] at this
          linarith
      have hB := caseB_gen (k := k) F hF hn α hα0 hα1 hanti d hdm hQ1 hQ2 s hs0 hs1 v hvs
      rw [hαdef, integral_alpha41 k hkpos s hs2] at hB
      obtain ⟨_, hnum⟩ := case2_numeric k hkpos s hs1 (by rw [hsk, le_div_iff₀ hαvpos]; linarith)
      rw [show 1 / (s * (k:ℝ)) = αv by rw [hsk, one_div_one_div]] at hnum
      refine le_trans (hεP _ hP1) ?_
      rw [hPeq]
      refine le_trans ?_ hB
      gcongr
    · -- Case 3: s = 1
      have hvs : ∀ r < (1:ℝ), v < (τ r : ℝ) := by
        intro r hr
        rcases le_or_gt r (2 / (k:ℝ)) with h | h
        · rw [(hτr r h).1]; exact hvτ
        · apply hthr
          have hrpos : 0 < r := lt_trans (by positivity) h
          rw [hαdef, alpha41_eq_of_gt k r h]
          calc αv < 1 / k := hcase
            _ ≤ 1 / (r * k) := by
              apply one_div_le_one_div_of_le (by positivity)
              nlinarith
      have hB := caseB_gen (k := k) F hF hn α hα0 hα1 hanti d hdm hQ1 hQ2 1 zero_le_one le_rfl v hvs
      have h2k : 2 / (k:ℝ) ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast (show 2 ≤ k by omega)
      rw [hαdef, integral_alpha41 k hkpos 1 h2k] at hB
      obtain ⟨_, hnum⟩ := case3_numeric k hk (Real.log (1 / ε)) hkL
      have hεe : Real.exp (-Real.log (1 / ε)) = ε := by
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
      rw [hεe] at hnum
      have hB' : 1 - ENNReal.ofReal ε ≤ inputLaw n k F {x | v < (reward (localRule fun _ => d) x : ℝ)} := by
        refine le_trans ?_ hB
        apply tsub_le_tsub_left _ 1
        apply ENNReal.ofReal_le_ofReal
        convert hnum using 2
        rw [one_mul]; ring
      exact le_trans (hεP' _ hP1) hB'


end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

/-- activation probability realizing the tie-broken threshold `(τ(t), u(t))` -/
noncomputable def gact (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (v : ℝ≥0) (t : ℝ) : ℝ :=
  if τ t < v then 1 else if v = τ t then 1 - u t else 0

noncomputable def adec (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) : Bool :=
  decide (y.2.2 < gact τ u y.2.1 y.1)

noncomputable def adec2 (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) : Bool :=
  decide (0 ≤ y.2.2 ∧ y.2.2 < gact τ u y.2.1 y.1)

lemma measurable_gact (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (hτ : Measurable τ) (hu : Measurable u) :
    Measurable fun p : ℝ≥0 × ℝ => gact τ u p.1 p.2 := by
  unfold gact
  refine Measurable.ite (measurableSet_lt (hτ.comp measurable_snd) measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_fst (hτ.comp measurable_snd))
      (measurable_const.sub (hu.comp measurable_snd)) measurable_const)

lemma gact_mem (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (v : ℝ≥0) (t : ℝ) (hu : u t ∈ Set.Icc (0:ℝ) 1) :
    gact τ u v t ∈ Set.Icc (0:ℝ) 1 := by
  unfold gact
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma measurable_adec2 (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (hτ : Measurable τ) (hu : Measurable u) :
    Measurable (adec2 τ u) := by
  apply measurable_to_countable'
  intro b
  have hg : Measurable fun y : ℝ × ℝ≥0 × ℝ => gact τ u y.2.1 y.1 :=
    (measurable_gact τ u hτ hu).comp (measurable_snd.fst.prodMk measurable_fst)
  have h1 : MeasurableSet {y : ℝ × ℝ≥0 × ℝ | 0 ≤ y.2.2 ∧ y.2.2 < gact τ u y.2.1 y.1} :=
    (measurableSet_le measurable_const measurable_snd.snd).inter
      (measurableSet_lt measurable_snd.snd hg)
  cases b
  · have : adec2 τ u ⁻¹' {false} = {y | 0 ≤ y.2.2 ∧ y.2.2 < gact τ u y.2.1 y.1}ᶜ := by
      ext y; simp [adec2]
    rw [this]; exact h1.compl
  · have : adec2 τ u ⁻¹' {true} = {y | 0 ≤ y.2.2 ∧ y.2.2 < gact τ u y.2.1 y.1} := by
      ext y; simp [adec2]
    rw [this]; exact h1

lemma adec2_imp (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) (h : adec2 τ u y = true) :
    τ y.1 ≤ y.2.1 := by
  simp only [adec2, decide_eq_true_eq] at h
  by_contra hlt; push_neg at hlt
  have : gact τ u y.2.1 y.1 = 0 := by
    unfold gact
    rw [if_neg (not_lt.mpr hlt.le), if_neg (ne_of_lt hlt)]
  linarith [h.1, h.2]

lemma unif01_Ico0 (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : unif01 (Set.Ico 0 c) = ENNReal.ofReal c := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (show Set.Ico (0:ℝ) c ⊆ Set.Icc 0 1 from
      fun x hx => ⟨hx.1, le_trans hx.2.le h1⟩), Real.volume_Ico, sub_zero]

lemma adec2_rej (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (r : ℝ)
    (hu : u r ∈ Set.Icc (0:ℝ) 1) (hτ : Measurable τ) (hum : Measurable u) :
    (G.prod unif01) {w | adec2 τ u (r, w) = false} = Gl G (τ r) (u r) := by
  have hm : MeasurableSet {w : ℝ≥0 × ℝ | adec2 τ u (r, w) = false} :=
    ((measurable_adec2 τ u hτ hum).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton false)
  rw [Measure.prod_apply hm, Gl_eq G _ _ hu.1 hu.2]
  have hslice : ∀ V : ℝ≥0, unif01 (Prod.mk V ⁻¹' {w : ℝ≥0 × ℝ | adec2 τ u (r, w) = false}) =
      (Set.Iio (τ r)).indicator 1 V + ({τ r} : Set ℝ≥0).indicator (fun _ => ENNReal.ofReal (u r)) V := by
    intro V
    have hpre : Prod.mk V ⁻¹' {w : ℝ≥0 × ℝ | adec2 τ u (r, w) = false} =
        (Set.Ico 0 (gact τ u V r))ᶜ := by
      ext U; simp [adec2]
    rw [hpre, prob_compl_eq_one_sub measurableSet_Ico]
    have hg := gact_mem τ u V r hu
    rw [unif01_Ico0 _ hg.1 hg.2]
    rcases lt_trichotomy V (τ r) with hlt | heq | hgt
    · have : gact τ u V r = 0 := by
        unfold gact; rw [if_neg (not_lt.mpr hlt.le), if_neg (ne_of_lt hlt)]
      rw [this, Set.indicator_of_mem (show V ∈ Set.Iio (τ r) from hlt),
        Set.indicator_of_notMem (show V ∉ ({τ r} : Set ℝ≥0) from ne_of_lt hlt)]
      simp
    · have : gact τ u V r = 1 - u r := by
        unfold gact; rw [if_neg (by rw [heq]; exact lt_irrefl _), if_pos heq]
      rw [this, Set.indicator_of_notMem (show V ∉ Set.Iio (τ r) by simp [heq]),
        Set.indicator_of_mem (show V ∈ ({τ r} : Set ℝ≥0) from heq), zero_add,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [hu.2])]
      congr 1; ring
    · have : gact τ u V r = 1 := by unfold gact; rw [if_pos hgt]
      rw [this, Set.indicator_of_notMem (show V ∉ Set.Iio (τ r) by simp [hgt.le]),
        Set.indicator_of_notMem (show V ∉ ({τ r} : Set ℝ≥0) from ne_of_gt hgt)]
      simp
  simp_rw [hslice]
  rw [lintegral_add_left (measurable_one.indicator measurableSet_Iio),
    lintegral_indicator measurableSet_Iio, lintegral_indicator (measurableSet_singleton _)]
  simp [mul_comm]

lemma adec2_acc (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (r v : ℝ)
    (hv : (τ r : ℝ) ≤ v) :
    (G.prod unif01) {w | adec2 τ u (r, w) = true ∧ v < (w.1 : ℝ)} = G {x | v < (x : ℝ)} := by
  have : {w : ℝ≥0 × ℝ | adec2 τ u (r, w) = true ∧ v < (w.1 : ℝ)} =
      {x : ℝ≥0 | v < (x : ℝ)} ×ˢ Set.Ico 0 1 := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ico, adec2, decide_eq_true_eq]
    have hg : ∀ h : v < (w.1 : ℝ), gact τ u w.1 r = 1 := by
      intro h
      unfold gact
      rw [if_pos]
      have : (τ r : ℝ) < w.1 := lt_of_le_of_lt hv h
      exact_mod_cast this
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h1, by rw [hg h3] at h2; exact h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, by rw [hg h3]; exact h2⟩, h3⟩
  rw [this, Measure.prod_prod, unif01_Ico0 1 zero_le_one le_rfl, ENNReal.ofReal_one, mul_one]

/-- reward depends on the rule only through its decisions at `x` -/
lemma reward_congr {n k : ℕ} (D D' : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ)
    (h : ∀ e, D e x = D' e x) : reward D x = reward D' x := by
  have hst : stopTime D x = stopTime D' x := by unfold stopTime; simp only [h]
  unfold reward; simp only [h, hst]

lemma marks_nonneg_ae {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i)) :
    ∀ᵐ x ∂(inputLaw n k F), ∀ e, 0 ≤ (x e).2.2 := by
  rw [ae_all_iff]
  intro e
  haveI : ∀ e : Fin n × Fin k, IsProbabilityMeasure (coordLaw (F e.1)) := fun e => by
    haveI := hF e.1; infer_instance
  rw [ae_iff]
  have : {x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ | ¬ 0 ≤ (x e).2.2} =
      (fun x => x e) ⁻¹' {z | z.2.2 < 0} := by ext x; simp
  rw [this, inputLaw_eq, (measurePreserving_eval (fun e : Fin n × Fin k => coordLaw (F e.1)) e).measure_preimage
    (measurableSet_lt measurable_snd.snd measurable_const).nullMeasurableSet]
  have : {z : ℝ × ℝ≥0 × ℝ | z.2.2 < 0} = Set.univ ×ˢ (Set.univ ×ˢ Set.Iio 0) := by
    ext z; simp
  rw [this]
  unfold coordLaw
  rw [Measure.prod_prod, Measure.prod_prod, unif01_Iio0]; simp

lemma value_adec_eq {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) :
    value n k F (localRule fun _ => adec τ u) = value n k F (localRule fun _ => adec2 τ u) := by
  unfold value
  apply lintegral_congr_ae
  filter_upwards [marks_nonneg_ae (k := k) F hF] with x hx
  rw [reward_congr (localRule fun _ => adec τ u) (localRule fun _ => adec2 τ u) x (fun e => by
    simp [localRule, adec, adec2, hx e])]

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

/-- the competition complexity exists once some positive `k₀` achieves -/
lemma cc_exists (C : AlgClass) (ε : ℝ) (k0 : ℕ) (hk0 : 0 < k0) (hA : Achieves C ε k0) :
    ∃ k, IsCompetitionComplexity C ε k ∧ k ≤ k0 := by
  classical
  have hex : ∃ k, 0 < k ∧ Achieves C ε k := ⟨k0, hk0, hA⟩
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩, Nat.find_min' hex ⟨hk0, hA⟩⟩
  intro k' hk' hlt hA'
  exact Nat.find_min hex hlt ⟨hk', hA'⟩

lemma log_inv_ge_one (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-1)) : 1 ≤ Real.log (1 / ε) := by
  rw [one_div, Real.log_inv, le_neg]
  calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log hε0 hε
    _ = -1 := Real.log_exp _

lemma half_pow_le (ε : ℝ) (hε0 : 0 < ε) (k : ℕ) (hk : 2 * Real.log (1 / ε) ≤ k) :
    (1/2 : ℝ) ^ k ≤ ε := by
  have hl2 : (1:ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL : Real.log (1/ε) = - Real.log ε := by rw [one_div, Real.log_inv]
  have hLn : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  rw [← Real.exp_log hε0, show (1/2 : ℝ) ^ k = Real.exp (- (k * Real.log 2)) by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div, inv_pow]]
  apply Real.exp_le_exp.mpr
  rcases le_or_gt 0 (Real.log (1/ε)) with h | h
  · nlinarith
  · nlinarith [Real.log_pos one_lt_two]

lemma achieves_single_blind (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) (hε : (1/2 : ℝ) ^ k ≤ ε) :
    Achieves IsSingleThreshold ε k ∧ Achieves (IsBlind fun _ => (1/2 : ℝ)) ε k := by
  constructor
  · intro n F hF
    exact ⟨blindRule F (fun _ => (1/2 : ℝ)), ⟨blindTau F (1/2), blindTie F (1/2), rfl⟩,
      blind_half_value F hF hk ε hε⟩
  · intro n F hF
    exact ⟨blindRule F (fun _ => (1/2 : ℝ)), ⟨fun t _ => ⟨by norm_num, by norm_num⟩, rfl⟩,
      blind_half_value F hF hk ε hε⟩

theorem t31_of_lower (hlow : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * Real.log (1 / ε) → ¬ Achieves IsSingleThreshold ε k) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      (∃ k : ℕ, IsCompetitionComplexity IsSingleThreshold ε k ∧
        c * Real.log (1 / ε) ≤ k ∧ (k : ℝ) ≤ C * Real.log (1 / ε)) ∧
      (∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * Real.log (1 / ε) ∧
        ∃ a : ℝ, a ∈ Set.Ico (0 : ℝ) 1 ∧ Achieves (IsBlind fun _ => a) ε k) := by
  obtain ⟨c, ε1, hc, hε1, hlow⟩ := hlow
  refine ⟨c, 3, min ε1 (Real.exp (-1)), hc, by norm_num, lt_min hε1 (Real.exp_pos _), ?_⟩
  intro ε ⟨hε0, hεle⟩
  have hL := log_inv_ge_one ε hε0 (le_trans hεle (min_le_right _ _))
  set L := Real.log (1 / ε) with hLdef
  set k0 := ⌈2 * L⌉₊ with hk0
  have hk0ge : 2 * L ≤ k0 := Nat.le_ceil _
  have hk0le : (k0 : ℝ) ≤ 3 * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * L by linarith)
    linarith
  have hk2 : 2 ≤ k0 := by
    have : (2:ℝ) ≤ k0 := by linarith
    exact_mod_cast this
  obtain ⟨hAs, hAb⟩ := achieves_single_blind ε k0 hk2 (half_pow_le ε hε0 k0 hk0ge)
  refine ⟨?_, ⟨k0, by omega, hk0le, 1/2, ⟨by norm_num, by norm_num⟩, hAb⟩⟩
  obtain ⟨k, hcc, hkle⟩ := cc_exists _ ε k0 (by omega) hAs
  refine ⟨k, hcc, ?_, le_trans (by exact_mod_cast hkle) hk0le⟩
  by_contra hlt; push_neg at hlt
  exact hlow ε ⟨hε0, le_trans hεle (min_le_left _ _)⟩ k hcc.1 hlt hcc.2.1

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

lemma kchoice (L : ℝ) (hL : 3 ≤ L) :
    ∃ k : ℕ, 16 ≤ k ∧ L ≤ ((k:ℝ) / 2) * Real.log k ∧ (k:ℝ) ≤ 12 * (L / Real.log L) := by
  have hL0 : 0 < L := by linarith
  set ℓ := Real.log L with hℓ
  have hℓ1 : 1 < ℓ := by
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) hL)
  have hℓpos : 0 < ℓ := by linarith
  have hℓhalf : ℓ < L / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < L / 2 by positivity)
    rw [Real.log_div hL0.ne' (by norm_num)] at h
    have := Real.log_two_lt_d9
    linarith
  set K := 4 * L / ℓ with hK
  have hKpos : 0 < K := by positivity
  set k := max 16 ⌈K⌉₊ with hk
  have hk16 : 16 ≤ k := le_max_left _ _
  have hkK : K ≤ k := le_trans (Nat.le_ceil K) (by exact_mod_cast le_max_right 16 ⌈K⌉₊)
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hKsq : Real.sqrt L ≤ K := by
    have hlogsq : ℓ = 2 * Real.log (Real.sqrt L) := by rw [hℓ, Real.log_sqrt hL0.le]; ring
    have h1 := Real.log_le_sub_one_of_pos hsq
    have h2 : ℓ ≤ 4 * Real.sqrt L := by linarith
    rw [hK, le_div_iff₀ hℓpos]
    have : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL0.le).symm
    nlinarith
  have hlogk : ℓ / 2 ≤ Real.log k := by
    have : Real.log (Real.sqrt L) = ℓ / 2 := by rw [hℓ, Real.log_sqrt hL0.le]
    rw [← this]
    exact Real.log_le_log hsq (le_trans hKsq hkK)
  refine ⟨k, hk16, ?_, ?_⟩
  · have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    calc L = (K / 2) * (ℓ / 2) := by rw [hK]; field_simp; ring
      _ ≤ ((k:ℝ) / 2) * Real.log k := by
          apply mul_le_mul (by linarith) hlogk (by positivity) (by positivity)
  · have hLℓ : 2 ≤ L / ℓ := by rw [le_div_iff₀ hℓpos]; linarith
    rcases le_total 16 ⌈K⌉₊ with h | h
    · rw [hk, max_eq_right h]
      have := Nat.ceil_lt_add_one hKpos.le
      have hK' : K = 4 * (L / ℓ) := by rw [hK]; ring
      linarith
    · rw [hk, max_eq_left h]; push_cast; linarith

/-- the activation-based upper bound (Theorem C.1, upper half) -/
theorem act41_value {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (hk : 16 ≤ k) (ε : ℝ) (hε0 : 0 < ε)
    (hkL : Real.log (1 / ε) ≤ ((k:ℝ) / 2) * Real.log k) :
    ENNReal.ofReal (1 - ε) * expectedOpt F ≤
      value n k F (localRule fun _ => adec (fun t => blindTau F (alpha41 k t))
        (fun t => blindTie F (alpha41 k t))) := by
  have hkpos : 0 < k := by omega
  obtain ⟨hmτ, hmu⟩ := measurable_blind F hF hn (alpha41 k) (measurable_alpha41 k)
    (fun t => (alpha41_pos k hkpos t).le) (alpha41_le_half k hkpos)
  have hu01 : ∀ r, blindTie F (alpha41 k r) ∈ Set.Icc (0:ℝ) 1 := fun r =>
    (blind_prop F hF hn (alpha41 k r) (alpha41_pos k hkpos r).le
      (lt_of_le_of_lt (alpha41_le_half k hkpos r) (by norm_num))).1
  rw [value_adec_eq F hF]
  apply value41_gen F hF hn hk ε hε0 hkL _ (measurable_adec2 _ _ hmτ hmu)
  · intro r r' w h
    simp only [adec2, gact, h]
  · intro y hy; exact adec2_imp _ _ y hy
  · intro i r; haveI := hF i; exact adec2_rej _ _ _ r (hu01 r) hmτ hmu
  · intro i r v hv; haveI := hF i; exact adec2_acc _ _ _ r v hv

lemma alpha41_mem (k : ℕ) (hk : 0 < k) (t : ℝ) : alpha41 k t ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(alpha41_pos k hk t).le, lt_of_le_of_lt (alpha41_le_half k hk t) (by norm_num)⟩

theorem achieves41 (k : ℕ) (hk : 16 ≤ k) (ε : ℝ) (hε0 : 0 < ε)
    (hkL : Real.log (1 / ε) ≤ ((k:ℝ) / 2) * Real.log k) :
    Achieves (IsBlind (alpha41 k)) ε k ∧ Achieves IsTimeThreshold ε k ∧ Achieves IsActivation ε k ∧
      Achieves (fun n k F D => IsBlind (alpha41 k) n k F D) ε k := by
  have hkpos : 0 < k := by omega
  have hblind : ∀ (n : ℕ) (F : Fin n → Measure ℝ≥0), (∀ i, IsProbabilityMeasure (F i)) →
      IsBlind (alpha41 k) n k F (blindRule F (alpha41 k)) ∧
      ENNReal.ofReal (1 - ε) * expectedOpt F ≤ value n k F (blindRule F (alpha41 k)) :=
    fun n F hF => ⟨⟨fun t _ => alpha41_mem k hkpos t, rfl⟩, blind41_value F hF hk ε hε0 hkL⟩
  refine ⟨fun n F hF => ⟨_, hblind n F hF⟩, ?_, ?_, fun n F hF => ⟨_, hblind n F hF⟩⟩
  · intro n F hF
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨timeRule (fun _ => 0) (fun _ => 0), ⟨_, _, measurable_const, measurable_const, rfl⟩, ?_⟩
      rw [expectedOpt_zero, mul_zero]; exact zero_le
    · obtain ⟨hmτ, hmu⟩ := measurable_blind F hF hn (alpha41 k) (measurable_alpha41 k)
        (fun t => (alpha41_pos k hkpos t).le) (alpha41_le_half k hkpos)
      exact ⟨blindRule F (alpha41 k), ⟨_, _, hmτ, hmu, rfl⟩, (hblind n F hF).2⟩
  · intro n F hF
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨fun e x => decide ((x e).2.2 < (fun (_ : Fin 0 × Fin k) (_ : ℝ≥0) (_ : ℝ) => (0:ℝ)) e (x e).2.1 (x e).1),
        ⟨fun _ _ _ => (0:ℝ), fun _ => measurable_const, fun _ _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [expectedOpt_zero, mul_zero]; exact zero_le
    · obtain ⟨hmτ, hmu⟩ := measurable_blind F hF hn (alpha41 k) (measurable_alpha41 k)
        (fun t => (alpha41_pos k hkpos t).le) (alpha41_le_half k hkpos)
      have hu01 : ∀ r, blindTie F (alpha41 k r) ∈ Set.Icc (0:ℝ) 1 := fun r =>
        (blind_prop F hF hn (alpha41 k r) (alpha41_pos k hkpos r).le
          (lt_of_le_of_lt (alpha41_le_half k hkpos r) (by norm_num))).1
      refine ⟨_, ⟨fun _ v t => gact (fun t => blindTau F (alpha41 k t))
          (fun t => blindTie F (alpha41 k t)) v t, fun _ => measurable_gact _ _ hmτ hmu,
          fun _ v t => gact_mem _ _ v t (hu01 t), rfl⟩, ?_⟩
      exact act41_value F hF hn hk ε hε0 hkL

end CCProphetSec

namespace CCProphetSec

lemma log_inv_ge_three (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-3)) : 3 ≤ Real.log (1 / ε) := by
  rw [one_div, Real.log_inv, le_neg]
  calc Real.log ε ≤ Real.log (Real.exp (-3)) := Real.log_le_log hε0 hε
    _ = -3 := Real.log_exp _

theorem lemma41_main :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∃ k : ℕ, IsCompetitionComplexity (fun n k F D => IsBlind (alpha41 k) n k F D) ε k ∧
        (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) := by
  refine ⟨12, Real.exp (-3), by norm_num, Real.exp_pos _, ?_⟩
  intro ε ⟨hε0, hε⟩
  obtain ⟨k0, hk16, hkL, hkC⟩ := kchoice _ (log_inv_ge_three ε hε0 hε)
  obtain ⟨_, _, _, hA⟩ := achieves41 k0 hk16 ε hε0 hkL
  obtain ⟨k, hcc, hkle⟩ := cc_exists _ ε k0 (by omega) hA
  exact ⟨k, hcc, le_trans (by exact_mod_cast hkle) hkC⟩

theorem t41_of_lower (hlow : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) →
        ¬ Achieves IsTimeThreshold ε k) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      (∃ k : ℕ, IsCompetitionComplexity IsTimeThreshold ε k ∧
        c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ k ∧
        (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))) ∧
      (∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ∧
        ∃ α : ℝ → ℝ, Measurable α ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ Set.Ico (0 : ℝ) 1) ∧
          Achieves (IsBlind α) ε k) := by
  obtain ⟨c, ε1, hc, hε1, hlow⟩ := hlow
  refine ⟨c, 12, min ε1 (Real.exp (-3)), hc, by norm_num, lt_min hε1 (Real.exp_pos _), ?_⟩
  intro ε ⟨hε0, hεle⟩
  obtain ⟨k0, hk16, hkL, hkC⟩ := kchoice _ (log_inv_ge_three ε hε0 (le_trans hεle (min_le_right _ _)))
  obtain ⟨hAb, hAt, _, _⟩ := achieves41 k0 hk16 ε hε0 hkL
  refine ⟨?_, ⟨k0, by omega, hkC, alpha41 k0, measurable_alpha41 k0,
    fun t _ => alpha41_mem k0 (by omega) t, hAb⟩⟩
  obtain ⟨k, hcc, hkle⟩ := cc_exists _ ε k0 (by omega) hAt
  refine ⟨k, hcc, ?_, le_trans (by exact_mod_cast hkle) hkC⟩
  by_contra hlt; push_neg at hlt
  exact hlow ε ⟨hε0, le_trans hεle (min_le_left _ _)⟩ k hcc.1 hlt hcc.2.1

theorem tC1_of_lower (hlow : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) →
        ¬ Achieves IsActivation ε k) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∃ k : ℕ, IsCompetitionComplexity IsActivation ε k ∧
        c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ k ∧
        (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) := by
  obtain ⟨c, ε1, hc, hε1, hlow⟩ := hlow
  refine ⟨c, 12, min ε1 (Real.exp (-3)), hc, by norm_num, lt_min hε1 (Real.exp_pos _), ?_⟩
  intro ε ⟨hε0, hεle⟩
  obtain ⟨k0, hk16, hkL, hkC⟩ := kchoice _ (log_inv_ge_three ε hε0 (le_trans hεle (min_le_right _ _)))
  obtain ⟨_, _, hAa, _⟩ := achieves41 k0 hk16 ε hε0 hkL
  obtain ⟨k, hcc, hkle⟩ := cc_exists _ ε k0 (by omega) hAa
  refine ⟨k, hcc, ?_, le_trans (by exact_mod_cast hkle) hkC⟩
  by_contra hlt; push_neg at hlt
  exact hlow ε ⟨hε0, le_trans hεle (min_le_left _ _)⟩ k hcc.1 hlt hcc.2.1

end CCProphetSec



open MeasureTheory
open scoped NNReal

open CCProphetSec in
theorem solution :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      (∃ k : ℕ, IsCompetitionComplexity IsTimeThreshold ε k ∧
        c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ k ∧
        (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))) ∧
      (∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ∧
        ∃ α : ℝ → ℝ, Measurable α ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ Set.Ico (0 : ℝ) 1) ∧
          Achieves (IsBlind α) ε k) :=
  t41_of_lower lemma_4_2

