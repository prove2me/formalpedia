-- Prove2me | solution 1 for SampQueryLB.LSISampling.theorem_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T13:22:59.088836+00:00
-- url     : https://prove2.me/submissions/8e171e3d-de4a-4b08-af06-7ae08d91323a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_62.hex_14.Thm_SampQueryLB_LSISampling_basic_properties
import Theorems.hex_5a.hex_9b.Thm_SampQueryLB_LSISampling_lemma_8_4
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
import Theorems.hex_01.hex_e2.Thm_SampQueryLB_LSISampling_lemma_8_6
import Theorems.hex_ad.hex_5c.Thm_SampQueryLB_LSISampling_corollary_8_11
import Theorems.hex_a2.hex_71.Thm_SampQueryLB_LSISampling_theorem_10

/-!
# Theorem 9 — lower bound for sampling smooth targets with a log-Sobolev inequality

Reduction to the results on the hidden-cap family `V_u`:

* `basic_properties` — `V_u` is smooth and `π_u` is the target of `V_u`;
* `lemma_8_4` — `V_u` is even, `V_u(0) = 0`, `V_u ≥ ‖x‖²/2`, the origin is the strict minimizer,
  `‖∇²V_u‖ ≤ C_L t²`;
* `lemma_8_5` — `c₋ e^{-t²/2}/t ≤ p_d(t) ≤ c₊ e^{-t²/2}/t`;
* `lemma_8_6` — `γ₀` is `3.1`-warm for `π_u`;
* `theorem_10` — `π_u` satisfies `LSI(c_LS p_d(t) t²)`;
* `corollary_8_11` — `sup_u E N_u ≥ 1/(50 p_d(t))`.

The cap parameter `t ≥ 4` is chosen with `e^{-t²/2}/t = a₀ α / L`, and the family is rescaled:
`W_u(z) = V_u(b z)` with `b² = L/(C_L t²)`. The target of `W_u` is the image of `π_u` under
`x ↦ x/b`, the warm start is the image of `γ₀`, and an algorithm for `W_u` is turned into one for
`V_u` with the same numbers of queries.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.SmoothLSI

open SampQueryLB.LSISampling

variable {d : ℕ}

/-! ## The run of an algorithm on a fixed potential -/

theorem history_succ (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ) (t : ℕ) :
    A.history V x w (t + 1) = fun i : Fin (t + 1) =>
      if h : (i : ℕ) < t then A.history V x w t ⟨i, h⟩
      else (A.query t ((x, w), A.history V x w t),
        firstOrderReply V (A.query t ((x, w), A.history V x w t))) := rfl

/-- The output of a run that stops for the first time after `n` rounds. -/
theorem output_eq_of_firstStop (A : WarmAlgorithm d) {V : Point d → ℝ} {p : Point d × ℝ} {n : ℕ}
    (h1 : A.Stops V p.1 p.2 n) (h2 : ∀ k < n, ¬A.Stops V p.1 p.2 k) :
    A.output V p.1 p.2 = A.out n (p, A.history V p.1 p.2 n) := by
  classical
  have hex : ∃ t, A.Stops V p.1 p.2 t := ⟨n, h1⟩
  have hfind : Nat.find hex = n := (Nat.find_eq_iff hex).mpr ⟨h1, h2⟩
  unfold WarmAlgorithm.output
  rw [dif_pos hex, hfind]

theorem output_eq_zero (A : WarmAlgorithm d) {V : Point d → ℝ} {p : Point d × ℝ}
    (h : ¬∃ t, A.Stops V p.1 p.2 t) : A.output V p.1 p.2 = 0 := by
  classical
  unfold WarmAlgorithm.output
  rw [dif_neg h]

/-- The oracle of a measurable potential is Borel. -/
theorem measurable_firstOrderReply {V : Point d → ℝ} (hV : Measurable V) :
    Measurable (firstOrderReply V) := by
  unfold firstOrderReply
  refine hV.prodMk ?_
  have h : gradient V = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ V x) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.measurable.comp (measurable_fderiv ℝ V)

theorem measurable_history (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) (k : ℕ) :
    Measurable (fun p : Point d × ℝ => A.history V p.1 p.2 k) := by
  induction k with
  | zero => exact measurable_pi_iff.mpr fun i => i.elim0
  | succ k ih =>
    have hq : Measurable (fun p : Point d × ℝ => A.query k (p, A.history V p.1 p.2 k)) :=
      (A.query_measurable k).comp (measurable_id.prodMk ih)
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : (i : ℕ) < k
    · have e : (fun p : Point d × ℝ => A.history V p.1 p.2 (k + 1) i) =
          fun p => A.history V p.1 p.2 k ⟨i, hi⟩ := by
        funext p
        rw [history_succ]
        exact dif_pos hi
      rw [e]
      exact (measurable_pi_apply _).comp ih
    · have e : (fun p : Point d × ℝ => A.history V p.1 p.2 (k + 1) i) =
          fun p => (A.query k (p, A.history V p.1 p.2 k),
            firstOrderReply V (A.query k (p, A.history V p.1 p.2 k))) := by
        funext p
        rw [history_succ]
        exact dif_neg hi
      rw [e]
      exact hq.prodMk (hR.comp hq)

theorem measurableSet_stops (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) (k : ℕ) :
    MeasurableSet {p : Point d × ℝ | A.Stops V p.1 p.2 k} :=
  (measurable_id.prodMk (measurable_history A hR k)) (A.stop_measurable k)

/-- The randomness for which the run stops for the first time after `n` rounds. -/
def firstStop (A : WarmAlgorithm d) (V : Point d → ℝ) (n : ℕ) : Set (Point d × ℝ) :=
  {p | A.Stops V p.1 p.2 n ∧ ∀ k < n, ¬A.Stops V p.1 p.2 k}

theorem measurableSet_firstStop (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) (n : ℕ) : MeasurableSet (firstStop A V n) := by
  have e : firstStop A V n = {p : Point d × ℝ | A.Stops V p.1 p.2 n} ∩
      ⋂ k ∈ Finset.range n, {p : Point d × ℝ | A.Stops V p.1 p.2 k}ᶜ := by
    ext p
    simp [firstStop]
  rw [e]
  exact (measurableSet_stops A hR n).inter
    (Finset.measurableSet_biInter _ fun k _ => (measurableSet_stops A hR k).compl)

/-- The output is a measurable function of the initial sample and the seed. -/
theorem measurable_output (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) :
    Measurable (fun p : Point d × ℝ => A.output V p.1 p.2) := by
  intro S hS
  have hout : ∀ n, Measurable (fun p : Point d × ℝ => A.out n (p, A.history V p.1 p.2 n)) :=
    fun n => (A.out_measurable n).comp (measurable_id.prodMk (measurable_history A hR n))
  have e : (fun p : Point d × ℝ => A.output V p.1 p.2) ⁻¹' S =
      (⋃ n : ℕ, firstStop A V n ∩
          (fun p : Point d × ℝ => A.out n (p, A.history V p.1 p.2 n)) ⁻¹' S) ∪
        ((⋂ n : ℕ, {p : Point d × ℝ | A.Stops V p.1 p.2 n}ᶜ) ∩
          {_p : Point d × ℝ | (0 : Point d) ∈ S}) := by
    ext p
    constructor
    · intro hp
      have hp' : A.output V p.1 p.2 ∈ S := hp
      by_cases hex : ∃ n, A.Stops V p.1 p.2 n
      · left
        classical
        have h1 := Nat.find_spec hex
        have h2 : ∀ k < Nat.find hex, ¬A.Stops V p.1 p.2 k := fun k hk => Nat.find_min hex hk
        rw [output_eq_of_firstStop A h1 h2] at hp'
        exact Set.mem_iUnion.mpr ⟨Nat.find hex, ⟨h1, h2⟩, hp'⟩
      · right
        rw [output_eq_zero A hex] at hp'
        exact ⟨Set.mem_iInter.mpr fun n hn => hex ⟨n, hn⟩, hp'⟩
    · rintro (hp | ⟨hp1, hp2⟩)
      · obtain ⟨n, ⟨h1, h2⟩, h3⟩ := Set.mem_iUnion.mp hp
        show A.output V p.1 p.2 ∈ S
        rw [output_eq_of_firstStop A h1 h2]
        exact h3
      · show A.output V p.1 p.2 ∈ S
        have hne : ¬∃ n, A.Stops V p.1 p.2 n := fun ⟨n, hn⟩ => Set.mem_iInter.mp hp1 n hn
        rw [output_eq_zero A hne]
        exact hp2
  rw [e]
  exact (MeasurableSet.iUnion fun n => (measurableSet_firstStop A hR n).inter (hout n hS)).union
    ((MeasurableSet.iInter fun n => (measurableSet_stops A hR n).compl).inter
      (MeasurableSet.const _))

theorem seedLaw_isProbabilityMeasure : IsProbabilityMeasure seedLaw := by
  constructor
  unfold seedLaw
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-! ## Rescaling a potential and an algorithm -/

/-- The rescaled potential `z ↦ V (b z)`. -/
def scalePot (b : ℝ) (V : Point d → ℝ) : Point d → ℝ := fun z => V (b • z)

theorem gradient_scalePot {b : ℝ} {V : Point d → ℝ} (hV : Differentiable ℝ V) (z : Point d) :
    gradient (scalePot b V) z = b • gradient V (b • z) := by
  have h1 : HasFDerivAt (fun z : Point d => b • z) (b • ContinuousLinearMap.id ℝ (Point d)) z :=
    (hasFDerivAt_id z).const_smul b
  have h2 : HasFDerivAt V (fderiv ℝ V (b • z)) (b • z) := (hV (b • z)).hasFDerivAt
  have h3 : HasFDerivAt (scalePot b V)
      ((fderiv ℝ V (b • z)).comp (b • ContinuousLinearMap.id ℝ (Point d))) z := h2.comp z h1
  have e : (InnerProductSpace.toDual ℝ (Point d)) (b • gradient V (b • z)) =
      (fderiv ℝ V (b • z)).comp (b • ContinuousLinearMap.id ℝ (Point d)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [gradient]
  have h4 : HasGradientAt (scalePot b V) (b • gradient V (b • z)) z := by
    rw [hasGradientAt_iff_hasFDerivAt, e]
    exact h3
  exact h4.gradient

/-- Transport of a history of the rescaled algorithm to a history of the original one. -/
noncomputable def histMap (b : ℝ) {t : ℕ} (h : Hist d t) : Hist d t :=
  fun i => (b⁻¹ • (h i).1, ((h i).2.1, b • (h i).2.2))

theorem measurable_histMap (b : ℝ) (t : ℕ) : Measurable (histMap (d := d) b (t := t)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hi : Measurable fun h : Hist d t => h i := measurable_pi_apply i
  exact (hi.fst.const_smul b⁻¹).prodMk (hi.snd.fst.prodMk (hi.snd.snd.const_smul b))

/-- Transport of the input of a round. -/
noncomputable def inMap (b : ℝ) {t : ℕ} (p : (Point d × ℝ) × Hist d t) : (Point d × ℝ) × Hist d t :=
  ((b⁻¹ • p.1.1, p.1.2), histMap b p.2)

theorem measurable_inMap (b : ℝ) (t : ℕ) : Measurable (inMap (d := d) b (t := t)) :=
  ((measurable_fst.fst.const_smul b⁻¹).prodMk measurable_fst.snd).prodMk
    ((measurable_histMap b t).comp measurable_snd)

/-- The algorithm for `V` obtained from an algorithm `A` for `z ↦ V (b z)`: each query `z` of
`A` is answered by the query `b z`, and the output is multiplied by `b`. -/
noncomputable def rescale (A : WarmAlgorithm d) (b : ℝ) : WarmAlgorithm d where
  query := fun t p => b • A.query t (inMap b p)
  stop := fun t => inMap b ⁻¹' A.stop t
  out := fun t p => b • A.out t (inMap b p)
  query_measurable := fun t => ((A.query_measurable t).comp (measurable_inMap b t)).const_smul b
  stop_measurable := fun t => measurable_inMap b t (A.stop_measurable t)
  out_measurable := fun t => ((A.out_measurable t).comp (measurable_inMap b t)).const_smul b

theorem rescale_history (A : WarmAlgorithm d) {b : ℝ} (hb : b ≠ 0) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (x : Point d) (w : ℝ) (t : ℕ) :
    histMap b ((rescale A b).history V x w t) = A.history (scalePot b V) (b⁻¹ • x) w t := by
  induction t with
  | zero =>
    funext i
    exact i.elim0
  | succ t ih =>
    have hq : (rescale A b).query t ((x, w), (rescale A b).history V x w t) =
        b • A.query t ((b⁻¹ • x, w), A.history (scalePot b V) (b⁻¹ • x) w t) := by
      show b • A.query t (inMap b ((x, w), (rescale A b).history V x w t)) = _
      unfold inMap
      simp only
      rw [ih]
    funext i
    rw [history_succ A]
    unfold histMap
    rw [history_succ (rescale A b)]
    by_cases hi : (i : ℕ) < t
    · simp only [dif_pos hi]
      rw [← ih]
      rfl
    · simp only [dif_neg hi]
      rw [hq]
      unfold firstOrderReply
      simp only
      rw [gradient_scalePot hV, inv_smul_smul₀ hb]
      rfl

theorem rescale_stops (A : WarmAlgorithm d) {b : ℝ} (hb : b ≠ 0) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (x : Point d) (w : ℝ) (t : ℕ) :
    (rescale A b).Stops V x w t ↔ A.Stops (scalePot b V) (b⁻¹ • x) w t := by
  unfold WarmAlgorithm.Stops
  show inMap b ((x, w), (rescale A b).history V x w t) ∈ A.stop t ↔ _
  unfold inMap
  simp only
  rw [rescale_history A hb hV]

theorem rescale_numQueries (A : WarmAlgorithm d) {b : ℝ} (hb : b ≠ 0) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (x : Point d) (w : ℝ) :
    (rescale A b).numQueries V x w = A.numQueries (scalePot b V) (b⁻¹ • x) w := by
  classical
  unfold WarmAlgorithm.numQueries
  by_cases hex : ∃ t, A.Stops (scalePot b V) (b⁻¹ • x) w t
  · have hex' : ∃ t, (rescale A b).Stops V x w t := by
      obtain ⟨t, ht⟩ := hex
      exact ⟨t, (rescale_stops A hb hV x w t).mpr ht⟩
    rw [dif_pos hex, dif_pos hex']
    congr 1
    exact Nat.find_congr' (rescale_stops A hb hV x w _)
  · have hex' : ¬∃ t, (rescale A b).Stops V x w t := fun ⟨t, ht⟩ =>
      hex ⟨t, (rescale_stops A hb hV x w t).mp ht⟩
    rw [dif_neg hex, dif_neg hex']

theorem rescale_output (A : WarmAlgorithm d) {b : ℝ} (hb : b ≠ 0) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (x : Point d) (w : ℝ) :
    (rescale A b).output V x w = b • A.output (scalePot b V) (b⁻¹ • x) w := by
  classical
  by_cases hex : ∃ t, A.Stops (scalePot b V) (b⁻¹ • x) w t
  · have h1 := Nat.find_spec hex
    have h2 : ∀ k < Nat.find hex, ¬A.Stops (scalePot b V) (b⁻¹ • x) w k :=
      fun k hk => Nat.find_min hex hk
    have h3 := output_eq_of_firstStop A (p := (b⁻¹ • x, w)) h1 h2
    have h4 := output_eq_of_firstStop (rescale A b) (p := (x, w))
      ((rescale_stops A hb hV x w _).mpr h1)
      (fun k hk h => h2 k hk ((rescale_stops A hb hV x w k).mp h))
    simp only at h3 h4
    rw [h3, h4]
    show b • A.out _ (inMap b ((x, w), (rescale A b).history V x w _)) = _
    unfold inMap
    simp only
    rw [rescale_history A hb hV]
  · have hex' : ¬∃ t, (rescale A b).Stops V x w t := fun ⟨t, ht⟩ =>
      hex ⟨t, (rescale_stops A hb hV x w t).mp ht⟩
    have h3 := output_eq_zero A (p := (b⁻¹ • x, w)) hex
    have h4 := output_eq_zero (rescale A b) (p := (x, w)) hex'
    simp only at h3 h4
    rw [h3, h4, smul_zero]

/-! ## The laws of the rescaled run -/

/-- The change of variables `(x, ω) ↦ (x / b, ω)` on the randomness. -/
noncomputable def seedEquiv (b : ℝ) (hb : b ≠ 0) : Point d × ℝ ≃ᵐ Point d × ℝ :=
  (MeasurableEquiv.smul₀ b⁻¹ (inv_ne_zero hb)).prodCongr (MeasurableEquiv.refl ℝ)

theorem seedEquiv_apply (b : ℝ) (hb : b ≠ 0) (p : Point d × ℝ) :
    seedEquiv b hb p = (b⁻¹ • p.1, p.2) := rfl

theorem map_prod_seedLaw (ν₀ : Measure (Point d)) [SFinite ν₀] (b : ℝ) (hb : b ≠ 0) :
    (ν₀.map (fun x : Point d => b⁻¹ • x)).prod seedLaw = (ν₀.prod seedLaw).map (seedEquiv b hb) := by
  have := seedLaw_isProbabilityMeasure
  have h := Measure.map_prod_map ν₀ seedLaw (measurable_const_smul (b⁻¹ : ℝ) (α := Point d))
    (measurable_id (α := ℝ))
  rw [Measure.map_id] at h
  rw [h]
  rfl

theorem rescale_expectedQueries (A : WarmAlgorithm d) {b : ℝ} (hb : b ≠ 0) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (ν₀ : Measure (Point d)) [SFinite ν₀] :
    expectedQueries (rescale A b) V ν₀ =
      expectedQueries A (scalePot b V) (ν₀.map (fun x : Point d => b⁻¹ • x)) := by
  unfold expectedQueries
  rw [map_prod_seedLaw ν₀ b hb, lintegral_map_equiv]
  refine lintegral_congr fun p => ?_
  rw [rescale_numQueries A hb hV, seedEquiv_apply]

theorem rescale_finiteQueriesAS (A : WarmAlgorithm d) {b : ℝ} (hb : b ≠ 0) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (ν₀ : Measure (Point d)) [SFinite ν₀]
    (h : FiniteQueriesAS A (scalePot b V) (ν₀.map (fun x : Point d => b⁻¹ • x))) :
    FiniteQueriesAS (rescale A b) V ν₀ := by
  unfold FiniteQueriesAS at h ⊢
  rw [map_prod_seedLaw ν₀ b hb, MeasurableEquiv.map_apply] at h
  rw [← h]
  congr 1
  ext p
  show (rescale A b).numQueries V p.1 p.2 = ⊤ ↔
    A.numQueries (scalePot b V) (seedEquiv b hb p).1 (seedEquiv b hb p).2 = ⊤
  rw [rescale_numQueries A hb hV, seedEquiv_apply]

theorem rescale_outputLaw (A : WarmAlgorithm d) {b : ℝ} (hb : b ≠ 0) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (ν₀ : Measure (Point d)) [SFinite ν₀] :
    outputLaw (rescale A b) V ν₀ =
      (outputLaw A (scalePot b V) (ν₀.map (fun x : Point d => b⁻¹ • x))).map
        (fun x : Point d => b • x) := by
  have hW : Measurable (scalePot b V) :=
    hV.continuous.measurable.comp (measurable_const_smul b)
  have hout := measurable_output A (measurable_firstOrderReply hW)
  unfold outputLaw
  rw [map_prod_seedLaw ν₀ b hb, Measure.map_map hout (seedEquiv b hb).measurable,
    Measure.map_map (measurable_const_smul b) (hout.comp (seedEquiv b hb).measurable)]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [rescale_output A hb hV, seedEquiv_apply]

theorem tvAtMost_map {μ₁ μ₂ : Measure (Point d)} {ε : ℝ} (h : TVAtMost μ₁ μ₂ ε)
    {f : Point d → Point d} (hf : Measurable f) : TVAtMost (μ₁.map f) (μ₂.map f) ε := by
  intro s hs
  rw [map_measureReal_apply hf hs, map_measureReal_apply hf hs]
  exact h _ (hf hs)

theorem tvAtMost_mono {μ₁ μ₂ : Measure (Point d)} {ε ε' : ℝ} (h : TVAtMost μ₁ μ₂ ε)
    (hε : ε ≤ ε') : TVAtMost μ₁ μ₂ ε' := fun s hs => (h s hs).trans hε

/-! ## The Gibbs measure of a rescaled potential -/

/-- The factor by which `z ↦ b z` scales Lebesgue integrals. -/
noncomputable def volScale (d : ℕ) (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(b ^ Module.finrank ℝ (Point d))⁻¹|

theorem volScale_ne_zero {b : ℝ} (hb : b ≠ 0) : volScale d b ≠ 0 := by
  unfold volScale
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hb))

theorem volScale_ne_top (b : ℝ) : volScale d b ≠ ⊤ := ENNReal.ofReal_ne_top

theorem lintegral_comp_smul_eq {b : ℝ} (hb : b ≠ 0) (F : Point d → ℝ≥0∞) :
    ∫⁻ z, F (b • z) = volScale d b * ∫⁻ x, F x := by
  have h := Measure.map_addHaar_smul (volume : Measure (Point d)) hb
  have h2 : ∫⁻ x, F x ∂(Measure.map (MeasurableEquiv.smul₀ b hb) (volume : Measure (Point d))) =
      ∫⁻ z, F (MeasurableEquiv.smul₀ b hb z) := lintegral_map_equiv F _
  have h3 : (⇑(MeasurableEquiv.smul₀ b hb) : Point d → Point d) = fun z => b • z := rfl
  rw [h3, h, lintegral_smul_measure, smul_eq_mul] at h2
  exact h2.symm

theorem partition_scalePot {b : ℝ} (hb : b ≠ 0) (V : Point d → ℝ) :
    partition (scalePot b V) = volScale d b * partition V :=
  lintegral_comp_smul_eq hb (gibbsDensity V)

theorem withDensity_scalePot {b : ℝ} (hb : b ≠ 0) (V : Point d → ℝ) :
    volume.withDensity (gibbsDensity (scalePot b V)) =
      volScale d b • (volume.withDensity (gibbsDensity V)).map (fun x : Point d => b⁻¹ • x) := by
  ext s hs
  have hpre : MeasurableSet ((fun x : Point d => b⁻¹ • x) ⁻¹' s) := measurable_const_smul b⁻¹ hs
  rw [withDensity_apply _ hs, Measure.smul_apply, Measure.map_apply (measurable_const_smul b⁻¹) hs,
    withDensity_apply _ hpre, ← lintegral_indicator hs, ← lintegral_indicator hpre, smul_eq_mul,
    ← lintegral_comp_smul_eq hb]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s
  · have hz' : b • z ∈ (fun x : Point d => b⁻¹ • x) ⁻¹' s := by
      show b⁻¹ • b • z ∈ s
      rwa [inv_smul_smul₀ hb]
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    rfl
  · have hz' : b • z ∉ (fun x : Point d => b⁻¹ • x) ⁻¹' s := by
      intro h
      apply hz
      have h' : b⁻¹ • b • z ∈ s := h
      rwa [inv_smul_smul₀ hb] at h'
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']

/-- The target of `z ↦ V (b z)` is the image of the target of `V` under `x ↦ x / b`. -/
theorem gibbs_scalePot {b : ℝ} (hb : b ≠ 0) (V : Point d → ℝ) :
    gibbs (scalePot b V) = (gibbs V).map (fun x : Point d => b⁻¹ • x) := by
  unfold gibbs
  rw [partition_scalePot hb, withDensity_scalePot hb, Measure.map_smul, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl (volScale_ne_zero hb)) (Or.inl (volScale_ne_top b)), mul_right_comm,
    ENNReal.inv_mul_cancel (volScale_ne_zero hb) (volScale_ne_top b), one_mul]

theorem map_gibbs_scalePot {b : ℝ} (hb : b ≠ 0) (V : Point d → ℝ) :
    (gibbs (scalePot b V)).map (fun x : Point d => b • x) = gibbs V := by
  rw [gibbs_scalePot hb, Measure.map_map (measurable_const_smul b) (measurable_const_smul b⁻¹)]
  have h : ((fun x : Point d => b • x) ∘ fun x : Point d => b⁻¹ • x) = id := by
    funext x
    simp [smul_inv_smul₀ hb]
  rw [h, Measure.map_id]

/-! ## Scaling of the log-Sobolev inequality and of the warm start -/

theorem energy_nonneg (μ : Measure (Point d)) (f : Point d → ℝ) : 0 ≤ energy μ f :=
  integral_nonneg fun x => by positivity

theorem satisfiesLSI_mono {μ : Measure (Point d)} {α α' : ℝ} (h : SatisfiesLSI μ α')
    (hα : 0 < α) (hle : α ≤ α') : SatisfiesLSI μ α := by
  intro f hf hfc
  refine (h f hf hfc).trans (mul_le_mul_of_nonneg_right ?_ (energy_nonneg μ f))
  exact div_le_div_of_nonneg_left (by norm_num) hα hle

theorem ent_map_smul (μ : Measure (Point d)) {c : ℝ} (hc : c ≠ 0) (g : Point d → ℝ) :
    ent (μ.map (fun x : Point d => c • x)) g = ent μ (fun x => g (c • x)) := by
  have h : ∀ F : Point d → ℝ,
      ∫ y, F y ∂(μ.map (fun x : Point d => c • x)) = ∫ x, F (c • x) ∂μ :=
    fun F => integral_map_equiv (MeasurableEquiv.smul₀ c hc) F
  unfold ent
  rw [h, h]

theorem satisfiesLSI_map_smul {μ : Measure (Point d)} {α₀ : ℝ} (h : SatisfiesLSI μ α₀) {c : ℝ}
    (hc : c ≠ 0) : SatisfiesLSI (μ.map (fun x : Point d => c • x)) (α₀ / c ^ 2) := by
  intro g hg hgc
  have hf : ContDiff ℝ ∞ (scalePot c g) := hg.comp (contDiff_const_smul c)
  have hfc : HasCompactSupport (scalePot c g) :=
    hgc.comp_homeomorph (Homeomorph.smulOfNeZero c hc)
  have h1 := h (scalePot c g) hf hfc
  have h2 : ent (μ.map (fun x : Point d => c • x)) (fun x => g x ^ 2) =
      ent μ (fun x => scalePot c g x ^ 2) := ent_map_smul μ hc _
  have h3 : energy μ (scalePot c g) = c ^ 2 * energy (μ.map (fun x : Point d => c • x)) g := by
    have h4 : ∫ y, ‖gradient g y‖ ^ 2 ∂(μ.map (fun x : Point d => c • x)) =
        ∫ x, ‖gradient g (c • x)‖ ^ 2 ∂μ :=
      integral_map_equiv (MeasurableEquiv.smul₀ c hc) (fun y => ‖gradient g y‖ ^ 2)
    unfold energy
    rw [h4, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ‖gradient (scalePot c g) x‖ ^ 2 = c ^ 2 * ‖gradient g (c • x)‖ ^ 2
    rw [gradient_scalePot (hg.differentiable (by simp)), norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
  rw [h2]
  calc ent μ (fun x => scalePot c g x ^ 2) ≤ 2 / α₀ * energy μ (scalePot c g) := h1
    _ = 2 / (α₀ / c ^ 2) * energy (μ.map (fun x : Point d => c • x)) g := by
        rw [h3, div_div_eq_mul_div]
        ring

theorem isWarm_map_smul {ν π : Measure (Point d)} [SigmaFinite ν] [SigmaFinite π] {M : ℝ}
    (h : IsWarm ν π M) {c : ℝ} (hc : c ≠ 0) :
    IsWarm (ν.map (fun x : Point d => c • x)) (π.map (fun x : Point d => c • x)) M := by
  obtain ⟨hac, hM⟩ := h
  have he : MeasurableEmbedding (fun x : Point d => c • x) :=
    (MeasurableEquiv.smul₀ c hc).measurableEmbedding
  refine ⟨hac.map (measurable_const_smul c), ?_⟩
  have h1 := he.rnDeriv_map ν π
  rw [ae_map_iff (measurable_const_smul c).aemeasurable
    (measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const)]
  filter_upwards [h1, hM] with x hx1 hx2
  rw [hx1]
  exact hx2

theorem isWarm_mono {ν π : Measure (Point d)} {M M' : ℝ} (h : IsWarm ν π M) (hM : M ≤ M') :
    IsWarm ν π M' :=
  ⟨h.1, h.2.mono fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hM)⟩

/-! ## Integrability, smoothness and the gradient of a rescaled potential -/

theorem integrable_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point d => Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  positivity

theorem integrableGibbs_scalePot {b : ℝ} (hb : 0 < b) {V : Point d → ℝ} (hVc : Continuous V)
    (hlow : ∀ x, ‖x‖ ^ 2 / 2 ≤ V x) : IntegrableGibbs (scalePot b V) := by
  unfold IntegrableGibbs
  have hcont : Continuous (scalePot b V) := hVc.comp (continuous_const_smul b)
  refine (integrable_exp_neg_sq d (b := b ^ 2 / 2) (by positivity)).mono'
    (Real.continuous_exp.comp hcont.neg).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have h := hlow (b • z)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb] at h
  show -V (b • z) ≤ -(b ^ 2 / 2) * ‖z‖ ^ 2
  nlinarith

/-- A bound on the derivative of the gradient gives the Lipschitz constant of the gradient of the
rescaled potential. -/
theorem lSmooth_scalePot {b K : ℝ} (hb : 0 < b) {V : Point d → ℝ} (hV : ContDiff ℝ ∞ V)
    (hK : ∀ x, ‖fderiv ℝ (gradient V) x‖ ≤ K) : LSmooth (scalePot b V) (b ^ 2 * K) := by
  have hgrad : gradient V = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ V x) :=
    rfl
  have hdiff : Differentiable ℝ (gradient V) := by
    rw [hgrad]
    have h1 : ContDiff ℝ ∞ (fderiv ℝ V) := hV.fderiv_right (by simp)
    exact ((InnerProductSpace.toDual ℝ (Point d)).symm.toContinuousLinearEquiv.contDiff.comp
      h1).differentiable (by simp)
  have hlip : ∀ x y : Point d, ‖gradient V x - gradient V y‖ ≤ K * ‖x - y‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hdiff z).differentiableWithinAt.mono
      (Set.subset_univ _) |>.differentiableAt Filter.univ_mem) (fun z _ => hK z) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
  intro x y
  rw [gradient_scalePot (hV.differentiable (by simp)), gradient_scalePot (hV.differentiable (by simp)),
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  have h := hlip (b • x) (b • y)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb] at h
  calc b * ‖gradient V (b • x) - gradient V (b • y)‖ ≤ b * (K * (b * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h hb.le
    _ = b ^ 2 * K * ‖x - y‖ := by ring

/-! ## The base measure is a centered Gaussian -/

theorem exp_neg_baseB (d : ℕ) :
    (fun x : Point d => Real.exp (-baseB d x)) = fun x => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) := by
  funext x
  unfold baseB
  rw [neg_mul]

theorem partition_baseB (d : ℕ) :
    partition (baseB d) =
      ENNReal.ofReal ((Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2)) := by
  have hI : Integrable (fun x : Point d => Real.exp (-baseB d x)) := by
    rw [exp_neg_baseB]
    exact integrable_exp_neg_sq d (by norm_num)
  have h : ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) = partition (baseB d) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    rfl
  rw [← h, exp_neg_baseB, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2) := by
    positivity
  have h0 : partition (baseB d) ≠ 0 := by
    rw [partition_baseB]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : partition (baseB d) ≠ ⊤ := by
    rw [partition_baseB]
    exact ENNReal.ofReal_ne_top
  constructor
  unfold gamma0 gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem integral_gamma0 (F : Point d → ℂ) :
    ∫ x, F x ∂(gamma0 d) = ((partition (baseB d))⁻¹).toReal •
      ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • F x := by
  have hmeas : Measurable (gibbsDensity (baseB d)) := by
    unfold gibbsDensity baseB
    fun_prop
  unfold gamma0 gibbs
  rw [integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (Real.exp (-baseB d x))).toReal • F x = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  unfold baseB
  simp only [neg_mul]

theorem charFun_gamma0_aux (t : Point d) :
    ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I) =
      (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Point d) (b := (3 / 4 : ℂ))
    (by norm_num) Complex.I t
  have e1 : (fun x : Point d =>
      Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I)) =
      fun v : Point d => Complex.exp (-(3 / 4 : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := by
    funext x
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 1
    push_cast
    ring
  rw [e1, h]
  congr 2
  rw [Complex.I_sq]
  push_cast
  ring

theorem charFun_gamma0 (t : Point d) :
    charFun (gamma0 d) t = Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have hP := gamma0_isProbabilityMeasure d
  have key : ∀ s : Point d, charFun (gamma0 d) s =
      (((partition (baseB d))⁻¹).toReal : ℂ) *
        (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖s‖ ^ 2 / 3 : ℝ)) := by
    intro s
    rw [charFun_apply, integral_gamma0, charFun_gamma0_aux, Complex.real_smul, mul_assoc]
  have h0 := key 0
  rw [charFun_zero, probReal_univ] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_one] at h0
  rw [key t, ← h0, one_mul]

theorem gamma0_eq_map_stdGaussian (d : ℕ) :
    gamma0 d = (stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x) := by
  have hP := gamma0_isProbabilityMeasure d
  have hP2 : IsProbabilityMeasure
      ((stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x)) :=
    Measure.isProbabilityMeasure_map (measurable_const_smul _).aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hn : ‖Real.sqrt (2 / 3) • t‖ ^ 2 = 2 / 3 * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num)]
  rw [charFun_gamma0, charFun_map_smul, charFun_stdGaussian]
  congr 1
  rw [← Complex.ofReal_pow, hn]
  push_cast
  ring

theorem isGaussian_map_smul (μ : Measure (Point d)) [IsGaussian μ] (c : ℝ) :
    IsGaussian (μ.map (fun x : Point d => c • x)) := by
  have h : IsGaussian (μ.map (c • ContinuousLinearMap.id ℝ (Point d))) := inferInstance
  exact h

/-- The image of `γ₀` under `x ↦ c x` is a Gaussian measure. -/
theorem warmStart_isGaussian (d : ℕ) (c : ℝ) :
    IsGaussian ((gamma0 d).map (fun x : Point d => c • x)) := by
  rw [gamma0_eq_map_stdGaussian]
  have := isGaussian_map_smul (stdGaussian (Point d)) (Real.sqrt (2 / 3))
  exact isGaussian_map_smul _ c

theorem integral_id_map_smul (μ : Measure (Point d)) (c : ℝ) :
    ∫ x, x ∂(μ.map (fun x : Point d => c • x)) = c • ∫ x, x ∂μ := by
  have h := integral_map (μ := μ) (measurable_const_smul c).aemeasurable
    (f := fun x : Point d => x) measurable_id.aestronglyMeasurable
  rw [h, integral_smul]

theorem integral_id_gamma0 (d : ℕ) : ∫ x, x ∂(gamma0 d) = 0 := by
  rw [gamma0_eq_map_stdGaussian, integral_id_map_smul, integral_id_stdGaussian, smul_zero]

/-- The image of `γ₀` under `x ↦ c x` has mean zero. -/
theorem warmStart_meanZero (d : ℕ) (c : ℝ) :
    MeanZero ((gamma0 d).map (fun x : Point d => c • x)) := by
  have hG := warmStart_isGaussian d c
  refine ⟨IsGaussian.integrable_id, ?_⟩
  rw [integral_id_map_smul, integral_id_gamma0, smul_zero]

/-! ## A mollifier and a radial cutoff -/

theorem exists_mollifier : ∃ ϱ : ℝ → ℝ, IsMollifier ϱ := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hr : φ.rOut = 1 / 2 := rfl
  refine ⟨φ.normed volume, ⟨φ.contDiff_normed, fun v => φ.nonneg_normed v,
    fun v => φ.normed_neg v, ?_, φ.integral_normed⟩⟩
  rw [φ.tsupport_normed_eq, hr]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  have h := abs_le.mp hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem exists_radialCutoff : ∃ χ : ℝ → ℝ, IsRadialCutoff χ := by
  let φ : ContDiffBump (33 / 40 : ℝ) := ⟨1 / 5, 3 / 10, by norm_num, by norm_num⟩
  have hrOut : φ.rOut = 3 / 10 := rfl
  have hrIn : φ.rIn = 1 / 5 := rfl
  refine ⟨φ, ⟨φ.contDiff, fun r => ⟨φ.nonneg, φ.le_one⟩, ?_, ?_⟩⟩
  · rw [φ.tsupport_eq, hrOut]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have h := abs_le.mp hx
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro r hr
    refine φ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, hrIn, abs_le]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-! ## The choice of the cap parameter -/

theorem exists_cap_parameter {a κ : ℝ} (ha : 1 ≤ a) (hκ : 4 * Real.exp 8 * a ≤ κ) :
    ∃ t : ℝ, 4 ≤ t ∧ Real.exp (-t ^ 2 / 2) / t = a / κ ∧ t ^ 2 ≤ 2 * Real.log κ := by
  have ha0 : 0 < a := by linarith
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hT4 : (4 : ℝ) ≤ max 4 (κ / a) := le_max_left _ _
  have hT0 : (0 : ℝ) < max 4 (κ / a) := by linarith
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t ^ 2 / 2) / t) (Set.Icc 4 (max 4 (κ / a))) := by
    refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => ?_
    have h := ht.1
    exact ne_of_gt (by linarith)
  have h4 : a / κ ≤ Real.exp (-(4 : ℝ) ^ 2 / 2) / 4 := by
    have e : (-(4 : ℝ) ^ 2 / 2) = -8 := by norm_num
    have h8 := Real.exp_pos 8
    rw [e, Real.exp_neg, div_le_div_iff₀ hκ0 (by norm_num), ← div_eq_inv_mul, le_div_iff₀ h8]
    linarith
  have hTg : Real.exp (-(max 4 (κ / a)) ^ 2 / 2) / max 4 (κ / a) ≤ a / κ := by
    have h1 : Real.exp (-(max 4 (κ / a)) ^ 2 / 2) / max 4 (κ / a) ≤ 1 / max 4 (κ / a) := by
      refine div_le_div_of_nonneg_right ?_ hT0.le
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (max 4 (κ / a))])
    have h2 : 1 / max 4 (κ / a) ≤ a / κ := by
      have h3 : κ / a ≤ max 4 (κ / a) := le_max_right _ _
      rw [div_le_iff₀ ha0] at h3
      rw [div_le_div_iff₀ hT0 hκ0]
      linarith
    exact h1.trans h2
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hT4 hcont ⟨hTg, h4⟩
  have hgt' : Real.exp (-t ^ 2 / 2) / t = a / κ := hgt
  have ht0 : 0 < t := by linarith [ht.1]
  refine ⟨t, ht.1, hgt', ?_⟩
  have h6 : Real.exp (-t ^ 2 / 2) * κ = a * t := by
    rw [div_eq_div_iff ht0.ne' hκ0.ne'] at hgt'
    exact hgt'
  have h7 : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have e : t ^ 2 / 2 + -t ^ 2 / 2 = 0 := by ring
    rw [e, Real.exp_zero]
  have h8 : κ = Real.exp (t ^ 2 / 2) * (a * t) := by
    rw [← h6, ← mul_assoc, h7, one_mul]
  have h9 : 1 ≤ a * t := by nlinarith [ht.1]
  have h5 : Real.exp (t ^ 2 / 2) ≤ κ := by
    rw [h8]
    nlinarith [Real.exp_pos (t ^ 2 / 2)]
  have h10 := Real.log_le_log (Real.exp_pos _) h5
  rw [Real.log_exp] at h10
  linarith

/-! ## The arithmetic of the constants -/

theorem dim_arith {D t κ : ℝ} {d : ℕ} (hD : 0 < D) (hκ1 : 1 ≤ κ)
    (htκ : t ^ 2 ≤ 2 * Real.log κ) (hd : 4 * D * Real.log (2 * κ) ^ 2 ≤ (d : ℝ)) :
    D * t ^ 4 ≤ (d : ℝ) := by
  have hlog : Real.log κ ≤ Real.log (2 * κ) := Real.log_le_log (by linarith) (by linarith)
  have h1 : t ^ 2 ≤ 2 * Real.log (2 * κ) := by linarith
  have h2 : (t ^ 2) ^ 2 ≤ (2 * Real.log (2 * κ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg t) h1 2
  have h3 : t ^ 4 ≤ 4 * Real.log (2 * κ) ^ 2 := by nlinarith
  calc D * t ^ 4 ≤ D * (4 * Real.log (2 * κ) ^ 2) := mul_le_mul_of_nonneg_left h3 hD.le
    _ = 4 * D * Real.log (2 * κ) ^ 2 := by ring
    _ ≤ d := hd

theorem rate_arith {α L CL cLS cm a p t b g : ℝ} (ht : 4 ≤ t) (hα : 0 < α) (hL : 0 < L)
    (hCL : 0 < CL) (hcLS : 0 < cLS) (hcm : 0 < cm) (ha : CL / (cLS * cm) ≤ a)
    (hg : g = a / (L / α)) (hp : cm * g ≤ p) (hb2 : b ^ 2 = L / (CL * t ^ 2)) :
    α / b ^ 2 ≤ cLS / (1 / (p * t ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have hCLa : CL ≤ a * (cLS * cm) := by rwa [div_le_iff₀ (by positivity)] at ha
  have ha0 : 0 < a := by
    by_contra hc
    have hc' : a ≤ 0 := not_lt.mp hc
    have : a * (cLS * cm) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' (by positivity)
    linarith
  have hg' : g = a * α / L := by
    rw [hg]
    field_simp
  have hp0 : 0 < p := lt_of_lt_of_le (by rw [hg']; positivity) hp
  have e1 : α / b ^ 2 = α * CL * t ^ 2 / L := by
    rw [hb2]
    field_simp
  have e2 : cLS / (1 / (p * t ^ 2)) = cLS * p * t ^ 2 := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_right hp hL.le
  have e3 : cm * g * L = cm * a * α := by
    rw [hg']
    field_simp
  rw [e3] at h1
  have h3 : α * CL ≤ cLS * (p * L) :=
    calc α * CL ≤ α * (a * (cLS * cm)) := mul_le_mul_of_nonneg_left hCLa hα.le
      _ = cLS * (cm * a * α) := by ring
      _ ≤ cLS * (p * L) := mul_le_mul_of_nonneg_left h1 hcLS.le
  rw [e1, e2, div_le_iff₀ hL]
  calc α * CL * t ^ 2 ≤ cLS * (p * L) * t ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
    _ = cLS * p * t ^ 2 * L := by ring

theorem bound_arith {α L cp a p g : ℝ} (hα : 0 < α) (hL : 0 < L) (hcp : 0 < cp) (ha : 0 < a)
    (hg : g = a / (L / α)) (hp0 : 0 < p) (hp : p ≤ cp * g) :
    1 / (50 * cp * a) * (L / α) ≤ 1 / (50 * p) := by
  have hg' : g = a * α / L := by
    rw [hg]
    field_simp
  have h1 := mul_le_mul_of_nonneg_right hp hL.le
  have e : cp * g * L = cp * a * α := by
    rw [hg']
    field_simp
  rw [e] at h1
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ## The properties of the rescaled family -/

theorem props_regular {b L K : ℝ} (hb : 0 < b) (hL : b ^ 2 * K = L) {V : Point d → ℝ}
    (hsmooth : ContDiff ℝ ∞ V) (heven : ∀ x, V (-x) = V x) (h0 : V 0 = 0)
    (hlow : ∀ x, ‖x‖ ^ 2 / 2 ≤ V x) (hmin : ∀ x, x ≠ 0 → V 0 < V x)
    (hK : ∀ x, ‖fderiv ℝ (gradient V) x‖ ≤ K) :
    (ContDiff ℝ ∞ (scalePot b V) ∧ IntegrableGibbs (scalePot b V) ∧
        ∀ x, scalePot b V (-x) = scalePot b V x) ∧
      (LSmooth (scalePot b V) L ∧ scalePot b V 0 = 0 ∧
        ∀ x, x ≠ 0 → scalePot b V 0 < scalePot b V x) := by
  have hz : scalePot b V 0 = V 0 := by
    show V (b • (0 : Point d)) = V 0
    rw [smul_zero]
  refine ⟨⟨hsmooth.comp (contDiff_const_smul b),
    integrableGibbs_scalePot hb hsmooth.continuous hlow, fun x => ?_⟩, ?_, ?_, fun x hx => ?_⟩
  · show V (b • -x) = V (b • x)
    rw [smul_neg, heven]
  · rw [← hL]
    exact lSmooth_scalePot hb hsmooth hK
  · rw [hz, h0]
  · rw [hz]
    exact hmin (b • x) (smul_ne_zero hb.ne' hx)

theorem props_lsi {b α : ℝ} (hb : 0 < b) {V : Point d → ℝ}
    (h : SatisfiesLSI (gibbs V) (α / b ^ 2)) : SatisfiesLSI (gibbs (scalePot b V)) α := by
  have h1 := satisfiesLSI_map_smul h (c := b⁻¹) (inv_ne_zero hb.ne')
  rw [← gibbs_scalePot hb.ne'] at h1
  have e : α / b ^ 2 / b⁻¹ ^ 2 = α := by
    rw [inv_pow]
    field_simp
  rwa [e] at h1

theorem props_warm {b : ℝ} (hb : 0 < b) {V : Point d → ℝ} {π : Measure (Point d)}
    [SigmaFinite π] (hπ : π = gibbs V) (h : IsWarm (gamma0 d) π 3.1) :
    IsWarm ((gamma0 d).map (fun x : Point d => b⁻¹ • x)) (gibbs (scalePot b V)) 4 := by
  have := gamma0_isProbabilityMeasure d
  have h1 := isWarm_map_smul h (c := b⁻¹) (inv_ne_zero hb.ne')
  rw [hπ, ← gibbs_scalePot hb.ne'] at h1
  exact isWarm_mono h1 (by norm_num)

theorem props_alg {b ε : ℝ} (hb : 0 < b) (hε : ε ≤ 1 / 10) {V : Point d → ℝ}
    (hV : Differentiable ℝ V) (A : WarmAlgorithm d)
    (h : FiniteQueriesAS A (scalePot b V) ((gamma0 d).map (fun x : Point d => b⁻¹ • x)) ∧
      TVAtMost (outputLaw A (scalePot b V) ((gamma0 d).map (fun x : Point d => b⁻¹ • x)))
        (gibbs (scalePot b V)) ε) :
    FiniteQueriesAS (rescale A b) V (gamma0 d) ∧
      TVAtMost (outputLaw (rescale A b) V (gamma0 d)) (gibbs V) (1 / 10) := by
  have := gamma0_isProbabilityMeasure d
  refine ⟨rescale_finiteQueriesAS A hb.ne' hV (gamma0 d) h.1, ?_⟩
  rw [rescale_outputLaw A hb.ne' hV (gamma0 d), ← map_gibbs_scalePot hb.ne' V]
  exact tvAtMost_map (tvAtMost_mono h.2 hε) (measurable_const_smul b)

/-! ## The rescaled family -/

/-- The statement for a potential family with prepared constants: the Hessian bound `L / b²`
and the log-Sobolev rate `α / b²` for `V_u` turn into `L` and `α` for `z ↦ V_u (b z)`. -/
theorem core (ϱ χ : ℝ → ℝ) {d : ℕ} {t b L α c : ℝ} (hb : 0 < b)
    (hreg : ∀ u : Point d, ‖u‖ = 1 →
      ContDiff ℝ ∞ (capV ϱ χ d t u) ∧ capPi ϱ χ d t u = gibbs (capV ϱ χ d t u))
    (hfour : ∀ u : Point d, ‖u‖ = 1 →
      (∀ x, capV ϱ χ d t u (-x) = capV ϱ χ d t u x) ∧ capV ϱ χ d t u 0 = 0 ∧
      (∀ x, ‖x‖ ^ 2 / 2 ≤ capV ϱ χ d t u x) ∧
      (∀ x, x ≠ 0 → capV ϱ χ d t u 0 < capV ϱ χ d t u x) ∧
      ∀ x, ‖fderiv ℝ (gradient (capV ϱ χ d t u)) x‖ ≤ L / b ^ 2)
    (hlsi : ∀ u : Point d, ‖u‖ = 1 → SatisfiesLSI (capPi ϱ χ d t u) (α / b ^ 2))
    (hwarm : ∀ u : Point d, ‖u‖ = 1 → IsWarm (gamma0 d) (capPi ϱ χ d t u) 3.1)
    (hquery : ∀ A : WarmAlgorithm d,
      (∀ u : Point d, ‖u‖ = 1 → FiniteQueriesAS A (capV ϱ χ d t u) (gamma0 d) ∧
        TVAtMost (outputLaw A (capV ϱ χ d t u) (gamma0 d)) (capPi ϱ χ d t u) (1 / 10)) →
      ENNReal.ofReal c ≤ ⨆ u : Metric.sphere (0 : Point d) 1,
        expectedQueries A (capV ϱ χ d t (u : Point d)) (gamma0 d)) :
    ∃ ν : Measure (Point d), IsGaussian ν ∧ MeanZero ν ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
      ∃ W : Metric.sphere (0 : Point d) 1 → Point d → ℝ,
        (∀ u, ContDiff ℝ ∞ (W u) ∧ IntegrableGibbs (W u) ∧ ∀ x, W u (-x) = W u x) ∧
        (∀ u, LSmooth (W u) L ∧ W u 0 = 0 ∧ ∀ x, x ≠ 0 → W u 0 < W u x) ∧
        (∀ u, SatisfiesLSI (gibbs (W u)) α) ∧
        (∀ u, IsWarm ν (gibbs (W u)) 4) ∧
        ∀ A : WarmAlgorithm d,
          (∀ u, FiniteQueriesAS A (W u) ν ∧ TVAtMost (outputLaw A (W u) ν) (gibbs (W u)) ε) →
          ENNReal.ofReal c ≤ ⨆ u, expectedQueries A (W u) ν := by
  have hbL : b ^ 2 * (L / b ^ 2) = L := by
    field_simp
  have hnorm : ∀ u : Metric.sphere (0 : Point d) 1, ‖(u : Point d)‖ = 1 :=
    fun u => mem_sphere_zero_iff_norm.mp u.2
  have hall : ∀ u : Metric.sphere (0 : Point d) 1,
      (ContDiff ℝ ∞ (scalePot b (capV ϱ χ d t (u : Point d))) ∧
          IntegrableGibbs (scalePot b (capV ϱ χ d t (u : Point d))) ∧
          ∀ x, scalePot b (capV ϱ χ d t (u : Point d)) (-x) =
            scalePot b (capV ϱ χ d t (u : Point d)) x) ∧
        (LSmooth (scalePot b (capV ϱ χ d t (u : Point d))) L ∧
          scalePot b (capV ϱ χ d t (u : Point d)) 0 = 0 ∧
          ∀ x, x ≠ 0 → scalePot b (capV ϱ χ d t (u : Point d)) 0 <
            scalePot b (capV ϱ χ d t (u : Point d)) x) := by
    intro u
    obtain ⟨hev, hz, hlow, hmin, hK⟩ := hfour u (hnorm u)
    exact props_regular hb hbL (hreg u (hnorm u)).1 hev hz hlow hmin hK
  refine ⟨(gamma0 d).map (fun x : Point d => b⁻¹ • x), warmStart_isGaussian d b⁻¹,
    warmStart_meanZero d b⁻¹, fun ε _ hε => ?_⟩
  refine ⟨fun u => scalePot b (capV ϱ χ d t (u : Point d)), fun u => (hall u).1,
    fun u => (hall u).2, fun u => ?_, fun u => ?_, fun A hA => ?_⟩
  · have h := hlsi u (hnorm u)
    rw [(hreg u (hnorm u)).2] at h
    exact props_lsi hb h
  · have hσ : SigmaFinite (capPi ϱ χ d t (u : Point d)) := by
      have := gamma0_isProbabilityMeasure d
      unfold capPi
      infer_instance
    exact props_warm hb (hreg u (hnorm u)).2 (hwarm u (hnorm u))
  · have hyp : ∀ u : Point d, ‖u‖ = 1 →
        FiniteQueriesAS (rescale A b) (capV ϱ χ d t u) (gamma0 d) ∧
          TVAtMost (outputLaw (rescale A b) (capV ϱ χ d t u) (gamma0 d)) (capPi ϱ χ d t u)
            (1 / 10) := by
      intro u hu
      obtain ⟨hs, hg⟩ := hreg u hu
      have hAu := hA ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
      rw [hg]
      exact props_alg hb hε (hs.differentiable (by simp)) A hAu
    refine (hquery (rescale A b) hyp).trans (le_of_eq (iSup_congr fun u => ?_))
    have := gamma0_isProbabilityMeasure d
    exact rescale_expectedQueries A hb.ne' ((hreg u (hnorm u)).1.differentiable (by simp))
      (gamma0 d)

/-- The statement for one pair `(t, d)` to which the results on the hidden-cap family apply. -/
theorem main_step (ϱ χ : ℝ → ℝ) {d : ℕ} {t L α a CL cLS cm cp : ℝ} (ht : 4 ≤ t) (hα : 0 < α)
    (hαL : α ≤ L) (hCL : 0 < CL) (hcLS : 0 < cLS) (hcm : 0 < cm) (hcp : 0 < cp) (ha1 : 1 ≤ a)
    (ha : CL / (cLS * cm) ≤ a) (hκ : Real.exp (-t ^ 2 / 2) / t = a / (L / α))
    (hbp : ∀ u : Point d, ‖u‖ = 1 →
      ContDiff ℝ ∞ (capV ϱ χ d t u) ∧ capPi ϱ χ d t u = gibbs (capV ϱ χ d t u))
    (h4 : ∀ u : Point d, ‖u‖ = 1 →
      (∀ x, capV ϱ χ d t u (-x) = capV ϱ χ d t u x) ∧ capV ϱ χ d t u 0 = 0 ∧
      (∀ x, ‖x‖ ^ 2 / 2 ≤ capV ϱ χ d t u x) ∧
      (∀ x, x ≠ 0 → capV ϱ χ d t u 0 < capV ϱ χ d t u x) ∧
      ∀ x, ‖fderiv ℝ (gradient (capV ϱ χ d t u)) x‖ ≤ CL * t ^ 2)
    (h5 : ∀ u : Point d, ‖u‖ = 1 → cm * (Real.exp (-t ^ 2 / 2) / t) ≤ capTail d u t ∧
      capTail d u t ≤ cp * (Real.exp (-t ^ 2 / 2) / t))
    (h6 : ∀ u : Point d, ‖u‖ = 1 → IsWarm (gamma0 d) (capPi ϱ χ d t u) 3.1)
    (h10 : ∀ u : Point d, ‖u‖ = 1 → SatisfiesLSI (capPi ϱ χ d t u) (cLS / resistance d u t))
    (h11 : ∀ A : WarmAlgorithm d,
      (∀ u : Point d, ‖u‖ = 1 → FiniteQueriesAS A (capV ϱ χ d t u) (gamma0 d) ∧
        TVAtMost (outputLaw A (capV ϱ χ d t u) (gamma0 d)) (capPi ϱ χ d t u) (1 / 10)) →
      ∀ u₀ : Point d, ‖u₀‖ = 1 → ENNReal.ofReal (1 / (50 * capTail d u₀ t)) ≤
        ⨆ u : Metric.sphere (0 : Point d) 1,
          expectedQueries A (capV ϱ χ d t (u : Point d)) (gamma0 d))
    (hd : 1 ≤ d) :
    ∃ ν : Measure (Point d), IsGaussian ν ∧ MeanZero ν ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
      ∃ W : Metric.sphere (0 : Point d) 1 → Point d → ℝ,
        (∀ u, ContDiff ℝ ∞ (W u) ∧ IntegrableGibbs (W u) ∧ ∀ x, W u (-x) = W u x) ∧
        (∀ u, LSmooth (W u) L ∧ W u 0 = 0 ∧ ∀ x, x ≠ 0 → W u 0 < W u x) ∧
        (∀ u, SatisfiesLSI (gibbs (W u)) α) ∧
        (∀ u, IsWarm ν (gibbs (W u)) 4) ∧
        ∀ A : WarmAlgorithm d,
          (∀ u, FiniteQueriesAS A (W u) ν ∧ TVAtMost (outputLaw A (W u) ν) (gibbs (W u)) ε) →
          ENNReal.ofReal (1 / (50 * cp * a) * (L / α)) ≤ ⨆ u, expectedQueries A (W u) ν := by
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have hq : 0 < L / (CL * t ^ 2) := by positivity
  have hb : 0 < Real.sqrt (L / (CL * t ^ 2)) := Real.sqrt_pos.mpr hq
  have hb2 : Real.sqrt (L / (CL * t ^ 2)) ^ 2 = L / (CL * t ^ 2) := Real.sq_sqrt hq.le
  have hK : L / Real.sqrt (L / (CL * t ^ 2)) ^ 2 = CL * t ^ 2 := by
    rw [hb2]
    field_simp
  have hgpos : 0 < Real.exp (-t ^ 2 / 2) / t := by positivity
  -- a unit vector
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Point d, ‖u₀‖ = 1 :=
    ⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), by simp⟩
  refine core ϱ χ hb hbp (fun u hu => ?_) (fun u hu => ?_) h6 (fun A hA => ?_)
  · rw [hK]
    exact h4 u hu
  · have hrate : α / Real.sqrt (L / (CL * t ^ 2)) ^ 2 ≤ cLS / resistance d u t :=
      rate_arith ht hα hL hCL hcLS hcm ha hκ (h5 u hu).1 hb2
    exact satisfiesLSI_mono (h10 u hu) (by positivity) hrate
  · have hp0 : 0 < capTail d u₀ t :=
      lt_of_lt_of_le (mul_pos hcm hgpos) (h5 u₀ hu₀).1
    exact (ENNReal.ofReal_le_ofReal
      (bound_arith hα hL hcp ha0 hκ hp0 (h5 u₀ hu₀).2)).trans (h11 A hA u₀ hu₀)

end SampQueryLB.LSISampling.SmoothLSI

open SampQueryLB.LSISampling SampQueryLB.LSISampling.SmoothLSI

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ κ0 : ℝ, 0 < κ0 ∧
      ∀ L α : ℝ, 0 < α → α ≤ L → κ0 ≤ L / α →
      ∀ d : ℕ, C * Real.log (2 * (L / α)) ^ 2 ≤ (d : ℝ) →
      ∃ ν : Measure (Point d), IsGaussian ν ∧ MeanZero ν ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
      ∃ W : Metric.sphere (0 : Point d) 1 → Point d → ℝ,
        (∀ u, ContDiff ℝ ∞ (W u) ∧ IntegrableGibbs (W u) ∧ ∀ x, W u (-x) = W u x) ∧
        (∀ u, LSmooth (W u) L ∧ W u 0 = 0 ∧ ∀ x, x ≠ 0 → W u 0 < W u x) ∧
        (∀ u, SatisfiesLSI (gibbs (W u)) α) ∧
        (∀ u, IsWarm ν (gibbs (W u)) 4) ∧
        ∀ A : WarmAlgorithm d,
          (∀ u, FiniteQueriesAS A (W u) ν ∧ TVAtMost (outputLaw A (W u) ν) (gibbs (W u)) ε) →
          ENNReal.ofReal (c * (L / α)) ≤ ⨆ u, expectedQueries A (W u) ν := by
  obtain ⟨ϱ, hϱ⟩ := exists_mollifier
  obtain ⟨χ, hχ⟩ := exists_radialCutoff
  obtain ⟨Db, -, hbp⟩ := basic_properties ϱ χ hϱ hχ
  obtain ⟨D4, -, CL, hCL, h4⟩ := lemma_8_4 ϱ χ hϱ hχ
  obtain ⟨D5, -, cm, hcm, cp, hcp, h5⟩ := lemma_8_5
  obtain ⟨D6, -, h6⟩ := lemma_8_6 ϱ χ hϱ hχ
  obtain ⟨D10, -, cLS, hcLS, h10⟩ := theorem_10 ϱ χ hϱ hχ
  obtain ⟨D11, -, h11⟩ := corollary_8_11 ϱ χ hϱ hχ
  have ha1 : (1 : ℝ) ≤ max 1 (CL / (cLS * cm)) := le_max_left _ _
  have ha2 : CL / (cLS * cm) ≤ max 1 (CL / (cLS * cm)) := le_max_right _ _
  have ha0 : (0 : ℝ) < max 1 (CL / (cLS * cm)) := by linarith
  obtain ⟨D, hD1, hDb, hD4, hD5, hD6, hD10, hD11⟩ : ∃ D : ℝ, 1 ≤ D ∧ Db ≤ D ∧ D4 ≤ D ∧
      D5 ≤ D ∧ D6 ≤ D ∧ D10 ≤ D ∧ D11 ≤ D :=
    ⟨max (max (max Db D4) (max D5 D6)) (max (max D10 D11) 1),
      le_trans (le_max_right _ _) (le_max_right _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)⟩
  have hD0 : 0 < D := by linarith
  refine ⟨1 / (50 * cp * max 1 (CL / (cLS * cm))), by positivity, 4 * D, by positivity,
    4 * Real.exp 8 * max 1 (CL / (cLS * cm)), by positivity, ?_⟩
  intro L α hα hαL hκ d hd
  obtain ⟨t, ht, hgt, htκ⟩ := exists_cap_parameter ha1 hκ
  have hκ1 : 1 ≤ L / α := by
    rw [le_div_iff₀ hα]
    linarith
  have hdt : D * t ^ 4 ≤ (d : ℝ) := dim_arith hD0 hκ1 htκ hd
  have ht4 : (256 : ℝ) ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4
    norm_num at h
    exact h
  have hd' : ∀ D' : ℝ, D' ≤ D → D' * t ^ 4 ≤ (d : ℝ) := fun D' h =>
    (mul_le_mul_of_nonneg_right h (by positivity)).trans hdt
  have hd1 : 1 ≤ d := by
    have h := hd' 1 hD1
    have h2 : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast h2
  exact main_step ϱ χ ht hα hαL hCL hcLS hcm hcp ha1 ha2 hgt
    (fun u hu => ⟨(hbp t ht d (hd' Db hDb) u hu).1, (hbp t ht d (hd' Db hDb) u hu).2.2.1⟩)
    (fun u hu => by
      obtain ⟨e1, e2, e3, e4, -, e6⟩ := h4 t ht d (hd' D4 hD4) u hu
      exact ⟨e1, e2, e3, e4, e6⟩)
    (fun u hu => (h5 t ht d (hd' D5 hD5) u hu).2.2.2.1)
    (fun u hu => ((h6 t ht d (hd' D6 hD6)).2 u hu).2.2.2)
    (fun u hu => h10 t ht d (hd' D10 hD10) u hu)
    (fun A hA u₀ hu₀ =>
      h11 t ht d (hd' D11 hD11) A (gamma0 d) (gamma0_isProbabilityMeasure d) hA u₀ hu₀)
    hd1
