-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_proposition_B_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:20.827142+00:00
-- url     : https://prove2.me/submissions/cc7941c9-60d3-4fc6-911f-a713be4f9710
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_53.hex_f2.Thm_ExPostPrivacy_whitehouse_lemma_B_5

open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}

private def ratioAt (T : Clock d) (a b : Vec d) (y : Report d) : ℝ≥0∞ :=
  ENNReal.ofReal (normalAt a (whenSeen T y) (y.2 y.1) / normalAt b (whenSeen T y) (y.2 y.1))

private theorem ratioAt_meas (T : Clock d) (a b : Vec d) : Measurable (ratioAt T a b) := by
  apply measurable_from_prod_countable_right
  intro n
  have hm := T.meas n
  simp only [ratioAt, whenSeen, normalAt, square]
  fun_prop

private theorem ratioAt_prefix {Ω : Type} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → Vec d)
    (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d) (a b : Vec d) (n : ℕ) :
    (sequenceLaw T B μ a).map (clip n) =
      ((sequenceLaw T B μ b).map (clip n)).withDensity (fun y => ratioAt T a b (n,y)) := by
  have hm : Measurable (fun y => ratioAt T a b (n,y)) :=
    (ratioAt_meas T a b).comp measurable_prodMk_left
  have hb : Measurable (fun y : Trace d => ENNReal.ofReal
        (normalAt b (T.time n y) (y n) / normalAt 0 (T.time 0 y) (y 0))) := by
    have hm0 := T.meas 0
    have hmn := T.meas n
    unfold normalAt square
    fun_prop
  rw [whitehouse_lemma_B_5 B μ hB, whitehouse_lemma_B_5 B μ hB, ← withDensity_mul _ hb hm]
  apply congrArg (referenceLaw T n).withDensity
  funext y
  simp only [Pi.mul_apply, ratioAt, whenSeen]
  have hpos : 0 < (T.time n y : ℝ) := T.pos n y
  have hpos0 : 0 < (T.time 0 y : ℝ) := T.pos 0 y
  have hn : 0 < normalAt b (T.time n y) (y n) := by unfold normalAt; positivity
  have hz : 0 < normalAt 0 (T.time 0 y) (y 0) := by unfold normalAt; positivity
  rw [← ENNReal.ofReal_mul (div_pos hn hz).le]
  congr 1
  field_simp

theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (a b : Vec d) :
    let P := stopped T B μ s a
    let Q := stopped T B μ s b
    P = Q.withDensity (fun y => ENNReal.ofReal
      (normalAt a (whenSeen T y) (y.2 y.1) / normalAt b (whenSeen T y) (y.2 y.1))) := by
  let f := ratioAt T a b
  let P := sequenceLaw T B μ a
  let Q := sequenceLaw T B μ b
  change P.map s.observe = (Q.map s.observe).withDensity f
  have hclip (n : ℕ) : Measurable (clip (Y := Vec d) n) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hobs : Measurable s.observe := by
    have h : Measurable (fun p : Report d => clip p.1 p.2) :=
      measurable_from_prod_countable_right hclip
    exact s.meas.prodMk (h.comp (s.meas.prodMk measurable_id))
  let slices : ℕ → Set (Report d) := fun n => {y | y.1 = n}
  have hu : ⋃ n, slices n = Set.univ := by
    ext y
    simp [slices]
  apply Measure.ext_of_iUnion_eq_univ hu
  intro n
  ext S hS
  have hs : MeasurableSet (S ∩ slices n) :=
    hS.inter (measurable_fst (measurableSet_singleton n))
  let A := {y : Trace d | (n,y) ∈ S} ∩ {y | s.index y = n}
  have ha : MeasurableSet A :=
    (measurable_prodMk_left hS).inter (s.meas (measurableSet_singleton n))
  have he : s.observe ⁻¹' (S ∩ slices n) = clip n ⁻¹' A := by
    ext y
    have hc : clip n y = clip n (clip n y) := by
      funext i
      simp [clip]
    change (s.observe y ∈ S ∧ s.index y = n) ↔
      ((n,clip n y) ∈ S ∧ s.index (clip n y) = n)
    rw [← s.causal y _ n hc]
    by_cases h : s.index y = n <;> simp [Stop.observe,h]
  have hp : P.map (clip n) = (Q.map (clip n)).withDensity (fun y => f (n,y)) :=
    ratioAt_prefix B μ hB T a b n
  have hm : Measurable f := ratioAt_meas T a b
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Measure.map_apply hobs hs,
    withDensity_apply _ hs, setLIntegral_map hs hm hobs, he, ← Measure.map_apply (hclip n) ha,
    hp, withDensity_apply _ ha, setLIntegral_map (f := fun y => f (n,y)) ha (hm.comp measurable_prodMk_left) (hclip n)]
  apply setLIntegral_congr_fun ((hclip n) ha)
  intro y hy
  rw [← he] at hy
  have hn : s.index y = n := hy.2
  simp only [Stop.observe, hn]
