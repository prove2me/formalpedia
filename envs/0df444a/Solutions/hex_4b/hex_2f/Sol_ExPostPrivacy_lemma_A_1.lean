-- Prove2me | solution 1 for ExPostPrivacy.lemma_A_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:35:54.375428+00:00
-- url     : https://prove2.me/submissions/90f8b4e2-0bec-413e-9c0c-b17e98de9380
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_78.hex_90.Thm_ExPostPrivacy_laplace_terminal_weight
import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

private theorem push {d : ℕ} (P Q : Measure (Report d)) [IsFiniteMeasure Q]
    (f : ℕ × Vec d → ℝ≥0∞) (hf : Measurable f)
    (he : P = Q.withDensity (fun y => f (lastPair y))) : Reduces P Q := by
  have hm : Measurable (lastPair (d := d)) := by
    apply measurable_fst.prodMk
    exact measurable_from_prod_countable_right (fun i => measurable_pi_apply i)
  have hmap : P.map lastPair = (Q.map lastPair).withDensity f := by
    rw [he]
    ext S hS
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
        setLIntegral_map hS hf hm]
  have hp : P ≪ Q := he ▸ withDensity_absolutelyContinuous _ _
  have hq : P.map lastPair ≪ Q.map lastPair := by
    rw [hmap]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hp,hq,?_⟩
  have h1 : P.rnDeriv Q =ᵐ[Q] fun y => f (lastPair y) := by
    rw [he]
    exact Measure.rnDeriv_withDensity Q (hf.comp hm)
  have h2 : (P.map lastPair).rnDeriv (Q.map lastPair) =ᵐ[Q.map lastPair] f := by
    rw [hmap]
    exact Measure.rnDeriv_withDensity _ hf
  filter_upwards [hp.ae_le h1, hp.ae_le (ae_of_ae_map hm.aemeasurable h2)] with y h k
  unfold logRatio
  rw [h,k]

private theorem stop_density {d : ℕ} (P Q : Measure (Trace d)) (s : Stop d)
    (f : Report d → ℝ≥0∞) (hm : Measurable f)
    (h : ∀ n, P.map (clip n) = (Q.map (clip n)).withDensity (fun y => f (n,y))) :
    P.map s.observe = (Q.map s.observe).withDensity f := by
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
    h n
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Measure.map_apply hobs hs,
    withDensity_apply _ hs, setLIntegral_map hs hm hobs, he, ← Measure.map_apply (hclip n) ha,
    hp, withDensity_apply _ ha, setLIntegral_map (f := fun y => f (n,y)) ha (hm.comp measurable_prodMk_left) (hclip n)]
  apply setLIntegral_congr_fun ((hclip n) ha)
  intro y hy
  rw [← he] at hy
  have hn : s.index y = n := hy.2
  simp only [Stop.observe, hn]

theorem solution {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : LaplaceMarginals g μ)
    (s : Stop d) (a b : Vec d) (Δ : ℝ) (hΔ : taxicab (a-b) ≤ Δ) :
    let P := s.law μ a
    let Q := s.law μ b
    Reduces P Q ∧
    ∀ᵐ y ∂P, let t := g.t y.1
             let z := y.2 y.1 - a
             logRatio P Q y = (taxicab (z + (a-b)) - taxicab z) / t ∧
             logRatio P Q y ≤ Δ / t := by
  let P := s.law μ a
  let Q := s.law μ b
  let f : ℕ × Vec d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp
    ((taxicab (p.2 - b) - taxicab (p.2 - a)) / g.t p.1))
  have hf : Measurable f := by
    have hg : Measurable g.t := measurable_of_countable _
    unfold f taxicab
    fun_prop
  have ht : Measurable (lastPair (d := d)) :=
    measurable_fst.prodMk (measurable_from_prod_countable_right fun i => measurable_pi_apply i)
  have hμ := hm.1
  have hQ : IsFiniteMeasure Q := by unfold Q Stop.law shifted; infer_instance
  have he : P = Q.withDensity (fun y => f (lastPair y)) := by
    apply stop_density _ _ s _ (hf.comp ht)
    exact fun n => laplace_terminal_weight μ n (g.t n) (g.pos n) (hm.2 n).1 (hm.2 n).2 a b
  have hr := push P Q f hf he
  refine ⟨hr,?_⟩
  have hder : P.rnDeriv Q =ᵐ[Q] fun y => f (lastPair y) := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ (hf.comp ht)
  filter_upwards [hr.1.ae_le hder] with y hy
  change logRatio P Q y = _ ∧ logRatio P Q y ≤ _
  unfold logRatio
  rw [hy]
  simp only [f,lastPair,ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp,
    show y.2 y.1 - a + (a-b) = y.2 y.1 - b by abel]
  refine ⟨trivial,div_le_div_of_nonneg_right ?_ (g.pos _).le⟩
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (add_le_add hΔ le_rfl)
  unfold taxicab
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  rw [show y.2 y.1 i - b i = (a i - b i) + (y.2 y.1 i - a i) by ring]
  exact abs_add_le _ _
