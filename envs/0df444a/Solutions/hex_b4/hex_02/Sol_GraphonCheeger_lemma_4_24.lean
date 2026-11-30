-- Prove2me | solution 1 for GraphonCheeger.lemma_4_24
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:02:56.909496+00:00
-- url     : https://prove2.me/submissions/5d27d41a-d10d-4b78-a0d1-58c9dcb22258

import Definitions.hex_cc.hex_f7.Def_GraphonCheeger_cheegerW
import Definitions.hex_4f.hex_5c.Def_GraphonCheeger_cutDist
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace GraphonCheeger

/-- Lemma 4.24, p.45 (Janson, Lo, McDiarmid, Skeja, Skerman, *Graphon Colourings and Limits of Graph Partitions*,
arXiv:2610.38599 (held version, sha256 3d198813…)): for graphons `W₁, W₂` on the same probability space and every
measurable `ψ : Ω → [0, 1]`, each of `C(·, ψ)`, `D(·, ψ)`, `m(·, ψ)` changes by at most
`‖W₁ − W₂‖_□` ((4.100)–(4.102)). -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W₁ W₂ : Ω → Ω → ℝ) (hW₁ : IsGraphon W₁) (hW₂ : IsGraphon W₂)
    (ψ : Ω → ℝ) (hψ : IsColouring ψ) :
    |cutVal μ W₁ ψ - cutVal μ W₂ ψ| ≤ cutNorm μ (fun x y => W₁ x y - W₂ x y) ∧
    |denom μ W₁ ψ - denom μ W₂ ψ| ≤ cutNorm μ (fun x y => W₁ x y - W₂ x y) ∧
    |mass μ W₁ ψ - mass μ W₂ ψ| ≤ cutNorm μ (fun x y => W₁ x y - W₂ x y)  := by
  classical
  set F : _ → _ → ℝ := fun x y => W₁ x y - W₂ x y with hF
  have Fm : Measurable (fun p : _ × _ => F p.1 p.2) := (show Measurable (fun p : _ × _ => W₁ p.1 p.2) from hW₁.1).sub hW₂.1
  have Fb : ∀ x y, |F x y| ≤ 1 := by
    intro x y
    have a := hW₁.2.2 x y; have b := hW₂.2.2 x y
    rw [abs_le]; constructor <;> simp only [hF] <;> linarith [a.1, a.2, b.1, b.2]
  have bdd : BddAbove {r : ℝ | ∃ S T : Set _, MeasurableSet S ∧ MeasurableSet T ∧ r = |∫ p in S ×ˢ T, F p.1 p.2 ∂(μ.prod μ)|} := by
    refine ⟨1, ?_⟩
    rintro r ⟨S, T, _, _, rfl⟩
    have h := norm_setIntegral_le_of_norm_le_const (μ := μ.prod μ) (s := S ×ˢ T) (f := fun p => F p.1 p.2) (C := 1)
      (measure_lt_top _ _) (fun p _ => by rw [Real.norm_eq_abs]; exact Fb _ _)
    rw [Real.norm_eq_abs, one_mul] at h
    exact h.trans measureReal_le_one
  have rect : ∀ S T : Set _, MeasurableSet S → MeasurableSet T → |∫ p in S ×ˢ T, F p.1 p.2 ∂(μ.prod μ)| ≤ GraphonCheeger.cutNorm μ F :=
    fun S T hS hT => le_csSup bdd ⟨S, T, hS, hT, rfl⟩
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1) with hν
  haveI : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  have layer : ∀ a : ℝ, a ∈ Set.Icc (0:ℝ) 1 → ∫ s, (if s < a then (1:ℝ) else 0) ∂ν = a := by
    intro a ha
    have e : (fun s : ℝ => if s < a then (1:ℝ) else 0) = (Set.Iio a).indicator (fun _ => (1:ℝ)) := by
      funext s; rw [Set.indicator_apply]; rfl
    rw [e, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one, hν,
      measureReal_restrict_apply measurableSet_Iio]
    have : Set.Iio a ∩ Set.Ioc (0:ℝ) 1 = Set.Ioo 0 a := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans ha.2⟩
    rw [this, Real.volume_real_Ioo_of_le ha.1, sub_zero]
  have key : ∀ f g : _ → ℝ, Measurable f → Measurable g → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      |∫ p, F p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)| ≤ GraphonCheeger.cutNorm μ F := by
    intro f g fm gm fb gb
    set H : (ℝ × ℝ) → (_ × _) → ℝ := fun st p => F p.1 p.2 * (if st.1 < f p.1 then 1 else 0) * (if st.2 < g p.2 then 1 else 0) with hH
    have Hm : Measurable (Function.uncurry H) := by
      refine ((Fm.comp measurable_snd).mul ?_).mul ?_
      · exact Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) (fm.comp (measurable_fst.comp measurable_snd))) measurable_const measurable_const
      · exact Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst) (gm.comp (measurable_snd.comp measurable_snd))) measurable_const measurable_const
    have Hint : Integrable (Function.uncurry H) ((ν.prod ν).prod (μ.prod μ)) := by
      refine Integrable.of_bound Hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun z => ?_))
      show ‖F z.2.1 z.2.2 * _ * _‖ ≤ 1
      rw [norm_mul, norm_mul]
      have a : ∀ c : Prop, [Decidable c] → ‖(if c then (1:ℝ) else 0)‖ ≤ 1 := by
        intro c _; split_ifs <;> simp
      exact mul_le_one₀ (mul_le_one₀ (by rw [Real.norm_eq_abs]; exact Fb _ _) (norm_nonneg _) (a _)) (norm_nonneg _) (a _)
    have inner : ∀ p : _ × _, ∫ st, H st p ∂(ν.prod ν) = F p.1 p.2 * f p.1 * g p.2 := by
      intro p
      have e : (fun st : ℝ × ℝ => H st p) = fun st => F p.1 p.2 * ((if st.1 < f p.1 then (1:ℝ) else 0) * (if st.2 < g p.2 then 1 else 0)) := by
        funext st; simp only [hH]; ring
      rw [e, integral_const_mul, integral_prod_mul (fun s : ℝ => if s < f p.1 then (1:ℝ) else 0) (fun s : ℝ => if s < g p.2 then (1:ℝ) else 0),
        layer _ (fb _), layer _ (gb _)]
      ring
    have outer : ∀ st : ℝ × ℝ, |∫ p, H st p ∂(μ.prod μ)| ≤ GraphonCheeger.cutNorm μ F := by
      intro st
      have e : (fun p => H st p) = ({x | st.1 < f x} ×ˢ {y | st.2 < g y}).indicator (fun p => F p.1 p.2) := by
        funext p
        rw [Set.indicator_apply]
        simp only [hH, Set.mem_prod, Set.mem_setOf_eq]
        by_cases a : st.1 < f p.1 <;> by_cases b : st.2 < g p.2 <;> simp [a, b]
      have S : MeasurableSet {x | st.1 < f x} := measurableSet_lt measurable_const fm
      have T : MeasurableSet {y | st.2 < g y} := measurableSet_lt measurable_const gm
      rw [e, integral_indicator (S.prod T)]
      exact rect _ _ S T
    have swap := integral_integral_swap Hint
    rw [show (∫ p, F p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)) = ∫ p, ∫ st, H st p ∂(ν.prod ν) ∂(μ.prod μ) from
      integral_congr_ae (Filter.Eventually.of_forall (fun p => (inner p).symm)), ← swap]
    have h := norm_integral_le_of_norm_le_const (μ := ν.prod ν) (f := fun st => ∫ p, H st p ∂(μ.prod μ))
      (C := GraphonCheeger.cutNorm μ F) (Filter.Eventually.of_forall (fun st => by rw [Real.norm_eq_abs]; exact outer st))
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
    exact h
  have ψm := hψ.1
  have ψb := hψ.2
  have ψ'b : ∀ x, 1 - ψ x ∈ Set.Icc (0:ℝ) 1 := fun x => ⟨sub_nonneg.2 (ψb x).2, by linarith [(ψb x).1]⟩
  have oneb : ∀ x : Ω, (fun _ : Ω => (1:ℝ)) x ∈ Set.Icc (0:ℝ) 1 := fun _ => ⟨zero_le_one, le_refl (1:ℝ)⟩
  have ib : ∀ (W : _ → _ → ℝ), GraphonCheeger.IsGraphon W → ∀ f g : _ → ℝ, Measurable f → Measurable g →
      (∀ x, f x ∈ Set.Icc (0:ℝ) 1) → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → Integrable (fun p : _ × _ => W p.1 p.2 * f p.1 * g p.2) (μ.prod μ) := by
    intro W hW f g fm gm fb gb
    have m : Measurable (fun p : _ × _ => W p.1 p.2 * f p.1 * g p.2) :=
      ((show Measurable (fun p : _ × _ => W p.1 p.2) from hW.1).mul (fm.comp measurable_fst)).mul (gm.comp measurable_snd)
    refine Integrable.of_bound m.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hW.2.2 _ _).1 (fb _).1) (gb _).1)]
    exact mul_le_one₀ (mul_le_one₀ (hW.2.2 _ _).2 (fb _).1 (fb _).2) (gb _).1 (gb _).2
  have diff : ∀ f g : _ → ℝ, Measurable f → Measurable g → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      |(∫ p, W₁ p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)) - ∫ p, W₂ p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)| ≤ GraphonCheeger.cutNorm μ F := by
    intro f g fm gm fb gb
    rw [← integral_sub (ib W₁ hW₁ f g fm gm fb gb) (ib W₂ hW₂ f g fm gm fb gb)]
    refine le_trans (le_of_eq ?_) (key f g fm gm fb gb)
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall (fun p => by simp only [hF]; ring))
  have massf : ∀ (W : _ → _ → ℝ), GraphonCheeger.IsGraphon W → ∀ f : _ → ℝ, Measurable f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      GraphonCheeger.mass μ W f = ∫ p, W p.1 p.2 * f p.1 * (fun _ => (1:ℝ)) p.2 ∂(μ.prod μ) := by
    intro W hW f fm fb
    rw [integral_prod _ (ib W hW f (fun _ => 1) fm measurable_const fb oneb)]
    unfold GraphonCheeger.mass GraphonCheeger.degFun
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [mul_one]
    rw [integral_mul_const]
  have dens : ∀ (W : _ → _ → ℝ), GraphonCheeger.IsGraphon W → GraphonCheeger.density μ W - GraphonCheeger.mass μ W ψ
      = ∫ p, W p.1 p.2 * (1 - ψ p.1) * (fun _ => (1:ℝ)) p.2 ∂(μ.prod μ) := by
    intro W hW
    have a := ib W hW (fun _ => 1) (fun _ => 1) measurable_const measurable_const oneb oneb
    have b := ib W hW ψ (fun _ => 1) ψm measurable_const ψb oneb
    rw [massf W hW ψ ψm ψb]
    have d : GraphonCheeger.density μ W = ∫ p, W p.1 p.2 * (fun _ => (1:ℝ)) p.1 * (fun _ => (1:ℝ)) p.2 ∂(μ.prod μ) := by
      unfold GraphonCheeger.density; simp only [mul_one]
    rw [d, ← integral_sub a b]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun p => by simp only; ring))
  have m1 : |GraphonCheeger.mass μ W₁ ψ - GraphonCheeger.mass μ W₂ ψ| ≤ GraphonCheeger.cutNorm μ F := by
    rw [massf W₁ hW₁ ψ ψm ψb, massf W₂ hW₂ ψ ψm ψb]
    exact diff ψ (fun _ => 1) ψm measurable_const ψb oneb
  have m2 : |(GraphonCheeger.density μ W₁ - GraphonCheeger.mass μ W₁ ψ) - (GraphonCheeger.density μ W₂ - GraphonCheeger.mass μ W₂ ψ)|
      ≤ GraphonCheeger.cutNorm μ F := by
    rw [dens W₁ hW₁, dens W₂ hW₂]
    exact diff (fun x => 1 - ψ x) (fun _ => 1) (measurable_const.sub ψm) measurable_const ψ'b oneb
  refine ⟨?_, ?_, m1⟩
  · exact diff ψ (fun x => 1 - ψ x) ψm (measurable_const.sub ψm) ψb ψ'b
  · unfold GraphonCheeger.denom
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le m1 m2)


end GraphonCheeger

