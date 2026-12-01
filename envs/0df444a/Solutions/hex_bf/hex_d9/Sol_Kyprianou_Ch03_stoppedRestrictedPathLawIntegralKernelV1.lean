-- Prove2me | solution 1 for Kyprianou.Ch03.stoppedRestrictedPathLawIntegralKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:37:38.024594+00:00
-- url     : https://prove2.me/submissions/e4cfdb76-8c15-4d85-a80d-f19be49ccfbb

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (E : Set Omega) (hE : MeasurableSet E)
    (S : Omega → ℝ) (U V : Omega → (NNReal → ℝ))
    (hS : AEMeasurable S (P.restrict E))
    (hU : AEMeasurable U (P.restrict E)) (hV : AEMeasurable V P)
    (hLaw : ∀ B : Set ℝ, MeasurableSet B →
      Measure.map U (P.restrict (E ∩ S ⁻¹' B)) =
        P (E ∩ S ⁻¹' B) • Measure.map V P)
    (k : ℝ × (NNReal → ℝ) → ℝ) (hk : Measurable k)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |k z| ≤ C) :
    (∫ w in E, k (S w, U w) ∂P) =
      ∫ w in E, (∫ v, k (S w, V v) ∂P) ∂P := by
  obtain ⟨C, hC0, hC⟩ := hb
  set μE := P.restrict E with hμE
  have hSU : AEMeasurable (fun w => (S w, U w)) μE := hS.prodMk hU
  -- joint law is a product
  have hprod : μE.map (fun w => (S w, U w)) = (μE.map S).prod (P.map V) := by
    symm
    apply Measure.prod_eq
    intro B Cset hB hCs
    rw [Measure.map_apply_of_aemeasurable hSU (hB.prod hCs),
      Measure.map_apply_of_aemeasurable hS hB]
    have hL := congrArg (fun m : Measure _ => m Cset) (hLaw B hB)
    simp only [Measure.smul_apply, smul_eq_mul] at hL
    have hUB : AEMeasurable U (P.restrict (E ∩ S ⁻¹' B)) :=
      hU.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    rw [Measure.map_apply_of_aemeasurable hUB hCs] at hL
    have hSB : NullMeasurableSet (S ⁻¹' B) μE := hS.nullMeasurableSet_preimage hB
    have hUC : NullMeasurableSet (U ⁻¹' Cset) μE := hU.nullMeasurableSet_preimage hCs
    rw [Measure.restrict_apply₀ (hUB.nullMeasurableSet_preimage hCs)] at hL
    rw [hμE, Measure.restrict_apply₀ hSB, Measure.restrict_apply₀ (by
      rw [show ((fun w => (S w, U w)) ⁻¹' (B ×ˢ Cset)) = S ⁻¹' B ∩ U ⁻¹' Cset from rfl]
      exact hSB.inter hUC)]
    rw [show ((fun w => (S w, U w)) ⁻¹' (B ×ˢ Cset)) = S ⁻¹' B ∩ U ⁻¹' Cset from rfl]
    rw [Measure.map_apply_of_aemeasurable hV hCs] at hL ⊢
    rw [show S ⁻¹' B ∩ U ⁻¹' Cset ∩ E = U ⁻¹' Cset ∩ (E ∩ S ⁻¹' B) by
      ext w; simp only [mem_inter_iff, mem_preimage]; tauto, hL, Set.inter_comm (S ⁻¹' B) E]
  have hkint : Integrable k ((μE.map S).prod (P.map V)) :=
    Integrable.of_bound hk.aestronglyMeasurable C (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hC z)
  calc (∫ w in E, k (S w, U w) ∂P) = ∫ z, k z ∂(μE.map (fun w => (S w, U w))) := by
        rw [integral_map hSU hk.aestronglyMeasurable]
    _ = ∫ z, k z ∂((μE.map S).prod (P.map V)) := by rw [hprod]
    _ = ∫ x, (∫ y, k (x, y) ∂(P.map V)) ∂(μE.map S) := integral_prod _ hkint
    _ = ∫ w in E, (∫ y, k (S w, y) ∂(P.map V)) ∂P := by
        rw [integral_map hS]
        exact (hk.stronglyMeasurable.integral_prod_right' (ν := P.map V)).aestronglyMeasurable
    _ = ∫ w in E, (∫ v, k (S w, V v) ∂P) ∂P := by
        congr 1; funext w
        exact integral_map hV (hk.comp measurable_prodMk_left).aestronglyMeasurable
