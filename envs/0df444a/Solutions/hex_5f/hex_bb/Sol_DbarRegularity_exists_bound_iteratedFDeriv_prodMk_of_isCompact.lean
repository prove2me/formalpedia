-- Prove2me | solution 1 for DbarRegularity.exists_bound_iteratedFDeriv_prodMk_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:36:01.569224+00:00
-- url     : https://prove2.me/submissions/a0a98abd-cd52-4aa8-b4f3-7b6031d0dbc3

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Compactness.Compact



namespace DbarRegularity

open Metric Set

lemma norm_iteratedFDeriv_prodMk_le {Z E G : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (U : Set (Z × E)) (hU : IsOpen U) (n : ℕ) (f : Z × E → G)
    (hf : ContDiffOn ℝ n f U) (z : Z) (x : E) (hx : (z, x) ∈ U) {m : ℕ} (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (fun y => f (z, y)) x‖ ≤ ‖iteratedFDeriv ℝ m f (z, x)‖ := by
  set g : E →L[ℝ] Z × E := ContinuousLinearMap.inr ℝ Z E
  set f' : Z × E → G := fun q => f ((z, 0) + q)
  set U' : Set (Z × E) := (fun q => (z, 0) + q) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hf' : ContDiffOn ℝ n f' U' :=
    hf.comp (contDiff_const.add contDiff_id : ContDiff ℝ n (fun q : Z × E => (z, (0 : E)) + q)).contDiffOn
      fun q hq => hq
  have hgU : IsOpen (g ⁻¹' U') := hU'.preimage g.continuous
  have hxU : g x ∈ U' := by simpa [g, U'] using hx
  have hxU' : x ∈ g ⁻¹' U' := hxU
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right g hf' hU'.uniqueDiffOn
    hgU.uniqueDiffOn hxU (by exact_mod_cast hm)
  have hfun : (f' ∘ g) = fun y => f (z, y) := by
    funext y; simp [f', g]
  rw [hfun, iteratedFDerivWithin_of_isOpen m hgU hxU', iteratedFDerivWithin_of_isOpen m hU' hxU]
    at hcomp
  rw [hcomp]
  have hg1 : ‖g‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [g]
  have h1 : iteratedFDeriv ℝ m f' (g x) = iteratedFDeriv ℝ m f (z, x) := by
    have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) m ((z, 0) : Z × E) (g x)
    simpa [f', g] using this
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hg1

theorem exists_bound_iteratedFDeriv_prodMk_of_isCompact_aux {Z E G : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (U : Set (Z × E)) (hU : IsOpen U) (n : ℕ) (f : Z × E → G)
    (hf : ContDiffOn ℝ n f U) (K : Set Z) (hK : IsCompact K) (x₀ : E)
    (hKU : ∀ z ∈ K, (z, x₀) ∈ U) :
    ∃ δ > 0, ∃ M : ℝ, ∀ z ∈ K, ∀ x ∈ ball x₀ δ, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun y => f (z, y)) x‖ ≤ M := by
  set φ : Z × E → ℝ := fun q => ∑ m ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ m f q‖ with hφ
  have hφc : ContinuousOn φ U := by
    refine continuousOn_finset_sum _ fun m hm => ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have h := hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm') hU.uniqueDiffOn
    exact (h.congr fun q hq => (iteratedFDerivWithin_of_isOpen m hU hq).symm).norm
  have hKc : IsCompact (K ×ˢ ({x₀} : Set E)) := hK.prod isCompact_singleton
  have hKsub : K ×ˢ ({x₀} : Set E) ⊆ U := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    obtain rfl := mem_singleton_iff.1 hx
    exact hKU z hz
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hφc.mono hKsub)
  have hN : IsOpen (U ∩ φ ⁻¹' Iio (B + 1)) := hφc.isOpen_inter_preimage hU isOpen_Iio
  have hKN : K ×ˢ ({x₀} : Set E) ⊆ U ∩ φ ⁻¹' Iio (B + 1) := by
    intro q hq
    refine ⟨hKsub hq, ?_⟩
    have := hB q hq
    simp only [mem_preimage, mem_Iio]
    linarith [le_abs_self (φ q), (Real.norm_eq_abs (φ q)).symm.le.trans this]
  obtain ⟨u, v, -, hv, hKu, hxv, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton hN hKN
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv x₀ (hxv rfl)
  refine ⟨δ, hδ, B + 1, fun z hz x hx m hm => ?_⟩
  have hzx : (z, x) ∈ U ∩ φ ⁻¹' Iio (B + 1) := huv ⟨hKu hz, hδv hx⟩
  refine (norm_iteratedFDeriv_prodMk_le U hU n f hf z x hzx.1 hm).trans ?_
  refine le_trans ?_ (le_of_lt hzx.2)
  exact Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m f (z, x)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))

end DbarRegularity

open DbarRegularity

open Metric Set

theorem solution {Z E G : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (U : Set (Z × E)) (hU : IsOpen U) (n : ℕ) (f : Z × E → G)
    (hf : ContDiffOn ℝ n f U) (K : Set Z) (hK : IsCompact K) (x₀ : E)
    (hKU : ∀ z ∈ K, (z, x₀) ∈ U) :
    ∃ δ > 0, ∃ M : ℝ, ∀ z ∈ K, ∀ x ∈ ball x₀ δ, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun y => f (z, y)) x‖ ≤ M :=
  exists_bound_iteratedFDeriv_prodMk_of_isCompact_aux U hU n f hf K hK x₀ hKU
