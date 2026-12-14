-- Prove2me | solution 1 for FWIterates.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:21.390221+00:00
-- url     : https://prove2.me/submissions/e2cd3d71-1ad1-4842-bc3c-76303b9fb66d

import Mathlib
import Definitions.hex_6f.hex_e1.Def_FWIterates_IsSketch
import Definitions.hex_9a.hex_ac.Def_FWIterates_IsInterpolant

open FWIterates Set Filter
open scoped RealInnerProductSpace Topology

private lemma rises_on_right {g p : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (p t) t)
    (hp : HasDerivAt p a 0) (h0 : p 0 = 0) (ha : 0 < a) :
    ∃ t ∈ Icc (0 : ℝ) 1, g 0 < g t := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hp).eventually (eventually_gt_nhds ha)
    filter_upwards [nhdsGT_le_nhdsNE _ hs, self_mem_nhdsWithin] with t ht ht'
    exact pos_of_slope_pos ht' ht h0
  obtain ⟨t, ht, hpt⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset
    (zero_lt_one : (0 : ℝ) < 1)).mp hpos
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt g (p s) s :=
    fun s hs => hg s ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope g p ht.1
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hps : 0 < p s := hpt hs
  rw [he, div_pos_iff_of_pos_right (sub_pos.mpr ht.1)] at hps
  exact ⟨t, ⟨ht.1.le, ht.2⟩, sub_pos.mp hps⟩

private lemma strict_of_tangent_curvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E → ℝ} {z y : E} (hD : IsOpen D) (hf : ConvexOn ℝ D f)
    (hc : ContDiffOn ℝ 2 f D) (hz : z ∈ D) (hy : y ∈ D)
    (h0 : fderiv ℝ f z (y - z) = 0)
    (h2 : 0 < fderiv ℝ (fderiv ℝ f) z (y - z) (y - z)) : f z < f y := by
  let w := y - z
  let L := fun t : ℝ => z + t • w
  let p := fun t : ℝ => fderiv ℝ f (L t) w
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ L) (p t) t := by
    intro t ht
    have hL : HasDerivAt L w t := by
      simpa only [L, one_smul] using ((hasDerivAt_id' t).smul_const w).const_add z
    have hm : L t ∈ D := hf.1.add_smul_sub_mem hz hy ht
    have hd := (hc.contDiffAt (hD.mem_nhds hm)).differentiableAt (by norm_num)
    exact hd.hasFDerivAt.comp_hasDerivAt t hL
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hc.contDiffAt (hD.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hp : HasDerivAt p (fderiv ℝ (fderiv ℝ f) z w w) 0 := by
    have hh := hdf.hasFDerivAt.hasLineDerivAt w
    unfold HasLineDerivAt at hh
    simpa only [p, L, map_zero, add_zero] using hh.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have hp0 : p 0 = 0 := by simpa [p, L, w] using h0
  obtain ⟨t, ht, hlt⟩ := rises_on_right hg hp hp0 h2
  have hseg : L t ∈ segment ℝ z y := by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hlt' : f z < f (L t) := by simpa [L] using hlt
  by_contra! hle
  exact hlt'.not_ge ((hf.le_on_segment hz hy hseg).trans (max_le le_rfl hle))

theorem solution (P : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
    (V u : ℕ → EuclideanSpace ℝ (Fin 2)) (δ : ℕ → ℝ) (hS : IsSketch P V u δ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (hD : IsOpen D) (hDc : Convex ℝ D) (hPD : P 0 ⊆ D)
    (d : ℕ) (hd : 2 ≤ d) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (η : ℕ → ℝ)
    (hI : IsInterpolant D d P V u δ f η)
    (C : Set (EuclideanSpace ℝ (Fin 2))) (hCD : C ⊆ D) (hC : IsCompact C) (hCc : Convex ℝ C)
    (x v : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ C) (hv : v ∈ C) (k : ℕ)
    (hVk : V k ∈ segment ℝ x v) (horth : ⟪v - x, u k⟫ = 0)
    (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hls : ∀ γ' ∈ Set.Icc (0 : ℝ) 1, f (x + γ • (v - x)) ≤ f (x + γ' • (v - x))) :
    (1 - γ) • x + γ • v = V k := by
  let y := x + γ • (v - x)
  have hy : y ∈ D := hCD (hCc.add_smul_sub_mem hx hv hγ)
  have hz : V k ∈ D := hCD (hCc.segment_subset hx hv hVk)
  rw [segment_eq_image'] at hVk
  obtain ⟨s, hs, he⟩ := hVk
  change x + s • (v - x) = V k at he
  have hle : f y ≤ f (V k) := he ▸ hls s hs
  have hw : y - V k = (γ - s) • (v - x) := by
    rw [← he, sub_smul]
    exact add_sub_add_left_eq_sub _ _ _
  obtain ⟨c, _, hc⟩ := hI.gradient_colinear k
  have ht : ⟪y - V k, gradient f (V k)⟫ = 0 := by
    rw [hc, hw, real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  have h0 : fderiv ℝ f (V k) (y - V k) = 0 := by
    rw [← inner_gradient_left, real_inner_comm]
    exact ht
  suffices y = V k by
    rw [← this]
    simp only [y, smul_sub, sub_smul, one_smul]
    abel
  by_contra hne
  obtain ⟨ℓ, hvtx, _⟩ := hS.admissible k
  have h2 := (hI.positive_curvature ℓ (V k) hz (hI.vertex_level ℓ (V k) hvtx)).2
    (y - V k) (sub_ne_zero.mpr hne) ht
  have hsmooth : ContDiffOn ℝ 2 f D := hI.contDiffOn.of_le (by exact_mod_cast hd)
  exact (strict_of_tangent_curvature hD hI.convexOn hsmooth hz hy h0 h2).not_ge hle
