-- Prove2me | solution 1 for Moise.manifoldBoundary_chart_invariant
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:13:54.053756+00:00
-- url     : https://prove2.me/submissions/0512610e-fc71-4f41-a19e-9216dc004f99

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Theorems.hex_ac.hex_48.Thm_Plasticity_Topology_isOpen_image_of_injOn_of_finrank_eq

open Moise

theorem solution (n : ℕ) (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary n M) {x : M} (hx : x ∈ manifoldBoundary n M)
    (U : Set M) (V : Set (EuclideanSpace ℝ (Fin n)))
    (hU : IsOpen U) (hxU : x ∈ U) (hV : IsOpen V)
    (φ : U ≃ₜ {y ∈ V | ∀ h : 0 < n, 0 ≤ y ⟨0, h⟩}) :
    ∃ h : 0 < n, (φ ⟨x, hxU⟩).1 ⟨0, h⟩ = 0 := by
  classical
  obtain ⟨U₀, V₀, hU₀, hxU₀, hV₀, ψ, hn, hψx⟩ := hx
  refine ⟨hn, ?_⟩
  let i : Fin n := ⟨0, hn⟩
  have hnonneg : 0 ≤ (φ ⟨x, hxU⟩).1 i := (φ ⟨x, hxU⟩).2.2 hn
  by_contra hne
  have hpos : 0 < (φ ⟨x, hxU⟩).1 i := lt_of_le_of_ne hnonneg (Ne.symm hne)
  let HV : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ V | ∀ h : 0 < n, 0 ≤ y ⟨0, h⟩}
  have memHV : ∀ z, z ∈ V → 0 < z i → z ∈ HV := fun z hzV hzi => ⟨hzV, fun _ => hzi.le⟩
  -- going back to `M` through `φ`
  let g : EuclideanSpace ℝ (Fin n) → M := fun z =>
    if hz : z ∈ HV then (φ.symm ⟨z, hz⟩).1 else x
  have hg : ∀ z (hz : z ∈ HV), g z = (φ.symm ⟨z, hz⟩).1 := fun z hz => by simp [g, hz]
  -- the open set of interior points of the `φ`-chart that lie in the `ψ`-chart
  let B : Set (EuclideanSpace ℝ (Fin n)) := {z | z ∈ V ∧ 0 < z i ∧ g z ∈ U₀}
  have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin n) => z i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  have hBopen : IsOpen B := by
    have hA : IsOpen (φ.symm ⁻¹' (Subtype.val ⁻¹' U₀) : Set HV) :=
      (hU₀.preimage continuous_subtype_val).preimage φ.symm.continuous
    obtain ⟨Q, hQ, hQA⟩ := isOpen_induced_iff.mp hA
    have hB : B = Q ∩ V ∩ {z | 0 < z i} := by
      ext z
      constructor
      · rintro ⟨hzV, hzi, hzU⟩
        have hz := memHV z hzV hzi
        have : (⟨z, hz⟩ : HV) ∈ Subtype.val ⁻¹' Q := by
          rw [hQA]; show (φ.symm ⟨z, hz⟩).1 ∈ U₀; rw [← hg z hz]; exact hzU
        exact ⟨⟨this, hzV⟩, hzi⟩
      · rintro ⟨⟨hzQ, hzV⟩, hzi⟩
        have hz := memHV z hzV hzi
        have : (⟨z, hz⟩ : HV) ∈ Subtype.val ⁻¹' Q := hzQ
        rw [hQA] at this
        exact ⟨hzV, hzi, by rw [hg z hz]; exact this⟩
    rw [hB]
    exact (hQ.inter hV).inter (isOpen_lt continuous_const hcoord)
  -- the transition map
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
    if hz : g z ∈ U₀ then (ψ ⟨g z, hz⟩).1 else 0
  have hf : ∀ z (hz : g z ∈ U₀), f z = (ψ ⟨g z, hz⟩).1 := fun z hz => by simp [f, hz]
  let k : B → U₀ := fun b =>
    ⟨(φ.symm ⟨b.1, memHV b.1 b.2.1 b.2.2.1⟩).1, by
      rw [← hg]; exact b.2.2.2⟩
  have hkc : Continuous k := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.symm.continuous.comp ?_)) _
    exact Continuous.subtype_mk continuous_subtype_val _
  have hfk : ∀ b : B, f b.1 = (ψ (k b)).1 := by
    intro b
    rw [hf b.1 b.2.2.2]
    congr 2
    exact Subtype.ext (hg _ _)
  have hfc : ContinuousOn f B := by
    rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp (ψ.continuous.comp hkc)).congr ?_
    intro b
    exact (hfk b).symm
  have hfinj : Set.InjOn f B := by
    intro z hz z' hz' hzz
    rw [hf z hz.2.2, hf z' hz'.2.2] at hzz
    have h1 := ψ.injective (Subtype.ext hzz)
    have h2 : g z = g z' := congrArg Subtype.val h1
    rw [hg z (memHV z hz.1 hz.2.1), hg z' (memHV z' hz'.1 hz'.2.1)] at h2
    have h3 := φ.symm.injective (Subtype.ext h2)
    exact congrArg Subtype.val h3
  have hopen : IsOpen (f '' B) :=
    Plasticity.Topology.isOpen_image_of_injOn_of_finrank_eq rfl B hBopen f hfc hfinj
  -- the image contains `ψ x`, which lies on the boundary hyperplane
  let p : EuclideanSpace ℝ (Fin n) := (ψ ⟨x, hxU₀⟩).1
  have hp : p ∈ f '' B := by
    let z₀ := (φ ⟨x, hxU⟩).1
    have hz₀ : z₀ ∈ HV := (φ ⟨x, hxU⟩).2
    have hgz : g z₀ = x := by
      rw [hg z₀ hz₀]
      simp [z₀]
    have hgzU : g z₀ ∈ U₀ := hgz ▸ hxU₀
    refine ⟨z₀, ⟨hz₀.1, hpos, hgzU⟩, ?_⟩
    rw [hf z₀ hgzU]
    congr 2
    exact Subtype.ext hgz
  have himg : ∀ w ∈ f '' B, 0 ≤ w i := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hf z hz.2.2]
    exact (ψ ⟨g z, hz.2.2⟩).2.2 hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  let q : EuclideanSpace ℝ (Fin n) := p - (ε / 2) • EuclideanSpace.single i 1
  have hq : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [q, sub_sub_cancel_left, norm_neg, norm_smul, EuclideanSpace.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have hq0 := himg q (hball hq)
  have hpi : p i = 0 := hψx
  simp only [q, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply, if_true,
    smul_eq_mul, mul_one, hpi] at hq0
  linarith
