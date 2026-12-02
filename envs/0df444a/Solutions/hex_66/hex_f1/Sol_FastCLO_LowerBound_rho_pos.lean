-- Prove2me | solution 1 for FastCLO.LowerBound.rho_pos
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:41:19.616087+00:00
-- url     : https://prove2.me/submissions/975d6c71-a17e-45c3-96c5-ca9e49d5b31c

import Mathlib
import Definitions.hex_31.hex_2c.Def_FastCLO_LowerBound_Model
import Definitions.hex_dd.hex_da.Def_FastCLO_LowerBound_Rho

open scoped InnerProductSpace
open FastCLO.LowerBound Filter Topology

lemma fastclo_Z_convex {d : ℕ} (P : Polytope d) : Convex ℝ P.Z := by
  intro x hx y hy a c ha hc hac i
  have h1 := hx i
  have h2 := hy i
  simp only [inner_add_right, inner_smul_right]
  have hb : a * P.b i + c * P.b i = P.b i := by rw [← add_mul, hac, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hc]

lemma fastclo_ext_eq {d : ℕ} (P : Polytope d) {z w : Vec d} (hz : z ∈ P.ext) (hw : w ∈ P.ext)
    (h : {i | ⟪P.A i, z⟫_ℝ = P.b i} = {i | ⟪P.A i, w⟫_ℝ = P.b i}) : w = z := by
  have hzZ : z ∈ P.Z := hz.1
  have hwZ : w ∈ P.Z := hw.1
  have hev : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), ⟪P.A i, z - t • (w - z)⟫_ℝ ≤ P.b i := by
    intro i
    rcases (hzZ i).lt_or_eq with hlt | heq
    · have hc : Continuous fun t : ℝ => ⟪P.A i, z - t • (w - z)⟫_ℝ := by fun_prop
      have := hc.tendsto 0
      simp only [zero_smul, sub_zero] at this
      exact (this.eventually (gt_mem_nhds hlt)).mono fun t ht => ht.le
    · have hi : i ∈ {i | ⟪P.A i, w⟫_ℝ = P.b i} := h ▸ heq
      simp only [Set.mem_ofPred_eq] at hi
      refine Eventually.of_forall fun t => ?_
      simp only [inner_sub_right, inner_smul_right, hi, heq]
      linarith
  have hall : ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ i, ⟪P.A i, z - t • (w - z)⟫_ℝ ≤ P.b i) ∧ t ∈ Set.Ioo 0 1 :=
    ((eventually_all.2 hev).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨t, ht1, ht0, ht1'⟩ := hall.exists
  have hx1 : z - t • (w - z) ∈ P.Z := ht1
  have hx2 : z + t • (w - z) ∈ P.Z := by
    have := fastclo_Z_convex P hzZ hwZ (a := 1 - t) (b := t) (by linarith) ht0.le (by ring)
    convert this using 1
    simp only [smul_sub, sub_smul, one_smul]; abel
  have hmem : z ∈ openSegment ℝ (z - t • (w - z)) (z + t • (w - z)) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have := hz.2 hx1 hx2 hmem
  have h0 : t • (w - z) = 0 := by
    have : z - t • (w - z) - z = 0 := by rw [this, sub_self]
    simpa using this
  rcases smul_eq_zero.1 h0 with h | h
  · exact absurd h ht0.ne'
  · exact (sub_eq_zero.1 h)

lemma fastclo_ext_finite {d : ℕ} (P : Polytope d) : P.ext.Finite := by
  refine Set.Finite.of_finite_image (f := fun z => {i | ⟪P.A i, z⟫_ℝ = P.b i}) (Set.toFinite _) ?_
  intro z hz w hw h
  exact (fastclo_ext_eq P hz hw h).symm

theorem solution {d : ℕ} (P : Polytope d) (h : P.ext.Nontrivial) : 0 < rho P := by
  have hfin := fastclo_ext_finite P
  set f : Vec d → ℝ := fun z => Metric.infDist z (convexHull ℝ (P.ext \ {z})) with hf
  have hpos : ∀ z ∈ P.ext, 0 < f z := by
    intro z hz
    have hnot : z ∉ convexHull ℝ (P.ext \ {z}) := by
      intro hm
      have h2 := ((Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff (fastclo_Z_convex P)).1 hz).2
      exact h2 (convexHull_mono (Set.sdiff_subset_sdiff_left (fun x hx => hx.1)) hm)
    have hcl : IsClosed (convexHull ℝ (P.ext \ {z})) :=
      ((hfin.subset Set.sdiff_subset).isCompact_convexHull ℝ).isClosed
    obtain ⟨w, hw, hwz⟩ := h.exists_ne z
    have hne : (convexHull ℝ (P.ext \ {z})).Nonempty :=
      ⟨w, subset_convexHull ℝ _ ⟨hw, hwz⟩⟩
    exact (hcl.notMem_iff_infDist_pos hne).1 hnot
  obtain ⟨z0, hz0, hmin⟩ := Set.exists_min_image P.ext f hfin h.nonempty
  refine lt_of_lt_of_le (hpos z0 hz0) (le_csInf ?_ ?_)
  · obtain ⟨z, hz, w, hw, hwz⟩ := h
    exact ⟨_, z, hz, w, subset_convexHull ℝ _ ⟨hw, hwz.symm⟩, rfl⟩
  · rintro r ⟨z, hz, z', hz', rfl⟩
    calc f z0 ≤ f z := hmin z hz
      _ ≤ ‖z - z'‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz'
