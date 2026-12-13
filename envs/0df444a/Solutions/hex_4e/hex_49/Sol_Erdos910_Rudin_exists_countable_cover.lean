-- Prove2me | solution 1 for Erdos910.Rudin.exists_countable_cover
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:41:22.60701+00:00
-- url     : https://prove2.me/submissions/e2ee9d38-ab42-4204-88a6-a3e21a4e35c2

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_fb.hex_92.Thm_Erdos910_Rudin_Plane_GB_mono

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
variable {Z : Type*} [TopologicalSpace Z]
theorem solution {g : ℝ → Z} {α β : ℝ} (hg : ContinuousOn g (Icc α β))
    {Y O : Set Z} (hY : g '' Icc α β ⊆ Y) (hO : IsOpen O) :
    ∃ T : Set Z, T.Countable ∧ T ⊆ Y ∩ O ∧
      ∀ x ∈ Icc α β, g x ∈ O → ∃ t ∈ T, g x ∈ connectedComponentIn (Y ∩ O) t := by
  set D : Set ℝ := {q | q ∈ Icc α β ∧ g q ∈ O ∧ (q = α ∨ q ∈ range ((↑) : ℚ → ℝ))} with hD
  refine ⟨g '' D, ?_, ?_, ?_⟩
  · refine Countable.image ?_ _
    refine ((countable_range ((↑) : ℚ → ℝ)).insert α).mono ?_
    rintro q ⟨-, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro _ ⟨q, ⟨hq, hqO, -⟩, rfl⟩
    exact ⟨hY (mem_image_of_mem g hq), hqO⟩
  · intro x hx hxO
    -- a neighbourhood of `x` in `[α, β]` mapped into `O`
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ y ∈ Icc α β, dist y x < ε → g y ∈ O := by
      have := (hg x hx).preimage_mem_nhdsWithin (hO.mem_nhds hxO)
      rcases Metric.mem_nhdsWithin_iff.1 this with ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun y hy hyx => h ⟨mem_ball.2 hyx, hy⟩⟩
    -- a point of `D` close to `x`
    obtain ⟨q, hqD, hqx⟩ : ∃ q ∈ D, dist q x < ε := by
      rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
      · have hxa : x = α := by linarith [hx.1, hx.2]
        refine ⟨α, ⟨⟨le_rfl, by linarith⟩, by rw [← hxa]; exact hxO, Or.inl rfl⟩, ?_⟩
        rw [hxa, dist_self]
        exact hε
      · have hlt : max α (x - ε) < min β (x + ε) := by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          exact ⟨⟨hab, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
        have hrI : (r : ℝ) ∈ Icc α β :=
          ⟨(le_max_left _ _).trans hr1.le, hr2.le.trans (min_le_left _ _)⟩
        have hrx : dist (r : ℝ) x < ε := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [le_max_right α (x - ε), min_le_right β (x + ε)]
        exact ⟨r, ⟨hrI, hball _ hrI hrx, Or.inr ⟨r, rfl⟩⟩, hrx⟩
    refine ⟨g q, mem_image_of_mem g hqD, ?_⟩
    have hsub : uIcc x q ⊆ Icc α β := uIcc_subset_Icc hx hqD.1
    have hconn : IsPreconnected (g '' uIcc x q) := isPreconnected_uIcc.image _ (hg.mono hsub)
    have hin : g '' uIcc x q ⊆ Y ∩ O := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hY (mem_image_of_mem g (hsub hy)), hball y (hsub hy) ?_⟩
      rw [Real.dist_eq]
      rw [Real.dist_eq] at hqx
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hy) hqx
    exact hconn.subset_connectedComponentIn (mem_image_of_mem g right_mem_uIcc) hin
      (mem_image_of_mem g left_mem_uIcc)
