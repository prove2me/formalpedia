-- Prove2me | solution 1 for Noba2021.Bridges.noUpwardJumpUniformLocalRise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:35:59.87829+00:00
-- url     : https://prove2.me/submissions/0cf2b596-a34f-44de-ba20-6c6c0ca1de70

import Mathlib
open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution (f L : ℝ → ℝ) (T : ℝ)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hl : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (L x)))
    (hNo : ∀ x∈Icc (0:ℝ) T, f x≤L x)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ > 0, ∀ s t : ℝ, s∈Icc 0 T → t∈Icc 0 T → s≤t → t-s<δ → f t-f s<ε := by
  let K := Icc (0:ℝ) T
  let U (x : K) := {y : ℝ | (y<x → |f y-L x|<ε/3) ∧ (x≤y → |f y-f x|<ε/3)}
  have hU (x : K) : U x∈𝓝 (x:ℝ) := by
    have H₁ := (Metric.tendsto_nhds.mp (hl x)) (ε/3) (by linarith)
    have H₂ := (Metric.tendsto_nhds.mp (hr x).tendsto) (ε/3) (by linarith)
    obtain ⟨S,hS,hS'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H₁
    obtain ⟨R,hR,hR'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H₂
    apply mem_of_superset (inter_mem hS hR)
    intro y hy
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have h' := hS' ⟨hy.1,h⟩
      change dist (f y) (L x)<ε/3 at h'
      simpa only [Real.dist_eq] using h'
    · have h' := hR' ⟨hy.2,h⟩
      change dist (f y) (f x)<ε/3 at h'
      simpa only [Real.dist_eq] using h'
  have hOpen (x : K) : (x:ℝ) ∈ interior (U x) := mem_interior_iff_mem_nhds.mpr (hU x)
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric (c:=fun x : K => interior (U x))
    isCompact_Icc (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hOpen ⟨x,hx⟩⟩)
  refine ⟨δ,hδ,fun s t hs ht hst hmesh => ?_⟩
  obtain ⟨x,hx⟩ := hd s hs
  have hsU := interior_subset (hx (Metric.mem_ball_self hδ))
  have htU := interior_subset (hx (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hmesh))
  have hNo' := hNo x x.2
  rcases lt_or_ge s (x:ℝ) with hS|hS
  · have hs' := abs_lt.mp (hsU.1 hS)
    rcases lt_or_ge t (x:ℝ) with hT|hT
    · have ht' := abs_lt.mp (htU.1 hT)
      linarith
    · have ht' := abs_lt.mp (htU.2 hT)
      linarith
  · have hs' := abs_lt.mp (hsU.2 hS)
    have ht' := abs_lt.mp (htU.2 (hS.trans hst))
    linarith
