-- Prove2me | solution 1 for montel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:21.19757+00:00
-- url     : https://prove2.me/submissions/5ebaf072-3494-4d06-b602-3509e3c7354d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_72.hex_f3.Thm_equicontinuousAt_of_norm_le_one

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {ι : Type*} (l : Ultrafilter ι) {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ 1) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn F f (l : Filter ι) U := by
  have hpt : ∀ z, ∃ w, z ∈ U → Tendsto (fun i => F i z) (l : Filter ι) (𝓝 w) := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
        (l.map (fun i => F i z)) (by
          rw [Ultrafilter.coe_map]
          refine tendsto_principal.2 (Eventually.of_forall fun i => ?_)
          rw [mem_closedBall_zero_iff]; exact hb i z hz)
      exact ⟨w, fun _ => by rwa [Ultrafilter.coe_map] at hw⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using hpt
  refine ⟨f, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  have heq : ∀ K' ∈ ({K} : Set (Set ℂ)), EquicontinuousOn F K' := by
    rintro K' rfl x hx
    exact (equicontinuousAt_of_norm_le_one hU hF hb (hKU hx)).equicontinuousWithinAt _
  have key := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K})
    (by simpa using hK) heq (l : Filter ι) f).2 (by
      rw [tendsto_pi_nhds]
      rintro ⟨x, hx⟩
      simp only [sUnion_singleton] at hx
      exact hf x (hKU hx))
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at key
  exact key K rfl
