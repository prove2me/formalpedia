-- Prove2me | solution 1 for minmax_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:20.569815+00:00
-- url     : https://prove2.me/submissions/9abc9b10-0741-4d75-897e-a394f862c44c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {S1 S2 : Submodule ℝ (ℂ → ℝ)} {R1 R2 : (ℂ → ℝ) → ENNReal}
    (P : (ℂ → ℝ) →ₗ[ℝ] (ℂ → ℝ)) (hPS : ∀ u ∈ S1, P u ∈ S2)
    (hinj : ∀ u ∈ S1, P u = 0 → u = 0) (hR : ∀ u ∈ S1, u ≠ 0 → R2 (P u) ≤ R1 u) (j : ℕ) :
    minmax S2 R2 j ≤ minmax S1 R1 j := by
  classical
  conv_rhs => unfold minmax
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hj => ?_
  have hinjV : Function.Injective (P.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hinj x (hV x.2) (by simpa using hx))
  set W := LinearMap.range (P.domRestrict V) with hW
  have hWdim : Module.finrank ℝ W = j := by
    rw [hW, LinearMap.finrank_range_of_inj hinjV, hj]
  have hWle : W ≤ S2 := by
    rintro _ ⟨x, rfl⟩
    exact hPS x (hV x.2)
  calc minmax S2 R2 j ≤ ⨆ (v : ℂ → ℝ) (_ : v ∈ W) (_ : v ≠ 0), R2 v := by
        unfold minmax
        exact iInf_le_of_le W (iInf_le_of_le hWle (iInf_le_of_le hWdim le_rfl))
    _ ≤ _ := by
        refine iSup_le fun v => iSup_le fun hv => iSup_le fun hv0 => ?_
        obtain ⟨x, rfl⟩ := hv
        have hx0 : (x : ℂ → ℝ) ≠ 0 := by
          rintro h
          apply hv0
          simp [h]
        calc R2 (P.domRestrict V x) ≤ R1 x := hR x (hV x.2) hx0
          _ ≤ _ := le_iSup_of_le (x : ℂ → ℝ) (le_iSup_of_le x.2
            (le_iSup (fun _ : (x : ℂ → ℝ) ≠ 0 => R1 x) hx0))
