-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.kills_interior
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:36:00.761981+00:00
-- url     : https://prove2.me/submissions/6983433a-b611-402c-846b-48b0da55f706

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Theorems.hex_41.hex_8d.Thm_PositivityTheory_ThKEnd_Cusp_cosI_mem
import Theorems.hex_7e.hex_cb.Thm_PositivityTheory_ThKEnd_Cusp_cosI_of_mem
import Theorems.hex_e2.hex_69.Thm_PositivityTheory_ThKEnd_Cusp_cosI_of_not
import Theorems.hex_23.hex_90.Thm_PositivityTheory_ThKEnd_Cusp_mem_scl
import Theorems.hex_f8.hex_d1.Thm_PositivityTheory_ThKEnd_Cusp_scl_compact
import Theorems.hex_42.hex_ba.Thm_PositivityTheory_ThKEnd_Cusp_scl_open
import Theorems.hex_ff.hex_33.Thm_PositivityTheory_ThKEnd_Cusp_small
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]
variable [NeBot (𝓝[≠] (0 : k))]
theorem solution {Λ : AddSubgroup V} (ho : IsOpen (Λ : Set V)) (hc : IsCompact (Λ : Set V)) (l : (V → ℂ) →ₗ[ℂ] ℂ) {U Ω : Set V}
    (hU : Kills l U) (h : ∀ Y ∈ Ω, Y ∈ U ∨ ∃ (s : V →ₗ[k] V) (c : ℂ), c ≠ 1 ∧ s Y = Y ∧ (∀ v, s v ∈ Λ ↔ v ∈ Λ) ∧
      ∀ φ ∈ SB V, l (fun y => φ (s y)) = c * l φ) : Kills l (interior Ω) := by
  exact fun φ hφ hs =>
  small (k := k) ho hc l hφ fun Y₀ hY => by
    refine ⟨Ω, mem_interior_iff_mem_nhds.1 (hs _ hY), fun a ha x hx => ?_⟩
    have hm := cosI_mem (scl_open ho a) (scl_compact hc ha) x
    by_cases hh : ∀ y, y - x ∈ scl a Λ → y ∈ U
    · exact hU _ hm fun y hy => hh y (by by_contra e; exact hy (cosI_of_not e))
    · push Not at hh
      obtain ⟨y, hy, hyU⟩ := hh
      obtain ⟨s, c, hc1, hsy, hΛ, hl⟩ := (h y (by simpa using hx _ hy)).resolve_left hyU
      have e : (fun z => cosI (scl a Λ) x (s z)) = cosI (scl a Λ) x := by
        funext z
        have i1 : ∀ w, w - x ∈ scl a Λ ↔ w - y ∈ scl a Λ := fun w =>
          ⟨fun e => by convert sub_mem e hy using 1; abel, fun e => by convert add_mem e hy using 1; abel⟩
        have i2 : s z - x ∈ scl a Λ ↔ z - x ∈ scl a Λ := by
          rw [i1, i1, mem_scl, mem_scl, ← hΛ (a⁻¹ • (z - y)), map_smul, map_sub, hsy]
        by_cases hz : z - x ∈ scl a Λ
        · rw [cosI_of_mem hz, cosI_of_mem (i2.2 hz)]
        · rw [cosI_of_not hz, cosI_of_not fun e => hz (i2.1 e)]
      have := hl _ hm
      rw [e] at this
      have h2 : (c - 1) * l (cosI (scl a Λ) x) = 0 := by rw [sub_mul, ← this]; ring
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc1)
