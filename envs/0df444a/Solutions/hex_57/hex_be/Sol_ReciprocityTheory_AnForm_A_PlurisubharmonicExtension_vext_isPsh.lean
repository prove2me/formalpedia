-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.vext_isPsh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:21:51.902017+00:00
-- url     : https://prove2.me/submissions/9095c4a1-d480-4702-838e-5684b354e3df

import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Theorems.hex_66.hex_f5.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_cont_circ
import Theorems.hex_b5.hex_58.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_ge
import Theorems.hex_78.hex_63.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_usc
import Theorems.hex_12.hex_16.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_bdd
import Theorems.hex_74.hex_54.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_circ_meas
import Theorems.hex_5a.hex_4c.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_good
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad
import Theorems.hex_03.hex_d0.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_ii_of_bdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology MeasureTheory
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open ReciprocityTheory.AnForm.A
variable {D : ℕ} {U : Set (Fin D → ℂ)} {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {C κ : ℝ}
variable (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) (hc : ContinuousOn u (U \ coordDiv S))
    (hpsh : IsPsh (U \ coordDiv S) u)
    (hg : ∀ z ∈ U \ coordDiv S, u z ≤ C * log (exp 1 + ∑ i ∈ S, log ‖z i‖⁻¹))
include hU hU1 hc hpsh hg
namespace ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
theorem _root_.solution : IsPsh U (vext U S u κ) := by
  refine ⟨vext_usc hU hU1 hc hpsh hg, fun z w hD => ⟨?_, ?_⟩⟩
  · set Dk := (fun ζ : ℂ => z + ζ • w) '' closedBall 0 1 with hDkdef
    have hDk : IsCompact Dk := (isCompact_closedBall _ _).image (by fun_prop)
    have hDkU : Dk ⊆ U := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact hD ζ (mem_closedBall_zero_iff.1 hζ)
    obtain ⟨M, hM⟩ := vext_bdd (κ := κ) hU hU1 hc hpsh hg hDk hDkU
    have hin : ∀ θ, z + circleMap 0 1 θ • w ∈ Dk := fun θ =>
      ⟨circleMap 0 1 θ, mem_closedBall_zero_iff.2 (by rw [norm_circleMap_zero]; simp), rfl⟩
    show IntervalIntegrable (fun θ => vext U S u κ (z + circleMap 0 1 θ • w)) volume 0 (2 * π)
    refine ii_of_bdd (vext_circ_meas hU hU1 hc hpsh hg (cont_circ z w 1)
      (fun θ => hDkU (hin θ))) (max |M| |κ|) (fun θ => ?_) _ _
    have h1 := hM _ (hin θ)
    have h2 := vext_ge (κ := κ) hU hU1 hc hpsh hg (hDkU (hin θ))
    rw [abs_le]
    constructor
    · have := neg_abs_le κ
      have := le_abs_self κ
      have := le_max_right |M| |κ|
      linarith
    · have := le_abs_self M
      have := le_max_left |M| |κ|
      linarith
  · have hzU : z ∈ U := by simpa using hD 0 (by simp)
    by_cases hzA : z ∈ coordDiv S
    · exact bad hU hU1 hc hpsh hg hzU hzA hD
    · exact good hU hU1 hc hpsh hg hzA hD
end ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
