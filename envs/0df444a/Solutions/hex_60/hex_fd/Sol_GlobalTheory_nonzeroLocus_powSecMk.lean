-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_powSecMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:09:16.519201+00:00
-- url     : https://prove2.me/submissions/a741a005-1b8f-48fb-87a8-c9f0b4c2bffd

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_14.hex_ee.Thm_GlobalTheory_nonzeroLocus_pow_eq_of
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk

set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {l m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (n : ℕ) (f : ∀ i, Γ(X, L.U i)) (h) :
    nonzeroLocus (powSecMk n f h) = ⨆ i, X.basicOpen (f i) := by
  refine nonzeroLocus_pow_eq_of _ _ (fun y hy => ?_) fun y J hJ => ?_
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
    exact ⟨fun _ => i, mem_powChart.2 (X.basicOpen_le _ hi)⟩
  · rw [powFn_powSecMk, gs_res _ y _ hJ, isUnit_gs_iff (𝟙 X) y _ (mem_powChart.1 hJ), Opens.mem_iSup]
    constructor
    · exact fun hy => ⟨_, hy⟩
    · rintro ⟨i, hi⟩
      have hy : y ∈ L.U i ⊓ L.U (J PUnit.unit) := ⟨X.basicOpen_le _ hi, mem_powChart.1 hJ⟩
      have e := congrArg (gs (𝟙 X) y _) (h i (J PUnit.unit))
      rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_pow _ y _ hy, gs_unit _ y _ hy] at e
      have hu := (isUnit_gs_iff (𝟙 X) y _ hy.1 (f i)).2 hi
      rw [e] at hu
      exact (isUnit_gs_iff (𝟙 X) y _ hy.2 _).1 (IsUnit.mul_iff.1 hu).2
end GlobalTheory
