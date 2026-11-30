-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.invDom_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:15:46.965941+00:00
-- url     : https://prove2.me/submissions/42a2fc83-334f-4469-a5b3-c28bc0d758af

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_c6.hex_97.Thm_GroundTheory_PAdicHodge_Laurent_eq_single_cmul_domTail
import Theorems.hex_54.hex_a2.Thm_GroundTheory_PAdicHodge_Laurent_domTail_spec
import Theorems.hex_8f.hex_8d.Thm_GroundTheory_PAdicHodge_Laurent_cmul_rearrange
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_e9.hex_0a.Thm_GroundTheory_PAdicHodge_Laurent_cmul_one_add_geomInv
import Theorems.hex_d2.hex_89.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_left
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hρ : 0 < ρ) (h : ConvergesAt a ρ) (ha : a ≠ 0) {N : ℤ}
    (hN : ∀ m, m ≠ N → ‖a m‖ * ρ ^ m < ‖a N‖ * ρ ^ N) :
    ConvergesAt (invDom a N) ρ ∧ cmul a (invDom a N) = Pi.single 0 1 := by
  have haN : a N ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Function.ne_iff.1 ha
    have := hN m (fun e => hm (e ▸ h0))
    rw [h0, norm_zero, zero_mul] at this
    exact absurd this (not_lt.2 (by positivity))
  obtain ⟨hu, hq⟩ := domTail_spec hρ h ha hN
  have hw := hu.geomInv hρ hq
  have hs1 := convergesAt_single N (a N) ρ
  have hs2 := convergesAt_single (-N) (a N)⁻¹ ρ
  refine ⟨hs2.cmul hρ hw, ?_⟩
  have e := eq_single_cmul_domTail haN
  rw [show cmul a (invDom a N) = cmul (cmul (Pi.single N (a N)) (Pi.single 0 1 + domTail a N))
    (invDom a N) from congrArg (fun x => cmul x (invDom a N)) e]
  unfold invDom
  rw [cmul_rearrange hρ hs1 ((convergesAt_single 0 1 ρ).add hρ hu) hs2 hw,
    cmul_one_add_geomInv hρ hu hq, cmul_single_zero_one, cmul_single_left]
  funext n
  simp only [Pi.single_apply, sub_neg_eq_add]
  by_cases hn : n = 0
  · subst hn; simp [haN]
  · simp [hn, show n + N ≠ N by omega]
end GroundTheory.PAdicHodge.Laurent
