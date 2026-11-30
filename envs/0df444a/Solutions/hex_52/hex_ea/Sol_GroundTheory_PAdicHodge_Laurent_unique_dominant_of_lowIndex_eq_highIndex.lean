-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.unique_dominant_of_lowIndex_eq_highIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:19:28.11429+00:00
-- url     : https://prove2.me/submissions/356da1de-276c-4a78-bebf-4807fb9031ca

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex
import Theorems.hex_bb.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_lowIndex_eq_highIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {α β : ℝ} (hα : 0 < α)
    (hconv : ∀ ρ ∈ Set.Icc α β, ConvergesAt a ρ) (ha : a ≠ 0)
    (h : lowIndex a α = highIndex a β) {ρ : ℝ} (hρ : ρ ∈ Set.Icc α β) :
    ∀ m, m ≠ lowIndex a α → ‖a m‖ * ρ ^ m < ‖a (lowIndex a α)‖ * ρ ^ (lowIndex a α) := by
  have hαβ : α ≤ β := hρ.1.trans hρ.2
  have hρ0 : 0 < ρ := hα.trans_le hρ.1
  have hcα := hconv α ⟨le_rfl, hαβ⟩
  have hcβ := hconv β ⟨hαβ, le_rfl⟩
  have hc := hconv ρ hρ
  have h1 := lowIndex_mono hα hρ.1 hcα hc ha
  have h2 := highIndex_mono hρ0 hρ.2 hc hcβ ha
  have h3 := lowIndex_le_highIndex hρ0 hc ha
  have e1 : lowIndex a ρ = lowIndex a α := by omega
  have e2 : lowIndex a ρ = highIndex a ρ := by omega
  intro m hm
  have := weight_lt_of_lowIndex_eq_highIndex hρ0 hc ha e2 m (by rw [e1]; exact hm)
  rwa [e1] at this
end GroundTheory.PAdicHodge.Laurent
