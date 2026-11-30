-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_LelongWeightLimit_exists_contDiff_eqOn_559fbad3aef1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T05:22:01.69037+00:00
-- url     : https://prove2.me/submissions/fe8cb88d-6a32-443d-8c38-0ce48c2b6095

import Mathlib
import Definitions.hex_20.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StLelongWeightLimit
import Definitions.hex_2d.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StLelongWeightDiff
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_47.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongWeightLimit
import Theorems.hex_56.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_smoothNear_of_contDiff_4853c0abca34
import Theorems.hex_17.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_contDiff_linEval_b27409562f54
import Theorems.hex_05.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_contDiff_logReg_5c8a3bcec6de
import Theorems.hex_86.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_of_contDiff_8ca53b5543f3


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology Matrix Set
open scoped ContDiff Manifold
open GroundTheory.Heights₂.Heights (varInt chartInt SmoothNear localMult linEval linForm logReg contDiff_linEval
  contDiff_logReg smoothNear_of_contDiff)
open GroundTheory.Heights₂.Heights.Targets.LelongWeightLimit
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.Targets.LelongWeightLimit
theorem _root_.solution {Z : Set (Fin n → ℂ)} (hZ : IsClosed Z) {f : (Fin n → ℂ) → ℝ}
    (hf : SmoothNear Z f) (hfc : HasCompactSupport f) :
    ∃ g : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ Z, g x = f x := by
  obtain ⟨U, hU, hZU, hfU⟩ := hf
  have hK : IsCompact (Z ∩ tsupport f) := hfc.isCompact.inter_left hZ
  obtain ⟨V, hV, hKV, hVU, -⟩ :=
    exists_open_between_and_isCompact_closure hK hU (inter_subset_left.trans hZU)
  obtain ⟨θ, hθ, -, hθs, hθ1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, Fin n → ℂ) (n := ⊤) hV hK.isClosed hKV
  rw [contMDiff_iff_contDiff] at hθ
  refine ⟨θ * f, ?_, hfc.mul_left, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact hθ.contDiffAt.mul (hfU.contDiffAt (hU.mem_nhds hx))
    · have hev : θ * f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hVU h)] with y hy
        have : θ y = 0 := by
          by_contra h
          exact hy (subset_closure (hθs ▸ (Function.mem_support.mpr h)))
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases hxf : x ∈ tsupport f
    · rw [Pi.mul_apply, (hθ1 x).1 ⟨hx, hxf⟩, one_mul]
    · rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hxf, mul_zero]
end GroundTheory.Heights₂.Heights.Targets.LelongWeightLimit
