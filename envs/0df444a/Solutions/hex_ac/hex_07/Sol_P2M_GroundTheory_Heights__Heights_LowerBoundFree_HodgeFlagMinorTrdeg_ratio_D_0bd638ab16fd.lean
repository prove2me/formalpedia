-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_ratio_D_0bd638ab16fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:51:18.581998+00:00
-- url     : https://prove2.me/submissions/435077ec-7f6d-4b2d-9a2a-ad9a5bbb6c48

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_b0.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_block_f5f46acb9a70
import Theorems.hex_b4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_zero_block_767b806c9100
import Theorems.hex_f7.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_topLeft_eq_c7538a4e5fba
import Theorems.hex_e1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_botRight_eq_0dfb306f4e5f
import Theorems.hex_cd.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_det_genMatFr_ne_zero_9ac6a0f33e38
import Theorems.hex_cb.hex_68.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_mapAlg_02373c15be57
import Theorems.hex_53.hex_59.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_det_mapAlg_2fc6bc9fef85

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type)
variable {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution (τ : Ψ) (a : Fin (n - j - 1)) (b : Fin (n - j)) (hab : (a : ℕ) < b) (A : Fin (n - 1)) (B : Fin n)
    (hA : (A : ℕ) = j + a) (hB : (B : ℕ) = j + b) :
    pivotMinor (genMat0Fr F Ψ n j τ) A B / leadMinor (genMat0Fr F Ψ n j τ) A =
      φD F Ψ h (pivotRatio F Ψ (n - j) (τ, ⟨a, ⟨b, hab⟩⟩)) := by
  have hz := zero_block F Ψ (n := n) (j := j) τ
  rw [pivotMinor_block h _ hz a b A B hA hB, leadMinor,
    pivotMinor_block h _ hz a (Fin.castLE (Nat.sub_le (n - j) 1) a) A _ hA (by simp [hA]),
    mul_div_mul_left _ _ (by rw [topLeft_eq, det_mapAlg]; exact (map_ne_zero_iff _ (φA F Ψ h).toRingHom.injective).2 (det_genMatFr_ne_zero F Ψ j τ)),
    botRight_eq, pivotMinor_mapAlg, pivotMinor_mapAlg, pivotRatio, map_div₀]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
