-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_z_indep_bb0f0267505c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:14.103185+00:00
-- url     : https://prove2.me/submissions/541b8d94-14bb-4468-9ec8-d44677b17ede

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_fc.hex_61.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_w_indep_74da15ab0088
import Theorems.hex_27.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_inclIdx_inj_aca2fcb7af4a
import Theorems.hex_98.hex_94.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_diag_ne_4ad31ecbf9f7
import Theorems.hex_ad.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_ratio_indep_4448d2e91bb4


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
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution : AlgebraicIndependent F (z F Ψ h) := by
  classical
  let δ : IdxLe Ψ n j → IdxLe Ψ n j := Sum.map (diagIdx Ψ j) (diagIdx Ψ (n - j))
  have hz := FlagRatioTrdeg.ratio_indep F (w_indep F Ψ h) δ (fun t => by rcases t with t | t <;> rfl)
  have hinj : Function.Injective (Sum.map (inclIdx Ψ j) (inclIdx Ψ (n - j))) :=
    Sum.map_injective.2 ⟨inclIdx_inj Ψ j, inclIdx_inj Ψ (n - j)⟩
  suffices e : (fun i => if δ i = i then w F Ψ h i else w F Ψ h i / w F Ψ h (δ i)) ∘
      Sum.map (inclIdx Ψ j) (inclIdx Ψ (n - j)) = z F Ψ h by
    rw [← e]
    exact hz.comp _ hinj
  funext q
  rcases q with q | q
  · have hne : δ (Sum.inl (inclIdx Ψ j q)) ≠ Sum.inl (inclIdx Ψ j q) :=
      fun e => diag_ne Ψ j q (Sum.inl_injective e)
    rw [Function.comp_apply, Sum.map_inl, if_neg hne]
    simp only [z, w, δ, Sum.map_inl, Sum.elim_inl, pivotRatio, map_div₀]
    rfl
  · have hne : δ (Sum.inr (inclIdx Ψ (n - j) q)) ≠ Sum.inr (inclIdx Ψ (n - j) q) :=
      fun e => diag_ne Ψ (n - j) q (Sum.inr_injective e)
    rw [Function.comp_apply, Sum.map_inr, if_neg hne]
    simp only [z, w, δ, Sum.map_inr, Sum.elim_inr, pivotRatio, map_div₀]
    rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
