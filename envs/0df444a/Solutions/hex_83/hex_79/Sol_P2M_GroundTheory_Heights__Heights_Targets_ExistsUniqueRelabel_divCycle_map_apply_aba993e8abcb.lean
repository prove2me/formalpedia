-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_divCycle_map_apply_aba993e8abcb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T04:50:21.58549+00:00
-- url     : https://prove2.me/submissions/21d7b1cd-d61a-4a07-91aa-a0c4fefdeec8

import Mathlib
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Theorems.hex_c9.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_multAt_map_fcc1675320fb
import Theorems.hex_51.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_mem_divSupp_map_iff_5ba5be09b67e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {K' : Type*} [Fintype K'] {ι' : K' → Type*} [∀ k, Fintype (ι' k)]
variable (e : K ≃ K') (σ : (Σ k, ι k) ≃ (Σ k', ι' k')) (hσ : ∀ p, (σ p).1 = e p.1)
include hσ
namespace GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
theorem _root_.solution (V W : Ideal (MRingOver F ι)) (f : MRingOver F ι) :
    divCycle (V.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) (ren σ f)
        (W.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) = divCycle V f W := by
  classical
  simp only [divCycle, Finsupp.ofSupportFinite_coe]
  by_cases hW : W ∈ divSupp V f
  · have hW' := (mem_divSupp_map_iff e σ hσ V W f).2 hW
    rw [if_pos hW, if_pos hW']
    haveI : W.IsPrime := hW.1.1.1
    exact multAt_map (ren σ) V W (le_sup_left.trans hW.1.1.2) f
  · have hW' := mt (mem_divSupp_map_iff e σ hσ V W f).1 hW
    rw [if_neg hW, if_neg hW']
end GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
