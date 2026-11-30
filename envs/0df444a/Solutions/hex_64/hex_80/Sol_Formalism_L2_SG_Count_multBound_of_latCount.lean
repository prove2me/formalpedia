-- Prove2me | solution 1 for Formalism.L2.SG.Count.multBound_of_latCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:13.523413+00:00
-- url     : https://prove2.me/submissions/fc7873d6-44f5-4013-b6bc-312488f26ff3

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_bf.hex_ea.Thm_Formalism_L2_SG_Count_dV_inv
import Theorems.hex_5a.hex_35.Thm_Formalism_L2_SG_Count_encard_le_ofReal_of_finset
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
namespace Formalism.L2.SG.Count
theorem _root_.solution (I : AutInst) (hL : LatCount I) (hT : DistTri) : MultBound I := by
  intro r hr K' hK' x hx
  have hbound : (3 * Real.sqrt (I.n : ℝ) / (LitS.Size.tau1 I x * LitS.Size.tau1 I x)) ^ (2 * I.n ^ 2 * I.f) *
      Real.exp (2 * (I.n : ℝ) ^ 2 * ∑ v, 2 * r v) = COm I r / LitS.Size.tau1 I x ^ (4 * I.n ^ 2 * I.f) := by
    have e1 : (LitS.Size.tau1 I x * LitS.Size.tau1 I x) ^ (2 * I.n ^ 2 * I.f) =
        LitS.Size.tau1 I x ^ (4 * I.n ^ 2 * I.f) := by
      rw [← pow_two, ← pow_mul]
      ring_nf
    have e2 : 2 * (I.n : ℝ) ^ 2 * ∑ v, 2 * r v = 4 * (I.n : ℝ) ^ 2 * ∑ v, r v := by
      rw [← Finset.mul_sum]
      ring
    rw [div_pow, e1, e2]
    unfold COm
    ring
  unfold FoldBound.mult
  refine iSup_le fun y => ?_
  apply encard_le_ofReal_of_finset
  intro S hS
  rcases S.eq_empty_or_nonempty with hS0 | ⟨γ0, hγ0S⟩
  · rw [hS0, Finset.card_empty, Nat.cast_zero]
    unfold COm
    have := hx
    positivity
  have hγ0 := hS γ0 hγ0S
  let F : rr_GF I → I.GFset := fun γ => ⟨((γ * γ0⁻¹ : rr_GF I) : I.GA), (γ * γ0⁻¹).2⟩
  have hFinj : Function.Injective F := by
    intro γ1 γ2 h
    have h2 : γ1 * γ0⁻¹ = γ2 * γ0⁻¹ := Subtype.ext (congrArg Subtype.val h)
    exact mul_right_cancel h2
  have hc := hL x x hx hx (fun v => 2 * r v) (fun v => by linarith [hr v]) (S.map ⟨F, hFinj⟩) ?_
  · rw [Finset.card_map] at hc
    rw [← hbound]
    exact hc
  · intro δ hδ
    obtain ⟨γ, hγS, hδeq⟩ := Finset.mem_map.1 hδ
    have h1 := hS γ hγS
    have hδv : (δ : I.GA) = (γ : I.GA) * (γ0 : I.GA)⁻¹ := by
      rw [← hδeq]
      rfl
    have e : x⁻¹ * ((γ : I.GA) * (γ0 : I.GA)⁻¹) * x =
        (x⁻¹ * ((γ : I.GA) * y)) * (x⁻¹ * ((γ0 : I.GA) * y))⁻¹ := by
      group
    rw [hδv, e]
    constructor
    · exact hK' (K'.mul_mem h1.2 (K'.inv_mem hγ0.2))
    · intro v
      refine le_trans (hT _ (I.ε v) ((x⁻¹ * ((γ : I.GA) * y)).1 v) ((x⁻¹ * ((γ0 : I.GA) * y)).1 v)⁻¹) ?_
      rw [dV_inv]
      linarith [h1.1 v, hγ0.1 v]
end Formalism.L2.SG.Count
