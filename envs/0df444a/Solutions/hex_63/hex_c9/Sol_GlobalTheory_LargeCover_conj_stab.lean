-- Prove2me | solution 1 for GlobalTheory.LargeCover.conj_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:13.703582+00:00
-- url     : https://prove2.me/submissions/1d916d08-7485-43ee-9d69-b725fa0a2451

import Mathlib
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsVanishingOffFramesLeSpanShortTheta
import Definitions.hex_9f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsStabiliserInvariantPullBoundedSection
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanShortGenUpto
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_Dict_Extend_mapL_mul
import Theorems.hex_56.hex_62.Thm_GlobalTheory_Dict_Extend_mapL_one
import Theorems.hex_15.hex_e8.Thm_GlobalTheory_Dict_Pull_inv_mulVec
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_Dict_Pull_isUn_inv
import Theorems.hex_d5.hex_ce.Thm_GlobalTheory_Dict_Pull_isUn_mul
import Theorems.hex_46.hex_b6.Thm_GlobalTheory_Dict_Pull_mem_mapL
import Theorems.hex_79.hex_2e.Thm_GlobalTheory_SW_LatFrame_mapL_mul
import Theorems.hex_28.hex_e3.Thm_GlobalTheory_SW_LatFrame_mapL_one
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_SW_Lev_isUn_inv
import Theorems.hex_a5.hex_5a.Thm_GlobalTheory_SW_Lev_isUn_mul
import Theorems.hex_84.hex_46.Thm_GlobalTheory_SW_Lev_mem_mapL
import Theorems.hex_58.hex_38.Thm_GlobalTheory_SW_RecSum_inv_mulVec
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_SW_UnAct_isUn_mul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory.Dict.Extend GlobalTheory.Dict.Pull
open GlobalTheory GlobalTheory.LargeCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LargeCover
theorem _root_.solution {X X' : Data E r} (hG : X'.Gm = X.Gm) {a g : GL (Fin r) E} {M : ℕ} (ha : IsUn X a) (hg : IsUn X g)
    (hfix : mapL g (mapL a X'.Λ) = mapL a X'.Λ)
    (hM : ∀ u ∈ mapL a X'.Λ, ∃ u' ∈ mapL a X'.Λ, (g : Matrix (Fin r) (Fin r) E) *ᵥ u = u + M • u') :
    IsUStab X'.Gm X'.Λ (a⁻¹ * g * a) ∧
      ∀ v ∈ X'.Λ, ∃ u ∈ X'.Λ, ((a⁻¹ * g * a : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v = v + M • u := by
  have hc : mapL (a⁻¹ * g * a) X'.Λ = X'.Λ := by
    rw [mapL_mul, mapL_mul, hfix, ← mapL_mul, inv_mul_cancel, mapL_one]
  refine ⟨⟨?_, fun x => ?_⟩, fun v hv => ?_⟩
  · rw [hG]
    exact isUn_mul (isUn_mul (isUn_inv ha) hg) ha
  · rw [← mem_mapL (a := a⁻¹ * g * a), hc]
  · obtain ⟨u', ⟨w, hw, e⟩, hu⟩ := hM _ (mem_mapL.2 hv)
    have e' : (a : Matrix (Fin r) (Fin r) E) *ᵥ w = u' := e
    refine ⟨w, hw, ?_⟩
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, ← e',
      Matrix.mulVec_add, Matrix.mulVec_smul, inv_mulVec, inv_mulVec]
end GlobalTheory.LargeCover
