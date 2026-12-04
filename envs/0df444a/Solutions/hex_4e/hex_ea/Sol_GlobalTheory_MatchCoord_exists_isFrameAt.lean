-- Prove2me | solution 1 for GlobalTheory.MatchCoord.exists_isFrameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:00:31.364263+00:00
-- url     : https://prove2.me/submissions/2283afce-85b2-481c-98b9-cddb52c4e29a

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_d6.hex_d1.Thm_GlobalTheory_MatchCoord_stk_valF_g
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
variable {L : LB X} {L' : LB X'}
namespace GlobalTheory.MatchCoord
theorem _root_.solution (hL : L.IsLB) (y : Sp F ⟶ X) {a : L.ι} (ha : ⊤ ≤ y ⁻¹ᵁ L.U a) {c : F} (hc : c ≠ 0) :
    ∃ τ, IsFrameAt L y τ ∧ τ a = c := by
  refine ⟨fun b => valF y (L.U b ⊓ L.U a) (L.g b a).val * c, ⟨fun b hb => mul_ne_zero (fun e => ?_) hc,
    fun b b' hb hb' => ?_⟩, ?_⟩
  · have := stk_valF_g hb ha
    rw [e, map_zero] at this
    exact Units.ne_zero _ this.symm
  · rw [← _root_.mul_assoc]
    refine congrArg (· * c) ((toStk (pt F)).injective ?_)
    rw [map_mul, stk_valF_g hb ha, stk_valF_g hb hb', stk_valF_g hb' ha, ← Units.val_mul,
      gm_cocycle hL y _ (mem_of_le hb) (mem_of_le hb') (mem_of_le ha)]
  · refine (congrArg (· * c) ((toStk (pt F)).injective (a₂ := 1) ?_)).trans (_root_.one_mul c)
    rw [stk_valF_g ha ha, gm_self hL y _ (mem_of_le ha), map_one, Units.val_one]
end GlobalTheory.MatchCoord
