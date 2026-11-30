-- Prove2me | solution 1 for GlobalTheory.IntegralPointCheck.lieMult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:59:26.329044+00:00
-- url     : https://prove2.me/submissions/401f5cba-d4d7-40f5-9f6e-9b8df8014f6e

import Mathlib
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_IsFractionRingIntO
import Theorems.hex_b1.hex_15.Thm_GlobalTheory_IntegralPointCheck_embHom_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.MainNotions.DIV.Cons (SCF intO)
open Formalism.L2.Pj.PointsOfFlagModel
open GlobalTheory GlobalTheory.IntegralPointCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {p : ℕ} {Y : Model Xo c β} {C : SCF p}
namespace GlobalTheory.IntegralPointCheck
theorem _root_.solution (P : PtC Y C) (τ : E →+* ℂ) : LieMult Y.t.act P.x0 (embHom P τ) (D.mult τ) := by
  have h := (Y.oF.geom ↥C.S P.y (P.fK.comp (IntermediateField.inclusion c.le).toRingHom) (by
    rw [pullback.condition, ← Category.assoc, P.y_over]
    exact (Spec.map_comp _ _).symm)).1 (embHom P τ)
  have key : embHom P τ H.rt = (P.fK.comp (IntermediateField.inclusion c.le).toRingHom) (baseKA l).ρ ↔
      τ (H.rt : E) = H.rt0 := by
    rw [embHom_apply, PtC.emb, RingHom.comp_apply, P.fK.injective.eq_iff, Subtype.ext_iff]
    rfl
  refine (GlobalTheory.LiePull.lieMult_pull _ _ _ _ _ _ _ Y.t.act Y.oF.t.act Y.m.cart Y.m.act _ P.y _ _).1 ?_
  unfold Datum.mult
  split_ifs with e
  · exact h.1 (key.2 e)
  · exact h.2 (fun e' => e (key.1 e'))
end GlobalTheory.IntegralPointCheck
