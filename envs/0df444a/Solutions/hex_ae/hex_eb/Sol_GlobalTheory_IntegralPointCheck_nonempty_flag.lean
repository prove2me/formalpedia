-- Prove2me | solution 1 for GlobalTheory.IntegralPointCheck.nonempty_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:07:57.79944+00:00
-- url     : https://prove2.me/submissions/85ec97b7-180d-4799-9b7f-95e9d8ade640

import Mathlib
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_IsFractionRingIntO
import Theorems.hex_b3.hex_25.Thm_GlobalTheory_IntegralPointCheck_lieMult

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
theorem _root_.solution (P : PtC Y C) : Nonempty P.Flag := by
  choose v hv hb using lieMult P
  exact ⟨⟨v, fun τ i => (hv τ i).1, fun τ i => (hv τ i).2, fun τ w h₁ h₂ => hb τ w ⟨h₁, h₂⟩⟩⟩
end GlobalTheory.IntegralPointCheck
