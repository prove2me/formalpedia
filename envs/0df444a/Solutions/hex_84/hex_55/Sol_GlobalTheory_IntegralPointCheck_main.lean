-- Prove2me | solution 1 for GlobalTheory.IntegralPointCheck.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:02.846161+00:00
-- url     : https://prove2.me/submissions/a4a83870-887f-4755-94ed-3245320cac8a

import Mathlib
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_IsFractionRingIntO
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_IntegralPointCheck_nonempty_flag
import Theorems.hex_eb.hex_f7.Thm_GlobalTheory_IntegralPointCheck_ext_of_generic
import Theorems.hex_6e.hex_c3.Thm_GlobalTheory_IntegralPointCheck_isEmpty_of_isUnit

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
theorem _root_.solution (P : PtC Y C) :
    Nonempty P.Flag ∧ (∀ P' : PtC Y C, P.y = P'.y → P = P') ∧ (2 ≤ p → ¬ IsUnit (p : O)) :=
  ⟨nonempty_flag P, ext_of_generic P, fun hp h => (isEmpty_of_isUnit hp h).elim P⟩
end GlobalTheory.IntegralPointCheck
