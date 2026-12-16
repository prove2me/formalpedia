-- Prove2me | solution 1 for GlobalTheory.T.pullbackThetaSectionsGaloisTwist_chart_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:34:06.901832+00:00
-- url     : https://prove2.me/submissions/32e38ff9-feec-4501-9a5c-46891086a441

import Mathlib
import Definitions.hex_d4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistChartAdd
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_51.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistChartAddStatement
import Theorems.hex_f0.hex_5e.Thm_GlobalTheory_Mum_Conj_secTw_add_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R))) (N : ℕ) (σ : Kb R →ₐ[FractionRing R] Kb R) (t t' t'' : SecK A.L (snd (TFK (R := R) (Kb R)) A.A).left N), (∀ j, t''.f j = t.f j + t'.f j) → ∀ j, (secTw A N σ t'').f j = (secTw A N σ t).f j + (secTw A N σ t').f j := by
  first | exact @GlobalTheory.Mum.Conj.secTw_add_chart | exact GlobalTheory.Mum.Conj.secTw_add_chart | (intros; apply GlobalTheory.Mum.Conj.secTw_add_chart <;> assumption)
end _root_.GlobalTheory.T
