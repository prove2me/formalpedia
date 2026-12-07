-- Prove2me | solution 1 for GlobalTheory.ExpandsPullOne.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:41.337187+00:00
-- url     : https://prove2.me/submissions/36d8098d-21d7-408e-8164-08c8ae2df5c9

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_4d.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullExp
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_52.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_Imports
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_PullEveryLevel_expands_pull_every_level
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpandsPullOne
namespace GlobalTheory.ExpandsPullOne
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [CharZero V] (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (t : SAB H (Sp V)) (P : PELUnif (IsLocalRing.maximalIdeal V) t) (a : 𝓞 E) (N k : ℕ), (letI := H.starRing; a * star a = (N : 𝓞 E)) → 0 < N → 0 < k → ∀ (s : P.U.SecK k) (F : Fam P.D.toPre (FractionRing V) k), P.U.Expands k s F → ∀ (s' : P.U.SecK (k * N)), IsPullByEnd P.U (t.act.act a) k N s s' → letI := H.starRing; ∃ (F' : Fam P.D.toPre (FractionRing V) (k * N)) (ζ : FractionRing V) (m : ℕ), 0 < m ∧ ζ ^ m = 1 ∧ PullAl P.D (FractionRing V) P.oD a k N F F' ∧ P.U.Expands (k * N) s' (ζ • F') := by
  intro V _ _ _ _ _ E _ _ _ H t P a N k hN hN0 hk s F hs s' hs'
  obtain ⟨F', h₁, h₂⟩ := GlobalTheory.PullEveryLevel.expands_pull_every_level GlobalTheory.abelianSchemeLaws_all.1 P a N hN hN0 hk
    s F hs s' hs'
  exact ⟨F', 1, 1, Nat.one_pos, one_pow 1, h₂, by rw [one_smul]; exact h₁⟩
end GlobalTheory.ExpandsPullOne
