-- Prove2me | solution 1 for GlobalTheory.MatchCoord.MeetsOpens.fn_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:54.214612+00:00
-- url     : https://prove2.me/submissions/343ee0ac-bec1-46ff-8375-a5f44c86b0a6

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MatchCoord_le_of_mem
import Theorems.hex_5d.hex_bc.Thm_GlobalTheory_MatchCoord_valF_sub
import Theorems.hex_50.hex_d2.Thm_GlobalTheory_MatchCoord_valF_ne_zero_iff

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
namespace GlobalTheory.MatchCoord
namespace MeetsOpens
theorem _root_.solution [IsReduced X] (hx : MeetsOpens x) {U : X.Opens} {a b : Γ(X, U)}
    (h : ∀ j, ⊤ ≤ x j ⁻¹ᵁ U → valF (x j) U a = valF (x j) U b) : a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_basicOpen_eq_bot _ (eq_bot_iff.2 fun y hy => ?_)
  obtain ⟨j, hj⟩ := hx _ y hy
  have hU : ⊤ ≤ x j ⁻¹ᵁ U := le_of_mem (X.basicOpen_le _ (mem_of_le hj))
  exact absurd (by rw [valF_sub hU, h j hU, sub_self]) ((valF_ne_zero_iff hU _).2 hj)
end MeetsOpens
end GlobalTheory.MatchCoord
