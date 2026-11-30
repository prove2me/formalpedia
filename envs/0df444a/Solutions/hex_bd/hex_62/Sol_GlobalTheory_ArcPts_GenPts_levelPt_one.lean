-- Prove2me | solution 1 for GlobalTheory.ArcPts.GenPts.levelPt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:27.040719+00:00
-- url     : https://prove2.me/submissions/ae2fc573-7985-4ab0-88ab-758352431088

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Theorems.hex_75.hex_82.Thm_GlobalTheory_ArcPts_isFShift_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
variable {S : Scheme.{0}}
variable {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S}
namespace GlobalTheory.ArcPts
namespace GenPts
theorem _root_.solution (Φ : GenPts A t y) (k : ℕ) [NeZero k] : Φ.LevelPt k 1 0 := by
  refine ⟨one_pow _, ⟨NeZero.ne k, fun α => ?_⟩, fun α α' th h th' h' z F F' j hF hF' hj => ?_⟩
  · rw [show (0 : A.La).y = 0 from rfl, map_zero]; exact dvd_zero _
  · rw [isFShift_zero_iff] at hF hF'
    rw [_root_.mul_one] at hj ⊢
    have hj' : ⊤ ≤ (fib (Φ.x z) ≫ pullback.fst t.G.hom y) ⁻¹ᵁ t.PP.L.U j := by
      rw [fib, pullback.lift_fst]; exact hj
    rw [Φ.val k α th h z j hj', Φ.val k α' th' h' z j hj', hF, hF']
    ring
end GenPts
end GlobalTheory.ArcPts
