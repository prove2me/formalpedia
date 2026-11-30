-- Prove2me | solution 1 for GlobalTheory.ArcPts.isFShift_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:21.451789+00:00
-- url     : https://prove2.me/submissions/1c4d668b-b70c-4827-8bf7-586d625e9dc0

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Theorems.hex_93.hex_02.Thm_GlobalTheory_AnArc_coeff_FSum
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
variable {O₁ : Type} [CommRing O₁] [StarRing O₁] (A : AnArc O₁)
namespace GlobalTheory.ArcPts
theorem _root_.solution (k : ℕ) [NeZero k] (α : A.X) (th : (Fin A.gB → ℂ) → ℂ) (z : A.V) (S : ℂ⸨X⸩) :
    IsFShift A k α th 0 z S ↔ S = A.FSum k α th z := by
  have hy : (0 : A.La).y = 0 := rfl
  have key : ∀ n : ℤ, (∑ᶠ (m : A.X) (_ : A.exponent k α m = n), A.term k α th m z) = (A.FSum k α th z).coeff n :=
    fun n => by
      rw [AnArc.coeff_FSum]
      exact finsum_cond_eq_sum_of_cond_iff _ fun {m} _ => by rw [AnArc.mem_level]
  simp only [IsFShift, hy, map_zero, LinearMap.zero_apply, add_zero, smul_zero, Int.zero_ediv, dvd_zero, and_true,
    key, ne_eq, NeZero.ne k, not_false_eq_true, true_and]
  exact ⟨fun h => HahnSeries.ext (funext h), fun h n => by rw [h]⟩
end GlobalTheory.ArcPts
