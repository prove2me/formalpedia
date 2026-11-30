-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot.logNorm_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:35:13.087482+00:00
-- url     : https://prove2.me/submissions/44036427-e98d-43e6-8bbe-bc5c5b71f858

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioSameDivisorMultiplicitiesStatement
import Definitions.hex_ec.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
open MvPolynomial MeasureTheory Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
theorem _root_.solution {M A B : HermLine ι} {f g : MRing ι} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ blockSet ι) (hf : evC z f ≠ 0) (hg : evC z g ≠ 0) :
    logNorm (twist M A B) f z - logNorm M g z =
      Real.log (‖evC z f‖ / ‖evC z g‖ * B.h z / A.h z) := by
  have hM := M.pos z hz
  have hA := A.pos z hz
  have hB := B.pos z hz
  have hf' : 0 < ‖evC z f‖ := norm_pos_iff.mpr hf
  have hg' : 0 < ‖evC z g‖ := norm_pos_iff.mpr hg
  have e1 : logNorm (twist M A B) f z = Real.log (‖evC z f‖ / (M.h z * A.h z * (B.h z)⁻¹)) := rfl
  have e2 : logNorm M g z = Real.log (‖evC z g‖ / M.h z) := rfl
  rw [e1, e2, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
end GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
