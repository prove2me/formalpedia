-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.trace_mul_sesq_eq_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:49:09.85486+00:00
-- url     : https://prove2.me/submissions/aaec694c-24b0-4843-ba1b-2f5849c0ade1

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
import Theorems.hex_d6.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_repr_eq_trace
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl
theorem _root_.solution (D : Datum H) (a : 𝓞 E) (x y : D.La) :
    Algebra.trace ℚ E ((a : E) * sesq D x y) = (D.EF (a • x) y : ℚ) := by
  classical
  have e : ∀ k, Algebra.trace ℚ E ((a : E) * ((D.EF (RingOfIntegers.basis E k • x) y : E) * HT.dualInt E k)) =
      (D.EF (RingOfIntegers.basis E k • x) y : ℚ) * ((RingOfIntegers.basis E).repr a k : ℚ) := by
    intro k
    rw [show (a : E) * ((D.EF (RingOfIntegers.basis E k • x) y : E) * HT.dualInt E k) =
        (D.EF (RingOfIntegers.basis E k • x) y : ℤ) • (HT.dualInt E k * (a : E)) by rw [zsmul_eq_mul]; ring,
      map_zsmul, zsmul_eq_mul, HT.LatBasic.repr_eq_trace]
  simp only [sesq, Finset.mul_sum, map_sum, e]
  have ha : a • x = ∑ k, ((RingOfIntegers.basis E).repr a k : ℤ) • (RingOfIntegers.basis E k • x) := by
    conv_lhs => rw [← (RingOfIntegers.basis E).sum_repr a]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => smul_assoc _ _ _
  rw [ha, map_sum, LinearMap.sum_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.Fl
