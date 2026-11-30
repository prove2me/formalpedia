-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LinFlat.gram_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:50:39.599615+00:00
-- url     : https://prove2.me/submissions/44ebd37c-17b9-4e67-afcc-9cfbf0d39d3e

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0c.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBoundStatement
import Definitions.hex_f6.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebra
import Theorems.hex_a5.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_hermForm_sum_left
import Theorems.hex_2e.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_hermForm_sum_right
import Theorems.hex_f0.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_star_hermForm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LinFlat
open Matrix
open scoped ComplexOrder
local notation "HF" => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
namespace GlobalTheory.CompanionTheory.Ar.LinFlat
theorem _root_.solution {r g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (HF Hm z z).re)
    (V : Fin r → Fin g → ℂ) (hV : LinearIndependent ℂ V) :
    (Matrix.of fun a b => HF Hm (V a) (V b)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext a b
    simp [Matrix.conjTranspose_apply, star_hermForm hH]
  · have hy : ∑ a, star (x a) • V a ≠ 0 := by
      intro h0
      have := Fintype.linearIndependent_iff.mp hV _ h0
      apply hx
      ext a
      simpa using this a
    have key : star x ⬝ᵥ ((Matrix.of fun a b => HF Hm (V a) (V b)) *ᵥ x) =
        HF Hm (∑ a, star (x a) • V a) (∑ a, star (x a) • V a) := by
      rw [hermForm_sum_left]
      simp_rw [hermForm_sum_right]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum, star_star]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [key, Complex.pos_iff]
    refine ⟨hpos _ hy, ?_⟩
    have hs := star_hermForm hH (∑ a, star (x a) • V a) (∑ a, star (x a) • V a)
    exact (Complex.conj_eq_iff_im.mp hs).symm
end GlobalTheory.CompanionTheory.Ar.LinFlat
