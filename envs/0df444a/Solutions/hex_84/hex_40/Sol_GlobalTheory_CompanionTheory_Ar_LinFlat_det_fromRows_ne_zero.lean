-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LinFlat.det_fromRows_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:46:41.872972+00:00
-- url     : https://prove2.me/submissions/1cddeaa1-f2be-48f3-82e7-8bb52c3b426b

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0c.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBoundStatement
import Definitions.hex_f6.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebra
import Theorems.hex_f2.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_eq_zero_of_vecMul_eq_zero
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LinFlat
open Matrix
open scoped ComplexOrder
local notation "HF" => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
namespace GlobalTheory.CompanionTheory.Ar.LinFlat
theorem _root_.solution {p q : ℕ} (A C : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ)
    (F : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ) (hAF : A * Fᵀ = 0) (hF : F.rank = q)
    (hC : A * Cᵀ = 1) : (fromRows C F).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hCA : C * Aᵀ = 1 := by
    have := congrArg Matrix.transpose hC
    simpa [Matrix.transpose_mul] using this
  have hFA : F * Aᵀ = 0 := by
    have := congrArg Matrix.transpose hAF
    simpa [Matrix.transpose_mul] using this
  have h1 : (v ∘ Sum.inl) ᵥ* C + (v ∘ Sum.inr) ᵥ* F = 0 := by
    rw [← hv0]
    ext n
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  have hx : v ∘ Sum.inl = 0 := by
    have := congrArg (fun u => u ᵥ* Aᵀ) h1
    simpa [Matrix.add_vecMul, Matrix.vecMul_vecMul, hCA, hFA] using this
  have hy : v ∘ Sum.inr = 0 := by
    apply eq_zero_of_vecMul_eq_zero F hF
    simpa [hx] using h1
  apply hv
  ext (i | j)
  · exact congrFun hx i
  · exact congrFun hy j
end GlobalTheory.CompanionTheory.Ar.LinFlat
