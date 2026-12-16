-- Prove2me | solution 2 for GlobalTheory.RedEig.rTensor_mul_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:29:09.506089+00:00
-- url     : https://prove2.me/submissions/88c18234-029a-483f-8398-433f55f9da40

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_f7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpanStatement
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorResidueNonzeroOfSplitStatement
import Definitions.hex_41.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOneStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRTensorRangeTensorAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
open GlobalTheory GlobalTheory.RedEig
theorem _root_.solution {O R k : Type} [CommRing O] [CommRing R] [CommRing k] (ρ₀ : R →+* k) (χ : O →+* R) (e : R ⊗[ℤ] O)
    (he : ∀ a : O, e * ((1 : R) ⊗ₜ[ℤ] a) = χ a • e) (a : O) :
    ρ₀.toIntAlgHom.toLinearMap.rTensor O e * ((1 : k) ⊗ₜ[ℤ] a) = ρ₀ (χ a) • ρ₀.toIntAlgHom.toLinearMap.rTensor O e := by
  set φ := Algebra.TensorProduct.map ρ₀.toIntAlgHom (AlgHom.id ℤ O) with hφ
  have hF : ∀ x, ρ₀.toIntAlgHom.toLinearMap.rTensor O x = φ x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul r o => simp [φ]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hsm : ∀ (r : R) x, φ (r • x) = ρ₀ r • φ x := by
    intro r x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul s o => simp [φ, TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have h1 : ((1 : k) ⊗ₜ[ℤ] a) = φ ((1 : R) ⊗ₜ[ℤ] a) := by simp [φ]
  rw [hF, h1, ← map_mul, he, hsm]
