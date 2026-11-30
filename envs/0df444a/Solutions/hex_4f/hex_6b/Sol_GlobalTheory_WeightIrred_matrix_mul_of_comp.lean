-- Prove2me | solution 1 for GlobalTheory.WeightIrred.matrix_mul_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:23:37.221795+00:00
-- url     : https://prove2.me/submissions/a6f0d073-a032-4a8f-b191-a3a94427250e

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
namespace GlobalTheory.WeightIrred
theorem _root_.solution {A M J : Type} [CommRing A] [AddCommGroup M] [Module A M] [Fintype J] (φ : o →+* A)
    (s : J → M) (uniq : ∀ c c' : J → o, ∑ l, φ (c l) • s l = ∑ l, φ (c' l) • s l → c = c')
    {u₁ u₂ u₃ : M ≃ₗ[A] M} {m₁ m₂ m₃ : Matrix J J o} (h₁ : ∀ i, u₁ (s i) = ∑ l, φ (m₁ l i) • s l)
    (h₂ : ∀ i, u₂ (s i) = ∑ l, φ (m₂ l i) • s l) (h₃ : ∀ i, u₃ (s i) = ∑ l, φ (m₃ l i) • s l) {x : o}
    (h : ∀ i, u₁ (u₂ (s i)) = φ x • u₃ (s i)) : m₁ * m₂ = x • m₃ := by
  ext l i
  have key := h i
  refine congrFun (uniq (fun l => (m₁ * m₂) l i) (fun l => (x • m₃) l i) ?_) l
  rw [h₂, h₃, map_sum, Finset.smul_sum] at key
  simp only [map_smul, h₁, Finset.smul_sum, smul_smul] at key
  rw [Finset.sum_comm] at key
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_smul, Matrix.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ key
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end GlobalTheory.WeightIrred
