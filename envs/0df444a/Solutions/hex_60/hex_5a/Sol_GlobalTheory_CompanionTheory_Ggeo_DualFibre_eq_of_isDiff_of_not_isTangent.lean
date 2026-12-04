-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.DualFibre.eq_of_isDiff_of_not_isTangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:36:21.179979+00:00
-- url     : https://prove2.me/submissions/33283e69-8c1e-475a-a067-3221bd22e8e7

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ContinuousOnValue
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSectionsProportionalOfCoordinates
import Definitions.hex_9d.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUnique
import Theorems.hex_7f.hex_ce.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_exists_affine_mem
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_top_le_of_basePt
import Theorems.hex_38.hex_ea.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_fderiv_eq_zero_of_affine
import Theorems.hex_83.hex_27.Thm_GlobalTheory_AdaptedCoord_fderiv_eq_zero_of_affine
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_e4.hex_f0.Thm_GlobalTheory_KeyFam_isPreirreducible_connectedComponent_of_smooth
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_94.hex_12.Thm_GlobalTheory_TorusTransfer_eq_zero_of_fderiv_eq_zero
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DualFibre
namespace GlobalTheory.CompanionTheory.Ggeo.DualFibre
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left) (g : ℕ) (u : HolUnif A L g), SmoothOfRelativeDimension g A.hom → ConnectedSpace A.left → ∀ (v : epsR ℂ ⟶ A), ¬ IsTangent v → ∀ (w w' : Fin g → ℂ), u.IsDiff w v → u.IsDiff w' v → w = w' := by
  intro A _ L g u hs hc v _ w w' h h'
  haveI : Smooth A.hom := SmoothOfRelativeDimension.smooth g A.hom
  haveI : PreirreducibleSpace A.left := ⟨by
    have := GlobalTheory.KeyFam.isPreirreducible_connectedComponent_of_smooth A.hom (Classical.arbitrary A.left)
    rwa [PreconnectedSpace.connectedComponent_eq_univ] at this⟩
  have hcomm : ∀ x y : 𝟙_ (Over (Sp ℂ)) ⟶ A, x * y = y * x := fun x y => by
    obtain ⟨z, rfl⟩ := u.ex_onto x
    obtain ⟨z', rfl⟩ := u.ex_onto y
    rw [← u.ex_add, ← u.ex_add, add_comm]
  obtain ⟨U, hU, h0, ha⟩ := exists_affine_mem hcomm (basePt v)
  have e1 : u.ex 0 = 1 := GlobalTheory.TangentOrigin.ex_zero u
  rw [← e1] at h0
  have hv := top_le_of_basePt v U ha
  have hDU : ∀ f : Γ(A.left, U), fderiv ℂ (fun z => valAt' (u.ex z).left U f) 0 (w - w') = 0 := fun f => by
    rw [map_sub, ← h U hv f, ← h' U hv f, sub_self]
  exact sub_eq_zero.1 (GlobalTheory.TorusTransfer.eq_zero_of_fderiv_eq_zero u (w - w')
    fun U₁ f h1 => fderiv_eq_zero_of_affine u _ U hU h0 hDU U₁ f h1)
end GlobalTheory.CompanionTheory.Ggeo.DualFibre
