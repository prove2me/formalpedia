-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo.finrank_le_map_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:11:11.641494+00:00
-- url     : https://prove2.me/submissions/b525e840-59b2-4172-bb70-528c7db01c57

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_74.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelRankBoundNormValuationStatement
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeKernelRankBoundNormStatement
import Definitions.hex_a7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperMultiplicationKernelStatement
import Definitions.hex_6e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteKernelNonzeroStatement
import Definitions.hex_72.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormalGermLocalStatement
import Definitions.hex_35.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientOfPowerFnsStatement
import Definitions.hex_c5.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFnsStatement
import Definitions.hex_ea.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLatticeStatement
import Definitions.hex_28.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientBilinearStatement
import Definitions.hex_9e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightCharFreeGeometric
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
variable {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
theorem _root_.solution {W V : Type} [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
    [FiniteDimensional k W] (K : Submodule k W) (f : W →ₗ[k] V) :
    Module.finrank k K ≤ Module.finrank k (K.map f) + Module.finrank k (K ⊓ LinearMap.ker f : Submodule k W) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict K)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : Module.finrank k ((LinearMap.ker f).comap K.subtype) =
      Module.finrank k (K ⊓ LinearMap.ker f : Submodule k W) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega
end GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
