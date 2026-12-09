-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptHodge.tauIn_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:13.31866+00:00
-- url     : https://prove2.me/submissions/5c32fc0f-e6ec-413b-b703-7eaef1df53b2

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_4f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmplePointsLocalizedModel
import Definitions.hex_4a.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeDvrDegreeStatement
import Definitions.hex_ba.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeLatticeGermSystemStatement
import Definitions.hex_a4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGermSystemStatement
import Definitions.hex_d1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureCharacterStatement
import Definitions.hex_6f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermSystemHeightFreeStatement
import Definitions.hex_3c.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeTransportEquivStatement
import Definitions.hex_fc.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelFibresPowerFreeStatement
import Definitions.hex_6c.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowFnsOfAbelianGenericStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_17.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperNormalCompactificationStatement
import Definitions.hex_60.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicBound
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptHodge
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptHodge
theorem _root_.solution {l : Level H} (c : Coeff l) (τ : E →+* ℂ) (a : 𝓞 E) :
    tauIn c (ComplexEmbedding.conjugate τ) a = tauIn c τ (H.bar a) := by
  apply Subtype.ext
  change (ComplexEmbedding.conjugate τ) (a : E) = τ ((H.bar a : 𝓞 E) : E)
  rw [H.bar_eq, ComplexEmbedding.conjugate_coe_eq, IsCMField.complexEmbedding_complexConj]
end GlobalTheory.CompanionTheory.Ar.Flat.CptHodge
