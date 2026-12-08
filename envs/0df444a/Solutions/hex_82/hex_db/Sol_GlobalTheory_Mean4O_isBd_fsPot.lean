-- Prove2me | solution 1 for GlobalTheory.Mean4O.isBd_fsPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:38:22.59805+00:00
-- url     : https://prove2.me/submissions/f708ff96-4366-459e-99c4-5aec3e0c255e

import Mathlib
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsRetractTensorTriple
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Theorems.hex_b0.hex_08.Thm_GlobalTheory_CxPts_t2Space_cxPts_of_isProjOver
import Theorems.hex_58.hex_69.Thm_GlobalTheory_ProjPos_fubiniStudy_weight_pullback_closed_immersion_strictPos
import Theorems.hex_b5.hex_59.Thm_GlobalTheory_ProjPos_fubiniStudy_weight_pullback_isSmooth
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_Weight_IsSmooth_isPosPot_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Mean4O
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
namespace GlobalTheory.Mean4O
theorem _root_.solution (σ : F →+* ℂ) : IsBd (atlasOf Y σ) ∅ (fun _ => Real.exp 1) (fsPot Y σ) :=
  have := CxPts.t2Space_cxPts_of_isProjOver σ Y.isProjOver
  InhabCalc.isBd_empty _ _
    ((ProjPos.fubiniStudy_weight_pullback_isSmooth _ _ (AnRead.all Y.str σ Y.dim)).isPotential (isAlgAtlas_atlasOf σ))
    (((ProjPos.fubiniStudy_weight_pullback_isSmooth _ _ (AnRead.all Y.str σ Y.dim)).isPosPot_iff (isAlgAtlas_atlasOf σ)).2
      (ProjPos.fubiniStudy_weight_pullback_closed_immersion_strictPos _ _ _))
end GlobalTheory.Mean4O
