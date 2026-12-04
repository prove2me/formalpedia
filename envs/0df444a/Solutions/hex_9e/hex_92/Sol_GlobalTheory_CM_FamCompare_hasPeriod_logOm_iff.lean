-- Prove2me | solution 1 for GlobalTheory.CM.FamCompare.hasPeriod_logOm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:59.779927+00:00
-- url     : https://prove2.me/submissions/7d76e6ce-28b4-4eec-a751-14bf5d792df6

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Theorems.hex_5c.hex_81.Thm_GlobalTheory_CM_FamCompare_logOm_quadratic
import Theorems.hex_da.hex_a3.Thm_GlobalTheory_CM_FamCompare_hasPeriod_iff
import Theorems.hex_8d.hex_55.Thm_GlobalTheory_CM_Compare_hasPeriod_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {R R' : Type} [CommRing R] [CommRing R'] {ω : R} {ω' : R'}
variable {M : Type} [Field M] [NumberField M] {w : 𝓞 M}
namespace GlobalTheory.CM.FamCompare
theorem _root_.solution [NeZero H.d] {χ : DirichletCharacter ℂ H.d} (h : IsKroneckerChar χ) {K : Type} [Field K]
    [NumberField K] (h2 : Module.finrank ℚ K = 2) (hD : discr K = -H.d) (C : Ell H (𝓞 M) w) :
    C.HasPeriod (logOm K χ).re ↔ EllipticFibrePrincipalData.HasPeriod C := by
  rw [logOm_quadratic h h2 hD, Complex.ofReal_re, hasPeriod_iff]
  rfl
end GlobalTheory.CM.FamCompare
