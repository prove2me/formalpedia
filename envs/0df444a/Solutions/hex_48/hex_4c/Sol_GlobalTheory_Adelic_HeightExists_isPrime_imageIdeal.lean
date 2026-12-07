-- Prove2me | solution 1 for GlobalTheory.Adelic.HeightExists.isPrime_imageIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:51:57.999633+00:00
-- url     : https://prove2.me/submissions/4aeaa6cd-5c5d-4588-8807-1305223767e8

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_38.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageIdealEqConeIdealOfGeneric
import Definitions.hex_a6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepBaseChange
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_Adelic_HeightExists_isIntegral
import Theorems.hex_29.hex_40.Thm_GlobalTheory_Adelic_HeightExists_exists_generic
import Theorems.hex_07.hex_c5.Thm_GlobalTheory_CompHt_imageIdeal_eq_coneIdeal_of_generic
import Theorems.hex_44.hex_c8.Thm_GlobalTheory_CompHt_isPrime_coneIdeal
import Theorems.hex_2a.hex_d5.Thm_GlobalTheory_ProjVar_Var_isPrime_coneIdeal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.HeightExists
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Twist GlobalTheory.ChowHt GlobalTheory.CompHt GlobalTheory.QCoh
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] (S : LinSys k)
variable {S}
namespace GlobalTheory.Adelic.HeightExists
theorem _root_.solution (h : S.IsVariety) : S.imageIdeal.IsPrime := by
  have := isIntegral h
  obtain ⟨Ω, _, _, x, hx, -⟩ := exists_generic h
  rw [imageIdeal_eq_coneIdeal_of_generic k Ω S x hx 1 _ one_ne_zero (one_smul _ _).symm]
  exact isPrime_coneIdeal _
end GlobalTheory.Adelic.HeightExists
