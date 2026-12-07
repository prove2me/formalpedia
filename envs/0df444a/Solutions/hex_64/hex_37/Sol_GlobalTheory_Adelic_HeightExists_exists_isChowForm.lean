-- Prove2me | solution 1 for GlobalTheory.Adelic.HeightExists.exists_isChowForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:04:51.907152+00:00
-- url     : https://prove2.me/submissions/9c911625-dca6-4ff1-8017-bb1f8a8ab3b5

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
import Theorems.hex_4e.hex_d9.Thm_GlobalTheory_Adelic_HeightExists_map_imageIdeal
import Theorems.hex_48.hex_4c.Thm_GlobalTheory_Adelic_HeightExists_isPrime_imageIdeal
import Theorems.hex_c3.hex_3f.Thm_GlobalTheory_Adelic_HeightExists_ringKrullDim_imageIdeal
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Adelic_LinSys_isHomogeneous_imageIdeal
import Theorems.hex_89.hex_1b.Thm_GlobalTheory_ChowExists_exists_isChowForm
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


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
theorem _root_.solution [CharZero k] (h : S.IsVariety) (hb : S.BasePointFree) (hd : S.del ≠ 0) :
    ∃ f, IsChowForm S.imageIdeal S.D (hilbertDegree S.imageIdeal) f :=
  ChowExists.exists_isChowForm S.isHomogeneous_imageIdeal
    (by rw [map_imageIdeal h]; exact isPrime_imageIdeal (h.baseChange _)) (ringKrullDim_imageIdeal h hb hd)
end GlobalTheory.Adelic.HeightExists
