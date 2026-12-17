-- Prove2me | solution 1 for GlobalTheory.FlatModel.BdryGeo.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:13:37.862585+00:00
-- url     : https://prove2.me/submissions/ea20c62c-dfda-403d-b664-e1bfe0d7b570

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionIntegralFrameStatement
import Definitions.hex_c9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrOverHeightOneStatement
import Definitions.hex_21.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseRingUnitsInvertPStatement
import Definitions.hex_e5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibrePointFieldStatement
import Definitions.hex_ea.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelDomainOverInclusionStatement
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelConjugateEmbeddingStatement
import Definitions.hex_51.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapFlatExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CubeFib_CubeSer_isUnit
import Theorems.hex_b8.hex_bb.Thm_GlobalTheory_DetLine_FromGeneric_IsVal_isUnit
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.BdryGeo
namespace GlobalTheory.FlatModel.BdryGeo
theorem _root_.solution (T₀ T : CDVR) (i : T₀.V →+* T.V) (iF : T₀.Fr →+* T.Fr)
    (hiF : ∀ a, algebraMap T.V T.Fr (i a) = iF (algebraMap T₀.V T₀.Fr a)) (hi : Function.Injective i)
    (hil : IsLocalHom i) (v : T₀.Fr) (u : T.Vˣ) (hv : iF v = algebraMap T.V T.Fr (u : T.V)) :
    ∃ w : T₀.Vˣ, algebraMap T₀.V T₀.Fr w = v := by
  have hinjT : Function.Injective (algebraMap T.V T.Fr) := IsFractionRing.injective T.V T.Fr
  rcases ValuationRing.isInteger_or_isInteger T₀.V v with ⟨z, hz⟩ | ⟨z, hz⟩
  · have h1 : i z = u := hinjT (by rw [hiF, hz, hv])
    have : IsUnit z := (isUnit_map_iff i z).1 (h1 ▸ u.isUnit)
    obtain ⟨w, rfl⟩ := this
    exact ⟨w, hz⟩
  · have h1 : i z = ((u⁻¹ : T.Vˣ) : T.V) := hinjT (by rw [hiF, hz, map_inv₀, hv, map_units_inv])
    have : IsUnit z := (isUnit_map_iff i z).1 (h1 ▸ (u⁻¹).isUnit)
    obtain ⟨w, rfl⟩ := this
    refine ⟨w⁻¹, ?_⟩
    rw [map_units_inv, hz, inv_inv]
end GlobalTheory.FlatModel.BdryGeo
