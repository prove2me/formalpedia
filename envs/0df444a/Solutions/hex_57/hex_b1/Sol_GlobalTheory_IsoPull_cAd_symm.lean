-- Prove2me | solution 1 for GlobalTheory.IsoPull.cAd_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:38.212421+00:00
-- url     : https://prove2.me/submissions/88b544c2-8a17-4574-b573-30939ebfb1cd

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_59.hex_cc.Thm_GlobalTheory_IsoPull_cInf_symm
import Theorems.hex_0f.hex_b9.Thm_GlobalTheory_IsoPull_cFin_symm
import Theorems.hex_36.hex_d1.Thm_GlobalTheory_IsoPull_pInf_cAd
import Theorems.hex_e5.hex_72.Thm_GlobalTheory_IsoPull_pFin_cAd
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
variable [IsTotallyComplex K] [IsTotallyComplex M]
namespace GlobalTheory.IsoPull
theorem _root_.solution (e : K ≃+* M) (x : Ad K) : cAd e.symm (cAd e x) = x :=
  ad_ext (by rw [pInf_cAd, pInf_cAd, cInf_symm]) (by rw [pFin_cAd, pFin_cAd, cFin_symm])
end GlobalTheory.IsoPull
