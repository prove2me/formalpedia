-- Prove2me | solution 1 for GlobalTheory.IsoPull.cAd_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:39:01.571076+00:00
-- url     : https://prove2.me/submissions/237caa6c-8117-4295-a79e-969900c30447

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_47.hex_84.Thm_GlobalTheory_IsoPull_ext_coord
import Theorems.hex_0c.hex_61.Thm_GlobalTheory_IsoPull_coord_cInf
import Theorems.hex_ef.hex_f4.Thm_GlobalTheory_IsoPull_cFin_algebraMap
import Theorems.hex_36.hex_d1.Thm_GlobalTheory_IsoPull_pInf_cAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c5.hex_15.Thm_GlobalTheory_CuspRep_coord_algebraMap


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
theorem _root_.solution (e : K ≃+* M) (x : K) : cAd e (algebraMap K _ x) = algebraMap M _ (e x) :=
  ad_ext (ext_coord fun τ => by rw [pInf_cAd, coord_cInf, coord_algebraMap, coord_algebraMap]; rfl)
    (cFin_algebraMap e x)
end GlobalTheory.IsoPull
