-- Prove2me | solution 1 for GlobalTheory.IsoPull.coord_atEmb_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:28.458753+00:00
-- url     : https://prove2.me/submissions/c617c125-2ed8-454e-9042-4299f1e11ccd

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_76.hex_43.Thm_GlobalTheory_IsoPull_norm_coord
import Theorems.hex_e1.hex_db.Thm_GlobalTheory_QuadraticEtale_norm_coord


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
variable {E : Type} [Field E]
namespace GlobalTheory.IsoPull
theorem _root_.solution {σ τ : E →+* ℂ} (h : InfinitePlace.mk σ ≠ InfinitePlace.mk τ) (z : ℂ) :
    coord σ (atEmb τ z) = 0 := by
  classical
  rw [← norm_eq_zero, norm_coord, norm_eq_zero]
  unfold atEmb
  exact Pi.single_eq_of_ne h _
end GlobalTheory.IsoPull
