-- Prove2me | solution 1 for GlobalTheory.IsoPull.ext_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:25.126879+00:00
-- url     : https://prove2.me/submissions/697c6f66-51e0-495f-8fa2-5a1cd6306838

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_e9.hex_f9.Thm_GlobalTheory_IsoPull_coord_embedding
import Theorems.hex_a6.hex_26.Thm_GlobalTheory_RootEx_Model_coord_embedding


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
theorem _root_.solution {x y : Cinf E} (h : ∀ τ, coord τ x = coord τ y) : x = y :=
  funext fun w => by rw [← coord_embedding w x, h, coord_embedding]
end GlobalTheory.IsoPull
