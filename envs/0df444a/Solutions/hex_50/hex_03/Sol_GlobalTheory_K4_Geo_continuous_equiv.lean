-- Prove2me | solution 1 for GlobalTheory.K4.Geo.continuous_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:32.599141+00:00
-- url     : https://prove2.me/submissions/94e70e1a-9c61-4515-a124-4e2b526a663a

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldProperties
import Theorems.hex_31.hex_36.Thm_GlobalTheory_K4_Geo_continuous_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.Geo
open Topology GlobalTheory.NeedB
variable (F K Ω : Type) [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [Algebra K Ω]
  [IsScalarTower F K Ω]
variable [Algebra.IsAlgebraic F Ω]
namespace GlobalTheory.K4.Geo
theorem _root_.solution : Continuous (equiv F K Ω) :=
  continuous_induced_rng.2 (continuous_restrict F K Ω)
end GlobalTheory.K4.Geo
