-- Prove2me | solution 1 for GlobalTheory.GeoFix.isAlgZp_zp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:00:36.256037+00:00
-- url     : https://prove2.me/submissions/581926de-0430-4998-a0ef-b106a39fa1c2

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_03.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedIntegersAdicComplete
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Theorems.hex_72.hex_e3.Thm_GlobalTheory_GeoFix_algebraMap_zp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.K5 GlobalTheory.Glue
open GlobalTheory GlobalTheory.GeoFix
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.GeoFix
theorem _root_.solution (m : ℤ_[p]) : IsAlgZp p (zp Ω m) := by
  refine ⟨Polynomial.X - Polynomial.C m, Polynomial.X_sub_C_ne_zero m, ?_⟩
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    zp, algebraMap_zp_eq, HahnSeries.C_apply, sub_self]
end GlobalTheory.GeoFix
