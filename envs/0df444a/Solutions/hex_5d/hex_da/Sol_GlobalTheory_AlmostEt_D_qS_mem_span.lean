-- Prove2me | solution 1 for GlobalTheory.AlmostEt.D_qS_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:17.687276+00:00
-- url     : https://prove2.me/submissions/09bda610-1e44-4760-a258-d3b03543e3b6

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_9f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostDualTraceDerivationMemSpanValuesStatement
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoinStatement
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PSqSmulKaehlerMemSpan
import Theorems.hex_8a.hex_2a.Thm_GlobalTheory_AlmostEt_qS_eq_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt
theorem _root_.solution (T : Tower p Ω) {k m : ℕ} (h : k ≤ m) :
    KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) (qS T k) ∈
      Submodule.span (integralClosure (O0 p) Ω)
        {KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) (zS T m),
          KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) (qS T m)} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [qS_eq_pow T k j, Derivation.leibniz_pow]
  exact Submodule.smul_of_tower_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
end GlobalTheory.AlmostEt
