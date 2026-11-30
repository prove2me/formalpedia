-- Prove2me | solution 1 for GlobalTheory.K5.OrthDecomp.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:02.289367+00:00
-- url     : https://prove2.me/submissions/55b07e11-9b7a-4062-9662-e754edabd560

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_5e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterPowersOrthogonalGeometricInvariant
import Definitions.hex_a5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralCoeffsOfGeometricFixedQExpansion
import Theorems.hex_49.hex_14.Thm_GlobalTheory_K5_Orth_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OrthDecomp
namespace GlobalTheory.K5.OrthDecomp
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : Tower p Ω) (N : ℕ) (c : ℕ → Ω), (∀ j, ∀ g ∈ Ggeo p Ω, g (c j) = c j) →
      IsInt p (∑ j ∈ Finset.range (p ^ N), c j * T.qq N ^ j) → ∀ j < p ^ N, IsInt p (c j) :=
  GlobalTheory.K5.Orth.orth
end GlobalTheory.K5.OrthDecomp
