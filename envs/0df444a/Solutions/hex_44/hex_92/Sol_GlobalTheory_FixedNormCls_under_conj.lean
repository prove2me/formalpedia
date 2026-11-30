-- Prove2me | solution 1 for GlobalTheory.FixedNormCls.under_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:50:41.304409+00:00
-- url     : https://prove2.me/submissions/529e301a-6a5d-45d7-a796-b212b2e0f144

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Theorems.hex_e0.hex_2a.Thm_GlobalTheory_FixedNormCls_mem_under_iff
import Theorems.hex_1a.hex_4a.Thm_GlobalTheory_FixedNormCls_valuation_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls
namespace GlobalTheory.FixedNormCls
theorem _root_.solution (L : Type) [Field L] [NumberField L] (c : L →ₐ[ℚ] L) (hc : ∀ x, c (c x) = x)
    (w : HeightOneSpectrum (𝓞 L)) : (conjEquiv c hc • w).under ℤ = w.under ℤ := by
  apply HeightOneSpectrum.ext
  ext m
  rw [mem_under_iff, mem_under_iff, ← valuation_conj L c hc, map_intCast]
end GlobalTheory.FixedNormCls
