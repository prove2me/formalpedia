-- Prove2me | solution 1 for GlobalTheory.ValCount.exists_eq_unit_mul_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:57.46273+00:00
-- url     : https://prove2.me/submissions/243ce5e3-6ba5-49c7-968a-584efb3d90c5

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (W : ValuationSubring K) [IsDiscreteValuationRing W] {ϖ : W} (hϖ : Irreducible ϖ)
    {a : K} (ha : a ≠ 0) : ∃ (n : ℤ) (u : W), IsUnit u ∧ a = (u : K) * (ϖ : K) ^ n := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ ha
  refine ⟨n, u, u.isUnit, ?_⟩
  rw [hu, Units.smul_def, Algebra.smul_def]; rfl
end GlobalTheory.ValCount
