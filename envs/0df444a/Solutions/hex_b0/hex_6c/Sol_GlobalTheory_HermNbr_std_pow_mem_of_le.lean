-- Prove2me | solution 1 for GlobalTheory.HermNbr.std_pow_mem_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:48.878893+00:00
-- url     : https://prove2.me/submissions/d983bc3d-6dad-4d12-8502-213f943e45a7

import Mathlib
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe
import Theorems.hex_91.hex_8d.Thm_GlobalTheory_HermNbr_mem_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
namespace GlobalTheory.HermNbr
theorem _root_.solution {ϖ : O} {x : Fin r → K} {k : Fin r → ℕ}
    (hk : ∀ i, algebraMap O K (ϖ ^ k i) * x i ∈ (algebraMap O K).range) :
    (ϖ ^ (∑ i, k i)) • x ∈ Submodule.span O (Set.range (Pi.basisFun K (Fin r))) := by
  rw [mem_std]
  intro i
  have hle : k i ≤ ∑ j, k j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Pi.smul_apply, Algebra.smul_def, ← Nat.sub_add_cancel hle, pow_add, map_mul, mul_assoc]
  exact mul_mem ⟨_, rfl⟩ (hk i)
end GlobalTheory.HermNbr
