-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AbelBounds.sum_Iic_ext_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:43:49.769793+00:00
-- url     : https://prove2.me/submissions/e739343b-6da9-4f12-a03d-3b2b7d366c14

import Mathlib
import Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_CompanionTheory_AbelBounds_extendByZeroOnSubset_apply_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbelBounds
namespace GlobalTheory.CompanionTheory.AbelBounds
theorem _root_.solution {N : ℕ} (D : Fin N → ℝ) (p : Fin N) :
    ∑ k ∈ Finset.Iic p, D k = ∑ k ∈ range ((p : ℕ) + 1), ext0 D k := by
  refine sum_nbij (fun k => (k : ℕ)) ?_ ?_ ?_ ?_
  · intro k hk
    have : k ≤ p := Finset.mem_Iic.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le this)
  · intro x _ y _ h
    exact Fin.ext h
  · intro k hk
    have hk' : k < (p : ℕ) + 1 := mem_range.mp (by simpa using hk)
    have hkN : k < N := lt_of_le_of_lt (Nat.le_of_lt_succ hk') p.2
    refine ⟨⟨k, hkN⟩, ?_, rfl⟩
    simp only [Finset.coe_Iic, Set.mem_Iic]
    exact Fin.mk_le_of_le_val (Nat.le_of_lt_succ hk')
  · intro k _
    exact (extendByZeroOnSubset_apply_coe D k).symm
end GlobalTheory.CompanionTheory.AbelBounds
