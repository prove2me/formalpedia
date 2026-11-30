-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:27.655147+00:00
-- url     : https://prove2.me/submissions/72b884db-88f3-4c91-b3a4-1a7d6b7d6160

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_93.hex_11.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_orth
import Theorems.hex_d0.hex_77.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_S_mul
import Theorems.hex_84.hex_fe.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_one_S
import Theorems.hex_4c.hex_cf.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_comm
import Theorems.hex_8d.hex_c9.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_mem_Bk
import Theorems.hex_1f.hex_b9.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_closed_Bk
import Theorems.hex_e8.hex_30.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_closed_sdiff
import Theorems.hex_34.hex_f3.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) {v : Mat C N} (hv : v ∈ A) (hu : IsUnit v) :
    ∀ T : Finset (Fin n), Closed E T → 1 - zT p T + zT p T * v ∈ S A p := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · simp only [zT, Finset.sum_empty, sub_zero, zero_mul, add_zero]; exact one_S hp
    · have hrB : r ∈ Bk E r := mem_Bk.mpr (by rw [hE.2.1]; exact hp.2 r)
      have hBT : Bk E r ⊆ T := fun j hj => (hT r j (mem_Bk.mp hj)).mp hr
      have hT' : Closed E (T \ Bk E r) := closed_sdiff hT (closed_Bk hE r)
      have hlt : T \ Bk E r ⊂ T := Finset.sdiff_ssubset hBT ⟨r, hrB⟩
      have ih' := ih _ hlt hT'
      have hsplit : zT p T = zT p (T \ Bk E r) + zT p (Bk E r) := (Finset.sum_sdiff hBT).symm
      have hBT0 : zT p (Bk E r) * zT p (T \ Bk E r) = 0 := zT_orth hp Finset.disjoint_sdiff
      have hc' := zT_comm hp hE hT' hv
      have e1 : zT p (Bk E r) * v * zT p (T \ Bk E r) = 0 := by
        rw [mul_assoc, ← hc', ← mul_assoc, hBT0, zero_mul]
      have e2 : zT p (Bk E r) * v * (zT p (T \ Bk E r) * v) = 0 := by rw [← mul_assoc, e1, zero_mul]
      have e3 : zT p (Bk E r) * (zT p (T \ Bk E r) * v) = 0 := by rw [← mul_assoc, hBT0, zero_mul]
      have key : 1 - zT p T + zT p T * v = (1 - zT p (Bk E r) + zT p (Bk E r) * v) *
          (1 - zT p (T \ Bk E r) + zT p (T \ Bk E r) * v) := by
        rw [hsplit]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hBT0, e1, e2, e3]
        abel
      rw [key]; exact S_mul hp (block hp hE r hv hu) ih'
end LateralTheory.DivDb.UnitFactorizationTheorem
