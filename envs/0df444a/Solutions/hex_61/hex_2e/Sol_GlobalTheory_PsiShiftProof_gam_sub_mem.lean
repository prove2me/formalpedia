-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.gam_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:15:45.411881+00:00
-- url     : https://prove2.me/submissions/0b680e00-a3cc-4f55-bb26-2a3d26807e12

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_a6.hex_22.Thm_GlobalTheory_PsiShiftProof_mem_Dp_zero
import Theorems.hex_ff.hex_9b.Thm_GlobalTheory_PsiShiftProof_coe_mem
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_PsiShiftProof_Dp_mul
import Theorems.hex_41.hex_04.Thm_GlobalTheory_PsiShiftProof_pow_mem
import Theorems.hex_f6.hex_c5.Thm_GlobalTheory_PsiShiftProof_gam_int
import Theorems.hex_97.hex_e3.Thm_GlobalTheory_PsiShiftProof_gam_vv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (h5 : 5 ≤ l) {x : k⸨X⸩} (hx : x ∈ Dp k 0) : gamPi k l x - x ∈ Dp k 2 := by
  obtain ⟨c, hc⟩ := gam_vv (k := k) h5
  have step : ∀ (s : ℤ), s ≤ 1 → (∀ b : k⟦X⟧, gamPi k l b - b ∈ Dp k s) →
      ∀ b : k⟦X⟧, gamPi k l b - b ∈ Dp k (s + 1) := by
    intro s hs h a
    set b : k⟦X⟧ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) a
    have ha : (a : k⸨X⸩) = vv k * (b : k⸨X⸩) + algebraMap k k⸨X⸩ (PowerSeries.constantCoeff a) := by
      conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const a, map_add, map_mul, ← vv_eq_coe_X]
      rfl
    obtain ⟨t, ht⟩ := gam_int (l := l) b
    have : gamPi k l a - a = vv k ^ 1 * (gamPi k l b - b) + vv k ^ 3 * ((c * t : k⟦X⟧) : k⸨X⸩) := by
      rw [ha, map_add (gamPi k l), map_mul (gamPi k l), AlgHom.commutes, hc, ht, map_mul]; ring
    rw [this]
    exact Submodule.add_mem _ (Dp_mul (pow_mem 1) (h b) (by omega)) (Dp_mul (pow_mem 3) (coe_mem _) (by omega))
  obtain ⟨a, rfl⟩ := mem_Dp_zero.1 hx
  refine step 1 le_rfl (step 0 zero_le_one fun b => ?_) a
  obtain ⟨t, ht⟩ := gam_int (l := l) b
  rw [ht]
  exact Submodule.sub_mem _ (coe_mem _) (coe_mem _)
end GlobalTheory.PsiShiftProof
