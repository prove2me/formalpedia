-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.mem_of_assemble_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:40.794816+00:00
-- url     : https://prove2.me/submissions/5963ecbb-f759-484d-9e7d-c65883c46076

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_PsiShiftProof_Dp_mul
import Theorems.hex_45.hex_7a.Thm_GlobalTheory_PsiShiftProof_one_add_pow_mem
import Theorems.hex_b4.hex_90.Thm_GlobalTheory_PsiShiftProof_mem_of_one_add_mul
import Theorems.hex_58.hex_de.Thm_GlobalTheory_PsiShiftProof_psi_pow_mul
import Theorems.hex_67.hex_4a.Thm_GlobalTheory_PsiShiftProof_psi_mem
import Theorems.hex_24.hex_9a.Thm_GlobalTheory_PsiShiftProof_phi_one_add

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
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
variable [CharP k l]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {s : ℤ} {y : Fin l → k⸨X⸩} (h : assemble k l y ∈ Dp k (l * s)) (j : Fin l) :
    y j ∈ Dp k s := by
  have h1 := psi_mem k l le_rfl (Dp_mul (one_add_pow_mem (l - j)) h (u := l * s) (by simp))
  apply mem_of_one_add_mul
  convert h1 using 1
  have hj := j.2
  have key : ∀ i : Fin l, (j : ℕ) ≤ i → (1 + vv k) ^ (l - j) * ((1 + vv k) ^ (i : ℕ) * phiPi k l (y i)) =
      (1 + vv k) ^ ((i : ℕ) - j) * phiPi k l ((1 + vv k) * y i) := by
    intro i hi
    rw [map_mul, phi_one_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2; omega
  rw [assemble, Finset.mul_sum, map_sum, Finset.sum_eq_single j]
  · rw [key j le_rfl, psi_pow_mul k l (by omega), if_pos (by omega)]
  · intro i _ hi
    have hi' : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
    have := i.2
    rcases lt_or_ge (i : ℕ) j with h2 | h2
    · rw [← mul_assoc, ← pow_add, psi_pow_mul k l (by omega), if_neg (by omega)]
    · rw [key i h2, psi_pow_mul k l (by omega), if_neg (by omega)]
  · simp
end GlobalTheory.PsiShiftProof
