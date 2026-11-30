-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.core_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:47.082686+00:00
-- url     : https://prove2.me/submissions/90515358-6d8e-4583-a52d-9a63db7f0e1f

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_6c.hex_32.Thm_GlobalTheory_PsiShiftProof_exists_mem_sh
import Theorems.hex_fd.hex_d5.Thm_GlobalTheory_PsiShiftProof_twist_bij
import Theorems.hex_b0.hex_17.Thm_GlobalTheory_PsiShiftProof_op_assemble
import Theorems.hex_89.hex_32.Thm_GlobalTheory_PsiShiftProof_exists_assemble
import Theorems.hex_00.hex_ce.Thm_GlobalTheory_PsiLemmaCompare_assemble_bijective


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
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l] {n : ℕ}
variable (h5 : 5 ≤ l) (H : Matrix (Fin n) (Fin n) k⸨X⸩) (hH : ∀ i m, (H - 1) i m ∈ Dp k 2)
include h5 hH
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (x : Fin n → k⸨X⸩) (hx : ∀ i, psiPi k l (x i) = 0)
    (h : ∀ i, ∑ m, phiPi k l (H i m) * gamPi k l (x m) - x i = 0) : x = 0 := by
  obtain ⟨y, h0, rfl⟩ := exists_assemble x hx
  have hz : assemble k l 0 = 0 := by simp [assemble]
  have : ∀ j, y j = 0 := by
    intro j
    by_cases hj : j = 0
    · rw [hj, h0]
    obtain ⟨s, hs⟩ := exists_mem_sh (y j)
    refine (twist_bij h5 H hH (Nat.pos_of_ne_zero (by simpa using hj)) j.2 s).2.1 hs (Submodule.zero_mem _) ?_
    funext i
    have h1 := h i
    rw [op_assemble, ← hz] at h1
    simpa using congrFun ((assemble_bijective k l).1 h1) j
  funext i
  simp [this, assemble]
end GlobalTheory.PsiShiftProof
