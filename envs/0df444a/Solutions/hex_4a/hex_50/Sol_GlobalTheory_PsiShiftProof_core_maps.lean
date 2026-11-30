-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.core_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:51.138964+00:00
-- url     : https://prove2.me/submissions/d9d875e5-1399-4245-839e-ff4c159d7ac3

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_69.hex_b2.Thm_GlobalTheory_PsiShiftProof_psi_assemble
import Theorems.hex_98.hex_ee.Thm_GlobalTheory_PsiShiftProof_assemble_mem
import Theorems.hex_7c.hex_b1.Thm_GlobalTheory_PsiShiftProof_mem_of_assemble_mem
import Theorems.hex_16.hex_5e.Thm_GlobalTheory_PsiShiftProof_mem_sh_piLat
import Theorems.hex_fd.hex_d5.Thm_GlobalTheory_PsiShiftProof_twist_bij
import Theorems.hex_b0.hex_17.Thm_GlobalTheory_PsiShiftProof_op_assemble
import Theorems.hex_89.hex_32.Thm_GlobalTheory_PsiShiftProof_exists_assemble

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
theorem _root_.solution {s : ℤ} (x : Fin n → k⸨X⸩) (hx : ∀ i, psiPi k l (x i) = 0) (hs : ∀ i, x i ∈ Dp k (l * s))
    (i : Fin n) : psiPi k l (∑ m, phiPi k l (H i m) * gamPi k l (x m) - x i) = 0 ∧
      ∑ m, phiPi k l (H i m) * gamPi k l (x m) - x i ∈ Dp k (l * (s + 1)) := by
  obtain ⟨y, h0, rfl⟩ := exists_assemble x hx
  rw [op_assemble, psi_assemble]
  refine ⟨by simp [h0], assemble_mem k l fun j => ?_⟩
  by_cases hj : j = 0
  · simp [hj, h0]
  · exact mem_sh_piLat.1 ((twist_bij h5 H hH (Nat.pos_of_ne_zero (by simpa using hj)) j.2 s).1
      (mem_sh_piLat.2 fun i => mem_of_assemble_mem k l (hs i) j)) i
end GlobalTheory.PsiShiftProof
