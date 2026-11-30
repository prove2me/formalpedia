-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.core_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:44:55.943277+00:00
-- url     : https://prove2.me/submissions/dce24995-32c2-4149-9349-4934a45d9b91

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
theorem _root_.solution {s : ℤ} (z : Fin n → k⸨X⸩) (hz : ∀ i, psiPi k l (z i) = 0) (hs : ∀ i, z i ∈ Dp k (l * (s + 1))) :
    ∃ x : Fin n → k⸨X⸩, (∀ i, psiPi k l (x i) = 0) ∧ (∀ i, x i ∈ Dp k (l * s)) ∧
      ∀ i, ∑ m, phiPi k l (H i m) * gamPi k l (x m) - x i = z i := by
  obtain ⟨w, h0, rfl⟩ := exists_assemble z hz
  have : ∀ j : Fin l, ∃ y ∈ sh s (piLat k n), (j = 0 → y = 0) ∧
      (1 + vv k) ^ (j : ℕ) • semiOp (gamPi k l) H y - y = w j := by
    intro j
    by_cases hj : j = 0
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, by simp [hj, h0]⟩
    obtain ⟨y, hy, h⟩ := (twist_bij h5 H hH (Nat.pos_of_ne_zero (by simpa using hj)) j.2 s).2.2
      (mem_sh_piLat.2 fun i => mem_of_assemble_mem k l (hs i) j)
    exact ⟨y, hy, fun e => absurd e hj, h⟩
  choose y h1 h2 h3 using this
  refine ⟨fun i => assemble k l fun j => y j i, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [psi_assemble, h2 0 rfl]; rfl
  · exact assemble_mem k l fun j => mem_sh_piLat.1 (h1 j) i
  · rw [op_assemble]; simp only [h3]
end GlobalTheory.PsiShiftProof
