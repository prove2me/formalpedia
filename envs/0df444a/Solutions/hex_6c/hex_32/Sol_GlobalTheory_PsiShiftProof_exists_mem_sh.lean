-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.exists_mem_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:05.112218+00:00
-- url     : https://prove2.me/submissions/b284ac16-d45a-4a96-8c8b-3a5a7628d353

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_41.hex_d6.Thm_GlobalTheory_PsiShiftProof_Dp_mono
import Theorems.hex_be.hex_90.Thm_GlobalTheory_PsiShiftProof_order_mem
import Theorems.hex_16.hex_5e.Thm_GlobalTheory_PsiShiftProof_mem_sh_piLat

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
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (y : Fin n → k⸨X⸩) : ∃ s, y ∈ sh s (piLat k n) := by
  obtain ⟨s, hs⟩ := (Set.finite_range fun i => (y i).order).bddBelow
  exact ⟨s, mem_sh_piLat.2 fun i => Dp_mono (hs ⟨i, rfl⟩) (order_mem _)⟩
end GlobalTheory.PsiShiftProof
