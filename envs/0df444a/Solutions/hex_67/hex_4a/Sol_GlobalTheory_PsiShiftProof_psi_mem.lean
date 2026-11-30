-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:13.23785+00:00
-- url     : https://prove2.me/submissions/89b5ab8a-e563-4e66-81be-ca896f869b7f

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_PsiShiftProof_mem_Dp_coeff
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_PsiShiftProof_psi_coeff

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
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {s t : ℤ} (h : l * t ≤ s) {y : k⸨X⸩} (hy : y ∈ Dp k s) : psiPi k l y ∈ Dp k t := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl.out.pos
  rw [mem_Dp_coeff] at hy ⊢
  intro m hm
  rw [psi_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : (i : ℤ) < l := by exact_mod_cast Finset.mem_range.1 hi
  rw [hy, smul_zero]
  nlinarith
end GlobalTheory.PsiShiftProof
