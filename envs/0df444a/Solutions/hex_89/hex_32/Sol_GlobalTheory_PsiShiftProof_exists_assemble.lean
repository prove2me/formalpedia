-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.exists_assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:08:22.079595+00:00
-- url     : https://prove2.me/submissions/906bb5d4-1488-482a-b874-5231666457b9

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_69.hex_b2.Thm_GlobalTheory_PsiShiftProof_psi_assemble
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
omit [CharP k l]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (x : Fin n → k⸨X⸩) (hx : ∀ i, psiPi k l (x i) = 0) :
    ∃ y : Fin l → Fin n → k⸨X⸩, y 0 = 0 ∧ x = fun i => assemble k l fun j => y j i := by
  choose y hy using fun i => (assemble_bijective k l).2 (x i)
  refine ⟨fun j i => y i j, funext fun i => ?_, funext fun i => (hy i).symm⟩
  change y i 0 = 0
  rw [← psi_assemble k l (y i), hy, hx]
end GlobalTheory.PsiShiftProof
