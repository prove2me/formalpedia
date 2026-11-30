-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.mem_sh_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:52:44.679028+00:00
-- url     : https://prove2.me/submissions/cf6a32e0-6649-4f0b-9f6a-f2b4657fb938

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_30.hex_29.Thm_GlobalTheory_PhiGam_Inh_mem_stdLat
import Theorems.hex_d5.hex_8a.Thm_GlobalTheory_PhiGam_mem_sh_iff_smul_mem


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
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V]
omit [Module k V] [IsScalarTower k k⸨X⸩ V]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {n : ℕ} (b : Module.Basis (Fin n) k⸨X⸩ V) (s : ℤ) (x : V) :
    x ∈ sh s (Submodule.span k⟦X⟧ (Set.range b)) ↔ ∀ i, b.repr x i ∈ Dp k s := by
  rw [mem_sh_iff_smul_mem, b.mem_span_iff_repr_mem k⟦X⟧]
  refine forall_congr' fun i => ?_
  rw [Dp, mem_sh_iff_smul_mem, mem_stdLat, map_smul, Finsupp.smul_apply]
  rfl
end GlobalTheory.PsiShiftProof
