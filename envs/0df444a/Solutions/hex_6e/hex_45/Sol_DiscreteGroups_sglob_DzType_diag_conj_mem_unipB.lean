-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.diag_conj_mem_unipB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:21:15.226865+00:00
-- url     : https://prove2.me/submissions/0c593c79-9ce1-4fac-be47-ac2fb6628d80

import Mathlib
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
import Theorems.hex_25.hex_be.Thm_DiscreteGroups_sglob_DzType_diag_conj_apply
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (t : Fin m → kˣ) {g : GL (Fin m) k} (hg : g ∈ unipB k (Fin m)) :
    diagT k (Fin m) t * g * (diagT k (Fin m) t)⁻¹ ∈ unipB k (Fin m) := by
  refine (mem_unipB _).2 ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [diag_conj_apply, ((mem_unipB _).1 hg).1 i j hij]; simp
  · rw [diag_conj_apply, ((mem_unipB _).1 hg).2 i]; simp
end DiscreteGroups.sglob.DzType
