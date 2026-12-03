-- Prove2me | solution 1 for Formalism.L2.Col.hiCorner_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:08:04.899767+00:00
-- url     : https://prove2.me/submissions/6fae877b-645d-4bfd-baa6-e99fd2771e68

import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Theorems.hex_a4.hex_bb.Thm_Formalism_L2_Col_hiCorner_memL
import Theorems.hex_01.hex_f8.Thm_Formalism_L2_Col_hiCorner_memR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {α β : 𝓞 E} {N e M : Submodule (𝓞 E) (Sp E n)} (hNe : HiRel α N e) (heM : HiRel β e M) :
    HiRel β N (hiCorner α β M N) ∧ HiRel α (hiCorner α β M N) M := by
  have hmem : ∀ y ∈ hiCorner α β M N, ∃ m ∈ M, ∃ x ∈ N, α • m + β • x = y := by
    intro y hy
    unfold hiCorner at hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨m, hm, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy1
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy2
    exact ⟨m, hm, x, hx, rfl⟩
  refine ⟨⟨fun x hx => hiCorner_memR α β M N hx, fun y hy => ?_⟩,
    ⟨fun y hy => ?_, fun m hm => hiCorner_memL α β M N hm⟩⟩
  · obtain ⟨m, hm, x, hx, rfl⟩ := hmem y hy
    rw [smul_add, smul_comm β α m]
    exact N.add_mem (hNe.2 _ (heM.2 _ hm)) (N.smul_mem _ (N.smul_mem _ hx))
  · obtain ⟨m, hm, x, hx, rfl⟩ := hmem y hy
    rw [smul_add, smul_comm α β x]
    exact M.add_mem (M.smul_mem _ (M.smul_mem _ hm)) (heM.1 _ (hNe.1 _ hx))
end Formalism.L2.Col
