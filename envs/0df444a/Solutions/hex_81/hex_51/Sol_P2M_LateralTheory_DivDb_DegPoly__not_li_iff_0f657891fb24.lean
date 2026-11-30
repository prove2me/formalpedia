-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DegPoly__not_li_iff_0f657891fb24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:54:19.181546+00:00
-- url     : https://prove2.me/submissions/3b32bf8a-5eb1-4d5c-8ae5-d89714fb8991

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
import Theorems.hex_d8.hex_4e.Thm_P2M_LateralTheory_DivDb_DegPoly__exists_minor_861b8f3e956f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂
namespace LateralTheory.DivDb.DegPoly₂
theorem _root_.solution {F ι : Type*} [Field F] [Fintype ι] {k : ℕ} (v : Fin k → ι → F) :
    ¬ LinearIndependent F v ↔ ∀ l : Fin k → ι, (Matrix.of fun a b => v b (l a)).det = 0 := by
  classical
  constructor
  · intro h l
    rw [Fintype.not_linearIndependent_iff] at h
    obtain ⟨g, hg, i, hi⟩ := h
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨g, fun h0 => hi (by rw [h0]; rfl), ?_⟩
    funext a
    have := congrFun hg (l a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  · intro h hv
    obtain ⟨l, hl⟩ := exists_minor v hv
    exact hl (h l)
end LateralTheory.DivDb.DegPoly₂
