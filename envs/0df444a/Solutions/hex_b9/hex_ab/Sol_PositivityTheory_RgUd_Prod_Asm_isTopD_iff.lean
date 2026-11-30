-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.isTopD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:32:12.450128+00:00
-- url     : https://prove2.me/submissions/54ea22b6-2bea-45c1-a32a-d0a49fb23393

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_61.hex_f8.Thm_PositivityTheory_RgUd_Prod_Asm_cast_cast
import Theorems.hex_ed.hex_11.Thm_PositivityTheory_RgUd_Prod_Asm_nd_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) {N n h : ℕ} (X : GRep k N) (e : N = n + h) :
    Prod.IsTopD ψ (X.cast e) ↔ ND ψ X h ∧ ∀ h', h < h' → ¬ ND ψ X h' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(nd_iff ψ X e).2 h1, fun h' hlt hnd => ?_⟩
    obtain ⟨n', e', hnt⟩ := hnd
    have hs := h2 n' h' (e.symm.trans e') hlt
    rw [cast_cast] at hs
    exact not_subsingleton _ hs
  · rintro ⟨h1, h2⟩
    refine ⟨(nd_iff ψ X e).1 h1, fun n' h' e' hlt => ?_⟩
    rw [cast_cast]
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    exact h2 h' hlt ⟨n', _, hns⟩
end PositivityTheory.RgUd.Prod.Asm
