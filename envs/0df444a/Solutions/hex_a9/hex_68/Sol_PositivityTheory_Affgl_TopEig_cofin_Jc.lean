-- Prove2me | solution 1 for PositivityTheory.Affgl.TopEig.cofin_Jc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:49:50.690037+00:00
-- url     : https://prove2.me/submissions/b5513179-e25f-4314-ab6a-32fd0b2b09ce

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_71.hex_7e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_TopEig
import Theorems.hex_8a.hex_94.Thm_PositivityTheory_Affgl_TopEig_cap_mem
import Theorems.hex_b7.hex_5f.Thm_PositivityTheory_Affgl_TopEig_abs_cofin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open PositivityTheory PositivityTheory.Affgl PositivityTheory.Affgl.TopEig
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Affgl.TopEig
theorem _root_.solution (c : (E →+* ℂ) → ℂ → ℂ) : Cofin (Jc (a := a) c) := by
  refine ⟨?_, Submodule.span ℂ {1}, FiniteDimensional.span_singleton ℂ _, ?_⟩
  · rintro _ ⟨τ, u, rfl⟩
    exact (Zalg E a).sub_mem (cap_mem τ u) ((Zalg E a).smul_mem (Zalg E a).one_mem _)
  · refine abs_cofin {z | ∃ τ u, z = cap (a := a) τ u} (Jc c) ?_
    rintro _ ⟨τ, u, rfl⟩
    exact ⟨c τ u, τ, u, rfl⟩
end PositivityTheory.Affgl.TopEig
