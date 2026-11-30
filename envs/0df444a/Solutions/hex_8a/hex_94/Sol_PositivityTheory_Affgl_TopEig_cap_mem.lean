-- Prove2me | solution 1 for PositivityTheory.Affgl.TopEig.cap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:23.077675+00:00
-- url     : https://prove2.me/submissions/5aeece74-3e1f-4617-a65c-bd1ff573d152

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_71.hex_7e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_TopEig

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
theorem _root_.solution (τ : E →+* ℂ) (u : ℂ) : cap (a := a) τ u ∈ Zalg E a := Algebra.subset_adjoin ⟨τ, u, rfl⟩
end PositivityTheory.Affgl.TopEig
