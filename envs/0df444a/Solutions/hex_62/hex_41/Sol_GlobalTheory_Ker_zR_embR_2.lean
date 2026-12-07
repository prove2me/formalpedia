-- Prove2me | solution 2 for GlobalTheory.Ker.zR_embR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:34.835344+00:00
-- url     : https://prove2.me/submissions/14775667-8274-4698-857e-7697caea1ff7

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.SW
open GlobalTheory GlobalTheory.Ker
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (X : Data E r)
  (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) {n : ℕ}
theorem solution (x : Frame X.Ψ r) (y : Matrix (Fin n) (Fin r) E) (k : Fin n) :
    zR X idx x (embR X y) k = GlobalTheory.Dict.pv X idx x (y k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
