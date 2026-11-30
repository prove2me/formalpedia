-- Prove2me | solution 1 for GlobalTheory.ThFr.hermForm_diagonal_c_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:06:09.743708+00:00
-- url     : https://prove2.me/submissions/c811df20-af48-4243-b206-e0fcf73a741c

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Theorems.hex_f1.hex_ae.Thm_GlobalTheory_ThFr_norm_per_of_isOrtho
import Theorems.hex_b2.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOrthogonality_maj_ortho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.ThFr
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (ho : X.IsOrtho x)
    (v : Fin r → E) :
    hermForm (Matrix.diagonal fun i => (X.c (idx i).1 : ℂ)) (per X x v ∘ idx) (per X x v ∘ idx) =
      ((∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v) : ℝ) : ℂ) := by
  rw [hermForm_diagonal_c]
  push_cast
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MajorantOrthogonality.maj_ortho X hx ho, ReciprocityTheory.MultiplicativeHeights.normSq]
  push_cast
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [mul_conj, normSq_eq_norm_sq, norm_per_of_isOrtho hx ho]
  push_cast
  rfl
end GlobalTheory.ThFr
