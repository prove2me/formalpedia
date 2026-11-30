-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.orth_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:52.316275+00:00
-- url     : https://prove2.me/submissions/d93a9d67-ebf2-418a-a192-3f8bb2057efb

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {Kf : Fin n → Fin n → Module.End ℂ Y}
    (hK : ∀ a b (x y : Y), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) {S : Submodule ℂ Y}
    (hS : ∀ a b, ∀ w ∈ S, Kf a b w ∈ S) (a b : Fin n) {r : Y} (hr : r ∈ Sᗮ) : Kf a b r ∈ Sᗮ := by
  rw [Submodule.mem_orthogonal] at hr ⊢
  intro u hu
  rw [← hK b a u r]
  exact hr _ (hS b a u hu)
end GlobalTheory.CompanionTheory.KTypeCone
