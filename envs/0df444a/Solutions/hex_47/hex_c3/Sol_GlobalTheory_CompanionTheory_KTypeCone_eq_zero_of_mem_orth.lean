-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.eq_zero_of_mem_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:46.057134+00:00
-- url     : https://prove2.me/submissions/d1ac476a-d1f8-4fe0-b148-cb3c4e155be7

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
theorem _root_.solution {S : Submodule ℂ Y} {x : Y} (h : x ∈ S) (h' : x ∈ Sᗮ) : x = 0 :=
  inner_self_eq_zero (𝕜 := ℂ).1 ((Submodule.mem_orthogonal _ _).1 h' x h)
end GlobalTheory.CompanionTheory.KTypeCone
