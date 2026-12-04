-- Prove2me | solution 2 for GlobalTheory.T.factors_through_zero_locus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:37.901772+00:00
-- url     : https://prove2.me/submissions/f19f2034-c05a-4bd3-8a50-456718670d5a

import Mathlib
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixInductionTransvectionDiagonal
import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_8a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorsThroughZeroLocus
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_FormsLocus_factors_quot_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Rg : Type) [CommRing Rg] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) Rg)) (T : Scheme.{0}) (g : T ⟶ Sp (MvPolynomial (Fin n) Rg)), (∃ w : T ⟶ Sp (MvPolynomial (Fin n) Rg ⧸ I), w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = g) ↔ ∀ P ∈ I, GlobalTheory.FormsLocus.ringOf g P = 0 := by
  first | (exact @GlobalTheory.FormsLocus.factors_quot_iff) | (exact GlobalTheory.FormsLocus.factors_quot_iff) | (intros; apply GlobalTheory.FormsLocus.factors_quot_iff  <;> assumption)
end _root_.GlobalTheory.T
