-- Prove2me | solution 1 for GlobalTheory.T.bounded_height_points_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:22:56.052642+00:00
-- url     : https://prove2.me/submissions/86a7c6ae-9f7a-4744-b9e4-6e60f94bb52d

import Mathlib
import Definitions.hex_95.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundedHeightPointsDense
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c0.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundedHeightPointsDenseStatement
import Theorems.hex_68.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Dense0_dense_bounded_lines


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ), IsArithVar P d → ∀ (J : Type) [Fintype J] (A : J → HermLine ι), (∀ j, IsSmoothHerm (A j)) → ∃ C : ℝ, ∀ f : MRing ι, (∃ a, IsMultiHomog f a) → f ∉ P → ∃ (L : Type) (_ : Field L) (_ : NumberField L), ∃ w ∈ ptsOver L P, aeval w f ≠ 0 ∧ ∀ j, |lineHt (A j) L w| ≤ C := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Dense0.dense_bounded_lines | exact GlobalTheory.CompanionTheory.Ar.Dense0.dense_bounded_lines | (intros; apply GlobalTheory.CompanionTheory.Ar.Dense0.dense_bounded_lines <;> assumption)
end _root_.GlobalTheory.T
