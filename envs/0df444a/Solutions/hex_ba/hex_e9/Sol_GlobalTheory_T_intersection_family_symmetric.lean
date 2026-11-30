-- Prove2me | solution 1 for GlobalTheory.T.intersection_family_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:39:26.423951+00:00
-- url     : https://prove2.me/submissions/5a75d0d1-54c9-449e-a86d-b71bd16a4c80

import Mathlib
import Definitions.hex_45.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilySymmetric
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e1.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilySymmetricStatement
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_movePositionToLast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ), IsIntersectionFamily I → ∀ (P : Ideal (MRing ι)) (e : ℕ) (L : Fin (e + 1) → HermLine ι) (i : Fin (e + 1)), IsArithVar P (e + 1) → (∀ j, IsSmoothHerm (L j)) → I P (e + 1) L = I P (e + 1) (Fin.snoc (fun j : Fin e => L (i.succAbove j)) (L i)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cmp.movePositionToLast | exact GlobalTheory.CompanionTheory.Ar.Cmp.movePositionToLast | (intros; apply GlobalTheory.CompanionTheory.Ar.Cmp.movePositionToLast <;> assumption)
end _root_.GlobalTheory.T
