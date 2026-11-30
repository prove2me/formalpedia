-- Prove2me | solution 1 for GlobalTheory.T.is_comb_tangent_iff_linear_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:50.313795+00:00
-- url     : https://prove2.me/submissions/6dc7c0f0-bd9c-42a0-8d43-7f4ff6ff1983

import Mathlib
import Definitions.hex_2b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombTangentIffLinearSum
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_5d.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombTangentIffLinearSumStatement
import Theorems.hex_98.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_isComb_lieModel_pt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (R : Type) [CommRing R] (G : Over S) [GrpObj G] [IsCommMonObj G] (x : Sp R ⟶ S) (Em : Type)
    [AddCommGroup Em] [Module R Em] (M : LieModel G x Em) (n : ℕ) (b : Fin n → Em) (cf : Fin n → R) (e : Em),
    IsComb cf (fun i => M.pt (b i)) (M.pt e) ↔ e = ∑ i, cf i • b i := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.CPoint.isComb_lieModel_pt_iff | exact GlobalTheory.CompanionTheory.Ar.Flat.CPoint.isComb_lieModel_pt_iff | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.CPoint.isComb_lieModel_pt_iff <;> assumption)
end _root_.GlobalTheory.T
