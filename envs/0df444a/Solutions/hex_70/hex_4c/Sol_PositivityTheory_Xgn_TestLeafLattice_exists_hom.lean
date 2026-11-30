-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLeafLattice.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:40.041657+00:00
-- url     : https://prove2.me/submissions/5d055bef-0eec-4f52-ae2b-290e84211a30

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_67.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticPeriodMatrixIntegrality
import Definitions.hex_79.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheorem
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_fd.hex_06.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLeafLattice
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLeafLattice
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [GrpObj G'] {p : ℕ}
  {N N' : Type} [AddCommGroup N] [AddCommGroup N']
  {pt : N → (Chart.sp (R₀ := R) R ⟶ G)} {pt' : N' → (Chart.sp (R₀ := R) R ⟶ G')}
namespace PositivityTheory.Xgn.TestLeafLattice
theorem _root_.solution (h : IsTorsPts G p pt) (h' : IsTorsPts G' p pt') (j : G ⟶ G') [IsMonHom j] :
    ∃ jN : N →+ N', ∀ x, pt' (jN x) = pt x ≫ j := by
  have hx : ∀ x, (pt x ≫ j) ^ p = 1 := fun x => by
    rw [← MonObj.pow_comp, (h.range _).2 ⟨x, rfl⟩, MonObj.one_comp]
  choose f hf using fun x => (h'.range _).1 (hx x)
  exact ⟨AddMonoidHom.mk' f fun x y => h'.inj (by rw [hf, h'.add, hf, hf, h.add, MonObj.mul_comp]), hf⟩
end PositivityTheory.Xgn.TestLeafLattice
