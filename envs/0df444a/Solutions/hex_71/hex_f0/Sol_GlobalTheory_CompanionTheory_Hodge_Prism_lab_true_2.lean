-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Hodge.Prism.lab_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:19:47.663411+00:00
-- url     : https://prove2.me/submissions/a04b0e0b-a865-44c8-b5e6-6b585b6574bb

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
variable {R : Type} [CommRing R] {C D : Type} [Category.{0} C] [Category.{0} D]
  {F : C ⥤ CommAlgCat.{0} R} {G : D ⥤ CommAlgCat.{0} R} (m m' : CoefMap (RingHom.id R) F G) (θ : m.G ⟶ m'.G)
variable (hθ : ∀ T b, m'.α T (mp F (θ.app T) b) = m.α T b)
theorem solution (k : ℕ) : lab (k + 1) 0 = OrderHom.const _ true := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lab; try unfold OrderHom.const; try unfold true; first | rfl | omega | ring | norm_num | simp_all | grind)
