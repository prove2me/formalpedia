-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HopfC.prA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:33:10.856606+00:00
-- url     : https://prove2.me/submissions/94ce1d94-6d66-4cc5-86cb-1e2e914ba0d1

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}
theorem solution {p p' q : ℕ} (e : Fin (p + 1) →o Fin (p' + 1)) (B : Bi F p q) (a : Fin (p' + 1) ⥤ C)
    (b : Fin (q + 1) ⥤ C) :
    prA F e B a b = Algebra.TensorProduct.map (mp F (a.map (homOfLE (Fin.le_last (e (Fin.last p)))))) (AlgHom.id R _)
      (B (e.monotone.functor ⋙ a) b) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold prA; try unfold Algebra.TensorProduct.map; try unfold a.map; first | rfl | simp_all | ring | omega | grind | aesop)
