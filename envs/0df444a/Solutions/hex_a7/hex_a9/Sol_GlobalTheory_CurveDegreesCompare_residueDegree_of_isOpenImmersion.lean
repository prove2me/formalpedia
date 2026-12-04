-- Prove2me | solution 1 for GlobalTheory.CurveDegreesCompare.residueDegree_of_isOpenImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:36:10.684206+00:00
-- url     : https://prove2.me/submissions/14f957f0-30a3-41e1-9700-02d4cc057427

import Mathlib
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CurveDegreesCompare
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
namespace GlobalTheory.CurveDegreesCompare
namespace _root_.GlobalTheory.CurveDegreesCompare
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : f.residueDegree x = 1 := by
  letI := (f.residueFieldMap x).hom.toAlgebra
  have hbij : Function.Bijective (algebraMap (Y.residueField (f x)) (X.residueField x)) :=
    ConcreteCategory.bijective_of_isIso (f.residueFieldMap x)
  let e : Y.residueField (f x) ≃ₗ[Y.residueField (f x)] X.residueField x :=
    (AlgEquiv.ofBijective (Algebra.ofId _ _) hbij).toLinearEquiv
  change Module.finrank (Y.residueField (f x)) (X.residueField x) = 1
  rw [← e.finrank_eq, Module.finrank_self]
end _root_.GlobalTheory.CurveDegreesCompare
end GlobalTheory.CurveDegreesCompare
