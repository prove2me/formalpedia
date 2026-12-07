-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_on_injection_abstract
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:49:36.267001+00:00
-- url     : https://prove2.me/submissions/aa60ffe0-4fd0-4faf-9f98-7a59aa785ef0

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_0c.hex_6e.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
set_option autoImplicit false

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

theorem _root_.solution
    {X Y : Scheme.{0}} {I : Type} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ Y.Etale} {C : Cone (WeilConjectures.Etale.ProLim.Ed E)} (hc : IsLimit C) (p : C.pt ⟶ Y)
    (hp : ∀ j, C.π.app j ≫ (E.obj j).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (g : X ⟶ Y) {Xb : Scheme.{0}} (b : Xb ⟶ C.pt) (P : Xb ⟶ X)
    (H : IsPullback P b g p)
    (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left] [QuasiSeparatedSpace V.left]
    (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (l : Over i)
    (x : Ext (WeilConjectures.Etale.freeSheaf (Scheme.smallEtaleTopology X)
      ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l))) G q) :
    (WeilConjectures.TraceFormula.Glue.rawLan_relHMate H q G).app (op (WeilConjectures.Etale.ProLim.limObj (c := C) i V))
      ((WeilConjectures.Etale.ProLim.lanObjIso hc p hp i V (WeilConjectures.Etale.relHPre g q G)).inv
        (colimit.ι (WeilConjectures.Etale.ProLim.stageF (c := C) p hp i V (WeilConjectures.Etale.relHPre g q G)) (op l) x)) =
    (WeilConjectures.Etale.relHPre b q ((FiniteFields.Etale.smallEtalePullback P).obj G)).map
      (WeilConjectures.Etale.ProLim.canon (c := C) p hp i V l).op
      (WeilConjectures.Etale.relHBaseChange H q G (WeilConjectures.Etale.ProLim.stageObj i V l) x) := by
  let r := WeilConjectures.Etale.relHBaseChangePre H q G
  let m := WeilConjectures.TraceFormula.Glue.rawLan_relHMate H q G
  have hu : (FiniteFields.Etale.smallEtaleBaseChange p).op.lanUnit.app (WeilConjectures.Etale.relHPre g q G) ≫
      Functor.whiskerLeft (FiniteFields.Etale.smallEtaleBaseChange p).op m = r := by
    have hm := (((FiniteFields.Etale.smallEtaleBaseChange p).op.lanAdjunction Ab.{1}).homEquiv
      (WeilConjectures.Etale.relHPre g q G) _).apply_symm_apply r
    rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at hm
    exact hm
  have huW := NatTrans.congr_app hu (op (WeilConjectures.Etale.ProLim.stageObj i V l))
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj] at huW
  have hn := NatTrans.naturality m (WeilConjectures.Etale.ProLim.canon (c := C) p hp i V l).op
  have hi := WeilConjectures.Etale.ProLim.ι_lanObjIso_inv hc p hp i V (WeilConjectures.Etale.relHPre g q G) l
  have hmorph : colimit.ι (WeilConjectures.Etale.ProLim.stageF (c := C) p hp i V (WeilConjectures.Etale.relHPre g q G)) (op l) ≫
      (WeilConjectures.Etale.ProLim.lanObjIso hc p hp i V (WeilConjectures.Etale.relHPre g q G)).inv ≫
      m.app (op (WeilConjectures.Etale.ProLim.limObj (c := C) i V)) =
      r.app (op (WeilConjectures.Etale.ProLim.stageObj i V l)) ≫
        (WeilConjectures.Etale.relHPre b q ((FiniteFields.Etale.smallEtalePullback P).obj G)).map (WeilConjectures.Etale.ProLim.canon (c := C) p hp i V l).op := by
    rw [← Category.assoc, hi, Category.assoc, hn, ← Category.assoc, huW]
  have hx := ConcreteCategory.congr_hom hmorph x
  dsimp only [m, r] at hx
  simp only [ConcreteCategory.comp_apply, WeilConjectures.Etale.relHBaseChangePre, AddCommGrpCat.hom_ofHom] at hx
  exact hx

end WeilConjectures.TraceFormula.Glue

end

end
