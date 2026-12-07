-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_desc_point_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:49:36.908222+00:00
-- url     : https://prove2.me/submissions/3ba5b777-60ae-477b-8d81-1ddca1b26f31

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
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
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
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c0.hex_af.Def_WeilConjectures_Etale_EtaleQcqs
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan
import Definitions.hex_b0.hex_87.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseDescBasisDensity
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_f8.hex_3a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullLimit
import Definitions.hex_4e.hex_f4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalSetup
import Theorems.hex_58.hex_5d.Thm_WeilConjectures_Etale_ProLim_exists_desc_local
set_option autoImplicit false

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y]

theorem _root_.solution (U : (WeilConjectures.Etale.geom c).Etale) (x : U.left) :
    ∃ (Z : ObjectProperty.FullSubcategory (WeilConjectures.Etale.ProLim.descB (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c)))
      (h : (WeilConjectures.TraceFormula.Glue.finishBase_descInclusion c).obj Z ⟶ U), x ∈ Set.range h.left := by
  letI : ∀ i : WeilConjectures.TraceFormula.Glue.finishBase_index k, IsAffine ((WeilConjectures.Etale.ProLim.Ed (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)).obj i) :=
    fun i => WeilConjectures.TraceFormula.Glue.finishBase_affineBase_stage c i
  letI : Etale U.hom := U.prop
  obtain ⟨i, V, hV, g, hg, h, hh, hx⟩ :=
    WeilConjectures.Etale.ProLim.exists_desc_local (D := WeilConjectures.Etale.ProLim.Ed (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c))
      (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_isLimit c) U.hom x
  letI : IsAffine V := hV
  letI : Etale g := hg
  let W : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale :=
    @Scheme.Etale.mk _ _ g hg
  let Z : ObjectProperty.FullSubcategory (WeilConjectures.Etale.ProLim.descB (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c)) :=
    ⟨WeilConjectures.Etale.ProLim.limObj (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) i W,
      ⟨i, W, ⟨(by change CompactSpace V; infer_instance),
        (by change QuasiSeparatedSpace V; infer_instance)⟩, rfl⟩⟩
  let a : (WeilConjectures.TraceFormula.Glue.finishBase_descInclusion c).obj Z ⟶ U :=
    MorphismProperty.Over.homMk h hh trivial
  exact ⟨Z, a, hx⟩

end WeilConjectures.TraceFormula.Glue

end

end
