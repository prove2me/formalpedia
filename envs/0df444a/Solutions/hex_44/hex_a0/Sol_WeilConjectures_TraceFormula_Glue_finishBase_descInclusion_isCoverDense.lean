-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_descInclusion_isCoverDense
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:12:48.764495+00:00
-- url     : https://prove2.me/submissions/ec5afa6b-5385-48a0-b3ca-07be502c3e66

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
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan
import Definitions.hex_b0.hex_87.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseDescBasisDensity
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Theorems.hex_83.hex_d5.Thm_WeilConjectures_TraceFormula_Glue_finishBase_desc_point_lift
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

theorem _root_.solution :
    (WeilConjectures.TraceFormula.Glue.finishBase_descInclusion c).IsCoverDense (Scheme.smallEtaleTopology (WeilConjectures.Etale.geom c)) := by
  constructor
  intro U
  choose Z a ha using WeilConjectures.TraceFormula.Glue.finishBase_desc_point_lift c U
  have hc : Sieve.ofArrows (fun x : U.left ↦ (WeilConjectures.TraceFormula.Glue.finishBase_descInclusion c).obj (Z x)) a ∈
      Scheme.smallEtaleTopology (WeilConjectures.Etale.geom c) U :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff a).2
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, ha x⟩)
  refine (Scheme.smallEtaleTopology (WeilConjectures.Etale.geom c)).superset_covering ?_ hc
  intro W h hh
  obtain ⟨x, t, rfl⟩ := (Sieve.mem_ofArrows_iff (fun x : U.left ↦ (WeilConjectures.TraceFormula.Glue.finishBase_descInclusion c).obj (Z x)) a h).1 hh
  exact ⟨⟨Z x, t, a x, rfl⟩⟩

end WeilConjectures.TraceFormula.Glue

end

end
