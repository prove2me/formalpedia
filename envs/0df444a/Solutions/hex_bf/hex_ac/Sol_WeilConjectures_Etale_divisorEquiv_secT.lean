-- Prove2me | solution 1 for WeilConjectures.Etale.divisorEquiv_secT
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.507467+00:00
-- url     : https://prove2.me/submissions/8e772a76-bf52-4173-961a-17c40f02a1a6

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_CurveDivisors
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_ec.hex_a5.Def_WeilConjectures_Etale_DivisorKPoints
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
import Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_0d.hex_4b.Def_WeilConjectures_Etale_PointSheaf
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))

variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']

lemma _root_.WeilConjectures.Etale.secT_val (x : ToType ((WeilConjectures.Etale.Dq c).obj.obj (op (WeilConjectures.Etale.termObj Y))))
    (l : (WeilConjectures.Etale.etalePt (WeilConjectures.Etale.kPts c')).obj (WeilConjectures.Etale.termObj Y')) :
    WeilConjectures.Etale.Cech.val (WeilConjectures.Etale.secT θ c c' ρ hθc x) l =
      WeilConjectures.Etale.Cech.val x (WeilConjectures.Etale.ptMap θ c c' ρ hθc (WeilConjectures.Etale.termObj Y) ((WeilConjectures.Etale.etalePt (WeilConjectures.Etale.kPts c')).map (WeilConjectures.Etale.termU θ) l)) :=
  rfl

variable [IsAlgClosed K] [IsAlgClosed K'] [IsProper c] [IsProper c'] [CompactSpace Y]
  [CompactSpace Y']

theorem _root_.solution (x : ToType ((WeilConjectures.Etale.Dq c).obj.obj (op (WeilConjectures.Etale.termObj Y)))) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    WeilConjectures.Etale.divisorEquiv c' (WeilConjectures.Etale.secT θ c c' ρ hθc x) =
      WeilConjectures.Curve.divTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc) (WeilConjectures.Etale.divisorEquiv c x) := by
  letI := WeilConjectures.Etale.ffAlg c
  letI := WeilConjectures.Etale.ffAlg c'
  ext w
  rw [WeilConjectures.Curve.divTransport_apply]
  simp only [WeilConjectures.Etale.divisorEquiv, AddEquiv.trans_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, WeilConjectures.Etale.globalDivEquiv_apply]
  rw [WeilConjectures.Etale.secT_val]
  congr 1
  set l' := (WeilConjectures.Etale.placeEquiv c').symm w
  set p := WeilConjectures.Etale.ptMap θ c c' ρ hθc (WeilConjectures.Etale.termObj Y) ((WeilConjectures.Etale.etalePt (WeilConjectures.Etale.kPts c')).map (WeilConjectures.Etale.termU θ) l')
  apply (WeilConjectures.Etale.placeEquiv c).injective
  rw [Equiv.apply_symm_apply, Equiv.eq_symm_apply]
  have hw : WeilConjectures.Etale.placeOf c' l' = w := (WeilConjectures.Etale.placeEquiv c').apply_symm_apply w
  have hz : p.1 (default : Spec (CommRingCat.of K)) = θ (l'.1 (default : Spec (CommRingCat.of K'))) := by
    rw [WeilConjectures.Etale.ptMap_termU]
    change θ (l'.1 (WeilConjectures.Etale.eK ρ (default : Spec (CommRingCat.of K)))) = θ (l'.1 default)
    congr 2
    exact Subsingleton.elim _ _
  rw [← hw]
  exact WeilConjectures.Etale.transport_place_of_stalk θ c c' ρ hθc _ _ hz _ (WeilConjectures.Etale.placeOf_spec c p) _ (WeilConjectures.Etale.placeOf_spec c' l')

end WeilConjectures.Etale

end

end
