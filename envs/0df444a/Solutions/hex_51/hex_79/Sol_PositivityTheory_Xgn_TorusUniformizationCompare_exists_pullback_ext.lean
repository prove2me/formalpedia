-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompare.exists_pullback_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:31:06.372203+00:00
-- url     : https://prove2.me/submissions/cbd2cf82-5a31-4c9a-b727-35307df3f8fb

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_29.hex_75.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompare
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_50.hex_18.Thm_GlobalTheory_SS_isPullback_overPullback_map_left
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_cc.hex_af.Thm_GlobalTheory_splitTorus_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.TorusUnif.toXQ_fst
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompare
namespace PositivityTheory.Xgn.TorusUniformizationCompare
theorem _root_.solution {k Ω : Type} [Field k] [Field Ω] (f : Sp Ω ⟶ Sp k)
    (G : Over (Sp k)) [GrpObj G] (T : TorusExtension G) :
    ∃ T' : TorusExtension ((Over.pullback f).obj G), ∀ (W : Over (Sp Ω)) (p : W ⟶ (Over.pullback f).obj G)
      (p₀ : Over.mk (W.hom ≫ f) ⟶ G), p₀.left = p.left ≫ pullback.fst G.hom f →
      ((letI := T'.grpB; p ≫ T'.q = 1) ↔ (letI := T.grpB; p₀ ≫ T.q = 1)) := by
  letI := T.grpB
  letI := T.addCommGroup
  haveI := T.q_hom
  haveI := T.i_hom
  obtain ⟨e, he, -⟩ := GlobalTheory.splitTorus_baseChange (Sp k) (Sp Ω) f T.X
  have hq := GlobalTheory.SS.isPullback_overPullback_map_left f T.q
  refine ⟨{ X := T.X
            addCommGroup := T.addCommGroup
            free := T.free
            finite := T.finite
            B := (Over.pullback f).obj T.B
            grpB := inferInstance
            isAbelian := GlobalTheory.isAbelianScheme_pullback_obj f T.B T.isAbelian
            q := (Over.pullback f).map T.q
            q_hom := inferInstance
            q_flat := MorphismProperty.of_isPullback (P := @Flat) hq T.q_flat
            q_surjective := MorphismProperty.of_isPullback (P := @Surjective) hq T.q_surjective
            q_quasiCompact := MorphismProperty.of_isPullback (P := @QuasiCompact) hq T.q_quasiCompact
            i := e.hom ≫ (Over.pullback f).map T.i
            i_hom := inferInstance
            isKernel := ?_ }, ?_⟩
  · have hk := T.isKernel.map (Over.pullback f)
    refine IsPullback.of_iso hk e.symm (Iso.refl _) (Functor.Monoidal.εIso (Over.pullback f)).symm (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp
    · exact toUnit_unique _ _
    · simp
    · simp
  · intro W p p₀ hp
    have hB := isGrpPullback_pullback T.B f
    have e1 : LiePull.pts hB (T := W) rfl (p ≫ (Over.pullback f).map T.q) = p₀ ≫ T.q := by
      apply Over.OverMorphism.ext
      change (p.left ≫ ((Over.pullback f).map T.q).left) ≫ pullback.fst T.B.hom f = p₀.left ≫ T.q.left
      rw [hp, Category.assoc, Category.assoc, hq.w]
    change p ≫ (Over.pullback f).map T.q = 1 ↔ p₀ ≫ T.q = 1
    rw [← e1]
    exact (MulEquiv.map_eq_one_iff _).symm
end PositivityTheory.Xgn.TorusUniformizationCompare
