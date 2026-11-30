-- Prove2me | solution 1 for PositivityTheory.Xgn.framed_point_specialization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:55.274727+00:00
-- url     : https://prove2.me/submissions/57f528d8-419b-4a43-83fd-b7909ea4bcd4

import Mathlib
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_36.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtension
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasis
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Theorems.hex_4f.hex_4e.Thm_PositivityTheory_Xgn_FramedPointSpecialization_exists_embedding
import Theorems.hex_bf.hex_65.Thm_PositivityTheory_Xgn_FramedPointSpecialization_exists_countable_field
import Theorems.hex_31.hex_66.Thm_PositivityTheory_Xgn_FramedPointSpecialization_frame_up_down
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory.Xgn.FramedPointSpecialization
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (F : Type) [Field F] (β : c.F →+* F) (y : Sp F ⟶ Xo.XF c) (v : Vecs y D.p) (w : Vecs y D.q), IsFramed U τ β y v w → ∃ (k : Type) (_ : Field k) (β₀ : c.F →+* k) (y₀ : Sp k ⟶ Xo.XF c) (v₀ : Vecs y₀ D.p) (w₀ : Vecs y₀ D.q) (f : k →+* F) (j : k →+* ℂ), IsFramed U τ β₀ y₀ v₀ w₀ ∧ f.comp β₀ = β ∧ j.comp β₀ = algebraMap c.F ℂ ∧ y = spMap f ≫ y₀ ∧ ∀ (F' : Type) [Field F'] (f' : k →+* F'), ∃ (v' : Vecs (spMap f' ≫ y₀) D.p) (w' : Vecs (spMap f' ≫ y₀) D.q), IsFramed U τ (f'.comp β₀) (spMap f' ≫ y₀) v' w' ∧ (∀ a, (v' a).left = spMap (dualMap f') ≫ (v₀ a).left) ∧ ∀ b, (w' b).left = spMap (dualMap f') ≫ (w₀ b).left := by
  intro E _ _ _ H D l Xo c U τ F _ β y v w h
  obtain ⟨hβ, hU, hv, hw⟩ := h
  haveI := c.fin
  haveI : Countable c.F := Countable.of_equiv _ (Module.finBasis ℚ c.F).equivFun.toEquiv.symm
  haveI := Xo.smooth
  haveI : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  haveI := Xo.univ.t.semi.smooth
  obtain ⟨k, _, _, f, y₀, rfl⟩ :=
    exists_countable_field (pullback.snd Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom)) y
  obtain ⟨b₀, hb₀⟩ := Spec.map_surjective (y₀ ≫ pullback.snd _ _)
  have hb : y₀ ≫ pullback.snd _ _ = spMap b₀.hom := hb₀.symm
  have hf : f.comp b₀.hom = β := by
    rw [Category.assoc, hb, ← Spec.map_comp] at hβ
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hβ)
  obtain ⟨j, hj⟩ := exists_embedding c.F k b₀.hom (algebraMap c.F ℂ)
  have hU₀ : Set.range y₀ ⊆ U := by
    rintro _ ⟨p, rfl⟩
    refine hU ⟨IsLocalRing.closedPoint F, ?_⟩
    exact (Scheme.Hom.comp_apply (spMap f) y₀ _).trans (congrArg y₀ (Subsingleton.elim _ _))
  subst hf
  obtain ⟨v₀, hv₀⟩ := (frame_up_down f (under y₀) (under (spMap f ≫ y₀)) (Category.assoc _ _ _) Xo.univ.t.act
    (b₀.hom.comp (tauIn c τ)) D.p).2 v hv
  obtain ⟨w₀, hw₀⟩ := (frame_up_down f (under y₀) (under (spMap f ≫ y₀)) (Category.assoc _ _ _) Xo.univ.t.act
    (b₀.hom.comp (tauIn c (ComplexEmbedding.conjugate τ))) D.q).2 w hw
  refine ⟨k, inferInstance, b₀.hom, y₀, v₀, w₀, f, j, ⟨hb, hU₀, hv₀, hw₀⟩, rfl, hj, rfl, fun F' _ f' => ?_⟩
  obtain ⟨v', hv', ev⟩ := (frame_up_down f' (under y₀) (under (spMap f' ≫ y₀)) (Category.assoc _ _ _) Xo.univ.t.act
    (b₀.hom.comp (tauIn c τ)) D.p).1 v₀ hv₀
  obtain ⟨w', hw', ew⟩ := (frame_up_down f' (under y₀) (under (spMap f' ≫ y₀)) (Category.assoc _ _ _) Xo.univ.t.act
    (b₀.hom.comp (tauIn c (ComplexEmbedding.conjugate τ))) D.q).1 w₀ hw₀
  refine ⟨v', w', ⟨?_, ?_, hv', hw'⟩, ev, ew⟩
  · rw [Category.assoc, hb, ← Spec.map_comp]
    rfl
  · rintro _ ⟨p, rfl⟩
    exact hU₀ ⟨spMap f' p, (Scheme.Hom.comp_apply (spMap f') y₀ p).symm⟩
end PositivityTheory.Xgn
