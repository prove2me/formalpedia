-- Prove2me | solution 1 for PositivityTheory.Xgn.IntegralModelFacts.lieMult_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:58:12.856228+00:00
-- url     : https://prove2.me/submissions/94b986e0-e6aa-403f-958d-f038012f5be0

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_65.hex_0a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IntegralModelFacts
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_rt0_conj_neg_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_2c.hex_db.Thm_GlobalTheory_DetExtend_lieMult_extend
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.IntegralModelFacts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace PositivityTheory.Xgn.IntegralModelFacts
theorem _root_.solution (Y : Model Xo c β) (τ : E →+* ℂ) (hτ : τ (H.rt : E) = H.rt0) {Ω : Type} [Field Ω]
    (i : c.F →+* Ω) (y : Sp Ω ⟶ Xo.XF c) (hy : y ≫ pullback.snd _ _ = spMap i) :
    LieMult Y.t.act (y ≫ Y.j) (i.comp (tauIn c τ)) D.p ∧
      LieMult Y.t.act (y ≫ Y.j) (i.comp (tauIn c (ComplexEmbedding.conjugate τ))) D.q := by
  haveI := Y.oF.t.semi.smooth
  let K := AlgebraicClosure Ω
  let e : Ω →+* K := algebraMap Ω K
  have hx : (spMap e ≫ y) ≫ (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s) =
      spMap (e.comp (i.comp (IntermediateField.inclusion c.le).toRingHom)) := by
    rw [pullback.condition, ← Category.assoc, Category.assoc _ y, hy]
    simp only [spMap, ← Spec.map_comp]
    rfl
  have hdet := (Y.oF.geom K (spMap e ≫ y) _ hx).1
  have key : ∀ (σ : 𝓞 E →+* Ω) (n : ℕ), LieMult Y.oF.t.act (spMap e ≫ y) (e.comp σ) n →
      LieMult Y.t.act (y ≫ Y.j) σ n := by
    intro σ n h
    rw [GlobalTheory.DetExtend.lieMult_extend] at h
    exact (GlobalTheory.LiePull.lieMult_pull (𝓞 E) _ _ Y.t.G Y.oF.t.G Y.j Y.m.cm.F Y.t.act Y.oF.t.act
      Y.m.cart Y.m.act Ω y σ n).1 h
  have hρ : ∀ σ : E →+* ℂ, (e.comp (i.comp (tauIn c σ))) H.rt =
      (e.comp (i.comp (IntermediateField.inclusion c.le).toRingHom)) (baseKA l).ρ ↔ σ (H.rt : E) = H.rt0 := by
    intro σ
    simp only [RingHom.comp_apply]
    rw [e.injective.eq_iff, i.injective.eq_iff, Subtype.ext_iff]
    rfl
  refine ⟨key _ _ ((hdet (e.comp (i.comp (tauIn c τ)))).1 ((hρ τ).2 hτ)),
    key _ _ ((hdet (e.comp (i.comp (tauIn c (ComplexEmbedding.conjugate τ))))).2 ?_)⟩
  intro h
  have h1 := (hρ _).1 h
  rw [ComplexEmbedding.conjugate_coe_eq, hτ,
    GlobalTheory.CompanionTheory.Ar.EigRank.rt0_conj_neg_ne_zero H.d_prime.pos H.sqrt_neg_disc_sq] at h1
  have h2 : (2 : ℂ) * H.rt0 = 0 := by linear_combination -h1
  have h0 : H.rt0 = 0 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h3 := H.sqrt_neg_disc_sq
  rw [h0] at h3
  have h4 : (H.d : ℂ) = 0 := by linear_combination h3
  exact H.d_prime.ne_zero (by exact_mod_cast h4)
end PositivityTheory.Xgn.IntegralModelFacts
