-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigRank.eig_finrank_label
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:34:09.137124+00:00
-- url     : https://prove2.me/submissions/e7217eb8-abb6-4db2-aa3c-4923b1f2e8ba

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraSide
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Theorems.hex_96.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_labelEmb_rt
import Theorems.hex_b9.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_structure_of_model_point
import Theorems.hex_00.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_lieModel_transport
import Theorems.hex_29.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_finrank_eigSp_of_lieMult
import Theorems.hex_03.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_finrank_eigSp_baseChange
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_7e.hex_65.Thm_GlobalTheory_T_lie_model_base_change_map
import Theorems.hex_04.hex_41.Thm_GlobalTheory_T_lie_model_finite_projective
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigRank
namespace GlobalTheory.CompanionTheory.Ar.EigRank
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (X : Scheme.{0}) (Ω : Type) [Field Ω] [CharZero Ω] (ξ : Sp Ω ⟶ X) (f : X ⟶ Y.X) (y₀ : Sp Ω ⟶ Xo.XF c) (t : SAB H X) (m : SABMap t Y.t f) (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel t.G ξ Li) (ρ : 𝓞 E →+* Module.End Ω Li) (cst : c.F →+* Ω), ξ ≫ f = y₀ ≫ Y.j → ξ ≫ f ≫ Y.s = spMap (cst.comp (algebraMap (𝓞 c.F) c.F)) → M.IsActOf t.act.act ρ → FiniteDimensional Ω Li ∧ ∀ s, Module.finrank Ω (eigSp ρ (cst.comp (labelEmb c s))) = labelRk D s := by
  intro E _ _ _ H D l Xo c Y X Ω _ _ ξ f y₀ t m Li _ _ M ρ cst hξ hs hact
  have : Smooth t.G.hom := t.semi.smooth
  have hfin : Module.Finite Ω Li := (GlobalTheory.T.lie_model_finite_projective X t.G Ω ξ Li M).1
  refine ⟨hfin, fun s => ?_⟩
  have : Smooth Y.oF.t.G.hom := Y.oF.t.semi.smooth
  obtain ⟨M₂, hM₂⟩ := lieModel_transport Y.X X (Xo.XF c) Y.t.G t.G Y.oF.t.G f Y.j m.cm.F Y.m.cm.F m.cart Y.m.cart
    Ω ξ y₀ hξ Li M (𝓞 E) t.act.act Y.oF.t.act.act Y.t.act.act ρ m.act Y.m.act hact
  let ic : Ω →+* AlgebraicClosure Ω := algebraMap Ω (AlgebraicClosure Ω)
  let x : Sp (AlgebraicClosure Ω) ⟶ Xo.XF c := Spec.map (CommRingCat.ofHom ic) ≫ y₀
  obtain ⟨E', _, _, ⟨M₃⟩⟩ := lieModel_exists (Xo.XF c) Y.oF.t.G (AlgebraicClosure Ω) x
  obtain ⟨ρ', hρ', -⟩ := lieModel_exists_unique_act _ Y.oF.t.G (AlgebraicClosure Ω) x E' M₃ (𝓞 E)
    Y.oF.t.act.act Y.oF.t.act.hom Y.oF.t.act.one Y.oF.t.act.mul Y.oF.t.act.add
  obtain ⟨j, hj, hjs, hjb⟩ := GlobalTheory.T.lie_model_base_change_map _ Y.oF.t.G Ω (AlgebraicClosure Ω) y₀ Li E' M₂ M₃
  obtain ⟨hli, hsp⟩ := hjb inferInstance _ (Module.finBasis Ω Li)
  have hc : ∀ a e, ρ' a (j e) = j (ρ a e) := by
    intro a e
    apply M₃.inj
    apply Over.OverMorphism.ext
    rw [hρ' a (j e), Over.comp_left, hj, hj, hM₂ a e, Over.comp_left, Category.assoc]
  have hbc := finrank_eigSp_baseChange Ω (AlgebraicClosure Ω) (𝓞 E) Li E' _ (Module.finBasis Ω Li) j hjs hli hsp ρ ρ' hc
    (cst.comp (labelEmb c s))
  let β : KA l →+* AlgebraicClosure Ω :=
    ic.comp (cst.comp (IntermediateField.inclusion c.le).toRingHom)
  have hy : y₀ ≫ Y.j ≫ Y.s = spMap (cst.comp (algebraMap (𝓞 c.F) c.F)) := by
    rw [← hs, ← Category.assoc y₀, ← hξ, Category.assoc]
  have hs' : x ≫ pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s = spMap β := by
    show (Spec.map (CommRingCat.ofHom ic) ≫ y₀) ≫ _ = _
    rw [Category.assoc, structure_of_model_point E H D l Xo c Y Ω y₀ cst hy]
    simp only [spMap, β, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hdet := (Y.oF.geom (AlgebraicClosure Ω) x β hs').1 (ic.comp (cst.comp (labelEmb c s)))
  have hne : β (baseKA l).ρ ≠ 0 := by
    intro h0
    have h1 := congrArg β (baseKA l).ρ_sq
    rw [map_pow, h0, map_neg, map_natCast] at h1
    have h2 : ((H.d : ℕ) : AlgebraicClosure Ω) = 0 := by
      have := h1.symm
      simpa using this
    exact H.d_prime.ne_zero (Nat.cast_eq_zero.mp h2)
  rw [hbc]
  cases s with
  | inl τ =>
    have e : (ic.comp (cst.comp (labelEmb c (Sum.inl τ)))) H.rt = β (baseKA l).ρ := by
      simp only [RingHom.comp_apply, (labelEmb_rt E H l c τ).1]
      rfl
    exact finrank_eigSp_of_lieMult _ Y.oF.t.G _ x _ Y.oF.t.act _ D.p E' M₃ ρ' hρ' (hdet.1 e)
  | inr τ =>
    have e : (ic.comp (cst.comp (labelEmb c (Sum.inr τ)))) H.rt = -β (baseKA l).ρ := by
      simp only [RingHom.comp_apply, (labelEmb_rt E H l c τ).2, map_neg]
      rfl
    have e' : (ic.comp (cst.comp (labelEmb c (Sum.inr τ)))) H.rt ≠ β (baseKA l).ρ := by
      rw [e]
      intro h
      apply hne
      have h2 : (2 : AlgebraicClosure Ω) * β (baseKA l).ρ = 0 := by
        linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact finrank_eigSp_of_lieMult _ Y.oF.t.G _ x _ Y.oF.t.act _ D.q E' M₃ ρ' hρ' (hdet.2 e')
end GlobalTheory.CompanionTheory.Ar.EigRank
