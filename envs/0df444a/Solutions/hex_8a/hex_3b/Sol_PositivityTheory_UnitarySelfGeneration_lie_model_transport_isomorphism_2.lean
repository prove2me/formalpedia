-- Prove2me | solution 2 for PositivityTheory.UnitarySelfGeneration.lie_model_transport_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:08:52.992022+00:00
-- url     : https://prove2.me/submissions/3fbf5ac8-d7c8-4c53-ae45-5ea53a7d4755

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a8.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MvSecValComp
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism
import Theorems.hex_a8.hex_bb.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_lat_le
import Theorems.hex_19.hex_de.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_htOm_le
import Theorems.hex_41.hex_56.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_model
import Theorems.hex_45.hex_44.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_grp_id
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_f5.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_htOm_le
import Theorems.hex_27.hex_88.Thm_GlobalTheory_T_weil_pairing_pullback_iff
import Theorems.hex_9f.hex_93.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_pow
import Theorems.hex_8e.hex_96.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_push
import Theorems.hex_fa.hex_f1.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_regAt_le
import Theorems.hex_c5.hex_4e.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_stalk
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.Isomove
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X X' : Scheme.{0}) (e : X' ≅ X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (ξ' : Sp Ω ⟶ X') (t : SAB H X) (t' : SAB H X') (m : SABMap t' t e.hom) (V : Type) [AddCommGroup V] [Module Ω V] (M : LieModel t.G ξ V), ξ' ≫ e.hom = ξ → ∃ M' : LieModel t'.G ξ' V, (∀ v, (M'.pt v).left ≫ m.φ = (M.pt v).left) ∧ (∀ n, FullTorsion t.G ξ n → FullTorsion t'.G ξ' n) ∧ (IsCptGen ξ → IsCptGen ξ') ∧ ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1), regAt ξ' q = regAt ξ ⟨e.hom q.1, h⟩ ∧ (M'.lat q : Set V) = M.lat ⟨e.hom q.1, h⟩ ∧ ∀ n, (M'.htOm t'.PP.L n q : Set (Module.Dual Ω V)) = M.htOm t.PP.L n ⟨e.hom q.1, h⟩ := by
  intro E _ _ _ H X X' e Ω _ ξ ξ' t t' m V _ _ M hξ
  have hφ : IsGrpPullback t'.G t.G e.hom m.φ := m.cart
  haveI : IsIso m.φ := hφ.1.isIso_fst_of_isIso
  have φψ : m.φ ≫ inv m.φ = 𝟙 _ := IsIso.hom_inv_id _
  have ψφ : inv m.φ ≫ m.φ = 𝟙 _ := IsIso.inv_hom_id _
  have fg : e.hom ≫ e.inv = 𝟙 X' := e.hom_inv_id
  have gf : e.inv ≫ e.hom = 𝟙 X := e.inv_hom_id
  have hψw : inv m.φ ≫ t'.G.hom = t.G.hom ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, ← hφ.1.w, gf, Category.comp_id,
      ← Category.assoc, ψφ, Category.id_comp]
  have hψ : IsGrpPullback t.G t'.G e.inv (inv m.φ) := by
    refine IsGrpPullback.cancel hφ ?_ hψw
    rw [gf, ψφ]
    exact Isomove.grp_id t.G
  have hξ' : ξ ≫ e.inv = ξ' := by rw [← hξ, Category.assoc, fg, Category.comp_id]
  obtain ⟨M', hM⟩ := Isomove.model hφ hψ fg φψ hξ M
  have hM' : ∀ v, (M'.pt v).left ≫ m.φ = (M.pt v).left := by
    intro v
    rw [← hM v, Category.assoc, ψφ, Category.comp_id]
  have hW1 : ∀ (n : ℕ) (k : Type) [Field k] (z' : Sp k ⟶ X') (z : Sp k ⟶ X), z' ≫ e.hom = z →
      ∀ (a' b' : Over.mk z' ⟶ t'.G) (a b : Over.mk z ⟶ t.G) (c : kˣ), a'.left ≫ m.φ = a.left →
        b'.left ≫ m.φ = b.left → Out.WeilIs t.G t.PP.L (n : ℤ) a b (unitOn c) →
          Out.WeilIs t'.G t'.PP.L (n : ℤ) a' b' (unitOn c) := by
    intro n k _ z' z hz a' b' a b c ha hb hw
    subst hz
    exact (GlobalTheory.T.weil_pairing_pullback_iff E H X X' t t' e.hom m k z' a' b' a b n c ha hb).mpr hw
  have hW2 : ∀ (n : ℕ) (k : Type) [Field k] (z' : Sp k ⟶ X) (z : Sp k ⟶ X'), z' ≫ e.inv = z →
      ∀ (a' b' : Over.mk z' ⟶ t.G) (a b : Over.mk z ⟶ t'.G) (c : kˣ), a'.left ≫ inv m.φ = a.left →
        b'.left ≫ inv m.φ = b.left → Out.WeilIs t'.G t'.PP.L (n : ℤ) a b (unitOn c) →
          Out.WeilIs t.G t.PP.L (n : ℤ) a' b' (unitOn c) := by
    intro n k _ z' z hz a' b' a b c ha hb hw
    have hz2 : z' = z ≫ e.hom := by rw [← hz, Category.assoc, gf, Category.comp_id]
    subst hz2
    have ha' : a.left ≫ m.φ = a'.left := by rw [← ha, Category.assoc, ψφ, Category.comp_id]
    have hb' : b.left ≫ m.φ = b'.left := by rw [← hb, Category.assoc, ψφ, Category.comp_id]
    exact (GlobalTheory.T.weil_pairing_pullback_iff E H X X' t t' e.hom m k z a b a' b' n c ha' hb').mp hw
  refine ⟨M', hM', ?_, ?_, ?_⟩
  · intro n hT k _ i g' hpow
    have hy : (spMap i ≫ ξ') ≫ e.hom = spMap i ≫ ξ := by rw [Category.assoc, hξ]
    obtain ⟨a, ha⟩ := mv_push hφ.1.w hy g'
    obtain ⟨x, hx⟩ := hT k i a (mv_pow hφ hy ha hpow)
    obtain ⟨x', hx'⟩ := mv_push hψw hξ' x
    refine ⟨x', ?_⟩
    calc g'.left = (g'.left ≫ m.φ) ≫ inv m.φ := by rw [Category.assoc, φψ, Category.comp_id]
      _ = (spMap i ≫ x.left) ≫ inv m.φ := by rw [ha, hx]
      _ = spMap i ≫ x'.left := by rw [Category.assoc, hx']
  · intro hc
    have hsp : ∀ p : Cpt ξ', genPt ξ ⤳ e.hom p.1 := by
      intro p
      have h0 : genPt ξ = e.hom (genPt ξ') := by
        show ξ _ = e.hom (ξ' _)
        rw [← hξ]
        exact Scheme.Hom.comp_apply _ _ _
      rw [h0]
      exact p.2.map e.hom.continuous
    refine ⟨?_, ?_⟩
    · have key : ∀ ζ : Sp Ω ⟶ X, ξ' ≫ e.hom = ζ → Function.Bijective (Scheme.stalkClosedPointTo ζ).hom →
          Function.Bijective (Scheme.stalkClosedPointTo ξ').hom := by
        intro ζ hζ hb
        subst hζ
        rw [Scheme.stalkClosedPointTo_comp] at hb
        change Function.Bijective ((Scheme.stalkClosedPointTo ξ').hom ∘ (e.hom.stalkMap _).hom) at hb
        exact (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap _))).mp hb
      exact key ξ hξ hc.bij
    · intro p a b hab
      obtain ⟨σ, -, h2, hbij⟩ := mv_stalk hξ p ⟨e.hom p.1, hsp p⟩ rfl
      obtain ⟨a0, rfl⟩ := (hbij inferInstance).2 a
      obtain ⟨b0, rfl⟩ := (hbij inferInstance).2 b
      have hab' : genMap ξ ⟨e.hom p.1, hsp p⟩ a0 = genMap ξ ⟨e.hom p.1, hsp p⟩ b0 := by
        rw [← h2]
        exact hab
      rw [hc.inj _ hab']
  · intro q h
    have hq2 : e.inv (e.hom q.1) = q.1 := by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
      rfl
    refine ⟨le_antisymm (mv_regAt_le (f := e.inv) hξ' ⟨e.hom q.1, h⟩ q hq2)
      (mv_regAt_le hξ q ⟨e.hom q.1, h⟩ rfl), ?_, ?_⟩
    · ext v
      constructor
      · intro hv
        exact Isomove.lat_le hφ gf hξ' hM' ⟨e.hom q.1, h⟩ q hq2 v hv
      · intro hv
        exact Isomove.lat_le hψ fg hξ hM q ⟨e.hom q.1, h⟩ rfl v hv
    · intro n
      ext w
      constructor
      · intro hw
        exact Isomove.htOm_le hφ hψ fg gf φψ ψφ hξ hM (hW1 n) q ⟨e.hom q.1, h⟩ rfl w hw
      · intro hw
        exact Isomove.htOm_le hψ hφ gf fg ψφ φψ hξ' hM' (hW2 n) ⟨e.hom q.1, h⟩ q hq2 w hw
end PositivityTheory.UnitarySelfGeneration
