-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTChart.isHTAt_of_isHT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:31:28.412185+00:00
-- url     : https://prove2.me/submissions/cb675ded-454f-44e9-8240-b43022fa8fe9

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_b9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersion
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_89.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilOpenChart
import Theorems.hex_68.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_lift_open
import Theorems.hex_f6.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_stalk_loc
import Theorems.hex_11.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_core_tan
import Theorems.hex_13.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_BT_isClosedImmersion_torsion_lift
import Theorems.hex_5a.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_hk_stalk
import Theorems.hex_91.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_pow_descend
import Theorems.hex_33.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_spec_comp
import Theorems.hex_36.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_tors_pt
import Theorems.hex_2d.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_comp
import Theorems.hex_f3.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_congr
import Theorems.hex_ab.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_res
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_spec
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_d3.hex_6e.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_comp
import Theorems.hex_9f.hex_81.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_congr
import Theorems.hex_e5.hex_40.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_spec
import Theorems.hex_aa.hex_a0.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_comp
import Theorems.hex_d3.hex_8b.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_congr
import Theorems.hex_b2.hex_65.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_res
import Theorems.hex_56.hex_11.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_spec
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTChart
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HTTie
namespace GlobalTheory.CompanionTheory.Ar.HTChart
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsLocallyNoetherian X] (Ω : Type) [Field Ω] [CharZero Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X), IsCptGen ξ → Flat.NormalCpt ξ → ∀ (G : Over X) [GrpObj G], IsSemiAbelian G → ∀ (L : LB G.left) (n : ℕ), 1 ≤ n → FullTorsion G ξ n → ∀ e, GenWeil G L ξ n e → ∀ (E : Type) [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E) (R : Type) [CommRing R] [IsDomain R] (x : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion x] (κ : FractionRing R ≃+* Ω), spMap (κ.toRingHom.comp (algebraMap R _)) ≫ x = ξ → ∀ (T : Type) [CommGroup T] [Finite T] (Γ : BT.QFGroup R T) (i : Γ.G.left ⟶ G.left), Γ.IsTorsionAlong G x n i → ∀ (L₀ : Type) [AddCommGroup L₀] [Module R L₀] (M₀ : LieModel G x L₀) (j : L₀ → E), (∀ v, (M.pt (j v)).left = spMap (dualMap (κ.toRingHom.comp (algebraMap R _))) ≫ (M₀.pt v).left) → ∀ (y : Over.mk ξ ⟶ G) (χ : T →* Rˣ) (w₀ : Module.Dual R L₀) (w : Module.Dual Ω E), y ^ n = 1 → (∀ (t : T) (g : Over.mk ξ ⟶ G), spMap κ.toRingHom ≫ (Γ.pt t).left ≫ i = g.left → κ (algebraMap R _ (χ t : R)) = e y g) → Γ.IsHT i M₀ n χ w₀ → (∀ v, w (j v) = κ (algebraMap R _ (w₀ v))) → ∀ q : Cpt ξ, q.1 ∈ Set.range x → M.IsHTAt L n y q w := by
  intro X _ Ω _ _ ξ hξ _ G _ hG L n _ hfull e hw E _ _ M R _ _ x _ κ hx T _ _ Γ i htor L₀ _ _ M₀ j hj y χ w₀ w hy hχ
    hHT hwj q hq
  haveI := hG.comm
  haveI := hG.smooth
  haveI := hG.separated
  obtain ⟨p, hp⟩ := hq
  obtain ⟨_, S, hS, hzs⟩ := stalk_loc x p q.1 hp
  have hg : (genMap ξ q).comp (algebraMap R (X.presheaf.stalk q.1)) =
      κ.toRingHom.comp (algebraMap R (FractionRing R)) := by
    have h1 : Spec.map (CommRingCat.ofHom ((genMap ξ q).comp (algebraMap R (X.presheaf.stalk q.1)))) ≫ x =
        Spec.map (CommRingCat.ofHom (κ.toRingHom.comp (algebraMap R (FractionRing R)))) ≫ x := by
      rw [spec_comp, Category.assoc, hzs, hk_stalk ξ q]
      exact hx.symm
    have h2 := Spec.map_injective ((cancel_mono x).1 h1)
    exact congrArg CommRingCat.Hom.hom h2
  obtain ⟨s, hs, hv⟩ := hHT
  have hc := BT.isClosedImmersion_torsion_lift G R T Γ x n i htor
  have hrange : (η[G]).left q.1 ∈ Set.range (pullback.fst G.hom x) := by
    have hover : G.hom ((η[G]).left q.1) = q.1 := by
      have e : ((η[G]).left ≫ G.hom) q.1 = q.1 := by
        rw [Over.w]
        rfl
      exact e
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback ((η[G]).left q.1) p (hover.trans hp.symm)
    exact ⟨z, hz1⟩
  obtain ⟨W, f, hW, hf⟩ : ∃ (W : G.left.Opens) (f : Γ(G.left, W)), (η[G]).left q.1 ∈ W ∧
      (i.app W).hom f = Γ.G.left.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ W ≤ ⊤)).op s := by
    have key : ∀ i', pullback.lift i Γ.G.hom htor.isOver ≫ pullback.fst G.hom x = i' →
        ∃ (W : G.left.Opens) (f : Γ(G.left, W)), (η[G]).left q.1 ∈ W ∧
        (i'.app W).hom f = Γ.G.left.presheaf.map (homOfLE (le_top : i' ⁻¹ᵁ W ≤ ⊤)).op s := by
      rintro _ rfl
      exact lift_open _ _ _ hrange s
    exact key i (pullback.lift_fst _ _ _)
  have hval : ∀ {B : Type} [CommRing B] (y : Spec (CommRingCat.of B) ⟶ Γ.G.left) (h : ⊤ ≤ (y ≫ i) ⁻¹ᵁ W),
      valAt (y ≫ i) W h f = valAt y ⊤ le_top s := by
    intro B _ y h
    rw [valAt_comp, hf]
    exact valAt_res y (i ⁻¹ᵁ W) ⊤ le_top h le_top s
  have hcore := fun (e' : E) (v : epsAt (X.fromSpecStalk q.1) ⟶ G) (hv' : IsTanAt G _ v)
      (he : (M.pt e').left = Spec.map (CommRingCat.ofHom (dualMap (genMap ξ q))) ≫ v.left) =>
    core_tan M S Γ i x hzs (genMap ξ q) _ hg M₀ j hj n w₀ w hwj s
      (fun b => by
        obtain ⟨v', -, a, c⟩ := hv b
        exact ⟨v', a, c⟩) W f hval e' v hv' he
  refine ⟨?_, W, f, hW, ?_, ?_⟩
  · show ∀ e' ∈ M.lat q, w e' ∈ regAt ξ q
    intro e' he'
    induction he' using Submodule.span_induction with
    | mem e' he' =>
      obtain ⟨v, htan, hpte⟩ := he'
      obtain ⟨c, hc', -⟩ := hcore e' v htan hpte
      rw [hc']
      exact ⟨c, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul c a _ ha =>
      have : w (c • a) = (c : Ω) * w a := by
        rw [Subring.smul_def, map_smul, smul_eq_mul]
      rw [this]
      exact mul_mem c.2 ha
  · intro K _ _ a xk g' c h hxk hg' hweil
    have hk : Spec.map (CommRingCat.ofHom (κ.toRingHom.comp (algebraMap R (FractionRing R)))) ≫ x = ξ := hx
    obtain ⟨g₀, hg₀⟩ := hfull K a g' hg'
    have hg0 : g₀ ^ n = 1 := pow_descend a hg₀ hg'
    obtain ⟨t, ht⟩ := tors_pt κ.toRingHom htor hk g₀ hg0
    have hc₁ := (hw.weil y g₀ hy hg0 K a xk g' c hxk hg₀).1 hweil
    have hsub : ∀ z : Spec (CommRingCat.of Ω), z = (spMap a) (IsLocalRing.closedPoint K) :=
      fun z => Subsingleton.elim (α := PrimeSpectrum Ω) _ _
    have h0 : ⊤ ≤ g₀.left ⁻¹ᵁ W := by
      intro z _
      have : g₀.left z = g'.left (IsLocalRing.closedPoint K) := by
        rw [hg₀, hsub z]; rfl
      show g₀.left z ∈ W
      rw [this]
      exact h (by trivial)
    have h1 : ⊤ ≤ ((Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ (Γ.pt t).left) ≫ i) ⁻¹ᵁ W := by
      have : (Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ (Γ.pt t).left) ≫ i = g₀.left := by
        rw [ht]; simp only [ptG, Category.assoc]
      rw [this]; exact h0
    have e1 : g'.left = spMap a ≫ (Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ (Γ.pt t).left) ≫ i := by
      rw [hg₀, ht]; simp only [ptG, Category.assoc]
    have e2 : secVal (B := K) g'.left W h f =
        valAt (spMap a ≫ (Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ (Γ.pt t).left) ≫ i) W
          (by rw [← e1]; exact h) f :=
      valAt_congr e1 W _ _ f
    have e7 := valAt_spec κ.toRingHom (Y := Γ.G.left) (Γ.pt t).left ⊤ le_top le_top s
    have e8 : valAt (Γ.pt t).left ⊤ le_top s = algebraMap R (FractionRing R) (χ t : R) := hs t
    rw [e2, valAt_spec a _ W h1, hval]
    refine (congrArg a e7).trans ?_
    rw [e8, hc₁, ← hχ t g₀ ht.symm]
    rfl
  · intro e' v hv' h
    obtain ⟨c, hc', hr⟩ := hcore e' v hv'.1 hv'.2
    obtain ⟨r, hr⟩ := hr h
    refine ⟨genMap ξ q r, ⟨r, rfl⟩, ?_⟩
    rw [hc', hr, map_add, map_mul, map_natCast]
    rfl
end GlobalTheory.CompanionTheory.Ar.HTChart
