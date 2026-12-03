-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTTieK.core_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:36:31.594157+00:00
-- url     : https://prove2.me/submissions/1a894987-0b95-4516-9254-06f47b1ece82

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HtExists
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_12.hex_f4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NatCastSmulMemHtLatK
import Theorems.hex_16.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_comp
import Theorems.hex_db.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_spec
import Theorems.hex_bf.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_res
import Theorems.hex_05.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_tors_ex
import Theorems.hex_58.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_tors_inj
import Theorems.hex_ba.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_weil_pow
import Theorems.hex_cd.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_exists_chi
import Theorems.hex_b8.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_congr
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_one_left
import Theorems.hex_5a.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_tan_mem
import Theorems.hex_5b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_sub
import Theorems.hex_ea.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HTTieK_comp_pow__4358b91a1fa9
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_mod
import Theorems.hex_28.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_mod_of_snd
import Theorems.hex_43.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_kL_comp
import Theorems.hex_40.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_exists_data
import Theorems.hex_53.hex_4f.Thm_CoverDenseAlt_one_left
import Theorems.hex_7a.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_ChartDer_one_left
import Theorems.hex_ef.hex_4c.Thm_GlobalTheory_T_existsUnique_tangent_dual_number
import Theorems.hex_d9.hex_ca.Thm_GlobalTheory_T_section_eq_zero_of_values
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
import Theorems.hex_27.hex_b4.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_sub
import Theorems.hex_94.hex_56.Thm_PositivityTheory_UnitarySelfGeneration_ht_char_section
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTTieK
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
variable [IsCommMonObj G] {R : Type} [CommRing R] [IsLocalRing R] {x : Spec (CommRingCat.of R) ⟶ X} {g : R →+* Ω}
  (hg : Function.Injective g) (hkx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) (M : LieModel G ξ E)
  {L : LB G.left} {N : ℕ} {e : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ} (hw : GenWeil G L ξ N e) {q : X}
include hg hkx hw
namespace GlobalTheory.CompanionTheory.Ar.HTTieK
theorem _root_.solution [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (hN : N ≠ 0)
    (hfrac : ∀ a : Ω, ∃ b c : R, g c ≠ 0 ∧ a * g c = g b)
    {T : Type} [CommGroup T] (Γ' : QFGroup R T) (i : Γ'.G.left ⟶ G.left) (htor : Γ'.IsTorsionAlong G x N i)
    {y : Over.mk ξ ⟶ G} (hy : y ^ N = 1) {w : Module.Dual Ω E} (hq : x (IsLocalRing.closedPoint R) = q)
    {W : G.left.Opens} {f : Γ(G.left, W)} (hW : (η[G]).left q ∈ W)
    (ha : ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (xk g' : Over.mk (spMap i ≫ ξ) ⟶ G) (c : kˣ)
        (h : ⊤ ≤ g'.left ⁻¹ᵁ W), xk.left = spMap i ≫ y.left → g' ^ N = 1 →
          Out.WeilIs G L N xk g' (unitOn c) → secVal (B := k) g'.left W h f = c)
    (hb : ∀ e' (v : epsAt x ⟶ G), IsTanAt G x v → (M.pt e').left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫ v.left →
        ∀ h : ⊤ ≤ v.left ⁻¹ᵁ W, ∃ r, w e' = g (BT.valAt v.left W h f).snd + N * g r)
    (hom : ∀ e' (v : epsAt x ⟶ G), IsTanAt G x v → (M.pt e').left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫ v.left →
      ∃ r, g r = w e') :
    M.IsHTFormOver N x g w := by
  have hkg : ∀ r, kL hg (algebraMap R (FractionRing R) r) = g r := fun r => RingHom.congr_fun (kL_comp hg) r
  have hk : Spec.map (CommRingCat.ofHom ((kL hg).comp (algebraMap R (FractionRing R)))) ≫ x = ξ := by
    rw [kL_comp hg]; exact hkx
  have hfrac' : ∀ a : Ω, ∃ b c : R, kL hg (algebraMap R _ c) ≠ 0 ∧
      a * kL hg (algebraMap R _ c) = kL hg (algebraMap R _ b) := fun a => by
    obtain ⟨b, c, h1, h2⟩ := hfrac a
    exact ⟨b, c, by rwa [hkg], by rw [hkg, hkg, h2]⟩
  have hfin : Finite T := by
    have := hw.finite
    choose g₁ hgN hgl using tors_ex (Γ' := Γ') (N := N) (i := i) (kL hg) htor hk
    exact Finite.of_injective (fun t => (⟨g₁ t, hgN t⟩ : {x : Over.mk ξ ⟶ G // x ^ N = 1}))
      (fun s t h => tors_inj (kL hg) htor ((hgl s).symm.trans
        ((congrArg (fun z : {x : Over.mk ξ ⟶ G // x ^ N = 1} => z.1.left) h).trans (hgl t))))
  obtain ⟨χ, hχ⟩ := exists_chi (kL hg) hw hN htor hk hfrac' hy
  obtain ⟨s, hs⟩ := PositivityTheory.UnitarySelfGeneration.ht_char_section R T Γ' χ

  have hval0 : ∀ g₁ : Over.mk ξ ⟶ G, g₁ ^ N = 1 → ∀ h : ⊤ ≤ g₁.left ⁻¹ᵁ W, BT.valAt g₁.left W h f = (e y g₁ : Ω) := by
    intro g₁ hg₁ h
    let a := algebraMap Ω (AlgebraicClosure Ω)
    let ψ : Over.mk (spMap a ≫ ξ) ⟶ Over.mk ξ := Over.homMk (spMap a) rfl
    have hg' : (ψ ≫ g₁) ^ N = 1 := by rw [← comp_pow', hg₁, MonObj.comp_one]
    have hwe := (hw.weil y g₁ hy hg₁ (AlgebraicClosure Ω) a (ψ ≫ y) (ψ ≫ g₁) (Units.map a.toMonoidHom (e y g₁))
      rfl rfl).2 rfl
    have h' : ⊤ ≤ (spMap a ≫ g₁.left) ⁻¹ᵁ W := fun z _ => h (by trivial)
    have h2 := ha (AlgebraicClosure Ω) a (ψ ≫ y) (ψ ≫ g₁) (Units.map a.toMonoidHom (e y g₁)) h' rfl hg' hwe
    apply a.injective
    exact (valAt_spec a g₁.left W h h' f).symm.trans h2
  have agree : (i.app W).hom f = Γ'.G.left.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ W ≤ ⊤)).op s := by
    rw [← sub_eq_zero]
    refine GlobalTheory.T.section_eq_zero_of_values R T Γ' (i ⁻¹ᵁ W) _ (fun t h => ?_)
    obtain ⟨g₁, hgN, hgl⟩ := tors_ex (kL hg) htor hk t
    have h0 : ⊤ ≤ g₁.left ⁻¹ᵁ W := by
      rw [hgl]
      exact fun z _ => h (by trivial)
    have h1 := hval0 g₁ hgN h0
    have e1 : BT.valAt (Γ'.pt t).left (i ⁻¹ᵁ W) h ((i.app W).hom f) = algebraMap R _ (χ t : R) := by
      apply (kL hg).injective
      rw [← hχ t g₁ hgl, ← h1, ← valAt_comp (Γ'.pt t).left i W h f]
      have h3 : ⊤ ≤ (Spec.map (CommRingCat.ofHom (kL hg)) ≫ (Γ'.pt t).left ≫ i) ⁻¹ᵁ W := by
        have : Spec.map (CommRingCat.ofHom (kL hg)) ≫ (Γ'.pt t).left ≫ i = g₁.left := hgl.symm
        rw [this]; exact h0
      exact (valAt_spec (kL hg) ((Γ'.pt t).left ≫ i) W h h3 f).symm.trans (valAt_congr hgl.symm W h3 h0 f)
    have e2 : BT.valAt (Γ'.pt t).left (i ⁻¹ᵁ W) h (Γ'.G.left.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ W ≤ ⊤)).op s) =
        algebraMap R _ (χ t : R) :=
      (valAt_res _ _ _ _ h le_top s).trans (hs t)
    rw [valAt_sub, e1, e2, sub_self]
  have fst1 : ∀ (v : epsAt x ⟶ G), IsTanAt G x v → ∀ h : ⊤ ≤ v.left ⁻¹ᵁ W, (BT.valAt v.left W h f).fst = 1 := by
    intro v hv h
    have h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫ v.left) ⁻¹ᵁ W :=
      fun z _ => h (by trivial)
    have e1 := valAt_spec (TrivSqZeroExt.fstHom R R R).toRingHom v.left W h h' f
    have e2 : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫ v.left =
        (1 : Over.mk ξ ⟶ G).left := by
      have : _ ≫ v.left = _ := hv
      rw [this, one_left, one_left]
      simp [← hkx]
    have h'' : ⊤ ≤ (1 : Over.mk ξ ⟶ G).left ⁻¹ᵁ W := by
      rw [← e2]
      exact fun z _ => h' (by trivial)
    have e3 := hval0 1 (one_pow N) h''
    have e4 := valAt_spec g _ W h' (by rw [e2]; exact h'') f
    have e5 : g (BT.valAt v.left W h f).fst = 1 := by
      have e6 : (TrivSqZeroExt.fstHom R R R).toRingHom (BT.valAt v.left W h f) = (BT.valAt v.left W h f).fst := rfl
      rw [← e6, ← e1, ← e4, valAt_congr e2 W _ h'' f, e3]
      have := weil_pow hw hy (one_pow N) 0
      simpa using congrArg Units.val this
    exact hg (by rw [e5, map_one])
  obtain ⟨L₀, _, _, M₀, j, w₀, hjl, hwj⟩ := exists_data hkx M hom hg
  refine ⟨inferInstance, T, inferInstance, Γ', i, L₀, inferInstance, inferInstance, M₀, j, χ, w₀, htor, hjl, ⟨s, hs, fun l => ?_⟩, hwj⟩
  obtain ⟨v', ⟨hv1, hv2⟩, -⟩ := GlobalTheory.T.existsUnique_tangent_dual_number R T Γ' X G x N i htor L₀ M₀ l
  refine ⟨v', hv1, hv2, ?_⟩
  have hl : ⊤ ≤ (M₀.pt l).left ⁻¹ᵁ W := tan_mem x _ (M₀.tan l) W (by rw [hq]; exact hW)
  have h2 : ⊤ ≤ (v' ≫ i) ⁻¹ᵁ W := by
    rw [hv2]
    exact fun z _ => hl (by trivial)
  obtain ⟨r, hr⟩ := hb (j l) _ (M₀.tan l) (hjl l) hl
  have e5 : w₀ l = (BT.valAt (M₀.pt l).left W hl f).snd + N * r := hg (by
    rw [← hwj, hr, map_add, map_mul, map_natCast])
  have e6 : BT.valAt v' ⊤ le_top s = BT.valAt (v' ≫ i) W h2 f := by
    rw [valAt_comp, agree]
    exact (valAt_res v' (i ⁻¹ᵁ W) ⊤ le_top h2 le_top s).symm
  rw [e6, valAt_mod (M₀.pt l).left N hv2 W hl h2 f]
  exact mod_of_snd N _ _ r (fst1 _ (M₀.tan l) hl) e5
end GlobalTheory.CompanionTheory.Ar.HTTieK
