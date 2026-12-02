-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTTieK.core_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:49.903949+00:00
-- url     : https://prove2.me/submissions/4e21b220-c88c-445d-82e6-90fbbafa3584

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
import Theorems.hex_93.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_tors_pt
import Theorems.hex_98.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_exists_alt
import Theorems.hex_b8.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_congr
import Theorems.hex_9e.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_pow_descend
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_valAt_mod
import Theorems.hex_77.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_snd_of_mod
import Theorems.hex_43.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_HTTieK_kL_comp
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
theorem _root_.solution (hfull : FullTorsion G ξ N) (w : Module.Dual Ω E)
    (hl : ∀ (_ : IsDomain R) (T : Type) (_ : CommGroup T) (Γ' : QFGroup R T) (i : Γ'.G.left ⟶ G.left),
      Γ'.IsTorsionAlong G x N i → ∀ s : Γ(Γ'.G.left, ⊤), ∃ (W : G.left.Opens) (f : Γ(G.left, W)), (η[G]).left q ∈ W ∧
        (i.app W).hom f = Γ'.G.left.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ W ≤ ⊤)).op s)
    (h : M.IsHTFormOver N x g w) :
    ∃ y : Over.mk ξ ⟶ G, y ^ N = 1 ∧ ∃ (W : G.left.Opens) (f : Γ(G.left, W)), (η[G]).left q ∈ W ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (xk g' : Over.mk (spMap i ≫ ξ) ⟶ G) (c : kˣ)
        (h : ⊤ ≤ g'.left ⁻¹ᵁ W), xk.left = spMap i ≫ y.left → g' ^ N = 1 →
          Out.WeilIs G L N xk g' (unitOn c) → secVal (B := k) g'.left W h f = c) ∧
      ∀ e' (v : epsAt x ⟶ G), IsTanAt G x v → (M.pt e').left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫ v.left →
        ∀ h : ⊤ ≤ v.left ⁻¹ᵁ W, ∃ r, w e' = g (BT.valAt v.left W h f).snd + N * g r := by
  obtain ⟨hdom, T, _, Γ', i, L', _, _, M₀, j, χ, w₀, htor, hpt, ⟨s, hs, hv⟩, hwj⟩ := h
  have hkk := kL_comp hg
  have hk : Spec.map (CommRingCat.ofHom ((kL hg).comp (algebraMap R (FractionRing R)))) ≫ x = ξ := by
    rw [hkk]; exact hkx
  obtain ⟨W, f, hW, hf⟩ := hl hdom T inferInstance Γ' i htor s
  have hval : ∀ {B : Type} [CommRing B] (y : Spec (CommRingCat.of B) ⟶ Γ'.G.left) (h : ⊤ ≤ (y ≫ i) ⁻¹ᵁ W),
      BT.valAt (y ≫ i) W h f = BT.valAt y ⊤ le_top s := by
    intro B _ y h
    rw [valAt_comp, hf]
    exact valAt_res y (i ⁻¹ᵁ W) ⊤ le_top h le_top s
  obtain ⟨y, hy, hye⟩ := exists_alt (kL hg) hw htor hk χ
  refine ⟨y, hy, W, f, hW, ?_, ?_⟩
  · intro K _ _ a xk g' c h hxk hg' hweil
    obtain ⟨g₀, hg₀⟩ := hfull K a g' hg'
    have hg0 : g₀ ^ N = 1 := pow_descend a hg₀ hg'
    obtain ⟨t, ht⟩ := tors_pt (kL hg) htor hk g₀ hg0
    have hc := (hw.weil y g₀ hy hg0 K a xk g' c hxk hg₀).1 hweil
    have hsub : ∀ z : Spec (CommRingCat.of Ω), z = (spMap a) (IsLocalRing.closedPoint K) :=
      fun z => Subsingleton.elim (α := PrimeSpectrum Ω) _ _
    have h0 : ⊤ ≤ g₀.left ⁻¹ᵁ W := by
      intro z _
      have : g₀.left z = g'.left (IsLocalRing.closedPoint K) := by
        rw [hg₀, hsub z]; rfl
      show g₀.left z ∈ W
      rw [this]
      exact h (by trivial)
    have h1 : ⊤ ≤ ((Spec.map (CommRingCat.ofHom (kL hg)) ≫ (Γ'.pt t).left) ≫ i) ⁻¹ᵁ W := by
      have : (Spec.map (CommRingCat.ofHom (kL hg)) ≫ (Γ'.pt t).left) ≫ i = g₀.left := by
        rw [ht]; simp only [ptG, Category.assoc]
      rw [this]; exact h0
    have e1 : g'.left = spMap a ≫ (Spec.map (CommRingCat.ofHom (kL hg)) ≫ (Γ'.pt t).left) ≫ i := by
      rw [hg₀, ht]; simp only [ptG, Category.assoc]
    have e2 : secVal (B := K) g'.left W h f = BT.valAt (spMap a ≫ (Spec.map (CommRingCat.ofHom (kL hg)) ≫ (Γ'.pt t).left) ≫ i) W (by rw [← e1]; exact h) f :=
      valAt_congr e1 W _ _ f
    have e7 := valAt_spec (kL hg) (Y := Γ'.G.left) (Γ'.pt t).left ⊤ le_top le_top s
    have e8 : BT.valAt (Γ'.pt t).left ⊤ le_top s = algebraMap R (FractionRing R) (χ t : R) := hs t
    rw [e2, valAt_spec a _ W h1, hval]
    refine (congrArg a e7).trans ?_
    rw [e8, hc, hye t g₀ hg0 ht]
  · intro e' v htan hpte hh
    obtain ⟨e₀, he₀⟩ := M₀.onto v htan
    have hje : j e₀ = e' := M.inj (Over.OverMorphism.ext ((hpt e₀).trans (by subst he₀; exact hpte.symm)))
    obtain ⟨v', hv1, hv2, hv3⟩ := hv e₀
    rw [he₀] at hv2
    have h2 : ⊤ ≤ (v' ≫ i) ⁻¹ᵁ W := by
      rw [hv2]
      exact fun z _ => hh (by trivial)
    have e3 := valAt_mod v.left N hv2 W hh h2 f
    rw [hval, hv3] at e3
    obtain ⟨r', e5⟩ := snd_of_mod N _ _ e3
    refine ⟨r', ?_⟩
    rw [← hje, hwj, e5, map_add, map_mul, map_natCast]
end GlobalTheory.CompanionTheory.Ar.HTTieK
