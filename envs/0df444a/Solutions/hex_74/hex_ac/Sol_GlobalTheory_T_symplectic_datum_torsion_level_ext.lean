-- Prove2me | solution 1 for GlobalTheory.T.symplectic_datum_torsion_level_ext
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:50.946104+00:00
-- url     : https://prove2.me/submissions/677b53a6-3385-4d65-9fd4-679601fb7b00

import Mathlib
import Definitions.hex_01.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelExt
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_87.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelExtStatement
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_45.hex_d1.Thm_GlobalTheory_ObjTheta_map_unitS
import Theorems.hex_66.hex_9c.Thm_GlobalTheory_PELFromSiegel_dense_range_generic
import Theorems.hex_bd.hex_98.Thm_GlobalTheory_PELFromSiegel_fromC_comp
import Theorems.hex_16.hex_78.Thm_GlobalTheory_SiegelMapProper_injective_of_generic
import Theorems.hex_bd.hex_8a.Thm_GlobalTheory_SiegelMapProper_isQProjOver_of_isPullback
import Theorems.hex_bf.hex_ed.Thm_GlobalTheory_SiegelMapProper_spMap_comp_spMap
import Theorems.hex_7b.hex_20.Thm_GlobalTheory_SiegelPullComp_id_comp_cancel
import Theorems.hex_16.hex_07.Thm_GlobalTheory_SympBasis_injective_of_pairing
import Theorems.hex_d4.hex_10.Thm_GlobalTheory_T_exists_isPELTriple_of_dense_fibres
import Theorems.hex_67.hex_02.Thm_GlobalTheory_T_pelObject_fibre_from_complex_charZero
import Theorems.hex_e7.hex_8d.Thm_GlobalTheory_T_siegelPre_pullback_principal_ringChange
import Theorems.hex_79.hex_9c.Thm_GlobalTheory_T_siegel_structure_pullback
import Theorems.hex_1d.hex_be.Thm_GlobalTheory_T_thetaLevelPullback_id_comp_cancel
import Theorems.hex_38.hex_4e.Thm_GlobalTheory_T_valuative_lift_generic_point
import Theorems.hex_d8.hex_3c.Thm_GlobalTheory_ThetaExtend_dim_of_generic
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_ThetaExtend_exists_pol
import Theorems.hex_74.hex_29.Thm_GlobalTheory_ThetaExtend_weilIs_of_generic
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_abelianScheme_hom_extends_dedekind_of_isGrpPullback
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_existsUnique_hom_extension_semiAbelian
import Theorems.hex_41.hex_d2.Thm_GlobalTheory_exists_isPEL_of_tmap
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_tObj_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.CechPic
variable {X Y Z : Scheme.{0}}
end GlobalTheory.CechPic
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.ThetaExtend
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.ThetaObjPull
theorem bij_of_pairing (hL : Out.Laws) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : Out.PolAV S) {o : Type} [CommRing o]
    {k : ℕ} (b : TBase o k) (s : S ⟶ Sp o) (pt : Fin (2 * P.g) → (Out.baseOver S ⟶ P.A)) (hpt : ∀ i, pt i ^ k = 1)
    (hw : ∀ i j, Out.WeilIs P.A P.L k (pt i) (pt j) (unitS s b.ζ ^ Out.stdSymp P.g i j))
    (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ S) (y : Over.mk x ⟶ P.A) (hy : y ^ k = 1) :
    ∃! c : Ix P.g k, Out.linComb (fun i => (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver S) ≫ pt i)
      (fun i => (c i).val) = y := by
  have := P.isAb.comm
  let β : o →+* K := (Spec.preimage (x ≫ s)).hom
  have hβ : x ≫ s = spMap β := (Spec.map_preimage (x ≫ s)).symm
  have hK : (k : K) ≠ 0 := by simpa using (b.unit.map β).ne_zero
  have hk0 : k ≠ 0 := by rintro rfl; simp at hK
  have : NeZero k := ⟨hk0⟩
  obtain ⟨hu, hm, -, -⟩ := hL.weil S P k (Over.mk x)
  have hze : IsPrimitiveRoot (Units.map β.toMonoidHom b.ζ) k := IsPrimitiveRoot.coe_units_iff.1 (b.prim K β)
  have hz : IsPrimitiveRoot (unitOn (Units.map β.toMonoidHom b.ζ)) k :=
    hze.map_of_injective (f := Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom)
      (Units.map_injective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1)
  let h : Over.mk x ⟶ Out.baseOver S := Over.homMk x (by simp)
  have hpt' : ∀ i, (h ≫ pt i) ^ k = 1 := fun i => by rw [← MonObj.comp_pow, hpt, MonObj.comp_one]
  have inj := SympBasis.injective_of_pairing (fun a b c => Out.WeilIs P.A P.L k a b c) k hu hm (fun i => h ≫ pt i) hpt'
    _ hz fun i j => by
      have w := CommPairing.weilIs_pull hL.globalFns P.isAb P.isLB h (hw i j)
      rw [map_zpow] at w
      exact ObjTheta.map_unitS s x β hβ b.ζ ▸ w
  have hcard := (hL.mulN S P k (Nat.pos_of_ne_zero hk0)).2.2.2.2 K x hK
  let F : (Fin (2 * P.g) → ZMod k) → {y : Over.mk x ⟶ P.A // y ^ k = 1} := fun c =>
    ⟨∏ i, (h ≫ pt i) ^ (c i).val, by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, hpt', one_pow]⟩
  have hB : Function.Bijective F := by
    have : Finite {y : Over.mk x ⟶ P.A // y ^ k = 1} :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hk0)
    refine Function.Injective.bijective_of_nat_card_le (fun a b e => inj congr(($e).1)) ?_
    rw [hcard]
    simp
  obtain ⟨c, hc, hc'⟩ := hB.existsUnique ⟨y, hy⟩
  refine ⟨c, ?_, fun c' e => hc' c' (Subtype.ext ?_)⟩
  · exact List.prod_ofFn.trans congr(($hc).1)
  · exact List.prod_ofFn.symm.trans e
end GlobalTheory.ThetaExtend
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.ThetaExtend
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.ThetaObjPull
theorem exists_tObj_extension : Out.Laws → Out.Laws2 → ∀ (g k : ℕ) (J La : Type) [AddCommGroup La] (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] La) (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (o B : Type) [CommRing o] [CommRing B] (b : TBase o k) (ζ : B) (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (β : o →+* V) (s₁ : Sp V ⟶ Sp B) (s' : Sp K ⟶ Sp o) (s₁' : Sp K ⟶ Sp B) (c : SiegPre g k ζ s₁) (c' : SiegPre g k ζ s₁') (t' : TObj g k J b s'), s' = spMap (algebraMap V K) ≫ spMap β → c.Principal → SiegPB c' c (spMap (algebraMap V K)) → TSieg bas bas' t' c' → ∃ t : TObj g k J b (spMap β), TMap t' t (spMap (algebraMap V K)) := by
  intro hL _ g k J La _ bas bas' o B _ _ b ζ V K _ _ _ _ _ _ β s₁ s' s₁' c c' t' hs ⟨ha, hk⟩ ⟨φ, φ₂, gp₀, sq, iP, hlev⟩
    ⟨e, he, iS, hpt⟩
  subst hs
  have := t'.ab.comm
  have hinv : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  have gp : IsGrpPullback t'.A c.A (spMap (algebraMap V K)) (e.inv.left ≫ φ) :=
    ((isGrpPullback_of_iso e.symm).comp gp₀).congr (Category.id_comp _) rfl
  have hΛ : (abelian₂ t'.A t'.L).IsLB := LB.isLB_linComb t'.isLB _ _
  obtain ⟨L, h, hr, hsym, hamp, hK, iL⟩ := exists_pol hL c.ab t'.pol gp c.isLB (fun T x y => by
    have a₁ := (cls_eq_iff c'.isLB (pull_isLB c.isLB _)).2 iP
    have a₂ := (cls_eq_iff c'.isLB (pull_isLB hΛ _)).2 iS
    have a₃ : cls _ hΛ = lam (cls t'.L t'.isLB) (fst _ _) (snd _ _) := cls_cube_two t'.isLB _ _ hΛ
    rw [cls_pull hΛ, a₁, cls_pull c.isLB, a₃, pull_lam] at a₂
    let x' : T ⟶ t'.A := x
    let y' : T ⟶ t'.A := y
    have a₄ := congrArg (pull (lift (x' ≫ e.inv) (y' ≫ e.inv)).left) a₂
    rw [pull_lam, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.comp_id, ← pull_comp] at a₄
    refine Eq.trans ?_ a₄
    congr 2
    apply pullback.hom_ext
    · refine (congrArg (fun q => q.left) (lift_fst (pushHom gp T x') (pushHom gp T y'))).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.1).trans ?_)
      rw [← Category.assoc, ← Over.comp_left, lift_fst, Over.comp_left, Category.assoc]
      rfl
    · refine (congrArg (fun q => q.left) (lift_snd (pushHom gp T x') (pushHom gp T y'))).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.2).trans ?_)
      rw [← Category.assoc, ← Over.comp_left, lift_snd, Over.comp_left, Category.assoc]
      rfl) ha hk
  have hdim := dim_of_generic c.ab gp.1 t'.dim (eSec t'.A (IsLocalRing.closedPoint K))
  choose act hact hact' _ using fun j => abelianScheme_hom_extends_dedekind_of_isGrpPullback
    existsUnique_hom_extension_semiAbelian V K c.A c.A t'.A t'.A _ _ c.ab c.ab gp gp (t'.act j) (t'.hom j)
  let P : Out.PolAV (Sp V) :=
    { A := c.A, isAb := c.ab, g := g, smoothDim := hdim, L := L, isLB := h, rigid := hr, sym := hsym, ample := hamp,
      ktriv := hK }
  let pt : Fin (2 * g) → (Out.baseOver (Sp V) ⟶ c.A) := fun i => c.lev (bas'.symm (bas (Pi.single i 1)))
  have tors : ∀ i, pt i ^ k = 1 := fun i => c.lev_tors _
  have hp : ∀ i, (t'.pt i).left ≫ e.inv.left ≫ φ = spMap (algebraMap V K) ≫ (pt i).left := fun i => by
    rw [← hpt i, ← Category.assoc, ← Over.comp_left, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hlev _
  have pair : ∀ i j, Out.WeilIs c.A L k (pt i) (pt j) (unitS (spMap β) b.ζ ^ Out.stdSymp g i j) := fun i j => by
    refine weilIs_of_generic hL P t'.pol gp iL (tors i) (tors j) (hp i) (hp j) _ ?_
    have u : Units.map (spMap (algebraMap V K)).appTop.hom.toMonoidHom (unitS (spMap β) b.ζ) =
        unitS (spMap (algebraMap V K) ≫ spMap β) b.ζ := by
      apply Units.ext
      show (spMap (algebraMap V K)).appTop.hom ((spMap β).appTop.hom _) = (_ ≫ spMap β).appTop.hom _
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [map_zpow, u]
    exact t'.pairing i j
  exact ⟨{ A := c.A, ab := c.ab, dim := hdim, L := L, isLB := h, rigid := hr, sym := hsym, ample := hamp, ktriv := hK,
           pt := pt, torsion := tors, bij := bij_of_pairing hL P b (spMap β) pt tors pair, pairing := pair,
           act := act, hom := hact }, e.inv.left ≫ φ, gp, iL, hp, hact'⟩
end GlobalTheory.ThetaExtend
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.siegel_extension_over_dvr : Out.Laws → Out.Laws2 → ∀ (g k : ℕ) (J La : Type) [AddCommGroup La] (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] La) (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (o B : Type) [CommRing o] [CommRing B] (b : TBase o k) (ζ : B) (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (β : o →+* V) (s₁ : Sp V ⟶ Sp B) (s' : Sp K ⟶ Sp o) (s₁' : Sp K ⟶ Sp B) (c : SiegPre g k ζ s₁) (c' : SiegPre g k ζ s₁') (t' : TObj g k J b s'), s' = spMap (algebraMap V K) ≫ spMap β → c.Principal → SiegPB c' c (spMap (algebraMap V K)) → TSieg bas bas' t' c' → ∃ t : TObj g k J b (spMap β), TMap t' t (spMap (algebraMap V K)) := by
  first | exact @GlobalTheory.ThetaExtend.exists_tObj_extension | exact GlobalTheory.ThetaExtend.exists_tObj_extension | (intros; apply GlobalTheory.ThetaExtend.exists_tObj_extension <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.PELFromSiegel
theorem exists_isPEL_extension : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (k : ℕ) (o B : Type) [CommRing o] [CommRing B] (b : TBase o k) (em : o →+* ℂ) (ρ : o) (ζ : B) (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [CharZero K] [Algebra V K] [IsFractionRing V K] (β : o →+* V) (s₁ : Sp V ⟶ Sp B) (s' : Sp K ⟶ Sp o) (s₁' : Sp K ⟶ Sp B) (c : SiegPre g k ζ s₁) (c' : SiegPre g k ζ s₁') (t' : TObj g k J b s') (τ' : SAB H (Sp K)), (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → ArBase em → s' = spMap (algebraMap V K) ≫ spMap β → c.Principal → SiegPB c' c (spMap (algebraMap V K)) → TSieg bas bas' t' c' → IsPEL D a bas ρ t' τ' → ∃ (t : TObj g k J b (spMap β)) (τ : SAB H (Sp V)), IsPEL D a bas ρ t τ ∧ TMap t' t (spMap (algebraMap V K)) := by
  intro hL hL2 hT E _ _ _ H D g J _ a w w' bas h1 hb hw hw' hcl bas' _ k o B _ _ b em ρ ζ V K _ _ _ _ _ _ _ β s₁ s' s₁'
    c c' t' τ' hk hρ hA hs hc hcc hS hP
  obtain ⟨N', rfl⟩ := hk
  obtain ⟨t, ht⟩ := GlobalTheory.T.siegel_extension_over_dvr hL hL2 g _ J D.La bas bas' o B b ζ V K β s₁ s' s₁' c c' t' hs hc hcc hS
  have hF := fromC_comp hs ht
    (GlobalTheory.T.pelObject_fibre_from_complex_charZero hL hL2 E H D g J a w w' bas h1 hb hw hw' hcl N' o b em ρ hρ hA _ s' t' τ' hP K (𝟙 _))
  rw [Category.id_comp] at hF
  obtain ⟨τ, hτ⟩ := GlobalTheory.T.exists_isPELTriple_of_dense_fibres hL hL2 hT E H D g J a bas w w' h1 hb hw hw' hcl _ o b em ρ (Sp V) (spMap β) t hρ hA.2.2
    ((dense_range_generic V K).mono fun p hp => ⟨K, _, _, hp, hF⟩)
  exact ⟨t, τ, hτ, ht⟩
end GlobalTheory.PELFromSiegel
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symplectic_datum_moduli_family : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (k : ℕ) (o B : Type) [CommRing o] [CommRing B] (b : TBase o k) (em : o →+* ℂ) (ρ : o) (ζ : B) (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [CharZero K] [Algebra V K] [IsFractionRing V K] (β : o →+* V) (s₁ : Sp V ⟶ Sp B) (s' : Sp K ⟶ Sp o) (s₁' : Sp K ⟶ Sp B) (c : SiegPre g k ζ s₁) (c' : SiegPre g k ζ s₁') (t' : TObj g k J b s') (τ' : SAB H (Sp K)), (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → ArBase em → s' = spMap (algebraMap V K) ≫ spMap β → c.Principal → SiegPB c' c (spMap (algebraMap V K)) → TSieg bas bas' t' c' → IsPEL D a bas ρ t' τ' → ∃ (t : TObj g k J b (spMap β)) (τ : SAB H (Sp V)), IsPEL D a bas ρ t τ ∧ TMap t' t (spMap (algebraMap V K)) := by
  first | exact @GlobalTheory.PELFromSiegel.exists_isPEL_extension | exact GlobalTheory.PELFromSiegel.exists_isPEL_extension | (intros; apply GlobalTheory.PELFromSiegel.exists_isPEL_extension <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.SiegelMapProper
theorem isProper_toSiegel : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (ρ : o), Odd k → 3 ≤ k → (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → em (b.ζ : o) = zeta k → ArBase em → ∀ (X : Scheme.{0}) (s : X ⟶ Sp o) (t : TObj g k J b s) (τ : SAB H X), PELRep D a bas ρ t → IsPEL D a bas ρ t τ → ∀ (p : ℕ) (Ag : SiegelFamily g p k), p.Prime → k.Coprime p → SRep Ag → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (O : Type) [CommRing O] (i : O →+* ℂ) (z : ZP p k →+* O) (bb : o →+* O), Function.Injective i → GlobalTheory.Models.IsInc (ZP p k).subtype i z → GlobalTheory.Models.IsInc em i bb → IsNoetherianRing O → ∀ (T : Scheme.{0}) (sT : T ⟶ Sp O) (f : T ⟶ X), IsPullback f sT s (spMap bb) → ∀ (tT : TObj g k J b (sT ≫ spMap bb)) (c : SiegPre g k (zetaZP p k) (sT ≫ spMap z)) (u : T ⟶ pullback Ag.s (spMap z)), TMap tT t f → TSieg bas bas' tT c → u ≫ pullback.snd _ _ = sT → SiegPB c Ag.univ (u ≫ pullback.fst _ _) → IsProper u := by
  intro L1 L2 L3 E _ _ _ H D g J _ a w w' bas hpq hbas hw hw' hcl k o _ b em ρ _ _ hk hρ _ har X s t τ hrep hpel
    p Ag _ _ hS bas' hbas' O _ i z bb hi _ hbb hO T sT f hT tT c u htT hc hu hcu
  have : IsDomain O := hi.isDomain i
  have : CharZero O := i.charZero
  have hbbi : Function.Injective bb := fun x y e => har.2.2 (by rw [← hbb x, ← hbb y, e])
  have := hrep.flat
  have : Flat sT := MorphismProperty.of_isPullback (P := @Flat) hT inferInstance
  have := hS.1
  have := Ag.smooth
  have : Smooth Ag.s := SmoothOfRelativeDimension.smooth (g * (g + 1) / 2) Ag.s
  refine GlobalTheory.T.valuative_lift_generic_point O T _ u (pullback.snd Ag.s (spMap z)) (hu ▸ isQProjOver_of_isPullback hT hrep.qproj)
    inferInstance inferInstance ?_
  intro V K _ _ _ _ _ _ x y hx hxy
  obtain ⟨δ', hδ⟩ := Spec.map_surjective (y ≫ pullback.snd Ag.s (spMap z))
  obtain ⟨δ, rfl⟩ : ∃ δ : O →+* V, CommRingCat.ofHom δ = δ' := ⟨δ'.hom, rfl⟩
  change spMap δ = _ at hδ
  have hxs : x ≫ sT = spMap (algebraMap V K) ≫ spMap δ := by
    rw [← hu, ← Category.assoc, hxy, Category.assoc, hδ]
  have hinj : Function.Injective ((algebraMap V K).comp δ) :=
    injective_of_generic sT x hx _ (by rw [hxs, spMap_comp_spMap])
  have : CharZero K := charZero_of_injective_ringHom hinj
  have hδi : Function.Injective δ := Function.Injective.of_comp (f := algebraMap V K) hinj
  have hxf : (x ≫ f) ≫ s = spMap (algebraMap V K) ≫ spMap (δ.comp bb) := by
    rw [Category.assoc, hT.w, ← Category.assoc, hxs, Category.assoc, spMap_comp_spMap]
  have hid : spMap (RingHom.id (ZP p k)) = 𝟙 _ := Spec.map_id _

  have hV := GlobalTheory.T.siegelPre_pullback_principal_ringChange g k _ _ (zetaZP p k) (zetaZP p k) (RingHom.id _) _ _ Ag.s
    ((y ≫ pullback.fst _ _) ≫ Ag.s) (y ≫ pullback.fst Ag.s (spMap z)) rfl (by rw [hid, Category.comp_id])
  obtain ⟨cV, hcV⟩ := hV.1 Ag.univ
  have hpr : cV.Principal := hV.2.1 _ _ hcV Ag.princ

  obtain ⟨cK, hcK⟩ := (GlobalTheory.T.siegelPre_pullback_principal_ringChange g k _ _ (zetaZP p k) (zetaZP p k) (RingHom.id _) _ _ (sT ≫ spMap z)
    (x ≫ sT ≫ spMap z) x rfl (by rw [hid, Category.comp_id])).1 c
  obtain ⟨tK, htK⟩ := GlobalTheory.tObj_pull o g k J b _ _ (sT ≫ spMap bb) ((x ≫ f) ≫ s) x tT
    (by rw [Category.assoc, hT.w])
  have htKf : TMap tK t (x ≫ f) := ((GlobalTheory.T.thetaLevelPullback_id_comp_cancel o g k J b _ _ _ _ _ _ t tT tK).2 f x htT).1 htK
  obtain ⟨τK, hτK⟩ := GlobalTheory.exists_isPEL_of_tmap E H D g J a bas k o b ρ _ _ _ _ t tK τ (x ≫ f) rfl htKf hpel
  have hsK : TSieg bas bas' tK cK :=
    (GlobalTheory.T.siegel_structure_pullback g k J _ bas bas' o _ b _ _ _ _ _ _ _ tT c tK cK x hc htK).1 hcK
  have hcKV : SiegPB cK cV (spMap (algebraMap V K)) := by
    refine ((GlobalTheory.SiegelPullComp.id_comp_cancel g k _ _ _ _ _ _ _ _ _ _ _ _ Ag.univ cV cK _ _).2 hcV).2 ?_
    rw [← Category.assoc (spMap (algebraMap V K)), ← hxy, Category.assoc x u]
    exact ((GlobalTheory.SiegelPullComp.id_comp_cancel g k _ _ _ _ _ _ _ _ _ _ _ _ Ag.univ c cK _ _).2 hcu).1 hcK
  obtain ⟨tV, τV, hτV, htV⟩ := GlobalTheory.T.symplectic_datum_moduli_family L1 L2 L3 E H D g J a w w' bas hpq hbas hw hw' hcl bas' hbas' k o _ b em ρ _
    V K (δ.comp bb) _ _ _ cV cK tK τK hk hρ har hxf hpr hcKV hsK hτK
  obtain ⟨fV, hfV, hmV⟩ := hrep.rep V (δ.comp bb) tV τV (hδi.comp hbbi) hτV
  have he : spMap (algebraMap V K) ≫ fV = x ≫ f :=
    hrep.inj K _ _ _ tK (by rw [hxf, Category.assoc, hfV])
      (((GlobalTheory.T.thetaLevelPullback_id_comp_cancel o g k J b _ _ _ _ _ _ t tV tK).2 fV _ hmV).1 htV) htKf
  refine ⟨hT.lift fV (spMap δ) (by rw [hfV, spMap_comp_spMap]), hT.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hT.lift_fst, he]
  · rw [Category.assoc, hT.lift_snd, hxs]
end GlobalTheory.SiegelMapProper
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (ρ : o), Odd k → 3 ≤ k → (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → em (b.ζ : o) = zeta k → ArBase em → ∀ (X : Scheme.{0}) (s : X ⟶ Sp o) (t : TObj g k J b s) (τ : SAB H X), PELRep D a bas ρ t → IsPEL D a bas ρ t τ → ∀ (p : ℕ) (Ag : SiegelFamily g p k), p.Prime → k.Coprime p → SRep Ag → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (O : Type) [CommRing O] (i : O →+* ℂ) (z : ZP p k →+* O) (bb : o →+* O), Function.Injective i → GlobalTheory.Models.IsInc (ZP p k).subtype i z → GlobalTheory.Models.IsInc em i bb → IsNoetherianRing O → ∀ (T : Scheme.{0}) (sT : T ⟶ Sp O) (f : T ⟶ X), IsPullback f sT s (spMap bb) → ∀ (tT : TObj g k J b (sT ≫ spMap bb)) (c : SiegPre g k (zetaZP p k) (sT ≫ spMap z)) (u : T ⟶ pullback Ag.s (spMap z)), TMap tT t f → TSieg bas bas' tT c → u ≫ pullback.snd _ _ = sT → SiegPB c Ag.univ (u ≫ pullback.fst _ _) → IsProper u := by
  first | exact @GlobalTheory.SiegelMapProper.isProper_toSiegel | exact GlobalTheory.SiegelMapProper.isProper_toSiegel | (intros; apply GlobalTheory.SiegelMapProper.isProper_toSiegel <;> assumption)
