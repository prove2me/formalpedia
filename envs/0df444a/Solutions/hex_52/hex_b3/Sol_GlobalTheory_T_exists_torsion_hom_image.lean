-- Prove2me | solution 1 for GlobalTheory.T.exists_torsion_hom_image
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:25:05.038251+00:00
-- url     : https://prove2.me/submissions/1575c261-3888-4156-bec4-0d7229c67ce0

import Mathlib
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImage
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_9a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImageStatement
import Theorems.hex_5d.hex_05.Thm_GlobalTheory_FieldRestrictionTest_existsUnique_pair_iff
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_FieldRestrictionTest_exists_isPullF
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_FieldRestrictionTest_isNsmul_restrict
import Theorems.hex_2c.hex_23.Thm_GlobalTheory_FieldRestrictionTest_isZero_restrict
import Theorems.hex_04.hex_3c.Thm_GlobalTheory_FiniteTorsLift_main
import Theorems.hex_87.hex_be.Thm_GlobalTheory_FlatTors_exists_torsion_toG
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_FlatTors_torsionIso_holds
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a5.hex_a7.Thm_GlobalTheory_GrpTangent_etale_id_pow
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_T_finite_part_image_generic
import Theorems.hex_34.hex_e2.Thm_GlobalTheory_T_generic_part_image_pullback
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_T_isFinite_and_flat_mul_abelianScheme
import Theorems.hex_97.hex_91.Thm_GlobalTheory_T_torsion_descent_finite_etale_cover
import Theorems.hex_fa.hex_46.Thm_GlobalTheory_TorsOverOpen_isAbelianScheme_restrict
import Theorems.hex_01.hex_b0.Thm_GlobalTheory_TorsOverOpen_isPullback_incl
import Theorems.hex_a3.hex_38.Thm_GlobalTheory_TorsOverOpen_pullback_map_pow
import Theorems.hex_ba.hex_21.Thm_GlobalTheory_TorsOverOpen_univ
import Theorems.hex_a0.hex_bf.Thm_GlobalTheory_TorsRepMap_iota_pull_eq
import Theorems.hex_6f.hex_85.Thm_GlobalTheory_TorsRepMap_isImage_mul
import Theorems.hex_1e.hex_db.Thm_GlobalTheory_TorsRepMap_isIota_zero
import Theorems.hex_d3.hex_e3.Thm_GlobalTheory_TorsRepMap_isPullF_iff_eq
import Theorems.hex_f4.hex_88.Thm_GlobalTheory_TorsRepMap_nsmul_eq
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_TorsionFormCompare_exists_represents
import Theorems.hex_70.hex_ea.Thm_GlobalTheory_TorsionFormCompare_formalEq_iff
import Theorems.hex_b2.hex_d5.Thm_GlobalTheory_TorsionFormCompare_isPull_iff_comp
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_TorsionFormCompare_tors_iff
import Theorems.hex_a8.hex_72.Thm_GlobalTheory_TorsionRepresent_comp_incl_pow
import Theorems.hex_8e.hex_72.Thm_GlobalTheory_TorusModel_eq_of_hasCoords
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_TorusModel_hasCoords_pull
import Theorems.hex_91.hex_94.Thm_GlobalTheory_TorusModel_isPointOf_iff_thick
import Theorems.hex_e1.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qk_equiv_refl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
namespace GlobalTheory.TorsOverOpen
open GlobalTheory.TorsionRepresent GlobalTheory.IndefiniteRowSideFullHecke.FlatTorsionIsomorphism
section
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (G : Over S) [GrpObj G] (k : ℕ)
theorem prop_snd (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    (h : P ((𝟙 ((Over.pullback f).obj G)) ^ k : (Over.pullback f).obj G ⟶ _).left) :
    P (pullback.snd (torsScheme G k).hom f) := by
  rw [← pullback_map_pow] at h
  have hη : η[G].left ≫ G.hom = 𝟙 S := Over.w η[G]
  have hι : (incl G k).left ≫ G.hom = (torsScheme G k).hom := Over.w _
  have hm : ((𝟙 G : G ⟶ G) ^ k).left ≫ G.hom = G.hom := Over.w _
  let s : S' ⟶ pullback G.hom f := pullback.lift (f ≫ η[G].left) (𝟙 _) (by
    rw [Category.assoc, hη]; simp)
  let a : pullback (torsScheme G k).hom f ⟶ pullback G.hom f :=
    pullback.lift (pullback.fst _ _ ≫ (incl G k).left) (pullback.snd _ _) (by
      rw [Category.assoc, hι, pullback.condition])
  let m : pullback G.hom f ⟶ pullback G.hom f := ((Over.pullback f).map ((𝟙 G : G ⟶ G) ^ k)).left
  have m1 : m ≫ pullback.fst G.hom f = pullback.fst G.hom f ≫ ((𝟙 G : G ⟶ G) ^ k).left := pullback.lift_fst _ _ _
  have m2 : m ≫ pullback.snd G.hom f = pullback.snd G.hom f := pullback.lift_snd _ _ _
  have a1 : a ≫ pullback.fst G.hom f = pullback.fst _ _ ≫ (incl G k).left := pullback.lift_fst _ _ _
  have a2 : a ≫ pullback.snd G.hom f = pullback.snd _ _ := pullback.lift_snd _ _ _
  have s1 : s ≫ pullback.fst G.hom f = f ≫ η[G].left := pullback.lift_fst _ _ _
  have s2 : s ≫ pullback.snd G.hom f = 𝟙 _ := pullback.lift_snd _ _ _
  have hr : IsPullback (pullback.fst G.hom f) m ((𝟙 G : G ⟶ G) ^ k).left (pullback.fst G.hom f) := by
    refine IsPullback.of_bot ?_ m1.symm (IsPullback.of_hasPullback G.hom f)
    rw [hm, m2]
    exact IsPullback.of_hasPullback G.hom f
  have ho := (IsPullback.of_hasPullback (torsScheme G k).hom f).paste_horiz (isPullback_incl G k)
  have hl : IsPullback a (pullback.snd (torsScheme G k).hom f) m s := by
    refine IsPullback.of_right ?_ ?_ hr
    · rw [a1, s1]
      exact ho
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, m1, s1, ← Category.assoc, a1]
        exact ho.w
      · rw [Category.assoc, Category.assoc, m2, s2, a2, Category.comp_id]
  exact MorphismProperty.of_isPullback hl h
end
end GlobalTheory.TorsOverOpen
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
namespace GlobalTheory.TorsOverOpen
open GlobalTheory.TorsionRepresent GlobalTheory.IndefiniteRowSideFullHecke.FlatTorsionIsomorphism
theorem torsion_finFlatEt : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => IsAbelianScheme ((Over.pullback W.ι).obj t.G) ∧ TorsFiniteFlat t.G W k ∧ ∃ (Z : Over W.toScheme) (n : overW W Z ⟶ t.G), FinFlatEt Z ∧ n ^ k = 1 ∧ ∀ (T : Over W.toScheme) (x : overW W T ⟶ t.G), x ^ k = 1 → ∃! h : T ⟶ Z, (Over.map W.ι).map h ≫ n = x := by
  intro E _ _ _ H R _ _ _ _ hR t P W _ hp ψW k hk
  have hA := isAbelianScheme_restrict t.G t.semi W hp
  have : IsNoetherianRing R := hR.1
  have : IsNoetherianRing (CommRingCat.of R) := hR.1
  have : IsLocallyNoetherian W.toScheme := isLocallyNoetherian_of_isOpenImmersion W.ι
  obtain ⟨h₁, h₂⟩ := GlobalTheory.T.isFinite_and_flat_mul_abelianScheme _ _ hA k hk
  have hfin := prop_snd W.ι t.G k @IsFinite h₁
  have hflat := prop_snd W.ι t.G k @Flat h₂
  have hs := t.semi.smooth
  have hsK : Smooth ((Over.pullback (jK R)).obj t.G).hom := inferInstanceAs (Smooth (pullback.snd t.G.hom (jK R)))
  have hu : IsUnit (k : Γ(Spec (CommRingCat.of (FractionRing R)), ⊤)) := by
    have : IsUnit (k : FractionRing R) := (Nat.cast_ne_zero.2 (by omega) : (k : FractionRing R) ≠ 0).isUnit
    simpa using this.map (Scheme.ΓSpecIso (.of (FractionRing R))).inv.hom
  have het : Etale (pullback.snd (torsScheme t.G k).hom (jK R)) :=
    prop_snd (jK R) t.G k @Etale (GlobalTheory.GrpTangent.etale_id_pow _ hu)
  have hn : (toTors W.ι t.G k ≫ incl t.G k) ^ k = 1 := comp_incl_pow t.G k _
  refine ⟨hA, ⟨_, _, hfin, hflat, hn, univ W.ι t.G k⟩, _, _, ⟨hfin, hflat, ?_⟩, hn, univ W.ι t.G k⟩
  have ho : IsOpenImmersion ((Over.pullback (jK R)).map (toTors W.ι t.G k)).left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) _ _
      (inferInstanceAs (IsOpenImmersion (pullback.fst (torsScheme t.G k).hom W.ι)))
  have e : ((Over.pullback (jK R)).map (toTors W.ι t.G k)).left ≫ pullback.snd (torsScheme t.G k).hom (jK R) =
      pullback.snd (overW W ((Over.pullback W.ι).obj (torsScheme t.G k))).hom (jK R) :=
    Over.w ((Over.pullback (jK R)).map (toTors W.ι t.G k))
  rw [← e]
  infer_instance
end GlobalTheory.TorsOverOpen
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.torsion_representable_finite_etale : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => IsAbelianScheme ((Over.pullback W.ι).obj t.G) ∧ TorsFiniteFlat t.G W k ∧ ∃ (Z : Over W.toScheme) (n : overW W Z ⟶ t.G), FinFlatEt Z ∧ n ^ k = 1 ∧ ∀ (T : Over W.toScheme) (x : overW W T ⟶ t.G), x ^ k = 1 → ∃! h : T ⟶ Z, (Over.map W.ι).map h ≫ n = x := by
  first | exact @GlobalTheory.TorsOverOpen.torsion_finFlatEt | exact GlobalTheory.TorsOverOpen.torsion_finFlatEt | (intros; apply GlobalTheory.TorsOverOpen.torsion_finFlatEt <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsMono
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.TorsionFormCompare
theorem hom_ext_of_isFinite {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (T : Over (Sp R))
    [IsFinite T.hom] {X : Scheme.{0}} [IsAffine X] {f g : T.left ⟶ X}
    (h : ∀ e, thickι (maximalIdeal R) e T ≫ f = thickι (maximalIdeal R) e T ≫ g) : f = g := by
  have : IsAffine T.left := isAffine_of_isAffineHom T.hom
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (T.left.isoSpec.inv ≫ T.hom)
  have hf : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  rw [IsFinite.SpecMap_iff] at hf
  letI : Algebra R Γ(T.left, ⊤) := φ.hom.toAlgebra
  have : Module.Finite R Γ(T.left, ⊤) := hf
  obtain ⟨a, ha⟩ := Spec.map_surjective (T.left.isoSpec.inv ≫ f ≫ X.isoSpec.hom)
  obtain ⟨b, hb⟩ := Spec.map_surjective (T.left.isoSpec.inv ≫ g ≫ X.isoSpec.hom)
  suffices a = b by
    rw [this, hb, cancel_epi, cancel_mono] at ha
    exact ha.symm
  ext s
  rw [← sub_eq_zero, ← Submodule.mem_bot R, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Γ(T.left, ⊤))
    (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top, Submodule.mem_iInf]
  intro e
  let J : Ideal Γ(T.left, ⊤) := (maximalIdeal R ^ (e + 1)).map φ.hom
  let q : Γ(T.left, ⊤) ⟶ CommRingCat.of (Γ(T.left, ⊤) ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let σ : CommRingCat.of (R ⧸ maximalIdeal R ^ (e + 1)) ⟶ CommRingCat.of (Γ(T.left, ⊤) ⧸ J) :=
    CommRingCat.ofHom (Ideal.quotientMap J φ.hom Ideal.le_comap_map)
  have w : (Spec.map q ≫ T.left.isoSpec.inv) ≫ T.hom = Spec.map σ ≫ thick R (maximalIdeal R) e := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp]
    exact (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _)
  have hl : pullback.lift _ _ w ≫ thickι (maximalIdeal R) e T = Spec.map q ≫ T.left.isoSpec.inv :=
    pullback.lift_fst _ _ _
  have e₁ : a ≫ q = b ≫ q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ha, hb, ← reassoc_of% hl, ← reassoc_of% hl, reassoc_of% h e]
  have e₂ : a.hom s - b.hom s ∈ J := Ideal.Quotient.eq.1 (congrArg (fun u => u.hom s) e₁)
  refine Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ e)) ?_
  rw [Ideal.smul_top_eq_map]
  exact e₂
end GlobalTheory.TorsMono
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsMono
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.TorsionFormCompare
theorem mono_torsion : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ (N : Over (Sp R)) (g₀ : GtPt P.D.toPre N) (x₀ : N ⟶ t.G), IsFinite N.hom → GtTors k g₀ → (∀ (T : Over (Sp R)) (g : GtPt P.D.toPre T), GtTors k g → ∃! h : T ⟶ N, GtPt.IsPull h.left g₀ g) → FormalEq P.U.toUnifPre x₀ g₀ → Mono x₀ := by
  intro E _ _ _ H R _ _ _ _ hR t P W _ _ ψW k _ N g₀ x₀ hN hg hu hF
  have := hR.1
  obtain ⟨Gt, _, _, Φ, hΦ, -⟩ := exists_represents P.D.toPre
  obtain ⟨c₀, rfl⟩ := (Φ N).surjective g₀
  have hc₀ := (tors_iff hΦ k c₀).1 hg
  have hp := (formalEq_iff _ _ _).1 hF
  have univ : ∀ {T} (x : T ⟶ Gt), x ^ k = 1 → ∃! h : T ⟶ N, h ≫ c₀ = x := fun {T} x hx =>
    (existsUnique_congr fun h => isPull_iff_comp hΦ h c₀ x).1 (hu T _ ((tors_iff hΦ k x).2 hx))
  have tz : ∀ {T} (h : T ⟶ N), (h ≫ c₀) ^ k = 1 := fun h => by rw [← MonObj.comp_pow, hc₀, MonObj.comp_one]
  have canc : ∀ {T} {h h' : T ⟶ N}, h ≫ c₀ = h' ≫ c₀ → h = h' := fun {T h h'} e => (univ _ (tz h')).unique e rfl
  have pt : ∀ {T} (h : T ⟶ N), IsPointOf P.U.toUnifPre (Φ T (h ≫ c₀)) (h ≫ x₀) := fun h => hp.pull h (hΦ.1 _ _ h c₀)
  have : IsAffine N.left := isAffine_of_isAffineHom N.hom
  have : IsSeparated t.G.hom := t.semi.separated
  have : IsFinite x₀.left := by
    have : IsFinite (x₀.left ≫ t.G.hom) := by rw [Over.w]; exact hN
    exact IsFinite.of_comp _ t.G.hom
  let Q : Over (Sp R) := Over.mk (pullback.fst x₀.left x₀.left ≫ N.hom)
  have : IsFinite Q.hom := inferInstanceAs (IsFinite (pullback.fst x₀.left x₀.left ≫ N.hom))
  let p₁ : Q ⟶ N := Over.homMk (pullback.fst x₀.left x₀.left) rfl
  let p₂ : Q ⟶ N := Over.homMk (pullback.snd x₀.left x₀.left) (by
    show _ = pullback.fst x₀.left x₀.left ≫ N.hom
    rw [← Over.w x₀, pullback.condition_assoc])
  have hx : p₁ ≫ x₀ = p₂ ≫ x₀ := Over.OverMorphism.ext pullback.condition
  have key : p₁.left = p₂.left := hom_ext_of_isFinite Q fun e => by
    have pl : ∀ w : Q ⟶ N, HasCoords P.U.toUnifPre e (Φ _ (fstG (maximalIdeal R) e Q ≫ w ≫ c₀)) (𝟙 _)
        (thickHom (maximalIdeal R) e (w ≫ x₀)) := fun w => by
      rw [← hasCoords_pull (hΦ.1 _ _ (fstG (maximalIdeal R) e Q) (w ≫ c₀)), Category.id_comp]
      exact (isPointOf_iff_thick _ _ _).1 (pt w) e
    have e₁ := (Φ _).injective (eq_of_hasCoords (pl p₁) (hx ▸ pl p₂))
    rw [← Category.assoc, ← Category.assoc] at e₁
    exact congrArg (·.left) (canc e₁)
  have key' : pullback.fst x₀.left x₀.left = pullback.snd x₀.left x₀.left := key
  refine ⟨fun h h' e => Over.OverMorphism.ext ?_⟩
  have e' : h.left ≫ x₀.left = h'.left ≫ x₀.left := congrArg (·.left) e
  rw [← pullback.lift_fst _ _ e', key', pullback.lift_snd]
end GlobalTheory.TorsMono
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsRepMap
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorsionFormCompare GlobalTheory.TorusModel GlobalTheory.FieldRestrictionTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {t : SAB H (Sp R)}
theorem exists_repMap : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ y N p₀, PairRep ψW k y N p₀ → ∃ v : overW W N ⟶ t.G, v ^ k = 1 ∧ ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (x : Sp F ⟶ N.left), OverGen F (overW W N) x → ∀ q : QkPt P.D.toPre F k, QkPtW.IsPullF F x p₀ q → IsImage P F k q (x ≫ v.left) := by
  intro E _ _ _ H R _ _ _ _ hR t P W hW hp ψW k hk y N p₀ hN
  have := hR.1
  have := hR.2.2.1
  have hP := GlobalTheory.FlatTors.torsionIso_holds E H R _ hR t P
  obtain ⟨u, hu, hu'⟩ := GlobalTheory.T.generic_part_image_pullback E H R hR t P W hW hp ψW k hk y N p₀ hN
  obtain ⟨Z, g₀, x₀, z1, z2, -, z3, z4, z5, z6⟩ := GlobalTheory.FlatTors.exists_torsion_toG E H R hR t P W hW hp ψW k hk
  have hZ : IsFinitePart P.U.toUnifPre k Z g₀ x₀ :=
    ⟨z1, z2, z3, z4, z5, GlobalTheory.TorsMono.mono_torsion E H R hR t P W hW hp ψW k hk Z g₀ x₀ z1 z3 z4 z6,
      GlobalTheory.FiniteTorsLift.main E H R hR t P W hW hp ψW k hk Z g₀ x₀ z1 z3 z4 z6, z6⟩
  have hgen := GlobalTheory.T.finite_part_image_generic E H R hR t P W hW hp ψW k hk Z g₀ x₀ hZ
  obtain ⟨Gt, _, _, Φ, hΦ, -⟩ := exists_represents P.D.toPre
  obtain ⟨c₀, rfl⟩ := (Φ Z).surjective g₀
  have hc₀ := (tors_iff hΦ k c₀).1 z3
  obtain ⟨c, hc⟩ := (Φ (overW W N)).surjective p₀.g
  let n₁ : overW W (N ⊗ N) ⟶ overW W N := (Over.map W.ι).map (fst N N)
  let n₂ : overW W (N ⊗ N) ⟶ overW W N := (Over.map W.ι).map (snd N N)
  have hk₀ : GtPt.IsIotaW ψW p₀.y (Φ _ (c ^ k)) := by
    obtain ⟨h, h1, h2⟩ := p₀.eq
    rw [← hc] at h1
    rwa [nsmul_eq hΦ k c h1] at h2
  have hpow : n₁ ≫ c ^ k = n₂ ≫ c ^ k :=
    (Φ _).injective (iota_pull_eq (fst N N) (snd N N) hk₀ (hΦ.1 _ _ _ _) (hΦ.1 _ _ _ _))
  have hδ : ((n₂ ≫ c)⁻¹ * (n₁ ≫ c)) ^ k = 1 := by
    rw [mul_pow, inv_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hpow, inv_mul_cancel]
  obtain ⟨e, he, -⟩ := z4 _ _ ((tors_iff hΦ k _).2 hδ)
  have he' : e ≫ c₀ = (n₂ ≫ c)⁻¹ * (n₁ ≫ c) := (isPull_iff_comp hΦ _ _ _).1 he
  obtain ⟨v, hv, hv'⟩ := GlobalTheory.T.torsion_descent_finite_etale_cover R W t.G k t.semi.separated
    (GlobalTheory.T.torsion_representable_finite_etale E H R hR t P W hW hp ψW k hk).2.1 N hN.1 hN.2.1 u (e ≫ x₀) hu
    (by rw [← MonObj.comp_pow, z5, MonObj.comp_one]) (fun F _ _ _ a b s ha hb => by
      obtain ⟨qa, hqa, -⟩ := (existsUnique_pair_iff (F := F) (a ≫ genι (overW W N)).left p₀).2
        (Over.w (a ≫ genι (overW W N)))
      obtain ⟨qb, hqb, -⟩ := (existsUnique_pair_iff (F := F) (b ≫ genι (overW W N)).left p₀).2
        (Over.w (b ≫ genι (overW W N)))
      obtain ⟨g, hg⟩ := exists_isPullF (s ≫ e) (Φ Z c₀)
      obtain ⟨h, h1, h2⟩ := z3
      obtain ⟨h', hh⟩ := exists_isPullF (s ≫ e) h
      let qd : QkPt P.D.toPre F k := ⟨0, g, h', isNsmul_restrict hg hh h1,
        isIota_zero P.D.tau_bimult (isZero_restrict hh h2)⟩
      have ia : IsImage P F k qa (a ≫ u).left := hu' F a.left (Over.w a) qa hqa
      have ib : IsImage P F k qb (b ≫ u).left := hu' F b.left (Over.w b) qb hqb
      have id : IsImage P F k qd (s ≫ e ≫ x₀).left := by
        rw [← Category.assoc]
        exact hgen F (s ≫ e).left (Over.w _) qd rfl hg
      refine isImage_mul hP hk ⟨qa, ?_, ?_, qk_equiv_refl P.D.tau_bimult qa⟩ ib id ia
      · exact hqa.1.trans (hqb.1.symm.trans (add_zero _).symm)
      · have ea := hqa.2
        have eb := hqb.2
        rw [← hc] at ea eb
        rw [isPullF_iff_eq hΦ] at ea eb hg
        have add := hΦ.2 _ ((b ≫ genι (overW W N)) ≫ c) ((s ≫ e) ≫ c₀)
        have em : ((b ≫ genι (overW W N)) ≫ c) * ((s ≫ e) ≫ c₀) = (a ≫ genι (overW W N)) ≫ c := by
          rw [← ha, ← hb, Category.assoc, Category.assoc, Category.assoc, he', ← MonObj.comp_mul,
            mul_inv_cancel_left]
        rw [em, ← ea, ← eb, ← hg] at add
        exact add)
  refine ⟨v, hv, fun F _ _ _ x hx q hq => ?_⟩
  let x' : Sp F ⟶ (genPart (overW W N)).left := pullback.lift x (jFK (R := R) F) hx
  have e₁ : x' ≫ (genι (overW W N)).left = x := pullback.lift_fst _ _ _
  have := hu' F x' (by
    show x' ≫ (genι (overW W N)).left ≫ _ = _
    rw [← Category.assoc, e₁]
    exact hx) q (e₁.symm ▸ hq)
  rwa [← hv', Over.comp_left, ← Category.assoc, e₁] at this
end GlobalTheory.TorsRepMap
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ y N p₀, PairRep ψW k y N p₀ → ∃ v : overW W N ⟶ t.G, v ^ k = 1 ∧ ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (x : Sp F ⟶ N.left), OverGen F (overW W N) x → ∀ q : QkPt P.D.toPre F k, QkPtW.IsPullF F x p₀ q → IsImage P F k q (x ≫ v.left) := by
  first | exact @GlobalTheory.TorsRepMap.exists_repMap | exact GlobalTheory.TorsRepMap.exists_repMap | (intros; apply GlobalTheory.TorsRepMap.exists_repMap <;> assumption)
