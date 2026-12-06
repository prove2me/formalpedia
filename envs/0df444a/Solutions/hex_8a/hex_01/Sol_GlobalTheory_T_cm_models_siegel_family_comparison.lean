-- Prove2me | solution 1 for GlobalTheory.T.cm_models_siegel_family_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:15:00.015882+00:00
-- url     : https://prove2.me/submissions/8f7a25ad-5549-40d2-ba95-5cbacb05b85b

import Mathlib
import Definitions.hex_e6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelsSiegelFamilyComparison
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_03.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelsSiegelFamilyComparisonStatement
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Theorems.hex_cd.hex_df.Thm_GlobalTheory_AbelianLocusCover_densePart_of_isPullback
import Theorems.hex_87.hex_64.Thm_GlobalTheory_AbelianLocusCover_exists_densePart
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_AbelianLocusCover_exists_torsion_cover
import Theorems.hex_47.hex_ca.Thm_GlobalTheory_AbelianLocusCover_isPullback_fraction
import Theorems.hex_19.hex_fd.Thm_GlobalTheory_AbelianLocusCover_mono_of_points
import Theorems.hex_36.hex_87.Thm_GlobalTheory_AbelianLocusCover_points_eq
import Theorems.hex_6f.hex_a2.Thm_GlobalTheory_AbelianLocusMap_exists_map_top
import Theorems.hex_86.hex_f3.Thm_GlobalTheory_AbelianLocusMap_isFinite_lift_comp
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_AbelianLocusMap_isFinite_lift_restrict
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_39.hex_a7.Thm_GlobalTheory_LevUniq_map_to_univ_unique
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_LevelMapField_exists_levelMap
import Theorems.hex_4c.hex_52.Thm_GlobalTheory_Models_good_pullback
import Theorems.hex_31.hex_47.Thm_GlobalTheory_Models_primeToPart_spec
import Theorems.hex_20.hex_41.Thm_GlobalTheory_SiegelComparison_comp_section
import Theorems.hex_df.hex_32.Thm_GlobalTheory_SiegelComparison_eq_comp_section
import Theorems.hex_bf.hex_11.Thm_GlobalTheory_SiegelComparison_exists_cancel
import Theorems.hex_72.hex_a4.Thm_GlobalTheory_SiegelComparison_exists_int_mul_mem
import Theorems.hex_e8.hex_3d.Thm_GlobalTheory_SiegelComparison_exists_levelImage
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_ff.hex_5c.Thm_GlobalTheory_SiegelComparison_exists_square
import Theorems.hex_03.hex_36.Thm_GlobalTheory_SiegelComparison_section_comp
import Theorems.hex_68.hex_73.Thm_GlobalTheory_SiegelDataPull_siegData_pull
import Theorems.hex_a6.hex_2e.Thm_GlobalTheory_etale_and_surjective_of_densePart_mono_finiteEtale
import Theorems.hex_9e.hex_dd.Thm_GlobalTheory_etale_coeff_adjoin_zeta
import Theorems.hex_79.hex_b7.Thm_GlobalTheory_isIso_stalkMap_of_flat_of_surjectiveOnStalks
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.AbelianLocusCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem levelMap_etale (hL : Out.Laws) (hL₂ : Out.Laws2) (hL₃ : Out.Laws3) (Xo : ∀ l : Level H, Moduli D l)
    (hN : ToroidalLevelCompatibility (H := H) (D := D)) {l l₁ : Level H} (hd : l.Dvd l₁) (c : Coeff l) (c₁ : Coeff l₁) (hc : c.F ≤ c₁.F)
    (o : Obj D l (baseKA l)
      (pullback.fst (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ (Xo l).s))
    (m0 : ObjMap o (Xo l).univ (pullback.fst _ _))
    (o₁ : Obj D l₁ (baseKA l₁)
      (pullback.fst (Xo l₁).s (spMap (IntermediateField.inclusion c₁.le).toRingHom) ≫ (Xo l₁).s))
    (m₁ : ObjMap o₁ (Xo l₁).univ (pullback.fst _ _)) [IsReduced ((Xo l₁).XF c₁)]
    (r : (Xo l₁).XF c₁ ⟶ (Xo l).XF c) (ν : SABMap o₁.t o.t r) (hν : LevComp o₁ o r ν)
    (hr : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc).toRingHom) :
    Etale (pullback.lift r _ hr) ∧ Surjective (pullback.lift r _ hr) := by
  obtain ⟨k, r', ν', hr', hk, hν', -, het, hsur⟩ :=
    LevelMapField.exists_levelMap hL hL₂ hL₃ E H D Xo hN l l₁ c₁ o₁ m₁ hd
  have ek : k = (IntermediateField.inclusion hc).toRingHom.comp (IntermediateField.inclusion c.le).toRingHom :=
    RingHom.ext fun x => Subtype.ext (hk x)
  subst ek
  obtain ⟨v, hv⟩ := LevelCover.sab_comp ν m0.toSABMap rfl
  have hr'' : (r ≫ pullback.fst _ _) ≫ (Xo l).s = r' ≫ (Xo l).s := by
    rw [hr', Category.assoc, pullback.condition, ← Category.assoc, hr, spMap_comp, Category.assoc]
  have e : r ≫ pullback.fst _ _ = r' :=
    (LevUniq.map_to_univ_unique hL hL₂ hL₃ E H D l l₁ (Xo l) _ _ _ _ o₁ _ _ v ν' inferInstance hr''
      ⟨fun a => by rw [hv, ← Category.assoc, hν.1 a, Category.assoc, m0.eta a, Category.assoc],
        fun a => by rw [hv, ← Category.assoc, hν.2 a, Category.assoc, m0.etaA a, Category.assoc]⟩ hν').1
  have P := (IsPullback.of_hasPullback (pullback.snd (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom))
    (spMap (IntermediateField.inclusion hc).toRingHom)).paste_horiz (IsPullback.of_hasPullback _ _)
  rw [← spMap_comp] at P
  have e' : pullback.lift r _ hr = pullback.lift r' _ hr' ≫ P.isoPullback.inv := by
    rw [Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, P.isoPullback_hom_fst, pullback.lift_fst, pullback.lift_fst_assoc, e]
    · rw [Category.assoc, P.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd]
  rw [e']
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.AbelianLocusCover
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.AbelianLocusCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem abelianLocus_finite_etale : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (l₁ : Level H) (c₁ : Coeff l₁) (O₁ : Type) [CommRing O₁] (β₁ : O₁ →+* c₁.F) (Y₁ : Model (Xo l₁) c₁ β₁) (b : O →+* O₁) (π : Y₁.X ⟶ Y.X) (N : ℕ), IsDedFrac β → IsDedFrac β₁ → IsInc (c.F.val.toRingHom.comp β) (c₁.F.val.toRingHom.comp β₁) b → Etale (spMap b) → (∃ n e : ℕ, n.Prime ∧ IsUnit (n : O) ∧ N = n ^ e) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c.F ≤ c₁.F → (∀ x : c₁.F, ∃ (y : O₁) (z : O), z ≠ 0 ∧ x * β₁ (b z) = β₁ y) → AbOpen Y.t.G → IsTransition Y Y₁ b π → ∀ (U : Y.X.Opens) (U₁ : Y₁.X.Opens), (U : Set Y.X) = abLocus Y.t.G → (U₁ : Set Y₁.X) = abLocus Y₁.t.G → ∃ e : U₁.toScheme ⟶ pullback (U.ι ≫ Y.s) (spMap b), e ≫ pullback.fst _ _ ≫ U.ι = U₁.ι ≫ π ∧ e ≫ pullback.snd _ _ = U₁.ι ≫ Y₁.s ∧ IsFinite e ∧ Etale e ∧ Surjective e := by
  intro hL hL₂ hL₃ E _ _ _ H D Xo hN l c O _ β Y l₁ c₁ O₁ _ β₁ Y₁ b π N hβ hβ₁ hinc het ⟨n, ε, hn, hu, hNe⟩ hM hMb hA
    hc hden ⟨U', hU', hpr⟩ ⟨π', mu, r, hπ₁, hπ₂, hfin, hj, hl₁, hl₂⟩ U U₁ hU hU₁
  obtain rfl : U' = U := SetLike.coe_injective (hU'.trans hU.symm)
  obtain ⟨nY, mβ, mj, jU, ejU, _, _, _, _⟩ := exists_densePart Y hβ U' hU
  obtain ⟨nY₁, mβ₁, -, jU₁, ejU₁, p₁, p₂, p₃, p₄⟩ := exists_densePart Y₁ hβ₁ U₁ hU₁
  have hUU : π ⁻¹ᵁ U' = U₁ := by
    ext x
    rw [hU₁]
    refine Iff.trans ?_ (abLocus_pullback abLocusOne Y.t.semi mu.cart.1 x)
    rw [← hU]
    exact Iff.rfl
  subst hUU
  have := IsNormalScheme.of_pred Y.normal
  have := IsNormalScheme.of_pred Y₁.normal

  let inc : c.F →+* c₁.F := (IntermediateField.inclusion hc).toRingHom
  have hinc' : β₁.comp b = inc.comp β := RingHom.ext fun x => Subtype.ext (hinc x)
  have hinc'' : spMap β₁ ≫ spMap b = spMap inc ≫ spMap β := by rw [← spMap_comp, ← spMap_comp, hinc']
  have R : IsPullback (spMap β₁) (spMap inc) (spMap b) (spMap β) := by
    letI := β.toAlgebra
    letI := β₁.toAlgebra
    have := hβ.2.2
    have := hβ₁.2.2
    exact isPullback_fraction b inc hinc' hden
  have hs : π ≫ Y.s = Y₁.s ≫ spMap b := by
    rw [← hπ₁, ← hπ₂, Category.assoc, Category.assoc, pullback.condition]
  have hr : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap inc := by
    rw [← cancel_mono (spMap β), Category.assoc, ← Y.j_s, ← Category.assoc, ← hj, Category.assoc, hs,
      ← Category.assoc, Y₁.j_s, Category.assoc, Category.assoc, hinc'']

  have w : (π ∣_ U') ≫ U'.ι ≫ Y.s = ((π ⁻¹ᵁ U').ι ≫ Y₁.s) ≫ spMap b := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hs, Category.assoc]
  let e : (π ⁻¹ᵁ U').toScheme ⟶ pullback (U'.ι ≫ Y.s) (spMap b) := pullback.lift _ _ w
  have e₁ : e ≫ pullback.fst _ _ = π ∣_ U' := pullback.lift_fst _ _ _
  have e₂ : e ≫ pullback.snd _ _ = (π ⁻¹ᵁ U').ι ≫ Y₁.s := pullback.lift_snd _ _ _
  have hef : IsFinite e := by
    let κ : pullback (U'.ι ≫ Y.s) (spMap b) ⟶ pullback Y.s (spMap b) :=
      pullback.lift (pullback.fst _ _ ≫ U'.ι) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
    have k₁ : κ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ U'.ι := pullback.lift_fst _ _ _
    have k₂ : κ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have Q : IsPullback (pullback.fst (U'.ι ≫ Y.s) (spMap b)) κ U'.ι (pullback.fst Y.s (spMap b)) :=
      IsPullback.of_bot (by rw [k₂]; exact IsPullback.of_hasPullback _ _) k₁.symm (IsPullback.of_hasPullback _ _)
    have Q' : IsPullback e (π ⁻¹ᵁ U').ι κ π' := by
      refine IsPullback.of_right (by rw [e₁, hπ₁]; exact isPullback_morphismRestrict π U') ?_ Q
      apply pullback.hom_ext
      · rw [Category.assoc, k₁, ← Category.assoc, e₁, Category.assoc, hπ₁, morphismRestrict_ι]
      · rw [Category.assoc, k₂, e₂, Category.assoc, hπ₂]
    exact MorphismProperty.of_isPullback Q'.flip hfin
  refine ⟨e, by rw [← Category.assoc, e₁, morphismRestrict_ι], e₂, hef, ?_⟩

  have hjs : jU ≫ U'.ι ≫ Y.s = pullback.snd _ _ ≫ spMap β := by rw [← Category.assoc, ejU, Y.j_s]
  let sF := pullback.snd (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom)
  let j : pullback sF (spMap inc) ⟶ pullback (U'.ι ≫ Y.s) (spMap b) :=
    pullback.lift (pullback.fst _ _ ≫ jU) (pullback.snd _ _ ≫ spMap β₁)
      (by rw [Category.assoc, hjs, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hinc''])
  have j₁ : j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ jU := pullback.lift_fst _ _ _
  have j₂ : j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap β₁ := pullback.lift_snd _ _ _
  have J : IsPullback j (pullback.fst sF (spMap inc)) (pullback.fst (U'.ι ≫ Y.s) (spMap b)) jU :=
    IsPullback.of_right (by rw [j₂, hjs]; exact (IsPullback.of_hasPullback sF (spMap inc)).flip.paste_horiz R) j₁
      (IsPullback.of_hasPullback _ _).flip
  obtain ⟨q₁, q₂, q₃, q₄⟩ := densePart_of_isPullback J (pullback.fst (U'.ι ≫ Y.s) (spMap b)).isOpenMap
  have := isNormalScheme_of_smooth (pullback.fst (U'.ι ≫ Y.s) (spMap b))
  have : IsLocallyNoetherian (pullback (U'.ι ≫ Y.s) (spMap b)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (U'.ι ≫ Y.s) (spMap b))

  obtain ⟨mm, hmm⟩ := LevelCover.sab_comp Y₁.m mu hj
  obtain ⟨ν, hν⟩ := LevelCover.sab_cancel Y.m mm r rfl
  have lev : LevComp Y₁.oF Y.oF r ν :=
    ⟨fun a => LevelCover.sec_cancel ν Y.m _ _ (by rw [hν, hmm]; exact hl₁ a),
      fun a => LevelCover.sec_cancel ν Y.m _ _ (by rw [hν, hmm]; exact hl₂ a)⟩
  have : IsReduced ((Xo l₁).XF c₁) := by
    have := isIso_stalkMap_of_flat_of_surjectiveOnStalks jU₁
    have := IsNormalScheme.of_isIso_stalkMap jU₁
    exact IsNormalScheme.isReduced
  obtain ⟨t₁, t₂⟩ := levelMap_etale hL hL₂ hL₃ Xo hN ⟨by rw [hM], hMb.le, by rw [hA]; exact Nat.dvd_lcm_left _ _⟩
    c c₁ hc Y.oF Y.m0 Y₁.oF Y₁.m0 r ν lev hr
  let e₀ : (Xo l₁).XF c₁ ⟶ pullback sF (spMap inc) := pullback.lift r _ hr
  have f₁ : e₀ ≫ pullback.fst _ _ = r := pullback.lift_fst _ _ _
  have f₂ : e₀ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsq : jU₁ ≫ e = e₀ ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc, e₁, Category.assoc, j₁, ← Category.assoc, f₁, ← cancel_mono U'.ι, Category.assoc,
        morphismRestrict_ι, ← Category.assoc, ejU₁, hj, Category.assoc, ejU]
    · rw [Category.assoc, e₂, Category.assoc, j₂, ← Category.assoc, ejU₁, Y₁.j_s, ← Category.assoc, f₂]

  obtain ⟨v, A', hA', hAv⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₁.A_pos.ne' n hn.ne_one
  have hco : A'.Coprime (l₁.A / l.A) := by
    have hd : l₁.A / l.A ∣ n ^ ε := by
      rw [← hNe, hA]
      refine Nat.dvd_of_mul_dvd_mul_left l.A_pos ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)]
      exact Nat.lcm_dvd_mul _ _
    exact (((Nat.Prime.coprime_iff_not_dvd hn).2 hA').symm.pow_right ε).coprime_dvd_right hd
  have hpow : ∀ (k : ℕ) a, Y₁.oF.etaA (k • a) = Y₁.oF.etaA a ^ k := by
    intro k a
    induction k with
    | zero =>
      have h0 := Y₁.oF.etaA_ker 0
      rw [smul_zero] at h0
      rw [zero_smul, pow_zero, h0]
    | succ k ih => rw [succ_nsmul, Y₁.oF.etaA_add, ih, pow_succ]
  have := D.fin
  have := D.proj
  have : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  have : Module.Flat ℤ D.La := Module.Flat.trans ℤ (𝓞 E) D.La
  have hbase : (e₀ ≫ j) ≫ pullback.fst _ _ ≫ U'.ι = r ≫ Y.j := by
    rw [Category.assoc, ← Category.assoc j, j₁, Category.assoc, ejU, ← Category.assoc, f₁]
  have hprop : IsProper (pullback.snd Y.t.G.hom (pullback.fst (U'.ι ≫ Y.s) (spMap b) ≫ U'.ι)) := by
    have hp := (IsPullback.of_hasPullback (Y.t.G.hom ∣_ U') (pullback.fst (U'.ι ≫ Y.s) (spMap b))).paste_horiz
      (isPullback_morphismRestrict Y.t.G.hom U').flip
    rw [← hp.isoPullback_inv_snd]
    infer_instance
  have hunit : IsUnit ((n ^ v : ℕ) : Γ(pullback (U'.ι ≫ Y.s) (spMap b), ⊤)) := by
    have h := (hu.pow v).map ((pullback.snd (U'.ι ≫ Y.s) (spMap b) ≫ spMap b).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom)
    rwa [← Nat.cast_pow, map_natCast] at h
  obtain ⟨Z, p, i, z₁, z₂, z₃, z₄⟩ := exists_torsion_cover Y.t.G Y.t.semi Y₁.oF.t.G
    (pullback.fst (U'.ι ≫ Y.s) (spMap b) ≫ U'.ι) (e₀ ≫ j) mm.φ (by rw [hbase]; exact mm.cart) hprop (n ^ v) hunit
    D.La (fun a => Y₁.oF.etaA (A' • a)) (fun a a' => by rw [smul_add, Y₁.oF.etaA_add])
    (fun a => by rw [← hpow, smul_smul, ← hAv, Y₁.oF.etaA_ker])
  have hi : Mono i := by
    refine mono_of_points i p e₀ j z₃ fun k _ y y' hy => ?_
    have h₀ : y ≫ e₀ = y' ≫ e₀ := by
      rw [← cancel_mono j, Category.assoc, Category.assoc, ← z₃, ← Category.assoc, hy, Category.assoc]
    have h₁ : y ≫ r = y' ≫ r := by rw [← f₁, ← Category.assoc, h₀, Category.assoc]
    refine points_eq (Xo l₁) c₁ Y₁.oF Y₁.m0 mm y y' (by rw [← Category.assoc, h₁, Category.assoc])
      (by rw [← f₂, ← Category.assoc, h₀, Category.assoc]) hco (fun a => ?_) (fun a => ?_) (fun a => ?_)
    · have h := hl₁ a
      rw [hM, Nat.div_self (lt_of_lt_of_le (by norm_num) l.three_le), pow_one] at h
      rw [hmm, h, ← Category.assoc, h₁, Category.assoc]
    · rw [← hpow]
      exact z₄ _ y y' hy a
    · rw [hmm, hl₂ a, ← Category.assoc, h₁, Category.assoc]
  exact GlobalTheory.etale_and_surjective_of_densePart_mono_finiteEtale _ _ _ _ Z j jU₁ e e₀ p i (IsNormalScheme.pred _) (IsNormalScheme.pred _) q₁ q₂ q₃ q₄
    p₁ p₂ p₃ p₄ hef hsq z₁ z₂ z₃ t₂ t₁ hi
end GlobalTheory.AbelianLocusCover
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
namespace GlobalTheory.AbelianLocusMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem exists_finite_map : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (b : RZ H n N →+* O) (U : Y.X.Opens), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l → N ∣ l.A → (n * l₀.M : O) ∈ Set.range (Units.val : Oˣ → O) → IsDedFrac β → IsInc (RZ H n N).subtype (c.F.val.toRingHom.comp β) b → Raises B Y → (U : Set Y.X) = abLocus Y.t.G → ∃ (f : U.toScheme ⟶ T.MM) (hf : f ≫ T.sM = (U.ι ≫ Y.s) ≫ spMap b) (tU : SAB H U.toScheme) (m₁ : SABMap tU Y.t U.ι) (m₂ : SABMap tU T.tM f), IsFinite (pullback.lift f _ hf) ∧ ∀ (x : D.La) (j' : (Xo l).XF c ⟶ U.toScheme) (y : (Xo l).XF c ⟶ tU.G.left), j' ≫ U.ι = Y.j → y ≫ m₁.φ = (Y.oF.etaA x ^ (l.A / N)).left ≫ Y.m.φ → y ≫ m₂.φ = j' ≫ f ≫ (T.lev x).left := by
  intro L₁ L₂ L₃ E _ _ _ H D Xo n N T hN l₀ B l c O _ β Y b U _ _ hd hNA _ hβ hb hR hU
  obtain ⟨g, hg, mu, r', hfin, hj, hlevel⟩ := exists_map_top L₁ L₂ L₃ hN B Y b hd hNA hβ hb hR
  have hUeq : U = g ⁻¹ᵁ T.U := by
    apply TopologicalSpace.Opens.ext
    rw [hU]
    ext x
    show x ∈ abLocus Y.t.G ↔ g x ∈ (T.U : Set T.Z)
    rw [T.U_eq]
    exact (abLocus_pullback abLocusOne T.t.semi mu.cart.1 x).symm
  subst hUeq
  have hpb := isPullback_morphismRestrict g T.U
  have hι : (g ∣_ T.U) ≫ T.U.ι = (g ⁻¹ᵁ T.U).ι ≫ g := morphismRestrict_ι g T.U
  have hf : ((g ∣_ T.U) ≫ T.u) ≫ T.sM = ((g ⁻¹ᵁ T.U).ι ≫ Y.s) ≫ spMap b := by
    simp only [Category.assoc]
    rw [T.u_over, ← Category.assoc (g ∣_ T.U), hι, Category.assoc, hg]
  have w₁ : (g ∣_ T.U) ≫ T.U.ι ≫ T.s = ((g ⁻¹ᵁ T.U).ι ≫ Y.s) ≫ spMap b := by
    rw [← Category.assoc (g ∣_ T.U), hι]
    simp only [Category.assoc]
    rw [hg]
  have h₁ := isFinite_lift_restrict hpb Y.s T.s (spMap b) hg w₁ hfin
  have w₂ : T.u ≫ T.sM = (T.U.ι ≫ T.s) ≫ 𝟙 _ := by rw [Category.comp_id, T.u_over]
  have h₂ : IsFinite (pullback.lift T.u (T.U.ι ≫ T.s) w₂) := by
    have e : pullback.lift T.u (T.U.ι ≫ T.s) w₂ = T.u ≫ inv (pullback.fst T.sM (𝟙 _)) := by
      rw [IsIso.eq_comp_inv, pullback.lift_fst]
    rw [e]
    have _ := T.u_fin
    infer_instance
  have hfinal := isFinite_lift_comp (g ∣_ T.U) T.u ((g ⁻¹ᵁ T.U).ι ≫ Y.s) (T.U.ι ≫ T.s) T.sM (spMap b) (𝟙 _)
    (spMap b) (Category.comp_id _) w₁ w₂ hf h₁ h₂
  have hcp : Out.CubePullSt := by
    first
    | exact L₁.cubePull
    | exact L₂.cubePull
    | exact L₃.cubePull
  have key : ∃ tU : SAB H (g ⁻¹ᵁ T.U).toScheme, Nonempty (SABMap tU Y.t (g ⁻¹ᵁ T.U).ι) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull hcp (g ⁻¹ᵁ T.U).ι Y.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨tU, ⟨m₁⟩⟩ := key
  obtain ⟨n₁, hn₁⟩ := GlobalTheory.LevelCover.sab_comp m₁ mu rfl
  obtain ⟨m', hm'⟩ := GlobalTheory.LevelCover.sab_cancel T.mU n₁ (g ∣_ T.U) hι
  obtain ⟨m₂, hm₂⟩ := GlobalTheory.LevelCover.sab_comp m' T.mM rfl
  refine ⟨(g ∣_ T.U) ≫ T.u, hf, tU, m₁, m₂, hfinal, ?_⟩
  intro x j' y hj' hy
  have hKmem : ∀ z ∈ RZ H n N, z ∈ KA B.l₁ := by
    intro z hz
    have hrt : H.rt0 ∈ KA B.l₁ := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hze : zeta N ∈ KA B.l₁ := by
      have e : zeta N = zeta B.l₁.A := by rw [B.A_eq]
      rw [e]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
    have h2 : (2 : ℂ) ∈ KA B.l₁ := by simp
    refine (Subring.closure_le (t := (KA B.l₁).toSubalgebra.toSubring)).2 ?_ hz
    intro w hw
    rcases hw with h | h | h
    · rw [h]
      show (1 + H.rt0) / 2 ∈ KA B.l₁
      exact div_mem (add_mem (one_mem _) hrt) h2
    · rw [h]
      show (n : ℂ)⁻¹ ∈ KA B.l₁
      exact inv_mem (natCast_mem _ n)
    · rw [Set.mem_singleton_iff.1 h]
      show zeta N ∈ KA B.l₁
      exact hze
  let β' : RZ H n N →+* KA B.l₁ := (RZ H n N).subtype.codRestrict (KA B.l₁) (fun z => hKmem z z.2)
  obtain ⟨W, fW, hW, -, -, hfa, -⟩ := T.fin B.l₁ B.A_eq β' (fun _ => rfl)
  have hrange : Set.range (T.a B.l₁ B.A_eq) ⊆ Set.range T.U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, T.U_eq, ← hfa]
    have h1 : W.ι (fW z) ∈ Set.range W.ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι, hW] at h1
    exact h1
  let a' := IsOpenImmersion.lift T.U.ι (T.a B.l₁ B.A_eq) hrange
  have ha' : a' ≫ T.U.ι = T.a B.l₁ B.A_eq := IsOpenImmersion.lift_fac _ _ _
  have hsec : ∀ {S : Scheme.{0}} {G : Over S} (z : 𝟙_ (Over S) ⟶ G), z.left ≫ G.hom = 𝟙 S :=
    fun z => Over.w z
  have hy'w : (((Xo B.l₁).univ.etaA x).left ≫ (T.m B.l₁ B.A_eq).φ) ≫ T.t.G.hom = a' ≫ T.U.ι := by
    rw [ha', Category.assoc, (T.m B.l₁ B.A_eq).cart.1.w, ← Category.assoc, hsec]
    exact Category.id_comp _
  let y' := T.mU.cart.1.lift _ _ hy'w
  have hy'1 : y' ≫ T.mU.φ = ((Xo B.l₁).univ.etaA x).left ≫ (T.m B.l₁ B.A_eq).φ :=
    T.mU.cart.1.lift_fst _ _ _
  have hy'2 : y' ≫ T.tU.G.hom = a' := T.mU.cart.1.lift_snd _ _ _
  have hlev := T.lev_eq B.l₁ B.A_eq a' x y' ha' hy'1
  have hYj : Y.j = Y.jQ ≫ pullback.fst _ _ := rfl
  have hyj : y ≫ tU.G.hom = j' := by
    rw [← cancel_mono (g ⁻¹ᵁ T.U).ι, Category.assoc, ← m₁.cart.1.w, ← Category.assoc y, hy, hj', hYj,
      Category.assoc, Y.m.cart.1.w, ← Category.assoc (Y.oF.etaA x ^ (l.A / N)).left, hsec]
    exact Category.id_comp _
  have hja : j' ≫ (g ∣_ T.U) = r' ≫ a' := by
    rw [← cancel_mono T.U.ι, Category.assoc, hι, ← Category.assoc j', hj', hj, Category.assoc, ha']
  have hym : y ≫ m'.φ = r' ≫ y' := by
    apply T.mU.cart.1.hom_ext
    · rw [Category.assoc, hm', hn₁, ← Category.assoc y, hy, Category.assoc, hlevel x, Category.assoc r', hy'1]
    · rw [Category.assoc, m'.cart.1.w, ← Category.assoc y, hyj, hja, Category.assoc r', hy'2]
  rw [hm₂, ← Category.assoc y, hym, Category.assoc r', hlev]
  simp only [Category.assoc]
  rw [← Category.assoc j', hja, Category.assoc]
end GlobalTheory.AbelianLocusMap
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.SiegelComparison
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
theorem siegelCompare : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ p : ℕ, p.Prime → p ≠ n → n.Prime → (∃ e, N = n ^ e) → ∃ Ag : SiegelFamily (Module.finrank ℚ E / 2 * (D.p + D.q)) p N, ∀ (W : ValuationSubring ℂ) (l₀ : Level H) (B : BaseModel T l₀) (l l₁ : Level H) (c : Coeff l) (c₁ : Coeff l₁) (Y : Model (Xo l) c (c.V W).subtype) (Y₁ : Model (Xo l₁) c₁ (c₁.V W).subtype) (b : c.V W →+* c₁.V W) (z : ZP p N →+* c₁.V W) (π : Y₁.X ⟶ Y.X), (p : ℂ) ∈ W.nonunits → IsPrimeToPart l₀ l p → n.Coprime l.M → IsIncl b → (∀ x, (((z x : c₁.V W) : c₁.F) : ℂ) = (x : ℂ)) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c₁.F = c.F ⊔ IntermediateField.adjoin ℚ {zeta N} → Raises B Y → Raises B Y₁ → IsTransition Y Y₁ b π → SiegelCompare Y Y₁ b π Ag z := by
  intro L₁ L₂ L₃ E _ _ _ H D Xo n N T hN₁ p hp hpn hn ⟨e, hN⟩
  obtain ⟨Ag, bas, hbas, hs⟩ := T.sieg p hp hpn
  refine ⟨Ag, fun W l₀ B l l₁ c c₁ Y Y₁ b z π hW hl₀ _ hb hz hM hMb hA hF hR hR₁ htr U U₁ hU hU₁ => ?_⟩
  have hnp : n.Coprime p := (Nat.coprime_primes hn hp).2 hpn.symm
  have hNp : N.Coprime p := hN ▸ hnp.pow_left e
  have hN0 : 0 < N := hN ▸ pow_pos hn.pos e
  obtain ⟨ded, unit, -⟩ := (CoeffRings.coeff_isDedFrac E H l c).2.2.2 p W hp hW
  obtain ⟨ded₁, unit₁, rz₁⟩ := (CoeffRings.coeff_isDedFrac E H l₁ c₁).2.2.2 p W hp hW
  refine ⟨?_, ?_⟩
  · have ab : AbOpen Y.t.G := by
      obtain ⟨_, r, ν, -, -, ⟨a⟩⟩ := hR
      exact (good_pullback L₃.gtBaseChange E H _ _ B.C.t Y.t a.π a.mu B.good).1
    refine AbelianLocusCover.abelianLocus_finite_etale L₁ L₂ L₃ E H D Xo hN₁ l c _ _ Y l₁ c₁ _ _ Y₁ b π N ded ded₁ hb
      (etale_coeff_adjoin_zeta E H l l₁ c c₁ p N W hp hW hNp hN0 hF b hb) ⟨n, e, hn, unit n hnp, hN⟩ hM hMb hA
      (hF ▸ le_sup_left) (fun x => ?_) ab htr U U₁ hU hU₁
    have := c₁.fin
    have := ded.2.1
    obtain ⟨m, y, hm, h⟩ := exists_int_mul_mem (c₁.V W) x
    exact ⟨y, m, Int.cast_ne_zero.2 hm, by rw [map_intCast, map_intCast]; exact h⟩
  obtain ⟨hd, hcop, -⟩ := (primeToPart_spec E H p hp).2.1 l l₀ hl₀
  obtain ⟨b', hb'⟩ := rz₁ n N hnp hN0
    (hF ▸ (le_sup_right : _ ≤ c.F ⊔ IntermediateField.adjoin ℚ {zeta N}) (IntermediateField.mem_adjoin_simple_self ℚ _))
  obtain ⟨f, hf, tU, m₁, m₂, hfin, hlev⟩ := AbelianLocusMap.exists_finite_map L₁ L₂ L₃ E H D Xo n N T hN₁ l₀ B l₁ c₁ _ _
    Y₁ b' U₁ hn.pos ⟨e, hN ▸ dvd_rfl⟩ ⟨hM ▸ hd.1, hMb ▸ hd.2.1, hA ▸ hd.2.2.trans (Nat.dvd_lcm_left _ _)⟩
    (hA ▸ Nat.dvd_lcm_right _ _) (by
      have := unit₁ (n * l₀.M) (Nat.Coprime.mul_left hnp hcop)
      rw [Nat.cast_mul] at this
      exact this) ded₁ hb' hR₁ hU₁
  obtain ⟨f', hf₁, hf₂, hfin⟩ : ∃ f' : U₁.toScheme ⟶ pullback T.sM (spMap b'),
      f' ≫ pullback.fst _ _ = f ∧ f' ≫ pullback.snd _ _ = U₁.ι ≫ Y₁.s ∧ IsFinite f' :=
    ⟨_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, hfin⟩
  obtain ⟨tT, ⟨mT⟩⟩ := exists_pull L₃.cubePull (pullback.fst T.sM (spMap b')) T.tM
  choose levT hlevT using fun x => exists_section mT _ (comp_section (pullback.fst T.sM (spMap b')) (T.lev x))
  choose lev' hlev' using fun x => exists_section m₂ _ (comp_section f (T.lev x))
  obtain ⟨ν', hν'⟩ := exists_cancel mT m₂ f' hf₁
  obtain ⟨w, hw, w₁, w₂⟩ := hs _ (c₁.F.val.toRingHom.comp (c₁.V W).subtype) z b'
    (Subtype.val_injective.comp Subtype.val_injective) hz hb' _ _ _ tT mT levT (IsPullback.of_hasPullback _ _) hlevT
  have hw' : w ≫ pullback.snd _ _ = pullback.snd T.sM (spMap b') := by
    obtain ⟨_, _, _, -, -, -, -, h, -⟩ := hw
    exact h
  have hd := GlobalTheory.SiegelDataPull.siegData_pull E H D _ _ _ _ f' tT tU ν' levT lev' _ p N Ag z bas w (fun x =>
    eq_comp_section mT f' _ _ _ (hlevT x)
      (((Category.assoc _ _ _).trans (congrArg ((lev' x).left ≫ ·) hν')).trans ((hlev' x).trans
        ((congrArg (· ≫ (T.lev x).left) hf₁.symm).trans (Category.assoc _ _ _))))
      (section_comp ν' _)) hw
  rw [hf₂, SiegData, Category.assoc U₁.ι] at hd
  obtain ⟨o, φ, φ₂, o₁, o₂, o₃, o₄, o₅, o₆⟩ := hd
  obtain ⟨q, q₁, q₂⟩ := exists_square m₁
  refine ⟨bas, f' ≫ w, o, φ ≫ m₁.φ, φ₂ ≫ q, hbas, (o₁.comp m₁.cart).congr (Category.id_comp _) rfl, ⟨?_, ?_⟩,
    LBIso.trans o.isLB (pull_isLB (DVR.linComb_isLB _ tU.PP.isLB _ _) _) (pull_isLB (DVR.linComb_isLB _ Y₁.t.PP.isLB _ _) _)
      o₃ (q₂ _ φ₂), fun u j' hj' => ?_, o₅, o₆, inferInstance, fun hM' => ?_⟩
  · rw [Category.assoc, q₁.1, reassoc_of% o₂.1]
  · rw [Category.assoc, q₁.2, reassoc_of% o₂.2]
  · obtain ⟨ν₀, hν₀⟩ := exists_cancel m₁ Y₁.m j' hj'
    have a₁ : ((Y₁.oF.etaA (bas u) ^ (l₁.A / N)).left ≫ ν₀.φ) ≫ m₁.φ =
        (Y₁.oF.etaA (bas u) ^ (l₁.A / N)).left ≫ Y₁.m.φ :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hν₀)
    have a₂ := eq_comp_section m₂ j' _ _ _ (hlev' (bas u)) (hlev (bas u) j' _ hj' a₁) (section_comp ν₀ _)
    refine Eq.trans ?_ a₁
    rw [a₂, ← o₄]
    exact ((Category.assoc _ _ _).trans (congrArg (j' ≫ ·) (Category.assoc _ _ _))).symm
  · have : Module.Free ℤ D.La := Module.Free.of_equiv bas
    have : Module.Finite ℤ D.La := Module.Finite.equiv bas
    have := Ag.qc
    have : Smooth Ag.s := @SmoothOfRelativeDimension.smooth _ _ _ Ag.s Ag.smooth
    have : LocallyOfFiniteType (pullback.snd T.sM (spMap b')) := by rw [← hw']; infer_instance
    have : QuasiCompact (pullback.snd T.sM (spMap b')) := by rw [← hw']; infer_instance
    have hc : l.M'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hM').symm
    have hc' : (l₁.M * l₁.A).Coprime p := by
      rw [hM, hA]
      exact Nat.Coprime.mul_left (hc.coprime_dvd_left (Nat.dvd_lcm_left _ _))
        ((Nat.Coprime.mul_left (hc.coprime_dvd_left (Nat.dvd_lcm_right _ _)) hNp).coprime_dvd_left
          (Nat.lcm_dvd_mul _ _))
    obtain ⟨XX, u, i, V, t, m, η', ηA', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃⟩ :=
      exists_levelImage L₁ L₂ L₃ Y₁ ded₁ U₁ hU₁ (unit₁ _ hc') (pullback.snd T.sM (spMap b')) tT
        (MorphismProperty.of_isPullback (P := @IsProper) mT.cart.1 T.MM_ab) f' hf₂ tU m₁ ν'
    exact ⟨XX, u, i ≫ w, V, t, tU, m₁, m, η', ηA', by rw [reassoc_of% a₁], a₂, a₃, a₄, a₅, a₆, a₇, a₈,
      by rw [Category.assoc, hw']; exact a₉, inferInstance,
      MorphismProperty.comp_mem @FormallyUnramified _ _ b₂ w₂, b₃⟩
end GlobalTheory.SiegelComparison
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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ p : ℕ, p.Prime → p ≠ n → n.Prime → (∃ e, N = n ^ e) → ∃ Ag : SiegelFamily (Module.finrank ℚ E / 2 * (D.p + D.q)) p N, ∀ (W : ValuationSubring ℂ) (l₀ : Level H) (B : BaseModel T l₀) (l l₁ : Level H) (c : Coeff l) (c₁ : Coeff l₁) (Y : Model (Xo l) c (c.V W).subtype) (Y₁ : Model (Xo l₁) c₁ (c₁.V W).subtype) (b : c.V W →+* c₁.V W) (z : ZP p N →+* c₁.V W) (π : Y₁.X ⟶ Y.X), (p : ℂ) ∈ W.nonunits → IsPrimeToPart l₀ l p → n.Coprime l.M → IsIncl b → (∀ x, (((z x : c₁.V W) : c₁.F) : ℂ) = (x : ℂ)) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c₁.F = c.F ⊔ IntermediateField.adjoin ℚ {zeta N} → Raises B Y → Raises B Y₁ → IsTransition Y Y₁ b π → SiegelCompare Y Y₁ b π Ag z := by
  first | exact @GlobalTheory.SiegelComparison.siegelCompare | exact GlobalTheory.SiegelComparison.siegelCompare | (intros; apply GlobalTheory.SiegelComparison.siegelCompare <;> assumption)
