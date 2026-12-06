-- Prove2me | solution 1 for GlobalTheory.Ex.Trait.hasArcData_at_trait
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:03:53.889623+00:00
-- url     : https://prove2.me/submissions/dcb592fc-ca13-4562-a006-1c033cc936aa

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExt
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeriesStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPointsStatement
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LiftValuationIntegralNormStatement
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_66.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTripleStatement
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRigidifiedIso
import Definitions.hex_fc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamilyFibreEqUniformisedPullbackGenericFibreStatement
import Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissibleStatement
import Definitions.hex_71.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRExtensionTorsionRationalStatement
import Definitions.hex_fe.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsionStatement
import Definitions.hex_bf.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsomorphismValuesCocycleEqBundleIsoValueStatement
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoCommActionAbelianPartTorsionStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianPullbackLineBundleStatement
import Definitions.hex_c7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelIsoOfValuedAgreementOverFieldStatement
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsMatchOfLevelGeFourStatement
import Definitions.hex_fa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLeStatement
import Definitions.hex_f1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionValuedFieldTwistedUniformisationStatement
import Definitions.hex_07.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionOfOneAlgClosedFieldStatement
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_46.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdmissibleBaseOfCompleteDvr
import Theorems.hex_0f.hex_44.Thm_GlobalTheory_Ex_Trait_admissible_base_of_complete_dvr
import Theorems.hex_d8.hex_a8.Thm_GlobalTheory_Ex_Trait_eq_of_generic
import Theorems.hex_46.hex_4e.Thm_GlobalTheory_Ex_Trait_hasArcData_of_model
import Theorems.hex_96.hex_52.Thm_GlobalTheory_Ex_exists_complete_isAlgClosed_cExt
import Theorems.hex_e4.hex_88.Thm_GlobalTheory_T_exists_completeDVR_extension_torsion_rational
import Theorems.hex_83.hex_12.Thm_GlobalTheory_T_exists_linearUniformisation_baseChange_admissible
import Theorems.hex_c1.hex_60.Thm_GlobalTheory_T_family_fibre_eq_uniformised_pullback_generic_fibre
import Theorems.hex_f5.hex_3c.Thm_GlobalTheory_T_moduli_model_ultrametric_points
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
theorem solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] (g : PowerSeries O' →+* R₁) (y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c), Function.Injective g → g.Finite → IsIntegrallyClosed R₁ → RealAt Y a g y₁ → y₁ ≫ Y.j ≫ Y.s = jK R₁ ≫ spMap g ≫ spMap (PowerSeries.C (R := O')) ≫ spMap b → ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], GlobalTheory.LN.CDvr W → ∀ (φ : R₁ →+* W) (gam : FractionRing R₁ →+* FractionRing W), (∀ r, gam (algebraMap R₁ _ r) = algebraMap W _ (φ r)) → ∀ χ : Sp W ⟶ Y.X, spMap gam ≫ y₁ ≫ Y.j = jK W ≫ χ → ¬ IsUnit (φ (g PowerSeries.X)) → ∃ (W' : Type) (_ : CommRing W') (_ : IsDomain W') (_ : IsLocalRing W') (io : W →+* W'), GlobalTheory.LN.CDvr W' ∧ Function.Injective io ∧ io.Finite ∧ Y.HasArcData a (IsLocalRing.maximalIdeal W') (io.comp (φ.comp (g.comp (PowerSeries.C (R := O'))))) (io (φ (g PowerSeries.X))) (spMap io ≫ χ) := by
  intro hV h6 hU hH hT hE hTU E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hB R₁ _ _ g y₁ hg _ _ hR hs W _ _ _ hW φ gam hgam χ hχ hu
  obtain ⟨hL, hL2, hL3, hL4, hL5⟩ := hV.1
  have := hW.1
  have := hW.2.2
  have hφ : Function.Injective φ := fun x y h => IsFractionRing.injective R₁ (FractionRing R₁) (gam.injective (by
    rw [hgam, hgam, h]))
  obtain ⟨C, _, _, _, _, _, -, -, hext⟩ := exists_complete_isAlgClosed_cExt W (FractionRing W)
  have : CharZero C := charZero_of_injective_ringHom (algebraMap (FractionRing W) C).injective
  set f₀ := φ.comp (g.comp (PowerSeries.C (R := O'))) with hf₀
  have inj₀ : Function.Injective f₀ := hφ.comp (hg.comp PowerSeries.C_injective)
  have injW : Function.Injective ((algebraMap (FractionRing W) C).comp (algebraMap W _)) :=
    (algebraMap (FractionRing W) C).injective.comp (IsFractionRing.injective W _)
  have injC : Function.Injective (((algebraMap (FractionRing W) C).comp (algebraMap W _)).comp f₀) := injW.comp inj₀
  letI : Algebra (FractionRing O') C := (IsFractionRing.lift (K := FractionRing O') injC).toAlgebra
  have al₀ : Along f₀ C := fun x => (IsFractionRing.lift_algebraMap injC x).symm
  have hu0 : algebraMap (FractionRing W) C (algebraMap W _ (φ (g PowerSeries.X))) ≠ 0 := fun h =>
    PowerSeries.X_ne_zero (hg (hφ (injW (h.trans (by simp)))))
  have hu1 := hext.2 _ ((IsLocalRing.mem_maximalIdeal _).2 hu)
  obtain ⟨A, r, o, hI, -, hF, hRe⟩ := hR.2 C ((algebraMap (FractionRing W) C).comp gam) (Units.mk0 _ hu0)
    (fun x => (al₀ x).symm.trans (congrArg _ (hgam _).symm)) (fun x => by
      rw [RingHom.comp_apply, hgam]; exact hext.1 _) (congrArg _ (hgam _).symm) hu1
  rw [spMap_comp, Category.assoc] at hF
  have sq : spMap gam ≫ jK R₁ = jK W ≫ spMap φ :=
    (spMap_comp _ gam).symm.trans ((congrArg spMap (RingHom.ext hgam)).trans (spMap_comp φ _))
  obtain ⟨M, f₁, χ₁, m₁, fin₁, al₁, hχ₁, -⟩ := GlobalTheory.T.moduli_model_ultrametric_points hV h6 hU hH hT hE hTU E H D l Xo c W₀ Y C W hW hext
    (FractionRing W) (algebraMap _ C) (fun _ => rfl) (spMap gam ≫ y₁) (f₀.comp b) (by
      have e : spMap (algebraMap (FractionRing W) (FractionRing W)) = 𝟙 _ := Spec.map_id _
      rw [e, Category.id_comp, Category.assoc, hs, reassoc_of% sq, hf₀, spMap_comp, spMap_comp, spMap_comp]
      simp only [Category.assoc]) o hF
  have inj₁ : Function.Injective f₁ := fun x y h => injW ((al₁ x).symm.trans (h ▸ al₁ y))
  obtain ⟨W₂, _, _, _, _, io, hW₂, inj₂, fin₂, loc₂, al₂, ext₂, t₁, t₂⟩ := GlobalTheory.T.exists_completeDVR_extension_torsion_rational hL M.W M.cdv C M.ext 3 (by decide)
    _ _ (𝟙 _) (spMap (f₁.comp f₀)) M.P.D.toPre.P a.D₀.P
  have := hW₂.1
  have := hW₂.2.2
  obtain ⟨t, m₀, P, ψ, gψ⟩ := GlobalTheory.T.exists_linearUniformisation_baseChange_admissible hL hL3 hL4 hL5 E H M.W W₂ _ _ (admissible_base_of_complete_dvr M.cdv) (admissible_base_of_complete_dvr hW₂) io inj₂
    (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit io x hx) M.t M.P
  obtain ⟨m, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m₁ m₀
  have al : Along (io.comp f₁) C := fun x => (al₂ _).trans (al₁ x)
  have inj : Function.Injective ((algebraMap W₂ (FractionRing W₂)).comp (io.comp f₁)) :=
    (IsFractionRing.injective W₂ _).comp (inj₂.comp inj₁)
  let δ : FractionRing W →+* FractionRing W₂ := IsFractionRing.lift inj
  have hδ : ∀ x, δ (algebraMap W _ x) = algebraMap W₂ _ (io (f₁ x)) := IsFractionRing.lift_algebraMap inj
  have sq₂ : spMap δ ≫ jK W = jK W₂ ≫ spMap (io.comp f₁) :=
    (spMap_comp _ δ).symm.trans ((congrArg spMap (RingHom.ext hδ)).trans (spMap_comp _ _))
  have jδ : jFK (R := W₂) C ≫ spMap δ = spMap (algebraMap (FractionRing W) C) :=
    (spMap_comp δ _).symm.trans (congrArg spMap (IsLocalization.ringHom_ext (nonZeroDivisors W) (RingHom.ext fun x =>
      (congrArg (algebraMap (FractionRing W₂) C) (hδ x)).trans (al x))))
  have jio : jFK (R := W₂) C ≫ jK W₂ ≫ spMap io = jFK (R := M.W) C ≫ jK M.W :=
    ((congrArg (_ ≫ ·) (spMap_comp _ _).symm).trans (spMap_comp _ _).symm).trans
      ((congrArg spMap (RingHom.ext fun x => al₂ x)).trans (spMap_comp _ _))
  have hy : (spMap δ ≫ spMap gam ≫ y₁) ≫ Y.j = jK W₂ ≫ spMap (io.comp f₁) ≫ χ := by
    rw [Category.assoc, Category.assoc, hχ, reassoc_of% sq₂]
  have eχ : spMap io ≫ χ₁ = spMap (io.comp f₁) ≫ χ := by
    refine eq_of_generic Y C ?_
    rw [← hy, reassoc_of% jio, hχ₁, Category.assoc (spMap δ), reassoc_of% jδ]
  obtain ⟨φ₀, g₀, l₀, a₀, hA, hM, -⟩ := hF
  have ey : spMap (algebraMap (FractionRing W) C) ≫ spMap gam ≫ y₁ = jFK (R := W₂) C ≫ spMap δ ≫ spMap gam ≫ y₁ := by
    rw [reassoc_of% jδ]
  rw [ey] at g₀ hA hM
  rw [← eχ] at hy
  obtain ⟨φ₂, g₂, l₂, a₂, e₂⟩ := GlobalTheory.T.family_fibre_eq_uniformised_pullback_generic_fibre E H D l Xo c _ _ Y W₂ _ t _ m P C _ (by rw [Category.assoc, hy]) o φ₀ g₀ l₀ a₀
  let M₂ : Mdl o := ⟨W₂, hW₂, ext₂, t, P, φ₂, g₂, l₂, a₂⟩
  refine ⟨W₂, _, _, _, io.comp f₁, hW₂, inj₂.comp inj₁, fin₂.comp fin₁, ?_⟩
  rw [← eχ]
  exact hasArcData_of_model hV h6 hU hH hT hE hTU Y a hB A M₂ ((io.comp f₁).comp f₀) _ hI hRe hu1 (al _).symm
    (fun x => (al _).trans (al₀ x)) m hy e₂ hA hM (t₁ _ ψ (gψ.congr (Category.comp_id _).symm rfl))
    fun B ψ' h => t₂ B ψ' (h.congr (spMap_comp (f₁.comp f₀) io) rfl)
