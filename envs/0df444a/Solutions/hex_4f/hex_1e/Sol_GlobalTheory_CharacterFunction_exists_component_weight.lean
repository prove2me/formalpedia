-- Prove2me | solution 1 for GlobalTheory.CharacterFunction.exists_component_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:45:12.150811+00:00
-- url     : https://prove2.me/submissions/ef3407a2-4eca-4290-85b1-699792e178e1

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_82.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePointsStatement
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonempty
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralRatZetaOfCoeff
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PointsDetectFrobeniusSectionsStatement
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEquivariantFunOnSpanningFamilies
import Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetEqOneOfTrivialOnHalf
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_dc.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelAutomorphismPeriodFamilyStatement
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComplexFrobeniusPointsStatement
import Definitions.hex_a2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneReductionOfDetOneStatement
import Definitions.hex_40.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariantStatement
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentWeight
import Theorems.hex_d8.hex_d2.Thm_GlobalTheory_CharacterFunction_exists_weight
import Theorems.hex_20.hex_1d.Thm_GlobalTheory_CharacterFunction_levAut_mul
import Theorems.hex_ee.hex_12.Thm_GlobalTheory_CharacterFunction_char_eq_one
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_48.hex_ab.Thm_GlobalTheory_PeriodExists_typeFn_period_exist
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_3f.hex_7a.Thm_GlobalTheory_T_level_automorphism_period_family
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory GlobalTheory.CharacterFunction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
namespace GlobalTheory.CharacterFunction
theorem _root_.solution {l l₂ : Level H} {pd : ℕ} {I : Ideal (𝓞 E)} (hr : 1 ≤ Dw.p + Dw.q) (hp : pd.Prime)
    (h5 : 5 ≤ pd) (hM : l₂.M = l.M * pd) (hA : l₂.A = 1) (hMb : l₂.Mb = l.Mb * I) {A : Type} [CommGroup A]
    (ψ : ((Dw.La ⧸ (I • ⊤ : Submodule (𝓞 E) Dw.La)) ≃ₗ[𝓞 E] (Dw.La ⧸ (I • ⊤ : Submodule (𝓞 E) Dw.La))) →* A)
    (Xo : Moduli Dw l₂) (c : Coeff l₂) {g₀ : ℕ} {ty : Fin g₀ → (E →+* ℂ)} (hty : IsTypeFn H Dw.p Dw.q ty)
    (F : FamilyUnif Xo (KA l₂).val.toRingHom ty) (N : ℕ) (hN : ∀ k, ψ k ^ N = 1) :
    ∃ v : Fin F.n → A, (∀ i, v i ^ N = 1) ∧ ∀ k (g : Sim Dw) (ρ : Xo.X ≅ Xo.X),
      (∀ a, g.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)) → Xo.LevAut g ρ →
      (∀ a, Submodule.Quotient.mk (g.f l₂.M a) = k (Submodule.Quotient.mk a)) →
      ∀ i j P P', IsPeriod (F.Di i) ty P → IsPeriod (F.Di j) ty P' → F.u i P ≫ ρ.hom = F.u j P' →
        v j = ψ k * v i := by
  have hper : ∀ i, ∃ P, IsPeriod (F.Di i) ty P := fun i =>
    ((PeriodExists.typeFn_period_exist E H (F.Di i)).2.1 g₀ ty (by rw [(F.sig i).1, (F.sig i).2]; exact hty)).2
  let R : Fin F.n → Fin F.n → A → Prop := fun i j a => ∃ (k : _) (g : Sim Dw) (ρ : Xo.X ≅ Xo.X),
    (∀ a, g.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)) ∧ Xo.LevAut g ρ ∧
    (∀ a, Submodule.Quotient.mk (g.f l₂.M a) = k (Submodule.Quotient.mk a)) ∧ a = ψ k ∧
    ∀ P, IsPeriod (F.Di i) ty P → ∃ P', IsPeriod (F.Di j) ty P' ∧ F.u i P ≫ ρ.hom = F.u j P'
  suffices key : ∃ v : Fin F.n → A, (∀ i, v i ^ N = 1) ∧ ∀ i j a, R i j a → v j = a * v i by
    obtain ⟨v, hv₀, hv⟩ := key
    refine ⟨v, hv₀, fun k g ρ hg hρ hk i j P P' hP hP' e => hv i j _ ⟨k, g, ρ, hg, hρ, hk, rfl, ?_⟩⟩
    obtain ⟨j', hj'⟩ := (GlobalTheory.T.level_automorphism_period_family E H Dw l₂ Xo c hr hA g₀ ty F g ρ hty hρ).1 i
    obtain ⟨Q, hQ, e'⟩ := hj' P hP
    obtain rfl := F.disj _ _ _ _ hQ hP' (e'.symm.trans e)
    exact hj'
  refine exists_weight R ?_ ?_ ?_ N (by rintro i j _ ⟨k, -, -, -, -, -, rfl, -⟩; exact hN k)
  · rintro i j m _ _ ⟨k, g, ρ, hg, hρ, hk, rfl, h⟩ ⟨k', g', ρ', hg', hρ', hk', rfl, h'⟩
    refine ⟨k * k', SimAlg.mul g g', ρ ≪≫ ρ', fun a => ?_, levAut_mul hρ hρ', fun a => ?_, (map_mul ψ _ _).symm,
      fun P hP => ?_⟩
    · have := add_mem (hg (g'.f l.M a)) (hg' a)
      rwa [sub_add_sub_cancel] at this
    · rw [LinearEquiv.mul_apply, ← hk', ← hk]; rfl
    · obtain ⟨P', hP', e⟩ := h P hP
      obtain ⟨P'', hP'', e'⟩ := h' P' hP'
      exact ⟨P'', hP'', by rw [Iso.trans_hom, ← Category.assoc, e, e']⟩
  · rintro i _ ⟨k, g, ρ, hg, hρ, hk, rfl, h⟩
    obtain ⟨P, hP⟩ := hper i
    obtain ⟨P', hP', e⟩ := h P hP
    obtain ⟨γ, hγ, hγ'⟩ := (GlobalTheory.T.level_automorphism_period_family E H Dw l₂ Xo c hr hA g₀ ty F g ρ hty hρ).2 i P P' hP hP' e
    exact char_eq_one hp h5 hM hA hMb ψ (F.Di i) (F.t i) (fun a => (F.t_inj i a).1) (F.t_surj i) g hg k hk γ hγ hγ'
  · rintro i j _ ⟨k, g, ρ, hg, hρ, hk, rfl, h⟩
    choose f hf using (GlobalTheory.T.level_automorphism_period_family E H Dw l₂ Xo c hr hA g₀ ty F g ρ hty hρ).1
    refine ⟨f, fun m => ?_, ?_, fun x => ⟨k, g, ρ, hg, hρ, hk, rfl, hf x⟩⟩
    · obtain ⟨Q, hQ⟩ := hper m
      have hs : ρ.inv ≫ Xo.s = Xo.s := by rw [Iso.inv_comp_eq, hρ.1]
      obtain ⟨x, P, hP, e⟩ := F.onto (F.u m Q ≫ ρ.inv) (by rw [Category.assoc, hs, F.over_σ m Q hQ])
      obtain ⟨P', hP', e'⟩ := hf x P hP
      rw [e, Category.assoc, Iso.inv_hom_id, Category.comp_id] at e'
      exact ⟨x, (F.disj _ _ _ _ hQ hP' e').symm⟩
    · obtain ⟨P, hP⟩ := hper i
      obtain ⟨P', hP', e⟩ := h P hP
      obtain ⟨P'', hP'', e'⟩ := hf i P hP
      exact F.disj _ _ _ _ hP'' hP' (e'.symm.trans e)
end GlobalTheory.CharacterFunction
