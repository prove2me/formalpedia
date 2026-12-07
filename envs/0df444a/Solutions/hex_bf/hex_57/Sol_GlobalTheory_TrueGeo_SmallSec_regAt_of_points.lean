-- Prove2me | solution 1 for GlobalTheory.TrueGeo.SmallSec.regAt_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:07:03.690999+00:00
-- url     : https://prove2.me/submissions/a61edef0-b8e6-4fe6-add3-d745de7db2c7

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_28.hex_13.Thm_GlobalTheory_TrueGeo_SmallSec_isIntegral_of_points
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnOf
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.SmallSec
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp (𝓞 F)) [LocallyOfFiniteType p]
    (hN : Geo.Tor.IsNormalScheme X) (hp : (p (genericPoint X)).asIdeal = ⊥) (U : X.Opens)
    (h : X.functionField) (hgen : ∀ x ∈ U, (p x).asIdeal = ⊥ → RegAt x h)
    (hpt : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (yt : Sp e.O ⟶ X),
      (spMap e.O.subtype ≫ yt) ≫ p =
        spMap (algebraMap F (AlgebraicClosure F)) ≫ spMap (algebraMap (𝓞 F) F) →
      ⊤ ≤ yt ⁻¹ᵁ U → e.w (valAt (spMap e.O.subtype ≫ yt) h) ≤ 1) :
    ∀ x ∈ U, RegAt x h := by
  intro x hx
  obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hx
  replace hW : IsAffineOpen W := hW
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  let ρ := Spec.preimage (hW.fromSpec ≫ p)
  have hρ : Spec.map ρ = hW.fromSpec ≫ p := Spec.map_preimage _
  let : Algebra (𝓞 F) Γ(X, W) := ρ.hom.toAlgebra
  have hft : Algebra.FiniteType (𝓞 F) Γ(X, W) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := ρ)).mp (hρ ▸ inferInstance)
  have := functionField_isFractionRing_of_isAffineOpen X W hW
  have hP (P : PrimeSpectrum Γ(X, W)) :
      (p (hW.fromSpec P)).asIdeal = P.asIdeal.comap (algebraMap (𝓞 F) Γ(X, W)) := by
    exact congrArg (fun q : Spec Γ(X, W) ⟶ Sp (𝓞 F) => (q P).asIdeal) hρ.symm
  have hPW (P : PrimeSpectrum Γ(X, W)) : hW.fromSpec P ∈ W := hW.range_fromSpec.le ⟨P, rfl⟩
  have hfn (a : Γ(X, W)) : algebraMap _ X.functionField a = fnOf W (gen_mem hxW) a := rfl
  have hinj : Function.Injective (algebraMap (𝓞 F) Γ(X, W)) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot, eq_bot_iff, ← hp]
    obtain ⟨P, hP'⟩ := hW.range_fromSpec.ge (gen_mem hxW)
    rw [← hP']
    exact (Ideal.comap_mono bot_le).trans (hP P).ge
  have hint : IsIntegral Γ(X, W) h := by
    refine isIntegral_of_points (F := F) _ _ hinj h (fun P hPp hP0 => ?_)
      fun v e φ h₁ h₂ a b hab ha => ?_
    · obtain ⟨c, rfl⟩ := hgen _ (hWU (hPW ⟨P, hPp⟩)) ((hP ⟨P, hPp⟩).trans hP0)
      let := X.presheaf.algebra_section_stalk (⟨_, hPW ⟨P, hPp⟩⟩ : W)
      have := hW.isLocalization_stalk' ⟨P, hPp⟩ (hPW ⟨P, hPp⟩)
      obtain ⟨⟨b, a⟩, e⟩ := @IsLocalization.surj _ _ P.primeCompl _ _ _ this c
      refine ⟨a, a.2, b, ?_⟩
      rw [hfn, hfn, ← algebraMap_germ (hPW ⟨P, hPp⟩), ← algebraMap_germ (hPW ⟨P, hPp⟩), ← map_mul,
        mul_comm]
      exact congrArg _ e
    · let φ' : Γ(X, W) →+* e.O := φ.codRestrict e.O fun s => (e.mem_O _).2 (h₂ s)
      have e₁ : spMap e.O.subtype ≫ Spec.map (CommRingCat.ofHom φ') ≫ hW.fromSpec =
          Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec := by
        rw [← Category.assoc, ← Spec.map_comp]
        rfl
      have e₂ : (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec) ≫ p =
          spMap (algebraMap F (AlgebraicClosure F)) ≫ spMap (algebraMap (𝓞 F) F) := by
        rw [Category.assoc, ← hρ, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext a
        exact h₁ a
      have h₃ := hpt v e (Spec.map (CommRingCat.ofHom φ') ≫ hW.fromSpec) (e₁ ▸ e₂)
        ((Points.le_preimage_specMap_fromSpec hW _).trans (Scheme.Hom.preimage_mono _ hWU))
      rw [e₁] at h₃
      have h₄ := Points.le_preimage_specMap_fromSpec hW (CommRingCat.ofHom φ)
      have h₅ := (Points.le_preimage_iff _ _).1 h₄
      have h₆ (c : Γ(X, W)) : valAt (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec)
          (algebraMap _ X.functionField c) = φ c := by
        rw [hfn, valAt_fnOf h₅, Points.valR_eq _ _ h₄, Points.valMap_specMap_fromSpec]
        rfl
      have h₇ : RegAt (below (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec)) h := by
        refine hgen _ (hWU h₅) ?_
        refine (congrArg (fun q : Sp (AlgebraicClosure F) ⟶ Sp (𝓞 F) =>
          (q (IsLocalRing.closedPoint (AlgebraicClosure F))).asIdeal) e₂).trans ?_
        change Ideal.comap (algebraMap (𝓞 F) F) (Ideal.comap (algebraMap F (AlgebraicClosure F))
          (IsLocalRing.maximalIdeal _)) = ⊥
        rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _
          (algebraMap F (AlgebraicClosure F)).injective,
          Ideal.comap_bot_of_injective _ (IsFractionRing.injective (𝓞 F) F)]
      rw [← h₆ b, ← hab, valAt_mul (f := algebraMap _ X.functionField a) (regAt_fnOf h₅ _ _) h₇, h₆,
        map_mul]
      exact mul_le_of_le_one_right (e.w.nonneg _) h₃
  let := X.presheaf.algebra_section_stalk (⟨x, hxW⟩ : W)
  have : IsScalarTower Γ(X, W) (X.presheaf.stalk x) X.functionField :=
    .of_algebraMap_eq fun a => (algebraMap_germ hxW a).symm
  have := (hN x).2
  exact IsIntegrallyClosed.algebraMap_eq_of_integral (hint.tower_top (A := X.presheaf.stalk x))
end GlobalTheory.TrueGeo.SmallSec
