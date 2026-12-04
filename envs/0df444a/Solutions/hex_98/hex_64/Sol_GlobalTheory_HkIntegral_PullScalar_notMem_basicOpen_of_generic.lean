-- Prove2me | solution 1 for GlobalTheory.HkIntegral.PullScalar.notMem_basicOpen_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:17:36.446112+00:00
-- url     : https://prove2.me/submissions/eb4bf92c-2a1c-4a36-8e8e-963f6431a076

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_14.hex_7b.Thm_Formalism_DV_GaussP_maximalIdeal_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_maximalIdeal_eq
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_35.hex_a4.Thm_GlobalTheory_DvrModel_notMem_basicOpen_iff
import Theorems.hex_23.hex_f1.Thm_GlobalTheory_Exist_CubicalExtension_app_injective_generic
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ef.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_constFn_eq_strMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
namespace GlobalTheory.HkIntegral.PullScalar
theorem _root_.solution {H A : Scheme.{0}} {p : H ⟶ Sp V} [Flat p] {d : A ⟶ H} {q : A ⟶ Sp K}
    (hK : IsPullback d q p (spMap (algebraMap V K))) {U : H.Opens} (α δ : Γ(H, U)) {a : K}
    (ha : a ∉ Set.range (algebraMap V K)) (h : ∀ z, d z ∈ U → cst q z a * gs d z U α = gs d z U δ) {x : H}
    (hx : p x = closedPoint V) : x ∉ H.basicOpen α := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have a₀ : a ≠ 0 := fun e => ha ⟨0, by rw [e, map_zero]⟩
  obtain ⟨c, hc⟩ : IsLocalization.IsInteger V a⁻¹ := (ValuationRing.isInteger_or_isInteger V a).resolve_left ha
  have hu : c ∈ maximalIdeal V := fun hu => by
    obtain ⟨u, rfl⟩ := hu
    exact ha ⟨(u⁻¹ : Vˣ), by rw [map_units_inv, hc, inv_inv]⟩
  rw [hϖ.maximalIdeal_eq] at hu
  obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton.1 hu
  have e : α = constFn p U (ϖ * c') * δ := Exist.CubicalExtension.app_injective_generic hK U (fn_ext fun z hz => by
    refine (gs_pull (𝟙 A) d z U hz _).trans (Eq.trans ?_ (gs_pull (𝟙 A) d z U hz _).symm)
    rw [Category.id_comp, gs_mul d z U hz, gs_constFn p U d z hz, hK.w, cst_comp, hc, ← h z hz, ← _root_.mul_assoc,
      ← H1.cst_mul, inv_mul_cancel₀ a₀, H1.cst_one, _root_.one_mul])
  rw [e, DVR.constFn_eq_strMap, map_mul, Scheme.basicOpen_mul, Scheme.basicOpen_mul]
  intro hx'
  exact (DvrModel.notMem_basicOpen_iff p hϖ x).2 hx
    ((H.basicOpen_res _ (homOfLE (le_top : U ≤ ⊤)).op).le hx'.1.1).2
end GlobalTheory.HkIntegral.PullScalar
