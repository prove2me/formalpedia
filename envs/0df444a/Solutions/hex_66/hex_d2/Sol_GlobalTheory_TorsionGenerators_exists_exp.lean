-- Prove2me | solution 1 for GlobalTheory.TorsionGenerators.exists_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:51.151109+00:00
-- url     : https://prove2.me/submissions/5a9ac32b-b1a5-4bf0-a78c-35760438c5c3

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntermediateFieldOfPowEqOne
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPrincipalDimOne
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Theorems.hex_e9.hex_82.Thm_GlobalTheory_TorsionGenerators_exists_fibre
import Theorems.hex_4f.hex_99.Thm_GlobalTheory_TorsionGenerators_spMap_dual_scale
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_19.hex_3f.Thm_GlobalTheory_HomDescent_exists_isMonHom_pull
import Theorems.hex_72.hex_47.Thm_GlobalTheory_HomDescent_isTangent_comp
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_LieMultiple_isLieComb_one_iff
import Theorems.hex_7b.hex_a4.Thm_GlobalTheory_LieMultiple_isLieComb_one_iff_comp
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1f.hex_67.Thm_GlobalTheory_SqZero_isTangent_comp
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_UnifDifferential_isDiff_scale
import Theorems.hex_79.hex_43.Thm_GlobalTheory_UnifPoint_exists_fibre
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_30.hex_04.Thm_GlobalTheory_hermForm_principal_dim_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory GlobalTheory.TorsionGenerators
variable {R : Type} [CommRing R]
namespace GlobalTheory.TorsionGenerators
theorem _root_.solution (hU : ThetaUnifAV) (hL : Out.Laws) (s : R →+* ℂ) (P : Out.PolAV (Sp R)) [IsCommMonObj P.A]
    (v : epsR R ⟶ P.A) (L : PeriodPair) (hg : P.g = 1) (hv : IsTangent v)
    (hΛ : ∀ (P' : Out.PolAV (Sp ℂ)) (φ' : P'.A.left ⟶ P.A.left) (v' : epsR ℂ ⟶ P'.A) (u' : HolUnif P'.A P'.L P'.g)
      (w' : Fin P'.g → ℂ), IsPolFibre s P P' φ' → IsVecOver s φ' v v' → u'.IsDiff w' v' →
      w' ≠ 0 ∧ ∀ z : ℂ, z ∈ L.lattice ↔ z • w' ∈ u'.Λ) :
    ∃ E : ℂ → (Over.mk (spMap s) ⟶ P.A), (∀ z z', E (z + z') = E z * E z') ∧ Function.Surjective E ∧
      (∀ z, E z = 1 ↔ z ∈ L.lattice) ∧
      (∀ (f : P.A ⟶ P.A) (c : R), IsMonHom f → IsLieComb ![c] ![v] (v ≫ f) → ∀ z, E z ≫ f = E (s c * z)) ∧
      ∀ (n : ℕ) (x y : ℂ) (m : ℤ) (c : ℂˣ), 0 < n → x ∈ L.lattice → y ∈ L.lattice →
        (m : ℝ) = (x * starRingEnd ℂ y).im / |(L.ω₁ * starRingEnd ℂ L.ω₂).im| →
        (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * m / n) →
        Out.WeilIs P.A P.L n (E ((n : ℂ)⁻¹ * x)) (E ((n : ℂ)⁻¹ * y)) (unitOn c) := by
  obtain ⟨P', φ, β, h, hβ, hW⟩ := exists_fibre hL P s
  obtain ⟨v', hv', -⟩ := existsUnique_isVecOver h.2.1.1 v
  obtain ⟨rig, hrig⟩ := P'.rigid
  obtain ⟨u, Hm, χ, Ef, hA, -, hd, -, hlin, -, hE, hB, hw⟩ := hU P' rig hrig
  have ht := hv'.isTangent h.2.1 hv
  obtain ⟨w, hw', -⟩ := hd v' ht
  obtain ⟨hw0, hl⟩ := hΛ P' φ v' u w h hv' hw'
  have hg' : P'.g = 1 := h.1.trans hg
  refine ⟨fun z => β (u.ex (z • w)), fun z z' => by simp only [add_smul, u.ex_add, map_mul], fun x => ?_,
    fun z => by simp only [MulEquiv.map_eq_one_iff, u.ker, hl], fun f c hf hc z => ?_, fun n x y m c hn hx hy hm hc => ?_⟩
  · obtain ⟨x, rfl⟩ := β.surjective x
    obtain ⟨y, rfl⟩ := u.ex_onto x
    have : Subsingleton (Fin P'.g) := by rw [hg']; infer_instance
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    refine ⟨y i / w i, congrArg (fun q => β (u.ex q)) (funext fun j => ?_)⟩
    rw [Subsingleton.elim j i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
  · obtain ⟨f', hf', ef⟩ := HomDescent.exists_isMonHom_pull h.2.1 h.2.1 f
    obtain ⟨F, hF⟩ := hlin f' hf'
    have d1 := HomLinear.isDiff_comp u u f' F hF ht hw'
    have hc' : IsLieComb ![s c] ![v'] (v' ≫ f') := by
      rw [LieMultiple.isLieComb_one_iff] at hc ⊢
      refine h.2.1.1.hom_ext ?_ ?_
      · have hv'' : v'.left ≫ φ = _ := hv'
        rw [Over.comp_left, Category.assoc, ef, ← Category.assoc, hv'', Category.assoc, ← Over.comp_left, hc,
          Category.assoc, hv'', ← Category.assoc, ← Category.assoc, spMap_dual_scale]
      · exact (Over.w _).trans (Over.w (Chart.spMap (Chart.scaleD (s c)) ≫ v')).symm
    have d2 := UnifDifferential.isDiff_scale u hw' (s c)
    rw [← (LieMultiple.isLieComb_one_iff_comp _ _ _).1 hc'] at d2
    have e : F w = s c • w := (hd _ (HomLinear.isTangent_comp f' ht)).unique d1 d2
    apply Over.OverMorphism.ext
    show (β (u.ex (z • w)) ≫ f).left = (β (u.ex ((s c * z) • w))).left
    rw [_root_.mul_comm, mul_smul, ← e, ← map_smul, hF, Over.comp_left, hβ, hβ, Over.comp_left, Category.assoc,
      Category.assoc, ef]
  · have H := hw n ⟨x • w, (hl x).1 hx⟩ ⟨y • w, (hl y).1 hy⟩ c hn ?_
    · simp only [mul_smul]
      exact hW _ _ _ _ H
    · have e := hE ⟨x • w, (hl x).1 hx⟩ ⟨y • w, (hl y).1 hy⟩
      rw [hermForm_principal_dim_one _ u.Λ w L Hm Ef hg' hw0 hl hA.1 (hA.2.1 w hw0) hE hB,
        Complex.div_ofReal_im, ← hm] at e
      rw [hc, Int.cast_injective e]
end GlobalTheory.TorsionGenerators
