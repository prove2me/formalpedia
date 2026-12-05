-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_vcPoint_pointHomOver_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:53:53.421582+00:00
-- url     : https://prove2.me/submissions/21e2aaab-96e7-46d0-b78b-9b4a3e79f88b

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius
import Theorems.hex_50.hex_e0.Thm_GroundTheory_Global_Elliptic_vcPoint_pointCongr
import Theorems.hex_94.hex_d2.Thm_GroundTheory_Global_Elliptic_pointCongr_symm_pointCongr
import Theorems.hex_cf.hex_9a.Thm_GroundTheory_Global_Elliptic_vcPoint_nsmul
import Theorems.hex_3f.hex_c2.Thm_GroundTheory_Global_Elliptic_vcPoint_eq_zero_of_eq_zero
import Theorems.hex_8d.hex_20.Thm_GroundTheory_Global_Elliptic_vcPoint_congr_change
import Theorems.hex_2c.hex_d5.Thm_GroundTheory_Global_Elliptic_exists_pointHomOver_eq_vcPoint
import Theorems.hex_d6.hex_37.Thm_GroundTheory_Global_Elliptic_isPrimitiveRoot_localizationAt
import Theorems.hex_08.hex_47.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_congr
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_84.hex_27.Thm_GroundTheory_Global_Elliptic_ELL_map_one
import Theorems.hex_49.hex_66.Thm_GroundTheory_Global_Elliptic_algebraMap_mem_maximalIdeal_localizationAt_iff
import Theorems.hex_c7.hex_86.Thm_GroundTheory_Global_Elliptic_algebraMap_mem_of_liesOver
import Theorems.hex_a6.hex_06.Thm_GroundTheory_Global_Elliptic_charP_residueField_localizationAt
import Theorems.hex_b8.hex_9e.Thm_GroundTheory_Global_Elliptic_reduceIsogeny_congr_eq_comp_frobeniusIsogeny
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_85.hex_1b.Thm_GroundTheory_Global_IsShortForm_baseChange
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_2a.hex_3b.Thm_GroundTheory_Global_automorphismEquivRootsOfUnity_apply
import Theorems.hex_d0.hex_6b.Thm_GroundTheory_Global_eq_of_map_eq_of_pow_eq_one
import Theorems.hex_91.hex_93.Thm_GroundTheory_Global_eq_of_reductionHom_eq_of_nsmul
import Theorems.hex_fa.hex_af.Thm_GroundTheory_Global_existsUnique_pow_eq_one_of_isPrimitiveRoot
import Theorems.hex_49.hex_35.Thm_GroundTheory_Global_functionFieldCongr_self
import Theorems.hex_ad.hex_46.Thm_GroundTheory_Global_pointHomOver_comp
import Theorems.hex_e7.hex_7b.Thm_GroundTheory_Global_pointHomOver_congr
import Theorems.hex_d7.hex_18.Thm_GroundTheory_Global_pointHomOver_frobeniusIsogeny
import Theorems.hex_3c.hex_14.Thm_GroundTheory_Global_reducePoint_pointHomOver
import Theorems.hex_06.hex_36.Thm_GroundTheory_Global_reducePoint_pointMapRing_localizationAtRingHom
import Theorems.hex_db.hex_6b.Thm_GroundTheory_Global_reducePoint_vcPoint
import Theorems.hex_77.hex_49.Thm_GroundTheory_Global_reductionHom_apply
import Theorems.hex_c2.hex_86.Thm_GroundTheory_Global_two_ne_zero_and_three_ne_zero_of_five_le_ringChar
import Theorems.hex_77.hex_e4.Thm_GroundTheory_Global_variableChangePoint_zero
import Theorems.hex_f2.hex_03.Thm_GroundTheory_Global_weberFunction_some
import Theorems.hex_a7.hex_34.Thm_GroundTheory_Global_weberFunction_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.automorphismEquivRootsOfUnity_apply
attribute [local simp] GroundTheory.Global.functionFieldCongr_self
attribute [local simp] GroundTheory.Global.variableChangePoint_zero
attribute [local simp] GroundTheory.Global.weberFunction_some
attribute [local simp] GroundTheory.Global.weberFunction_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
  GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K] {L : IntermediateField K ℂ} [NumberField L]
set_option maxHeartbeats 1000000
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (𝔭 : HeightOneSpectrum (𝓞 K))
    (hv : (Ideal.absNorm 𝔭.asIdeal).Prime) (h5 : 5 ≤ Ideal.absNorm 𝔭.asIdeal)
    (𝔓 : HeightOneSpectrum (𝓞 L)) [𝔓.asIdeal.LiesOver 𝔭.asIdeal]
    {τ : L ≃ₐ[K] L} (hτ : IsArithFrobAt (𝓞 K) τ 𝔓.asIdeal)
    {A : WeierstrassCurve L} [A.IsElliptic]
    (hEA : Nonempty (isogEnd (A.baseChange ℂ) ≃+* 𝓞 K))
    (hEA' : Nonempty (isogEnd ((A.map (τ : L →+* L)).baseChange ℂ) ≃+* 𝓞 K))
    (φ : Isogeny A (A.map (τ : L →+* L)))
    (hφ : (homConstSet (A.baseChange ℂ) ((A.map (τ : L →+* L)).baseChange ℂ) : Set ℂ) =
      (algebraMap L ℂ (invConst φ) * ·) ''
        idealLattice (algebraMap K ℂ) (𝔭.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
    {W : WeierstrassCurve (localizationAt L 𝔓)} [W.IsElliptic]
    (hW : W.map (algebraMap (localizationAt L 𝔓) L) = A) [W.IsShortNF]
    (ha₄ : W.a₄ = 0 ∨ IsUnit W.a₄) (ha₆ : W.a₆ = 0 ∨ IsUnit W.a₆)
    {ζ₁₂ : L} (hζ : IsPrimitiveRoot ζ₁₂ 12) {m : ℕ} (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal) :
    ∃ (D : VariableChange L) (hD : D • A.map (τ : L →+* L) = A.map (τ : L →+* L)),
      ∀ t : A.toAffine.Point, m • t = 0 →
        pointHomOver ℂ φ t = vcPoint D hD (pointMapRing (τ : L →+* L) A t) := by
  classical
  subst hW
  obtain ⟨p, hpdef⟩ : ∃ p, p = Ideal.absNorm 𝔭.asIdeal := ⟨_, rfl⟩
  have hv₀ := hv
  rw [← hpdef] at hv h5
  have : Fact p.Prime := ⟨hv⟩
  have : CharP (ResidueField (localizationAt L 𝔓)) p := by
    refine charP_residueField_localizationAt 𝔓 hv ?_
    have := algebraMap_mem_of_liesOver (𝔓 := 𝔓) (Ideal.absNorm_mem 𝔭.asIdeal)
    rwa [map_natCast, ← hpdef] at this
  have h23 : (2 : ResidueField (localizationAt L 𝔓)) ≠ 0 ∧ (3 : ResidueField (localizationAt L 𝔓)) ≠ 0 := by
    refine two_ne_zero_and_three_ne_zero_of_five_le_ringChar ?_
    rw [ringChar.eq (ResidueField (localizationAt L 𝔓)) p]
    exact h5
  have hW' : (W.map (localizationAtRingHom 𝔓 hτ)).map (algebraMap (localizationAt L 𝔓) L) =
      (W.map (algebraMap (localizationAt L 𝔓) L)).map (τ : L →+* L) := by
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, comp_algebraMap_localizationAtRingHom]
  have hres : ∀ x, IsLocalRing.residue _ ((localizationAtRingHom 𝔓 hτ) x) = IsLocalRing.residue (localizationAt L 𝔓) x ^ p :=
    fun x ↦ by rw [hpdef]; exact residue_localizationAtRingHom_of_absNorm 𝔓 hτ 𝔭 x
  have htw : (W.map (IsLocalRing.residue (localizationAt L 𝔓))).map
      (frobenius (ResidueField (localizationAt L 𝔓)) p) = (W.map (localizationAtRingHom 𝔓 hτ)).map (IsLocalRing.residue _) :=
    map_residue_eq_frobeniusTwist W p hres
  obtain ⟨-, -, ⟨ψ, hred, hψdeg, -, -⟩, -⟩ :=
    reduceIsogeny_congr_eq_comp_frobeniusIsogeny hK 𝔭 hv₀ 𝔓 hEA hEA' φ hφ rfl hW' p

  have htw' : (W.map (localizationAtRingHom 𝔓 hτ)).map (IsLocalRing.residue (localizationAt L 𝔓)) =
      frobeniusTwist (W.map (IsLocalRing.residue (localizationAt L 𝔓))) p := htw.symm
  have hT : IsShortForm (frobeniusTwist (W.map (IsLocalRing.residue (localizationAt L 𝔓))) p) :=
    ⟨by simp [frobeniusTwist], by simp [frobeniusTwist], by simp [frobeniusTwist]⟩
  have hψ'deg : (ψ.congr rfl htw').degree = 1 := by rw [Isogeny.degree_congr]; exact hψdeg
  obtain ⟨u, hu, hu12, hu4, hu6, hψ'P⟩ :=
    exists_pointHomOver_eq_vcPoint (AlgebraicClosure (ResidueField (localizationAt L 𝔓))) hT
      h23.1 h23.2 (ψ.congr rfl htw') hψ'deg

  have hζ𝒪 := isPrimitiveRoot_localizationAt 𝔓 hζ
  have h12 : ((12 : ℕ) : ResidueField (localizationAt L 𝔓)) ≠ 0 := by
    rw [show ((12 : ℕ) : ResidueField (localizationAt L 𝔓)) = 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero h23.1 h23.1) h23.2
  obtain ⟨η, ⟨hη12, hηu⟩, -⟩ :=
    existsUnique_pow_eq_one_of_isPrimitiveRoot (IsLocalRing.residue _) hζ𝒪 h12 hu12
  have hηunit : IsUnit η := IsUnit.of_pow_eq_one hη12 (by norm_num)
  have injRoot : ∀ {a b : localizationAt L 𝔓}, a ^ 12 = 1 → b ^ 12 = 1 →
      IsLocalRing.residue _ a = IsLocalRing.residue _ b → a = b :=
    fun ha hb h ↦ eq_of_map_eq_of_pow_eq_one (IsLocalRing.residue _) hζ𝒪 h12 ha hb h
  have hres_ne : ∀ {a : localizationAt L 𝔓}, IsUnit a → IsLocalRing.residue _ a ≠ 0 := fun ha ↦ by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      not_not]
    exact ha
  have hW'1 : (W.map (localizationAtRingHom 𝔓 hτ)).a₁ = 0 := by simp
  have hW'2 : (W.map (localizationAtRingHom 𝔓 hτ)).a₂ = 0 := by simp
  have hW'3 : (W.map (localizationAtRingHom 𝔓 hτ)).a₃ = 0 := by simp
  have hpow : ∀ {n : ℕ}, n ∣ 12 → (u : ResidueField (localizationAt L 𝔓)) ^ n = 1 → η ^ n = 1 := by
    intro n _ hun
    refine injRoot (by rw [← pow_mul, mul_comm, pow_mul, hη12, one_pow]) (one_pow _) ?_
    rw [map_pow, hηu, hun, map_one]
  have key4 : η ^ 4 * (W.map (localizationAtRingHom 𝔓 hτ)).a₄ = (W.map (localizationAtRingHom 𝔓 hτ)).a₄ := by
    rcases ha₄ with h0 | hunit
    · simp [h0]
    · have hne : (frobeniusTwist (W.map (IsLocalRing.residue (localizationAt L 𝔓))) p).a₄ ≠ 0 := by
        simp only [frobeniusTwist, WeierstrassCurve.map_a₄, frobenius_def]
        exact pow_ne_zero _ (hres_ne hunit)
      have hu4' : (u : ResidueField (localizationAt L 𝔓)) ^ 4 = 1 :=
        mul_right_cancel₀ hne (by rw [one_mul]; exact hu4.symm)
      rw [hpow (by norm_num) hu4', one_mul]
  have key6 : η ^ 6 * (W.map (localizationAtRingHom 𝔓 hτ)).a₆ = (W.map (localizationAtRingHom 𝔓 hτ)).a₆ := by
    rcases ha₆ with h0 | hunit
    · simp [h0]
    · have hne : (frobeniusTwist (W.map (IsLocalRing.residue (localizationAt L 𝔓))) p).a₆ ≠ 0 := by
        simp only [frobeniusTwist, WeierstrassCurve.map_a₆, frobenius_def]
        exact pow_ne_zero _ (hres_ne hunit)
      have hu6' : (u : ResidueField (localizationAt L 𝔓)) ^ 6 = 1 :=
        mul_right_cancel₀ hne (by rw [one_mul]; exact hu6.symm)
      rw [hpow (by norm_num) hu6', one_mul]
  have hηc : ((hηunit.unit : (localizationAt L 𝔓)ˣ) : localizationAt L 𝔓) = η := hηunit.unit_spec
  have hC : scaleChange hηunit.unit • (W.map (localizationAtRingHom 𝔓 hτ)) = (W.map (localizationAtRingHom 𝔓 hτ)) := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [scaleChange, variableChange_a₁]
    · simp [scaleChange, variableChange_a₂]
    · simp [scaleChange, variableChange_a₃]
    · simp only [scaleChange, variableChange_a₄, hW'1, hW'2, hW'3, inv_inv, hηc]
      linear_combination key4
    · simp only [scaleChange, variableChange_a₆, hW'1, hW'2, hW'3, inv_inv, hηc]
      linear_combination key6
  have hD' : ((scaleChange hηunit.unit).map (algebraMap (localizationAt L 𝔓) L)) • (W.map (localizationAtRingHom 𝔓 hτ)).map (algebraMap (localizationAt L 𝔓) L) =
      (W.map (localizationAtRingHom 𝔓 hτ)).map (algebraMap (localizationAt L 𝔓) L) := by
    rw [map_variableChange, hC]
  have hD : ((scaleChange hηunit.unit).map (algebraMap (localizationAt L 𝔓) L)) • (W.map (algebraMap (localizationAt L 𝔓) L)).map (τ : L →+* L) =
      (W.map (algebraMap (localizationAt L 𝔓) L)).map (τ : L →+* L) := by
    rw [← hW']
    exact hD'
  refine ⟨((scaleChange hηunit.unit).map (algebraMap (localizationAt L 𝔓) L)), hD, fun t ht ↦ ?_⟩

  have hm' : (m : ResidueField (localizationAt L 𝔓)) ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue (localizationAt L 𝔓)), Ne, IsLocalRing.residue_eq_zero_iff,
      ← map_natCast (algebraMap (𝓞 L) (localizationAt L 𝔓)), algebraMap_mem_maximalIdeal_localizationAt_iff]
    intro h
    apply hm
    rw [Ideal.LiesOver.over (P := 𝔓.asIdeal) (p := 𝔭.asIdeal), Ideal.mem_comap, map_natCast]
    exact h
  have e0 : pointHomOver ℂ (φ.congr rfl hW'.symm) t = pointCongr hW'.symm (pointHomOver ℂ φ t) :=
    pointHomOver_congr ℂ φ rfl hW'.symm t
  have hX : m • (pointCongr (map_curveK_eq L L (comp_algebraMap_localizationAtRingHom 𝔓 hτ) W) (pointMapRing (τ : L →+* L) (W.map (algebraMap (localizationAt L 𝔓) L)) t)) = 0 := by rw [← map_nsmul, ← map_nsmul, ht, map_zero, map_zero]
  have hφ0 : m • pointHomOver ℂ (φ.congr rfl hW'.symm) t = 0 := by rw [← map_nsmul, ht, map_zero]
  have hvX : m • vcPoint ((scaleChange hηunit.unit).map (algebraMap (localizationAt L 𝔓) L)) hD' (pointCongr (map_curveK_eq L L (comp_algebraMap_localizationAtRingHom 𝔓 hτ) W) (pointMapRing (τ : L →+* L) (W.map (algebraMap (localizationAt L 𝔓) L)) t)) = 0 := by
    rw [vcPoint_nsmul]
    exact vcPoint_eq_zero_of_eq_zero _ _ hX

  have r1 : reducePoint L (W.map (localizationAtRingHom 𝔓 hτ)) (pointHomOver ℂ (φ.congr rfl hW'.symm) t) =
      pointCongr htw (vcPoint (scaleChange u) hu (pointMapRing (frobenius (ResidueField (localizationAt L 𝔓)) p) (W.map (IsLocalRing.residue (localizationAt L 𝔓))) (reducePoint L W t))) := by
    have hred' : reduceIsogeny L W (W.map (localizationAtRingHom 𝔓 hτ)) (φ.congr rfl hW'.symm) =
        ψ.comp (frobeniusIsogeny (W.map (IsLocalRing.residue (localizationAt L 𝔓))) p) := hred
    refine (reducePoint_pointHomOver L ℂ (AlgebraicClosure (ResidueField (localizationAt L 𝔓)))
      (φ.congr rfl hW'.symm) t).trans ?_
    rw [hred', pointHomOver_comp, pointHomOver_frobeniusIsogeny]
    have h1 := pointHomOver_congr (AlgebraicClosure (ResidueField (localizationAt L 𝔓))) ψ rfl htw' (pointMapRing (frobenius (ResidueField (localizationAt L 𝔓)) p) (W.map (IsLocalRing.residue (localizationAt L 𝔓))) (reducePoint L W t))
    rw [hψ'P] at h1
    rw [← pointCongr_symm_pointCongr htw'
      (pointHomOver (AlgebraicClosure (ResidueField (localizationAt L 𝔓))) ψ (pointMapRing (frobenius (ResidueField (localizationAt L 𝔓)) p) (W.map (IsLocalRing.residue (localizationAt L 𝔓))) (reducePoint L W t))), ← h1]
    rfl
  have hCres : (scaleChange hηunit.unit).map (IsLocalRing.residue (localizationAt L 𝔓)) =
      scaleChange u := by
    have hu' : Units.map (IsLocalRing.residue (localizationAt L 𝔓) : _ →* _) hηunit.unit = u :=
      Units.ext (by rw [Units.coe_map, hηc]; exact hηu)
    simp only [scaleChange, VariableChange.map, map_zero, map_inv, hu']
  have r2 : reducePoint L (W.map (localizationAtRingHom 𝔓 hτ)) (vcPoint ((scaleChange hηunit.unit).map (algebraMap (localizationAt L 𝔓) L)) hD' (pointCongr (map_curveK_eq L L (comp_algebraMap_localizationAtRingHom 𝔓 hτ) W) (pointMapRing (τ : L →+* L) (W.map (algebraMap (localizationAt L 𝔓) L)) t))) = pointCongr htw (vcPoint (scaleChange u) hu (pointMapRing (frobenius (ResidueField (localizationAt L 𝔓)) p) (W.map (IsLocalRing.residue (localizationAt L 𝔓))) (reducePoint L W t))) := by
    rw [reducePoint_vcPoint L (W.map (localizationAtRingHom 𝔓 hτ)) (scaleChange hηunit.unit) hC (pointCongr (map_curveK_eq L L (comp_algebraMap_localizationAtRingHom 𝔓 hτ) W) (pointMapRing (τ : L →+* L) (W.map (algebraMap (localizationAt L 𝔓) L)) t)),
      reducePoint_pointMapRing_localizationAtRingHom 𝔓 hτ 𝔭 p hpdef.symm W t]
    exact (vcPoint_congr_change hCres _ _ _).trans
      (vcPoint_pointCongr htw (scaleChange u) hu (by rw [← htw]; exact hu) _)
  have heq := eq_of_reductionHom_eq_of_nsmul L (W.map (localizationAtRingHom 𝔓 hτ)) hm' hφ0 hvX
    (by rw [reductionHom_apply, reductionHom_apply, r1, r2])

  have e1 : pointHomOver ℂ φ t = pointCongr hW' (pointHomOver ℂ (φ.congr rfl hW'.symm) t) := by
    rw [e0, pointCongr_symm_pointCongr]
  rw [e1, heq]
  refine (vcPoint_pointCongr hW' _ hD' hD _).symm.trans ?_
  congr 1
end GroundTheory.Global.Elliptic
