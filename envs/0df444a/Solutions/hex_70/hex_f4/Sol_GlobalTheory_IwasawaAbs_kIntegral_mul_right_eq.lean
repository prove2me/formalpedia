-- Prove2me | solution 1 for GlobalTheory.IwasawaAbs.kIntegral_mul_right_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:11:13.821623+00:00
-- url     : https://prove2.me/submissions/84e36e0c-c129-4903-b0b1-ad85830293b8

import Mathlib
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureIwasawaQuotient
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveAveragingFunctionStatement
import Definitions.hex_b1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaAveragingIntegralFormulaStatement
import Definitions.hex_3e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaQuotientIntegralFormulaStatement
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientIntegralEquivariantComplexStatement
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHaarIntegralFormula
import Theorems.hex_9f.hex_be.Thm_GlobalTheory_IwasawaAbs_modulus_facts
import Theorems.hex_3c.hex_73.Thm_GlobalTheory_T_exists_positive_averaging_function
import Theorems.hex_14.hex_30.Thm_GlobalTheory_T_iwasawa_averaging_integral_formula
import Theorems.hex_d4.hex_a6.Thm_GlobalTheory_T_iwasawa_quotient_integral_formula
import Theorems.hex_39.hex_a2.Thm_GlobalTheory_T_quotient_integral_equivariant_complex
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.IwasawaAbs
namespace GlobalTheory.IwasawaAbs
theorem _root_.solution : ∀ (G Kt : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group Kt] [TopologicalSpace Kt]
    [IsTopologicalGroup Kt] [CompactSpace Kt] [T2Space Kt] [MeasurableSpace Kt] [BorelSpace Kt]
    (ι : Kt →* G) (P : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure Kt) (δ : P → ℝ≥0),
    Continuous ι → Function.Injective ι → IsClosed (P : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure →
    μK.IsHaarMeasure → (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k : Kt, g = p * ι k) → ∀ Ψ : G → ℂ,
    (∀ g : G, Integrable (fun k => Ψ (ι k * g)) μK) → (∀ (p : P) (g : G), Ψ (p * g) = (δ p : ℂ) * Ψ g) →
    ∀ g : G, ∫ k, Ψ (ι k * g) ∂μK = ∫ k, Ψ (ι k) ∂μK := by
  intro G Kt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι P μG μP μK δ hι hinj hP hG hPH hKH hright hδ hdec Ψ hint heq g
  set K : Subgroup G := ι.range with hKdef
  have hKc : IsCompact (K : Set G) := by rw [hKdef, MonoidHom.coe_range]; exact isCompact_range hι
  let r : Kt →* K := ι.rangeRestrict
  have hr : Continuous r := continuous_induced_rng.2 hι
  have hrinj : Function.Injective r := MonoidHom.rangeRestrict_injective_iff.2 hinj
  have hrsurj : Function.Surjective r := MonoidHom.rangeRestrict_surjective ι
  let e : Kt ≃ₜ K := hr.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r ⟨hrinj, hrsurj⟩)
  have he : MeasurableEmbedding (r : Kt → K) := e.measurableEmbedding
  set μK' : Measure K := μK.map r with hμK'
  haveI : μK'.IsHaarMeasure :=
    Measure.isHaarMeasure_map μK r hr hrsurj (by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot)
  have hdec' : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k := fun g => by
    obtain ⟨p, hp, k, rfl⟩ := hdec g
    exact ⟨p, hp, ι k, ⟨k, rfl⟩, rfl⟩
  have core : ∀ Φ : G → ℝ≥0∞, (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
      (∀ g : G, AEMeasurable (fun x : K => Φ ((x : G) * g)) μK') → ∀ g : G,
      ∫⁻ x : K, Φ ((x : G) * g) ∂μK' = ∫⁻ x : K, Φ (x : G) ∂μK' := by
    intro Φ hΦ hae g
    haveI : LocallyCompactSpace P := hP.isClosedEmbedding_subtypeVal.locallyCompactSpace
    haveI : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology _
    obtain ⟨b, hb, hbU⟩ := GlobalTheory.T.exists_positive_averaging_function G P K μP hP hKc hPH hdec'
    obtain ⟨hδ0, hδ1⟩ := modulus_facts P K μP δ hP hKc hδ
    set U : G → ℝ≥0∞ := fun g => ∫⁻ q : P, b ((q : G) * g) ∂μP with hUdef
    have hUm : Measurable U := by
      have : Measurable fun x : G × P => b ((x.2 : G) * x.1) :=
        hb.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
      exact this.lintegral_prod_right'
    have hUeq : ∀ (p : P) (g : G), U ((p : G) * g) = (δ p : ℝ≥0∞) * U g := by
      intro p g
      have hbg : Measurable fun q : P => b ((q : G) * g) := hb.comp (measurable_subtype_coe.mul_const g)
      calc U ((p : G) * g) = ∫⁻ q : P, (fun q' : P => b ((q' : G) * g)) (q * p) ∂μP := by
            simp only [hUdef, Subgroup.coe_mul, mul_assoc]
        _ = ∫⁻ q : P, b ((q : G) * g) ∂(μP.map (· * p)) := (lintegral_map hbg (measurable_mul_const p)).symm
        _ = (δ p : ℝ≥0∞) * U g := by rw [hδ p, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    have hΦae : AEMeasurable Φ μG :=
      GlobalTheory.T.iwasawa_quotient_integral_formula G P K μG μP μK' δ U hP hKc hG hPH inferInstance hright hδ hdec' hUm hbU hUeq hδ1 Φ hΦ
        (by simpa using hae 1)
    exact GlobalTheory.T.iwasawa_averaging_integral_formula G P K μG μP μK' δ b hP hKc hG hPH inferInstance hright hδ hdec' hb hbU Φ hΦae hΦ g
  have key := GlobalTheory.T.quotient_integral_equivariant_complex G P K μK' (fun x => (x : G)) δ core
  have hint' : ∀ g : G, Integrable (fun x : K => Ψ ((x : G) * g)) μK' := fun g => by
    rw [hμK', he.integrable_map_iff]
    exact hint g
  have h := key Ψ hint' heq g
  rw [hμK', he.integral_map, he.integral_map] at h
  exact h
end GlobalTheory.IwasawaAbs
