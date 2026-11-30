-- Prove2me | solution 1 for GlobalTheory.IwasawaAE.lintegral_mul_right_eq_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:10.209669+00:00
-- url     : https://prove2.me/submissions/18765950-74e7-4e74-bb0c-02da04582dd9

import Mathlib
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureIwasawaQuotient
import Definitions.hex_67.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaAveragingIntegralFormula
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_NAK_exists_eq_smul_map_mulMap_of_right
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
open GlobalTheory GlobalTheory.IwasawaAE
namespace GlobalTheory.IwasawaAE
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure K) (δ : P → ℝ≥0) (b : G → ℝ≥0∞),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure → μK.IsHaarMeasure →
    (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) → Measurable b →
    (∀ g : G, (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ 0 ∧ (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ ∞) →
    ∀ Φ : G → ℝ≥0∞, AEMeasurable Φ μG → (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
    ∀ g : G, ∫⁻ k : K, Φ ((k : G) * g) ∂μK = ∫⁻ k : K, Φ (k : G) ∂μK := by
  intro G _ _ _ _ _ _ _ _ P K μG μP μK δ b hPc hKc hG hPH hKH hright hδ hdec hb hU Φ hΦ hΦeq g
  haveI := hG; haveI := hPH; haveI := hKH
  haveI : LocallyCompactSpace P := hPc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hsurj : Function.Surjective (GroundTheory.Automorphic.HaarSK.mulMap P K) := by
    intro x
    obtain ⟨p, hp, k, hk, rfl⟩ := hdec x
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), rfl⟩
  obtain ⟨c, hc⟩ := GlobalTheory.NAK.exists_eq_smul_map_mulMap_of_right P K μG (fun k _ => hright k) hPc hKc hsurj μP μK
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 := (isOpen_univ (X := G)).measure_pos μG Set.univ_nonempty
    rw [hc] at h0
    simp at h0
  have hm : Measurable (GroundTheory.Automorphic.HaarSK.mulMap P K) :=
    (measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
  set M := Measure.map (GroundTheory.Automorphic.HaarSK.mulMap P K) (μP.prod μK) with hM
  have hMG : M = c⁻¹ • μG := by rw [hc, inv_smul_smul₀ hc0]
  have hmeas : ∀ h : G, Measurable (fun z : P × K => (z.1 : G) * z.2 * h) := fun h =>
    ((measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)).mul_const h
  have hmap : ∀ h : G, Measure.map (fun z : P × K => (z.1 : G) * z.2 * h) (μP.prod μK) = M := by
    intro h
    have e : (fun z : P × K => (z.1 : G) * z.2 * h) = (· * h) ∘ GroundTheory.Automorphic.HaarSK.mulMap P K := by
      funext z; rfl
    rw [e, ← Measure.map_map (measurable_mul_const h) hm, ← hM, hMG, Measure.map_smul, hright]
  set U : G → ℝ≥0∞ := fun x => ∫⁻ q : P, b ((q : G) * x) ∂μP with hUdef
  have hUm : Measurable U :=
    Measurable.lintegral_prod_right' (f := fun z : G × P => b ((z.2 : G) * z.1))
      (hb.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst))
  have hUeq : ∀ (p : P) (x : G), U ((p : G) * x) = (δ p : ℝ≥0∞) * U x := by
    intro p x
    have hf : Measurable (fun q : P => b ((q : G) * x)) := hb.comp (measurable_subtype_coe.mul_const x)
    calc U ((p : G) * x) = ∫⁻ q : P, b (((q * p : P) : G) * x) ∂μP := by
          refine lintegral_congr fun q => ?_
          rw [Subgroup.coe_mul, mul_assoc]
      _ = ∫⁻ q : P, b ((q : G) * x) ∂(μP.map (· * p)) := (lintegral_map hf (measurable_mul_const p)).symm
      _ = _ := by rw [hδ p, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  have hδ0 : ∀ p : P, (δ p : ℝ≥0∞) ≠ 0 := by
    intro p h
    have h1 := hUeq p 1
    rw [h, zero_mul, mul_one] at h1
    exact (hU (p : G)).1 h1
  set H : G → ℝ≥0∞ := fun x => b x * (Φ x / U x) with hHdef
  have hkey : ∀ x : G, ∫⁻ q : P, H ((q : G) * x) ∂μP = Φ x := by
    intro x
    have h1 : ∀ q : P, H ((q : G) * x) = b ((q : G) * x) * (Φ x / U x) := by
      intro q
      simp only [hHdef]
      rw [hΦeq, hUeq, ENNReal.mul_div_mul_left _ _ (hδ0 q) ENNReal.coe_ne_top]
    simp_rw [h1]
    rw [lintegral_mul_const (f := fun q : P => b ((q : G) * x)) _ (hb.comp (measurable_subtype_coe.mul_const x))]
    exact ENNReal.mul_div_cancel (hU x).1 (hU x).2
  have hHM : AEMeasurable H M := by
    rw [hMG]; exact (hb.aemeasurable.mul (hΦ.div hUm.aemeasurable)).smul_measure _
  have hall : ∀ h : G, ∫⁻ k : K, Φ ((k : G) * h) ∂μK = ∫⁻ y, H y ∂M := by
    intro h
    have hHh : AEMeasurable H (Measure.map (fun z : P × K => (z.1 : G) * z.2 * h) (μP.prod μK)) := by
      rw [hmap h]; exact hHM
    rw [← hmap h, lintegral_map' hHh (hmeas h).aemeasurable,
      lintegral_prod_symm (fun z : P × K => H ((z.1 : G) * z.2 * h)) (hHh.comp_aemeasurable (hmeas h).aemeasurable)]
    refine lintegral_congr fun k => ?_
    rw [← hkey]
    refine lintegral_congr fun q => ?_
    simp only [mul_assoc]
  rw [hall g, ← hall 1]
  simp only [mul_one]
end GlobalTheory.IwasawaAE
