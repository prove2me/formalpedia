-- Prove2me | solution 1 for QECCertificates.lowerHyp_of_lightSet_card_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:17:41.448928+00:00
-- url     : https://prove2.me/submissions/618ad47e-43ed-47f6-a5fb-44598944c17b

module
public import Definitions.hex_c1.hex_5f.Def_LeanPool_QECCertificates_GF2_Membership
public import Definitions.hex_26.hex_56.Def_LeanPool_QECCertificates_GF2_RankEchelon
public import Definitions.hex_5e.hex_85.Def_LeanPool_QECCertificates_GF2_Witness
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
public import Definitions.hex_43.hex_b6.Def_LeanPool_QECCertificates_GF2_LowerBound
public import Theorems.hex_f8.hex_9d.Thm_QECCertificates_mem_lightSet
public import Theorems.hex_b8.hex_bb.Thm_QECCertificates_mem_lightCand
public import Theorems.hex_f0.hex_ab.Thm_QECCertificates_Matrix_rowSpace_eq_spanL_ofFn
public import Theorems.hex_13.hex_63.Thm_QECCertificates_addSmul_apply
public import Theorems.hex_eb.hex_9b.Thm_QECCertificates_add_self
public import Theorems.hex_f3.hex_6c.Thm_QECCertificates_castSuccEmb_apply
public import Theorems.hex_74.hex_56.Thm_QECCertificates_inKerB_iff
public import Theorems.hex_6e.hex_8e.Thm_QECCertificates_inSpanEch_eq_false_iff
public import Theorems.hex_03.hex_44.Thm_QECCertificates_lightVecs_nil
public import Theorems.hex_09.hex_ad.Thm_QECCertificates_mem_kerL
public import Theorems.hex_db.hex_58.Thm_QECCertificates_mem_lightVecs
public import Theorems.hex_43.hex_7a.Thm_QECCertificates_mem_support
public import Theorems.hex_98.hex_d0.Thm_QECCertificates_rowReduceFrom_cons
public import Theorems.hex_c2.hex_c3.Thm_QECCertificates_rowReduceFrom_nil
public import Theorems.hex_b5.hex_85.Thm_QECCertificates_snocV_castSucc
public import Theorems.hex_93.hex_bb.Thm_QECCertificates_snocV_last
public import Theorems.hex_b8.hex_a7.Thm_QECCertificates_snocV_zero_zero
public import Theorems.hex_ef.hex_f6.Thm_QECCertificates_wtRec_eq_hammingNorm
public import Theorems.hex_9a.hex_f0.Thm_QECCertificates_wtRec_zero
attribute [local simp] QECCertificates.addSmul_apply
attribute [local simp] QECCertificates.add_self
attribute [local simp] QECCertificates.castSuccEmb_apply
attribute [local simp] QECCertificates.lightVecs_nil
attribute [local simp] QECCertificates.mem_kerL
attribute [local simp] QECCertificates.mem_support
attribute [local simp] QECCertificates.rowReduceFrom_cons
attribute [local simp] QECCertificates.rowReduceFrom_nil
attribute [local simp] QECCertificates.snocV_castSucc
attribute [local simp] QECCertificates.snocV_last
attribute [local simp] QECCertificates.snocV_zero_zero
attribute [local simp] QECCertificates.wtRec_zero



set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
namespace QECCertificates
theorem _root_.solution {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin m₂) (Fin n) (ZMod 2))
    {d : ℕ} (h : (lightSet M₁ M₂ d).card = 0) :
    ∀ E, E ∈ LinearMap.ker M₁.toLin' → E ∉ M₂.certificateRowSpace → d ≤ hammingNorm E := by
  intro E hker hnot
  by_contra hlt
  have hlt' : hammingNorm E < d := not_le.mp hlt
  have hne : E ≠ 0 := fun h0 => hnot (h0 ▸ M₂.certificateRowSpace.zero_mem)
  have hpos : 0 < hammingNorm E := Nat.pos_of_ne_zero fun h0 => hne (hammingNorm_eq_zero.mp h0)
  have hcov : E ∈ lightVecs n (d - 1) := by
    refine mem_lightVecs n (d - 1) E ?_
    rw [wtRec_eq_hammingNorm]
    omega
  have hmem : E ∈ lightCand M₁ M₂ d := by
    rw [mem_lightCand]
    exact ⟨hcov, hpos, (inKerB_iff M₁ E).mpr hker,
      (inSpanEch_eq_false_iff (List.ofFn fun i => M₂ i) E).mpr
        (by rwa [Matrix.rowSpace_eq_spanL_ofFn] at hnot)⟩
  have hmem' : E ∈ lightSet M₁ M₂ d := mem_lightSet.mpr hmem
  rw [Finset.card_eq_zero] at h
  rw [h] at hmem'
  simp at hmem'
end QECCertificates
