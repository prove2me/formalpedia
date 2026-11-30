-- Prove2me | solution 1 for SheetDecomposition.relDeg_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:56.396951+00:00
-- url     : https://prove2.me/submissions/d8326956-42fc-48f6-b6f5-4c222a3654b4

import Definitions.hex_37.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDim
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_93.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPushForward
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_a6.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_NumericalSegre
import Definitions.hex_fe.hex_b6.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPullB
import Theorems.hex_a9.hex_8b.Thm_SheetDecomposition_map_homFrac
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G MvPolynomial
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
namespace SheetDecomposition
theorem _root_.solution [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] (j : K ↪ K') (y : (Σ b, ι' b) → Ω)
    (hy : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) [(pointIdeal k y).IsPrime] :
    relDeg j (pointIdeal k y) = IntermediateField.relfinrank (fnField k (y ∘ blockIncl j ι')) (fnField k y) := by
  let P' := pointIdeal k y
  let M := MvPolynomial K' Ω
  let L := FractionRing M
  let q : (MRing ι' k ⧸ P') →ₐ[k] M := Ideal.kerLiftAlg (pointConeMap k y)
  have hq : Function.Injective q := Ideal.kerLiftAlg_injective _
  let g : (MRing ι' k ⧸ P') →ₐ[k] L := (IsScalarTower.toAlgHom k M L).comp q
  have hg : Function.Injective g := (IsFractionRing.injective M L).comp hq
  let φ : FractionRing (MRing ι' k ⧸ P') →ₐ[k] L := IsFractionRing.liftAlgHom hg
  let c : Ω →ₐ[k] L := (IsScalarTower.toAlgHom k M L).comp (IsScalarTower.toAlgHom k Ω M)
  let t : K' → L := fun b => algebraMap M L (X b)
  have ht : ∀ b, t b ≠ 0 := by
    intro b h
    apply X_ne_zero (R := Ω) b
    apply IsFractionRing.injective M L
    rw [map_zero]
    exact h
  have hφ : ∀ p, φ (algebraMap (MRing ι' k ⧸ P') _ (Ideal.Quotient.mk P' (X p))) = c (y p) * t p.1 := by
    intro p
    simp only [φ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    show algebraMap M L (q (Ideal.Quotient.mk P' (X p))) = _
    rw [show q (Ideal.Quotient.mk P' (X p)) = pointConeMap k y (X p) from Ideal.kerLiftAlg_mk _ _]
    simp only [pointConeMap, aeval_X, map_mul]
    rfl
  have h1 := map_homFrac P' φ c t y hy ht hφ
  let φ₂ := φ.comp (contractFracMap j P')
  have hφ₂ : ∀ p, φ₂ (algebraMap _ (FractionRing (MRing (fun b => ι' (j b)) k ⧸ contractPrime j P'))
      (Ideal.Quotient.mk (contractPrime j P') (X p))) = c ((y ∘ blockIncl j ι') p) * (t ∘ j) p.1 := by
    intro p
    have hc : contractQuot j P' (Ideal.Quotient.mk (contractPrime j P') (X p)) =
        Ideal.Quotient.mk P' (X (blockIncl j ι' p)) := by
      show Ideal.Quotient.mk P' (rename (blockIncl j ι') (X p)) = _
      rw [rename_X]
    have hcf : contractFracMap j P' (algebraMap _ (FractionRing (MRing (fun b => ι' (j b)) k ⧸ contractPrime j P'))
        (Ideal.Quotient.mk (contractPrime j P') (X p))) =
        algebraMap _ (FractionRing (MRing ι' k ⧸ P')) (contractQuot j P' (Ideal.Quotient.mk (contractPrime j P') (X p))) := by
      unfold contractFracMap
      erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      rfl
    simp only [φ₂, AlgHom.comp_apply]
    rw [hcf, hc, hφ]
    rfl
  have h2 := map_homFrac (contractPrime j P') φ₂ c (t ∘ j) (y ∘ blockIncl j ι') (fun b => hy (j b))
    (fun b => ht (j b)) hφ₂
  unfold relDeg
  rw [← IntermediateField.relfinrank_map_map _ _ φ, IntermediateField.map_map, h1]
  erw [h2]
  exact IntermediateField.relfinrank_map_map _ _ c
end SheetDecomposition
