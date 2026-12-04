-- Prove2me | solution 1 for Formalism.L2.AlgTh.tensor_integral_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:20:46.653297+00:00
-- url     : https://prove2.me/submissions/b4cf2af8-fda8-4b42-8658-3e9b7bf28ab2

import Definitions.hex_6b.hex_61.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementC
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Theorems.hex_43.hex_73.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_odd_b
import Theorems.hex_53.hex_99.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_qint_smul_mem
import Theorems.hex_45.hex_ab.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_img_smul_mem
import Theorems.hex_b5.hex_b3.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_idx_coord_mem
import Theorems.hex_b2.hex_76.Thm_Formalism_ELL_FormalGroupCubeJets_step1
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_1f.hex_a5.Thm_Formalism_L2_Th1_B_Jets_step1
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_5e.hex_d0.Thm_Formalism_L2_Th1_F_th0Basic
import Theorems.hex_de.hex_bd.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_odd_b
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_3f.hex_66.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_opU
import Theorems.hex_07.hex_cc.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_prodFn
import Theorems.hex_b1.hex_97.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_tens4
import Theorems.hex_80.hex_e6.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_linSubst
import Theorems.hex_cb.hex_f1.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_sumProd
import Theorems.hex_49.hex_9f.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_tensor4
import Theorems.hex_aa.hex_53.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_norm_coeff
import Theorems.hex_87.hex_83.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_smul_img_mem
import Theorems.hex_63.hex_40.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_taylorMv_sum
import Theorems.hex_fb.hex_4d.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_trans_mem
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_07.hex_a9.Thm_Formalism_L2_Th1_H_cosetRepsExist
import Theorems.hex_da.hex_42.Thm_Formalism_L2_Th1_H_heisenbergAnalytic
import Theorems.hex_ba.hex_90.Thm_Formalism_L2_Th1_H_stdDataCm
import Theorems.hex_5d.hex_dc.Thm_Formalism_L2_Th1_H_taylorMvComp
import Theorems.hex_fc.hex_d9.Thm_Formalism_L2_Th1_H_taylorMvLinear
import Theorems.hex_ff.hex_08.Thm_Formalism_L2_Th1_H_taylorMvProd
import Theorems.hex_fb.hex_36.Thm_Formalism_L2_Th1_H_taylorMvTens4
import Theorems.hex_74.hex_b9.Thm_Formalism_L2_Th1_Top_HAux_odd_b
import Theorems.hex_be.hex_5f.Thm_P2M_Formalism_L2_Th1_H_quadraticSemicharacter_identity_reformulated__7c2ebc9ec6cd
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH thetaZ)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.CM (omegaK)
open TensorIntegralTorsion
open Formalism.L2.Th1.H Formalism.L2.Th1.H.FormalGroupLawNegation Formalism.L2.Th1.GD
namespace Formalism.L2.AlgTh
theorem _root_.solution : TensZEt := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hOK n _ _ h Λ hSD hSt θ hθ p _ ι g₁ ε hIso hp hidx2 hε hT t αq M hαq hM hαt hMt
  have hidx1 : relIdx (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) ≠ 0 := by
    intro h0
    exact hp (h0 ▸ dvd_zero p)
  have hStd := stdDataCm a₀ b₀ c₀ dK ha hdK lam hlam hOK.1 hOK.2.1 hOK.2.2.1 n h Λ g₁ hIso hSD hSt hidx1 hidx2
  obtain ⟨S, hS⟩ := (cosetRepsExist _ _ _ hidx1).1
  have hΛα : ∀ x ∈ Λ, αq • x ∈ Λ := fun x hx => qint_smul_mem Λ b₀ dK (odd_b hOK) hSt αq hαq x hx
  have huM := smul_img_mem Λ g₁ t _ hMt
  have huα := smul_img_mem Λ g₁ t _ hαt
  let cx : (Fin 4 × n → ℂ) → ℂ := fun x => ε * (↑√↑(relIdx (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ))))⁻¹
      * alphaQ (√↑dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)) x
      * Complex.exp (-↑Real.pi * Complex.I * ↑(Formalism.L2.Th1.H.altE (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
          (g₁ fun w : Fin 4 × n => t w.2) x))
  let fx : (Fin 4 × n → ℂ) → Fin 4 × n → ℂ → ℂ := fun x w => Formalism.L2.Th1.F.opU (cmL a₀ b₀ dK ha hdK lam hlam)
      ((g₁ fun w : Fin 4 × n => t w.2) w + x w) (Formalism.L2.Th1.F.th0 (cmL a₀ b₀ dK ha hdK lam hlam) (lam * ↑a₀ / 2))
  refine ⟨↥S, inferInstance, fun x => ι (cx x),
    fun x => (g₁ fun w : Fin 4 × n => t w.2) + (x : Fin 4 × n → ℂ),
    relIdx (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)), ?_, Nat.pos_of_ne_zero hidx1, hp, ?_, ?_, ?_⟩
  · intro x
    exact norm_coeff ι _ _ hStd.selfDual _ hStd.betaSemi _ hp ε hε _ _ M hM huM (hS.1 x x.2)
  · intro x w
    have hx := img_smul_mem Λ g₁ αq hΛα x (hS.1 x x.2)
    have hv := (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)).add_mem huα hx
    have := idx_coord_mem (cmL a₀ b₀ dK ha hdK lam hlam) _ _ hv w
    simpa [Pi.add_apply, smul_eq_mul, mul_add, mul_assoc] using this
  · intro x w
    have := trans_mem (cmL a₀ b₀ dK ha hdK lam hlam) _ _ _ M huM (hS.1 x x.2) w
    rw [Nat.mul_comm] at this
    simpa [Pi.add_apply] using this
  · let M₀ : Matrix (Fin 4 × n) (Fin 4 × n) ℂ := fun w w' => g₁.symm (Pi.single w' 1) w
    have hmv : ∀ y : Fin 4 × n → ℂ, M₀.mulVec y = g₁.symm y := by
      intro y
      have hy : y = ∑ w' : Fin 4 × n, y w' • (Pi.single w' (1 : ℂ) : Fin 4 × n → ℂ) := by
        ext w
        simp [Finset.sum_apply, Pi.single_apply]
      ext w
      conv_rhs => rw [hy]
      simp [Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, M₀, mul_comm]
    have hF : AnalyticAt ℂ (opU (matH h) t θ) 0 :=
      heisenbergAnalytic (n → ℂ) (matH h) t θ hθ.1 0 (Set.mem_univ _)
    have hth0 := (Formalism.L2.Th1.F.th0Basic _ _ hStd.per hStd.half).1
    have hfac : ∀ x : Fin 4 × n → ℂ, ∀ w : Fin 4 × n, AnalyticAt ℂ (fx x w) 0 :=
      fun x w => analyticAt_opU _ _ hth0
    have hfun : (fun y => Formalism.L2.Th1.H.tens4 (opU (matH h) t θ) (M₀.mulVec y))
        = fun y => ∑ x ∈ S, cx x * Formalism.L2.Th1.H.prodFn (fx x) y := by
      funext y
      rw [hmv, quadraticSemicharacter_identity_reformulated₂ _ _ n h Λ _ _ g₁ hStd ε θ hT S hS t y]
      rfl
    have step1 : Formalism.L2.Th1.H.linSubst M₀ (Formalism.L2.Th1.E.tensor4 (taylorMv (opU (matH h) t θ)))
        = taylorMv (fun y => Formalism.L2.Th1.H.tens4 (opU (matH h) t θ) (M₀.mulVec y)) := by
      rw [taylorMvComp _ _ M₀ _ (analyticAt_tens4 hF), taylorMvTens4 _ _ hF]
    have e1 : taylorMv (fun y => Formalism.L2.Th1.H.tens4 (opU (matH h) t θ) (M₀.mulVec y))
        = ∑ x ∈ S, MvPowerSeries.C (cx x) * taylorMv (Formalism.L2.Th1.H.prodFn (fx x)) := by
      rw [hfun]
      exact (taylorMv_sum taylorMvLinear S cx (fun x => Formalism.L2.Th1.H.prodFn (fx x))
        (fun x => analyticAt_prodFn (hfac x))).2
    calc _ = MvPowerSeries.map (ι : ℂ →+* ℂ_[p])
          (Formalism.L2.Th1.H.linSubst M₀ (Formalism.L2.Th1.E.tensor4 (taylorMv (opU (matH h) t θ)))) := by
          rw [map_linSubst, map_tensor4]
          rfl
      _ = MvPowerSeries.map (ι : ℂ →+* ℂ_[p]) (∑ x ∈ S, MvPowerSeries.C (cx x) *
            ∏ w : Fin 4 × n, Formalism.InvariantFactorPaths.G7.at1 w (Formalism.L2.Th1.F.taylor0 (fx x w))) := by
          rw [step1, e1]
          congr 1
          exact Finset.sum_congr rfl (fun x _ => by rw [taylorMvProd _ _ (hfac x)])
      _ = _ := by
          rw [map_sumProd, Formalism.L2.Th1.Top.thetaZ, Formalism.L2.Th1.E.thetaProd]
          exact (Finset.sum_coe_sort S _).symm
end Formalism.L2.AlgTh
