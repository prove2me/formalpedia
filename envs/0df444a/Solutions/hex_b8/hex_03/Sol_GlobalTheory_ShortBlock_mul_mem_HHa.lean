-- Prove2me | solution 1 for GlobalTheory.ShortBlock.mul_mem_HHa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:38.168635+00:00
-- url     : https://prove2.me/submissions/d66bcce0-3e0b-42e3-a207-fc6b7f9a62bf

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Theorems.hex_93.hex_ae.Thm_GlobalTheory_ShortBlock_col_injective
import Theorems.hex_02.hex_eb.Thm_GlobalTheory_ShortBlock_pderiv_rename_col_of_ne
import Theorems.hex_9d.hex_74.Thm_GlobalTheory_ShortBlock_mem_harmK_iff
import Theorems.hex_9f.hex_1f.Thm_GlobalTheory_ShortBlock_rowShift_rename_col
import Theorems.hex_53.hex_37.Thm_GlobalTheory_ShortBlock_castAdd_ne_natAdd
import Theorems.hex_d9.hex_4a.Thm_P2M_GlobalTheory_ShortBlock_natAdd_inj__84522aec20e7
import Theorems.hex_bc.hex_2d.Thm_P2M_GlobalTheory_ShortBlock_castAdd_inj__173cacd66531
import Theorems.hex_24.hex_61.Thm_GlobalTheory_ShortBlock_block_apply_left
import Theorems.hex_60.hex_cd.Thm_GlobalTheory_ShortBlock_block_apply_right
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
variable {n₁ n₂ : ℕ}
namespace GlobalTheory.ShortBlock
theorem _root_.solution (cc : T → T) (isX : T → Prop) {a₁ a₂ : T → ℕ → ℕ}
    {P₁ : MvPolynomial (Letter T r n₁) k} {P₂ : MvPolynomial (Letter T r n₂) k}
    (h₁ : P₁ ∈ HHa r n₁ k cc isX a₁) (h₂ : P₂ ∈ HHa r n₂ k cc isX a₂) :
    rename (col (Fin.castAdd n₂)) P₁ * rename (col (Fin.natAdd n₁)) P₂ ∈
      HHa r (n₁ + n₂) k cc isX (fun τ i => a₁ τ i + a₂ τ i) := by
  unfold HHa at *
  unfold RowInv RowDeg at *
  simp only [Set.mem_ofPred_eq] at *
  obtain ⟨h₁H, h₁I, h₁D⟩ := h₁
  obtain ⟨h₂H, h₂I, h₂D⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_harmK_iff] at h₁H h₂H ⊢
    intro τ hτ i i'
    rw [Fin.sum_univ_add]
    have hL : ∀ x : Fin n₁, pderiv (⟨τ, (i, Fin.castAdd n₂ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂))
        (pderiv (⟨cc τ, (i', Fin.castAdd n₂ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂))
          (rename (col (Fin.castAdd n₂)) P₁ * rename (col (Fin.natAdd n₁)) P₂)) =
        rename (col (Fin.natAdd n₁)) P₂ *
          rename (col (Fin.castAdd n₂)) (pderiv (⟨τ, (i, x)⟩ : Formalism.L2.Pj.Letter T r n₁)
            (pderiv ⟨cc τ, (i', x)⟩ P₁)) := by
      intro x
      have e1 : ∀ (ρ : T) (j : Fin (r ρ)), (⟨ρ, (j, Fin.castAdd n₂ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂)) =
          col (Fin.castAdd n₂) ⟨ρ, (j, x)⟩ := fun _ _ => rfl
      have z : ∀ (ρ : T) (j : Fin (r ρ)), pderiv (⟨ρ, (j, Fin.castAdd n₂ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂))
          (rename (col (Fin.natAdd n₁)) P₂) = 0 :=
        fun ρ j => pderiv_rename_col_of_ne (fun y => (castAdd_ne_natAdd x y).symm) ρ j P₂
      rw [Derivation.leibniz, z, smul_zero, zero_add, smul_eq_mul, Derivation.leibniz, z, smul_zero,
        add_zero, smul_eq_mul, e1 τ i, e1 (cc τ) i', pderiv_rename (col_injective castAdd_inj'),
        pderiv_rename (col_injective castAdd_inj')]
    have hR : ∀ x : Fin n₂, pderiv (⟨τ, (i, Fin.natAdd n₁ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂))
        (pderiv (⟨cc τ, (i', Fin.natAdd n₁ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂))
          (rename (col (Fin.castAdd n₂)) P₁ * rename (col (Fin.natAdd n₁)) P₂)) =
        rename (col (Fin.castAdd n₂)) P₁ *
          rename (col (Fin.natAdd n₁)) (pderiv (⟨τ, (i, x)⟩ : Formalism.L2.Pj.Letter T r n₂)
            (pderiv ⟨cc τ, (i', x)⟩ P₂)) := by
      intro x
      have e1 : ∀ (ρ : T) (j : Fin (r ρ)), (⟨ρ, (j, Fin.natAdd n₁ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂)) =
          col (Fin.natAdd n₁) ⟨ρ, (j, x)⟩ := fun _ _ => rfl
      have z : ∀ (ρ : T) (j : Fin (r ρ)), pderiv (⟨ρ, (j, Fin.natAdd n₁ x)⟩ : Formalism.L2.Pj.Letter T r (n₁ + n₂))
          (rename (col (Fin.castAdd n₂)) P₁) = 0 :=
        fun ρ j => pderiv_rename_col_of_ne (fun y => castAdd_ne_natAdd y x) ρ j P₁
      rw [Derivation.leibniz, z, smul_zero, add_zero, smul_eq_mul, Derivation.leibniz, z, smul_zero,
        add_zero, smul_eq_mul, e1 τ i, e1 (cc τ) i', pderiv_rename (col_injective natAdd_inj'),
        pderiv_rename (col_injective natAdd_inj')]
    rw [Finset.sum_congr rfl (fun x _ => hL x), Finset.sum_congr rfl (fun x _ => hR x),
      ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, h₁H τ hτ i i', h₂H τ hτ i i',
      map_zero, map_zero, mul_zero, mul_zero, add_zero]
  · intro σ i i' hii' t
    rw [map_mul, rowShift_rename_col, rowShift_rename_col, h₁I σ i i' hii' t, h₂I σ i i' hii' t]
  · classical
    intro m hm σ i
    obtain ⟨m₁', hm₁, m₂', hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    rw [support_rename_of_injective (col_injective castAdd_inj')] at hm₁
    rw [support_rename_of_injective (col_injective natAdd_inj')] at hm₂
    obtain ⟨m₁, hn₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨m₂, hn₂, rfl⟩ := Finset.mem_image.mp hm₂
    rw [Fin.sum_univ_add]
    simp only [block_apply_left, block_apply_right]
    rw [h₁D m₁ hn₁ σ i, h₂D m₂ hn₂ σ i]
end GlobalTheory.ShortBlock
