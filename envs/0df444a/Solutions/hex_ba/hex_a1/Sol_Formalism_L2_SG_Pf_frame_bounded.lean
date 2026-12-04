-- Prove2me | solution 1 for Formalism.L2.SG.Pf.frame_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:01:31.266462+00:00
-- url     : https://prove2.me/submissions/38ae7fed-942a-4abc-808f-dd10192679bf

import Mathlib
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Theorems.hex_d3.hex_89.Thm_P2M_Formalism_L2_SG_Pf_hJ_sum_right__e2dc63fd6f0b
import Theorems.hex_71.hex_ac.Thm_P2M_Formalism_L2_SG_Pf_hJ_conj__1b0ad732291b
import Theorems.hex_db.hex_d7.Thm_Formalism_L2_SG_Pf_hJ_inUJ
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ENNReal
open Matrix
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
section Om
variable (I : AutInst)
end Om
section NO
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end NO
section PureH
variable {n : ℕ} (ε : Fin n → Bool)
private theorem frame_expand_lemma {p k : ℕ} (e f : Fin p → Fin n → ℂ) (z : Fin n → ℂ) (w : Fin k → Fin n → ℂ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hff : ∀ a b, hJ ε (f a) (f b) = 0)
    (hef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0)
    (hez : ∀ a, hJ ε (e a) z = 0) (hfz : ∀ a, hJ ε (f a) z = 0) (hzz : hJ ε z z ≠ 0)
    (hww : ∀ a b, hJ ε (w a) (w b) = if a = b then 1 else 0)
    (hew : ∀ c a, hJ ε (e c) (w a) = 0) (hfw : ∀ c a, hJ ε (f c) (w a) = 0) (hzw : ∀ a, hJ ε z (w a) = 0)
    (hcard : 2 * p + 1 + k = n) (y : Fin n → ℂ) :
    y = ∑ a, hJ ε (f a) y • e a + ∑ a, hJ ε (e a) y • f a + (hJ ε z y / hJ ε z z) • z +
      ∑ b, hJ ε (w b) y • w b := by
  classical
  have hadd : ∀ x y y' : Fin n → ℂ, hJ ε x (y + y') = hJ ε x y + hJ ε x y' := by
    intro x y y'; unfold hJ; simp [Matrix.mulVec_add]
  have hsmul : ∀ (x : Fin n → ℂ) (c : ℂ) (y : Fin n → ℂ), hJ ε x (c • y) = c * hJ ε x y := by
    intro x c y; unfold hJ; simp [Matrix.mulVec_smul]
  have hsum : ∀ (m : ℕ) (x : Fin n → ℂ) (c : Fin m → ℂ) (y : Fin m → Fin n → ℂ),
      hJ ε x (∑ i, c i • y i) = ∑ i, c i * hJ ε x (y i) :=
    fun m x c y => hJ_sum_right' ε Finset.univ x c y
  have hfe : ∀ a b, hJ ε (f a) (e b) = if b = a then 1 else 0 := by
    intro a b; rw [hJ_conj', hef]; split_ifs <;> simp
  have hze : ∀ a, hJ ε z (e a) = 0 := by intro a; rw [hJ_conj', hez]; simp
  have hzf : ∀ a, hJ ε z (f a) = 0 := by intro a; rw [hJ_conj', hfz]; simp
  have hwe : ∀ c a, hJ ε (w c) (e a) = 0 := by intro c a; rw [hJ_conj', hew]; simp
  have hwf : ∀ c a, hJ ε (w c) (f a) = 0 := by intro c a; rw [hJ_conj', hfw]; simp
  have hwz : ∀ c, hJ ε (w c) z = 0 := by intro c; rw [hJ_conj', hzw]; simp
  have ex1 : ∀ c (x1 x2 : Fin p → ℂ) (x3 : ℂ) (x4 : Fin k → ℂ),
      hJ ε (f c) (∑ a, x1 a • e a + ∑ a, x2 a • f a + x3 • z + ∑ b, x4 b • w b) = x1 c := by
    intro c x1 x2 x3 x4
    simp only [hadd, hsmul, hsum, hfe, hff, hfz, hfw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add]
  have ex2 : ∀ c (x1 x2 : Fin p → ℂ) (x3 : ℂ) (x4 : Fin k → ℂ),
      hJ ε (e c) (∑ a, x1 a • e a + ∑ a, x2 a • f a + x3 • z + ∑ b, x4 b • w b) = x2 c := by
    intro c x1 x2 x3 x4
    simp only [hadd, hsmul, hsum, hee, hef, hez, hew, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add]
  have ex3 : ∀ (x1 x2 : Fin p → ℂ) (x3 : ℂ) (x4 : Fin k → ℂ),
      hJ ε z (∑ a, x1 a • e a + ∑ a, x2 a • f a + x3 • z + ∑ b, x4 b • w b) = x3 * hJ ε z z := by
    intro x1 x2 x3 x4
    simp only [hadd, hsmul, hsum, hze, hzf, hzw, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have ex4 : ∀ c (x1 x2 : Fin p → ℂ) (x3 : ℂ) (x4 : Fin k → ℂ),
      hJ ε (w c) (∑ a, x1 a • e a + ∑ a, x2 a • f a + x3 • z + ∑ b, x4 b • w b) = x4 c := by
    intro c x1 x2 x3 x4
    simp only [hadd, hsmul, hsum, hwe, hwf, hwz, hww, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add]
  let Ψ : ((Fin p → ℂ) × (Fin p → ℂ) × ℂ × (Fin k → ℂ)) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x => ∑ a, x.1 a • e a + ∑ a, x.2.1 a • f a + x.2.2.1 • z + ∑ b, x.2.2.2 b • w b
      map_add' := by
        intro x x'
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro r x
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective Ψ := by
    intro x x' h
    have h' : (∑ a, x.1 a • e a + ∑ a, x.2.1 a • f a + x.2.2.1 • z + ∑ b, x.2.2.2 b • w b) =
        ∑ a, x'.1 a • e a + ∑ a, x'.2.1 a • f a + x'.2.2.1 • z + ∑ b, x'.2.2.2 b • w b := h
    have h1 : x.1 = x'.1 := funext fun c => by
      have := congrArg (hJ ε (f c)) h'; rwa [ex1, ex1] at this
    have h2 : x.2.1 = x'.2.1 := funext fun c => by
      have := congrArg (hJ ε (e c)) h'; rwa [ex2, ex2] at this
    have h3 : x.2.2.1 = x'.2.2.1 := by
      have := congrArg (hJ ε z) h'; rw [ex3, ex3] at this; exact mul_right_cancel₀ hzz this
    have h4 : x.2.2.2 = x'.2.2.2 := funext fun c => by
      have := congrArg (hJ ε (w c)) h'; rwa [ex4, ex4] at this
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hdim : Module.finrank ℂ ((Fin p → ℂ) × (Fin p → ℂ) × ℂ × (Fin k → ℂ)) =
      Module.finrank ℂ (Fin n → ℂ) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj y
  have hx' : (∑ a, x.1 a • e a + ∑ a, x.2.1 a • f a + x.2.2.1 • z + ∑ b, x.2.2.2 b • w b) = y := hx
  subst hx'
  simp only [ex1, ex2, ex3, ex4, mul_div_cancel_right₀ _ hzz]
end PureH
section HFin
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end HFin
section Col
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Col
end Formalism.L2.SG.Pf
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.Pf
theorem _root_.solution {p k : ℕ} (e f : Fin p → Fin n → ℂ) (z : Fin n → ℂ) (w : Fin k → Fin n → ℂ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hff : ∀ a b, hJ ε (f a) (f b) = 0)
    (hef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0)
    (hez : ∀ a, hJ ε (e a) z = 0) (hfz : ∀ a, hJ ε (f a) z = 0) (hzz : hJ ε z z ≠ 0)
    (hww : ∀ a b, hJ ε (w a) (w b) = if a = b then 1 else 0)
    (hew : ∀ c a, hJ ε (e c) (w a) = 0) (hfw : ∀ c a, hJ ε (f c) (w a) = 0) (hzw : ∀ a, hJ ε z (w a) = 0)
    (hcard : 2 * p + 1 + k = n) :
    ∃ C : ℝ, ∀ g : Matrix (Fin n) (Fin n) ℂ, Formalism.REAL.inUJ ε g → (∀ a, g *ᵥ e a = e a) →
      (∀ a, g *ᵥ f a = f a) → g *ᵥ z = z → ∀ i j, ‖g i j‖ ≤ C := by
  classical
  have hw : ∀ g : Matrix (Fin n) (Fin n) ℂ, Formalism.REAL.inUJ ε g → (∀ a, g *ᵥ e a = e a) →
      (∀ a, g *ᵥ f a = f a) → g *ᵥ z = z → ∀ b i, ‖(g *ᵥ w b) i‖ ≤ ∑ c, ‖w c i‖ := by
    intro g hg he hf hz b i
    have h1 : ∀ a, hJ ε (f a) (g *ᵥ w b) = 0 := fun a => by
      have := hJ_inUJ ε hg (f a) (w b); rw [hf a] at this; rw [this]; exact hfw a b
    have h2 : ∀ a, hJ ε (e a) (g *ᵥ w b) = 0 := fun a => by
      have := hJ_inUJ ε hg (e a) (w b); rw [he a] at this; rw [this]; exact hew a b
    have h3 : hJ ε z (g *ᵥ w b) = 0 := by
      have := hJ_inUJ ε hg z (w b); rw [hz] at this; rw [this]; exact hzw b
    have hexp := frame_expand_lemma ε e f z w hee hff hef hez hfz hzz hww hew hfw hzw hcard (g *ᵥ w b)
    simp only [h1, h2, h3, zero_smul, Finset.sum_const_zero, zero_div, zero_add] at hexp
    have hnorm : ∑ c, hJ ε (w c) (g *ᵥ w b) * starRingEnd ℂ (hJ ε (w c) (g *ᵥ w b)) = 1 := by
      have h := hJ_inUJ ε hg (w b) (w b)
      rw [hww b b, if_pos rfl] at h
      rw [← h]
      conv_rhs => arg 3; rw [hexp]
      rw [hJ_sum_right']
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hJ_conj' ε (g *ᵥ w b) (w c)]
    have hre : ∑ c, ‖hJ ε (w c) (g *ᵥ w b)‖ ^ 2 = 1 := by
      have := congrArg Complex.re hnorm
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re,
        Complex.one_re] at this
      exact this
    have hd : ∀ c, ‖hJ ε (w c) (g *ᵥ w b)‖ ≤ 1 := by
      intro c
      have hc : ‖hJ ε (w c) (g *ᵥ w b)‖ ^ 2 ≤ 1 := by
        rw [← hre]
        exact Finset.single_le_sum (f := fun c => ‖hJ ε (w c) (g *ᵥ w b)‖ ^ 2)
          (fun c _ => sq_nonneg _) (Finset.mem_univ c)
      nlinarith [norm_nonneg (hJ ε (w c) (g *ᵥ w b))]
    rw [hexp, Finset.sum_apply]
    calc ‖∑ c, (hJ ε (w c) (g *ᵥ w b) • w c) i‖ ≤ ∑ c, ‖(hJ ε (w c) (g *ᵥ w b) • w c) i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ c, ‖w c i‖ := Finset.sum_le_sum fun c _ => by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hd c)
  let T : Fin n → Fin n → ℝ := fun i j =>
    ∑ a, ‖hJ ε (f a) (Pi.single j 1)‖ * ‖e a i‖ + ∑ a, ‖hJ ε (e a) (Pi.single j 1)‖ * ‖f a i‖ +
      ‖hJ ε z (Pi.single j 1) / hJ ε z z‖ * ‖z i‖ + ∑ b, ‖hJ ε (w b) (Pi.single j 1)‖ * ∑ c, ‖w c i‖
  have hT : ∀ i j, 0 ≤ T i j := fun i j => by positivity
  refine ⟨∑ i, ∑ j, T i j, ?_⟩
  intro g hg he hf hz i j
  have hB : ‖g i j‖ ≤ T i j := by
    have hexp := frame_expand_lemma ε e f z w hee hff hef hez hfz hzz hww hew hfw hzw hcard
      (Pi.single j (1 : ℂ))
    have hgij : g i j = (g *ᵥ Pi.single j (1 : ℂ)) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    conv_lhs => rw [hgij, hexp]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, he, hf, hz, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
    · exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
    · exact le_of_eq (norm_mul _ _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hw g hg he hf hz b i) (norm_nonneg _)
  calc ‖g i j‖ ≤ T i j := hB
    _ ≤ ∑ j', T i j' := Finset.single_le_sum (fun j' _ => hT i j') (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', T i' j' := Finset.single_le_sum (f := fun i' => ∑ j', T i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hT i' j') (Finset.mem_univ i)
end Formalism.L2.SG.Pf
