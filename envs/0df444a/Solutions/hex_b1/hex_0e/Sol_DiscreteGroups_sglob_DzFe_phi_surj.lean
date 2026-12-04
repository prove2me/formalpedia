-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.phi_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:46:38.356587+00:00
-- url     : https://prove2.me/submissions/538912b9-e854-44d3-ad92-706f41d9f392

import Mathlib
import Definitions.hex_08.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
import Definitions.hex_3d.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_RhoInvMulSelf
import Theorems.hex_e1.hex_8c.Thm_DiscreteGroups_sglob_DzFe_cycinv_mul_apply
import Theorems.hex_5a.hex_e1.Thm_DiscreteGroups_sglob_DzFe_hpGL_val
import Theorems.hex_1f.hex_87.Thm_DiscreteGroups_sglob_DzFe_umGL_val
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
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



set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution {j : ℕ} (_hj : j < m) (y : Gn g (m + 1)) (hy : IsY j (y : Mt g (m + 1))) :
    ∃ p, phi j p = y := by
  set z : Gn g (m + 1) := (cyc g (m + 1))⁻¹ * y with hzdef
  have hz : ∀ l k, (z : Mt g (m + 1)) l k = (y : Mt g (m + 1)) (finRotate (m + 1) l) k := fun l k => by
    rw [hzdef, Units.val_mul, cycinv_mul_apply]
  set N : SIdx m → ZMod g := fun q => (z : Mt g (m + 1)) q.1.1 q.1.2 with hNdef
  have hzU : ∀ l, l ≠ Fin.last m → ∀ k, (z : Mt g (m + 1)) l k = Um N l k := by
    intro l hl k
    have hσ : ((finRotate (m + 1) l : Fin (m + 1)) : ℕ) = l + 1 := coe_finRotate_of_ne_last hl
    by_cases hkl : k ≤ l
    · have hkl' : (k : ℕ) ≤ l := hkl
      rw [hz, hy.2 k (finRotate (m + 1) l) (by rw [Fin.lt_def, hσ]; omega)]
      simp only [Um, Matrix.of_apply]
      by_cases e : k = l
      · subst e
        rw [if_pos hσ, if_pos rfl]
      · have e' : l ≠ k := Ne.symm e
        have hlk : ¬ l < k := not_lt.2 hkl
        have e2 : ¬ ((finRotate (m + 1) l : Fin (m + 1)) : ℕ) = (k : ℕ) + 1 := by
          rw [hσ]
          intro h'
          exact e (Fin.ext (by omega))
        rw [if_neg e2, if_neg e', dif_neg hlk]
    · have hlk : l < k := not_le.1 hkl
      simp only [Um, Matrix.of_apply, if_neg (ne_of_lt hlk), dif_pos hlk, hNdef]
  set U : Gn g (m + 1) := umGL N with hUdef
  set h : Gn g (m + 1) := z * U⁻¹ with hhdef
  have hrow : ∀ l, l ≠ Fin.last m → ∀ k, (h : Mt g (m + 1)) l k = (1 : Mt g (m + 1)) l k := by
    intro l hl k
    rw [hhdef, Units.val_mul, Matrix.mul_apply]
    simp_rw [hzU l hl]
    rw [← Matrix.mul_apply, ← umGL_val, ← hUdef, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hUinv : (((U⁻¹ : Gn g (m + 1)) : Mt g (m + 1))).BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    let _ := U.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular (um_upper N)
  have hlast : ∀ k : Fin (m + 1), (k : ℕ) ≤ j → (h : Mt g (m + 1)) (Fin.last m) k = 0 := by
    intro k hk
    rw [hhdef, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    by_cases ha : (a : ℕ) ≤ j
    · rw [hz, finRotate_last, hy.1 a ha, zero_mul]
    · rw [hUinv (show k < a by rw [Fin.lt_def]; omega), mul_zero]
  have hdet : (h : Mt g (m + 1)) (Fin.last m) (Fin.last m) ≠ 0 := by
    have hl : (h : Mt g (m + 1)).BlockTriangular OrderDual.toDual := by
      intro a b hab
      have hab' : a < b := hab
      have ha : a ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hab' (Fin.le_last b))
      rw [hrow a ha, Matrix.one_apply_ne (ne_of_lt hab')]
    have hd : (h : Mt g (m + 1)).det = (h : Mt g (m + 1)) (Fin.last m) (Fin.last m) := by
      rw [Matrix.det_of_lowerTriangular _ hl, Fin.prod_univ_castSucc]
      simp [hrow _ (Fin.castSucc_lt_last _).ne]
    rw [← hd]
    exact IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit)
  set t : (ZMod g)ˣ := Units.mk0 _ hdet with htdef
  set w : WIdx m j → ZMod g := fun q => (h : Mt g (m + 1)) (Fin.last m) q.1 with hwdef
  refine ⟨(N, t, w), ?_⟩
  have hH : hpGL (rvec j t w) (by rw [rvec_last]; exact t.ne_zero) = h := by
    apply Units.ext
    ext a b
    rw [hpGL_val]
    simp only [Hp, Matrix.of_apply]
    by_cases ha : a = Fin.last m
    · subst ha
      rw [if_pos rfl]
      simp only [rvec]
      by_cases hb : b = Fin.last m
      · subst hb
        simp [htdef]
      · rw [if_neg hb]
        split_ifs with hb2
        · rfl
        · have hbm : (b : ℕ) ≠ m := fun e => hb (Fin.ext (by simp [e]))
          have := b.2
          have hbj : (b : ℕ) ≤ j := by
            by_contra hc
            exact hb2 ⟨by omega, by omega⟩
          exact (hlast b hbj).symm
    · rw [if_neg ha, hrow a ha]
  show cyc g (m + 1) * hpGL (rvec j t w) _ * umGL N = y
  rw [hH, hhdef, hzdef, ← hUdef]
  group
end DiscreteGroups.sglob.DzFe
