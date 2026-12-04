-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.exists_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:23.551847+00:00
-- url     : https://prove2.me/submissions/8991fff4-b7b1-4ddc-ba2b-07f30ce2df25

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Theorems.hex_5b.hex_8b.Thm_GlobalTheory_FinAdIdent_mulVec_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinAdIdent
section Generic
variable {A : Type} [CommRing A] {n : ℕ}
private theorem cT_add_twisted_operators {A : Type} [CommRing A] {m k : Type} (σ : A →+* A) (X Y : Matrix m k A) :
    Formalism.UG.cT σ (X + Y) = Formalism.UG.cT σ X + Formalism.UG.cT σ Y := by
  ext i j; simp [Formalism.UG.cT]
private theorem cT_smul_twisted_operators {A : Type} [CommRing A] {m k : Type} (σ : A →+* A) (c : A) (X : Matrix m k A) :
    Formalism.UG.cT σ (c • X) = σ c • Formalism.UG.cT σ X := by
  ext i j; simp [Formalism.UG.cT]
private theorem cT_cT_of_involutive' {A : Type} [CommRing A] {m k : Type} (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x)
    (X : Matrix m k A) : Formalism.UG.cT σ (Formalism.UG.cT σ X) = X := by
  ext i j; simp [Formalism.UG.cT, hσ]
private theorem cT_mul_twisted_operators {A : Type} [CommRing A] {m k l : Type} [Fintype k] (σ : A →+* A) (X : Matrix m k A)
    (Y : Matrix k l A) : Formalism.UG.cT σ (X * Y) = Formalism.UG.cT σ Y * Formalism.UG.cT σ X := by
  simp [Formalism.UG.cT, Matrix.map_mul, Matrix.transpose_mul]
private theorem cT_one_twisted_operators {A : Type} [CommRing A] {m : Type} [DecidableEq m] (σ : A →+* A) :
    Formalism.UG.cT σ (1 : Matrix m m A) = 1 := by
  simp [Formalism.UG.cT, Matrix.map_one]
private theorem orthogonal_idempotent_combination_mul {A : Type} [CommRing A] {m : Type} [Fintype m] {e f g : A} (he : e * e = e) (hf : f * f = f)
    (hg : g * g = g) (hef : e * f = 0) (heg : e * g = 0) (hfg : f * g = 0) (X Y Z X' Y' Z' : Matrix m m A) :
    (e • X + f • Y + g • Z) * (e • X' + f • Y' + g • Z') = e • (X * X') + f • (Y * Y') + g • (Z * Z') := by
  have hfe : f * e = 0 := by rw [mul_comm]; exact hef
  have hge : g * e = 0 := by rw [mul_comm]; exact heg
  have hgf : g * f = 0 := by rw [mul_comm]; exact hfg
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, hf, hg, hef, heg, hfg, hfe, hge, hgf,
    zero_smul, add_zero, zero_add]
private theorem cT_mul_self_eq_one_and_smul_eq_of_idempotent {A : Type} [CommRing A] {n : ℕ} (τ : A →+* A) (hτ : ∀ x, τ (τ x) = x) {p : A}
    (hp : p * p = p) (hq : p * τ p = 0) (a : GL (Fin n) A) :
    Formalism.UG.cT τ (p • a.val + τ p • Formalism.UG.cT τ (a⁻¹).val + (1 - p - τ p) • 1) *
              (p • a.val + τ p • Formalism.UG.cT τ (a⁻¹).val + (1 - p - τ p) • 1) = 1 ∧
      p • (p • a.val + τ p • Formalism.UG.cT τ (a⁻¹).val + (1 - p - τ p) • 1) = p • a.val := by
  have hqq : τ p * τ p = τ p := by rw [← map_mul, hp]
  have hqp : τ p * p = 0 := by rw [mul_comm]; exact hq
  have hrr : (1 - p - τ p) * (1 - p - τ p) = 1 - p - τ p := by linear_combination hp + hqq + 2 * hq
  have hpr : p * (1 - p - τ p) = 0 := by linear_combination -hp - hq
  have hqr : τ p * (1 - p - τ p) = 0 := by linear_combination -hqq - hqp
  have hτr : τ (1 - p - τ p) = 1 - p - τ p := by simp [hτ]; ring
  refine ⟨?_, ?_⟩
  · have hc : Formalism.UG.cT τ (p • a.val + τ p • Formalism.UG.cT τ (a⁻¹).val + (1 - p - τ p) • 1) =
        p • (a⁻¹).val + τ p • Formalism.UG.cT τ a.val + (1 - p - τ p) • 1 := by
      rw [cT_add_twisted_operators, cT_add_twisted_operators, cT_smul_twisted_operators, cT_smul_twisted_operators, cT_smul_twisted_operators, cT_cT_of_involutive' τ hτ, cT_one_twisted_operators, hτ, hτr]
      abel
    rw [hc, orthogonal_idempotent_combination_mul hp hqq hrr hq hpr hqr, ← cT_mul_twisted_operators, Units.inv_mul, cT_one_twisted_operators, Matrix.mul_one,
      ← add_smul, ← add_smul, show p + τ p + (1 - p - τ p) = 1 by ring, one_smul]
  · simp only [smul_add, smul_smul, hp, hq, hpr, zero_smul, add_zero]
end Generic
variable {D : D7}
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
end Loc
end GlobalTheory.FinAdIdent
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.FinAdIdent
theorem _root_.solution (S : Subring A) (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) (hS : ∀ x ∈ S, σ x ∈ S) {n' : ℕ} (h : n = n')
    (J : Matrix (Fin n) (Fin n) A) (J' : Matrix (Fin n') (Fin n') A) (β : GL (Fin n) A) (β' : GL (Fin n') A)
    (u : GL (Fin n) S) (u' : GL (Fin n') S)
    (hu : Formalism.UG.cT σ (β * Formalism.UG.bc S.subtype u).val * J * (β * Formalism.UG.bc S.subtype u).val = 1)
    (hu' : Formalism.UG.cT σ (β' * Formalism.UG.bc S.subtype u').val * J' * (β' * Formalism.UG.bc S.subtype u').val = 1)
    (H : Set (Fin n → A)) (H' : Set (Fin n' → A)) (hH : ∀ x, x ∈ H ↔ ∀ i, (β⁻¹).val.mulVec x i ∈ S)
    (hH' : ∀ x, x ∈ H' ↔ ∀ i, (β'⁻¹).val.mulVec x i ∈ S) (p : S) (hp : p * p = p) (hq : (p : A) * σ p = 0) :
    ∃ (j : Matrix (Fin n') (Fin n) A) (U : Matrix (Fin n') (Fin n) S), Function.Bijective j.mulVec ∧
      Formalism.UG.cT σ j * J' * j = J ∧ j.mulVec '' H = H' ∧ β'.val * U.map S.subtype = j * β.val ∧
      ∀ a b, p * U a b = p * if a.val = b.val then 1 else 0 := by
  subst h
  obtain ⟨b, hb⟩ : ∃ b, b = β * Formalism.UG.bc S.subtype u := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = β' * Formalism.UG.bc S.subtype u' := ⟨_, rfl⟩
  rw [← hb] at hu
  rw [← hb'] at hu'
  have hbcS : ∀ (w : GL (Fin n) S) i k, (Formalism.UG.bc S.subtype w).val i k ∈ S := fun w i k => (w.val i k).2
  have hmul : ∀ X Y : Matrix (Fin n) (Fin n) A, (∀ i k, X i k ∈ S) → (∀ i k, Y i k ∈ S) → ∀ i k, (X * Y) i k ∈ S :=
    fun X Y hX hY i k => by
      rw [Matrix.mul_apply]
      exact S.sum_mem fun l _ => S.mul_mem (hX i l) (hY l k)
  have hpA : (p : A) * p = p := by rw [← Subring.coe_mul, hp]
  set a := Formalism.UG.bc S.subtype (u'⁻¹ * u) with ha
  set y := (p : A) • a.val + σ p • Formalism.UG.cT σ (a⁻¹).val + (1 - (p : A) - σ p) • 1 with hydef
  obtain ⟨hy, hpy⟩ := cT_mul_self_eq_one_and_smul_eq_of_idempotent σ hσ hpA hq a
  rw [← hydef] at hy hpy
  have hy' : y * Formalism.UG.cT σ y = 1 := mul_eq_one_comm.mp hy
  have hyS : ∀ i k, y i k ∈ S := by
    intro i k
    have hai : ∀ i k, (a⁻¹).val i k ∈ S := by
      intro i k; rw [ha, ← map_inv]; exact hbcS _ i k
    simp only [hydef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Formalism.UG.cT, Matrix.transpose_apply,
      Matrix.map_apply]
    refine S.add_mem (S.add_mem (S.mul_mem p.2 (hbcS _ i k)) (S.mul_mem (hS _ p.2) (hS _ (hai k i))))
      (S.mul_mem (S.sub_mem (S.sub_mem S.one_mem p.2) (hS _ p.2)) ?_)
    rw [Matrix.one_apply]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  have hcyS : ∀ i k, Formalism.UG.cT σ y i k ∈ S := fun i k => hS _ (hyS k i)
  have hcuS : ∀ i k, ((Formalism.UG.bc S.subtype u)⁻¹).val i k ∈ S := by
    intro i k; rw [← map_inv]; exact hbcS _ i k
  have hcuS' : ∀ i k, ((Formalism.UG.bc S.subtype u')⁻¹).val i k ∈ S := by
    intro i k; rw [← map_inv]; exact hbcS _ i k

  set U0 := (Formalism.UG.bc S.subtype u').val * y * ((Formalism.UG.bc S.subtype u)⁻¹).val with hU0
  set V0 := (Formalism.UG.bc S.subtype u).val * Formalism.UG.cT σ y * ((Formalism.UG.bc S.subtype u')⁻¹).val with hV0
  have hU0S : ∀ i k, U0 i k ∈ S := hmul _ _ (hmul _ _ (hbcS u') hyS) hcuS
  have hV0S : ∀ i k, V0 i k ∈ S := hmul _ _ (hmul _ _ (hbcS u) hcyS) hcuS'
  set j := b'.val * y * (b⁻¹).val with hj
  set j' := b.val * Formalism.UG.cT σ y * (b'⁻¹).val with hj'
  have h1 : j * j' = 1 := by
    simp only [hj, hj', Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc y, hy', Matrix.one_mul, Units.mul_inv]
  have h2 : j' * j = 1 := by
    simp only [hj, hj', Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (Formalism.UG.cT σ y), hy, Matrix.one_mul, Units.mul_inv]
  have hjβ : j * β.val = β'.val * U0 := by
    simp only [hj, hU0, hb, hb', _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hj'β : j' * β'.val = β.val * V0 := by
    simp only [hj', hV0, hb, hb', _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hβj : (β'⁻¹).val * j = U0 * (β⁻¹).val := by
    calc (β'⁻¹).val * j = (β'⁻¹).val * (j * β.val) * (β⁻¹).val := by
          rw [Matrix.mul_assoc (β'⁻¹).val, Matrix.mul_assoc j, Units.mul_inv, Matrix.mul_one]
      _ = U0 * (β⁻¹).val := by rw [hjβ, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hβj' : (β⁻¹).val * j' = V0 * (β'⁻¹).val := by
    calc (β⁻¹).val * j' = (β⁻¹).val * (j' * β'.val) * (β'⁻¹).val := by
          rw [Matrix.mul_assoc (β⁻¹).val, Matrix.mul_assoc j', Units.mul_inv, Matrix.mul_one]
      _ = V0 * (β'⁻¹).val := by rw [hj'β, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  let US : Matrix (Fin n) (Fin n) S := Matrix.of fun i k => ⟨U0 i k, hU0S i k⟩
  let VS : Matrix (Fin n) (Fin n) S := Matrix.of fun i k => ⟨V0 i k, hV0S i k⟩
  have hUmap : US.map S.subtype = U0 := by ext i k; rfl
  have hVmap : VS.map S.subtype = V0 := by ext i k; rfl
  have hJ : J = Formalism.UG.cT σ (b⁻¹).val * (b⁻¹).val := by
    calc J = Formalism.UG.cT σ (b.val * (b⁻¹).val) * J * (b.val * (b⁻¹).val) := by
          rw [Units.mul_inv, cT_one_twisted_operators, Matrix.one_mul, Matrix.mul_one]
      _ = Formalism.UG.cT σ (b⁻¹).val * (Formalism.UG.cT σ b.val * J * b.val) * (b⁻¹).val := by
          rw [cT_mul_twisted_operators]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]
  have hu2 : ∀ X : Matrix (Fin n) (Fin n) A, Formalism.UG.cT σ b'.val * (J' * (b'.val * X)) = X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul]
  have hy2 : ∀ X : Matrix (Fin n) (Fin n) A, Formalism.UG.cT σ y * (y * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hy, Matrix.one_mul]
  have hpU : (p : A) • U0 = (p : A) • 1 := by
    calc (p : A) • U0 = (Formalism.UG.bc S.subtype u').val * ((p : A) • y) * ((Formalism.UG.bc S.subtype u)⁻¹).val := by
          rw [hU0, Matrix.mul_smul, Matrix.smul_mul]
      _ = (Formalism.UG.bc S.subtype u').val * ((p : A) • a.val) * ((Formalism.UG.bc S.subtype u)⁻¹).val := by rw [hpy]
      _ = (p : A) • 1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ha, map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc,
            Units.mul_inv, Matrix.one_mul, Units.mul_inv]
  refine ⟨j, US, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro x x' hxx
      have := congrArg j'.mulVec hxx
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.one_mulVec] at this
    · intro x'
      exact ⟨j'.mulVec x', by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]⟩
  · rw [hJ, hj, cT_mul_twisted_operators, cT_mul_twisted_operators]
    simp only [Matrix.mul_assoc]
    rw [hu2, hy2]
  · ext x'
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hH']
      intro i
      rw [Matrix.mulVec_mulVec, hβj, ← Matrix.mulVec_mulVec, ← hUmap]
      exact mulVec_int S US _ ((hH x).1 hx) i
    · intro hx'
      refine ⟨j'.mulVec x', ?_, ?_⟩
      · rw [hH]
        intro i
        rw [Matrix.mulVec_mulVec, hβj', ← Matrix.mulVec_mulVec, ← hVmap]
        exact mulVec_int S VS _ ((hH' x').1 hx') i
      · rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  · rw [hUmap, hjβ]
  · intro a' b''
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul]
    have e := congrFun (congrFun hpU a') b''
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    show (p : A) * U0 a' b'' = (p : A) * ((if a'.val = b''.val then 1 else 0 : S) : A)
    rw [e, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (congrArg Fin.val h1) h2
    · exact absurd (Fin.ext h2) h1
    · simp
end GlobalTheory.FinAdIdent
