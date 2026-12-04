-- Prove2me | solution 1 for GlobalTheory.PMon.Extract.extract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:23:08.155481+00:00
-- url     : https://prove2.me/submissions/7feca442-fdee-406d-b8f8-70764eb1625c

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis
import Theorems.hex_7b.hex_44.Thm_GlobalTheory_PMon_Extract_abstract
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_01.hex_93.Thm_GlobalTheory_PMon_ResR_resMat_apply
import Theorems.hex_ff.hex_dd.Thm_GlobalTheory_PMon_iota_kur
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_PMon_kd_mem_Fil
import Theorems.hex_12.hex_e8.Thm_GlobalTheory_PMon_mem_S0_of_sum_eq
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_PMon_phi_iter_kur
import Theorems.hex_5c.hex_53.Thm_GlobalTheory_PMon_q_mem_Fil
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Extract
namespace GlobalTheory.PMon.Extract
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (r : ℕ) (ω : Fin r → ↥(MaximalUnramifiedExtension l)), (∀ k, fr l r (ω k) = ω k) → ∀ (hdet : (frobMat ω).det ≠ 0) (n : Type) [Fintype n] [DecidableEq n] (U : Fin r → GL n P.R.BdR) (x y : Fin r × n), (∀ m, UnitM P (U m)) → ∀ (A₀ : GL (n × Fin r) P.R.B), (∀ i j, P.φB ((A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B) i j) = (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B) i j) → ∀ W₀ : GL (n × Fin r) P.R.BdR, UnitM P W₀ → (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B).map (ev P 0) = (U0 P ω hdet U : Matrix (n × Fin r) (n × Fin r) P.R.BdR) * Matrix.diagonal (fun j : n × Fin r => tz P (eps x y (j.2, j.1))) * (W₀ : Matrix (n × Fin r) (n × Fin r) P.R.BdR) → ∀ a : n → n → P.R.B, Submodule.span ℚ_[l] (Set.range fun jk : n × Fin r => ω jk.2 • a jk.1) = Submodule.span ℚ_[l] (Set.range (colv P ω A₀)) → ∃ A : GL n P.R.B, (∀ i j, P.φB^[r] ((A : Matrix n n P.R.B) i j) = (A : Matrix n n P.R.B) i j) ∧ ∀ m : Fin r, ∃ W : GL n P.R.BdR, UnitM P W ∧ (A : Matrix n n P.R.B).map (ev P m) = (U m : Matrix n n P.R.BdR) * Matrix.diagonal (fun j => tz P (eps x y (m, j))) * (W : Matrix n n P.R.BdR) := by
  intro l _ P r ω hω hdet n _ _ U x y hU A₀ hA₀ W₀ hW₀ hA a hsp
  classical
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact ⟨1, fun i j => rfl, fun m => m.elim0⟩
  have hcoe : ∀ (m : ℕ) (b : P.R.B), (P.φB ^ m) b = P.φB^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ k ih => intro b; rw [pow_succ, AlgHom.mul_apply, ih, Function.iterate_succ_apply]
  have hWu := hW₀
  unfold UnitM at hWu
  let ι : P.R.B →+* P.R.BdR := (P.ιB : P.R.B →+* P.R.BdR)
  let pGL : GL (n × Fin r) P.R.B :=
    Units.map ((algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).mapMatrix :
      Matrix (n × Fin r) (n × Fin r) ↥(MaximalUnramifiedExtension l) →+* Matrix (n × Fin r) (n × Fin r) P.R.B).toMonoidHom (resGL n ω hdet)
  have hpv : ∀ a b, (pGL : Matrix (n × Fin r) (n × Fin r) P.R.B) a b =
      algebraMap ↥(MaximalUnramifiedExtension l) P.R.B ((resGL n ω hdet : Matrix (n × Fin r) (n × Fin r) ↥(MaximalUnramifiedExtension l)) a b) := fun a b => rfl
  have hqv : ∀ a b, ((pGL⁻¹ : GL (n × Fin r) P.R.B) : Matrix (n × Fin r) (n × Fin r) P.R.B) a b =
      algebraMap ↥(MaximalUnramifiedExtension l) P.R.B ((((resGL n ω hdet)⁻¹ : GL (n × Fin r) ↥(MaximalUnramifiedExtension l)) :
        Matrix (n × Fin r) (n × Fin r) ↥(MaximalUnramifiedExtension l)) a b) := fun a b => rfl
  have hres : (resGL n ω hdet : Matrix (n × Fin r) (n × Fin r) ↥(MaximalUnramifiedExtension l)) = resMat n ω := rfl
  have hwu : ∀ k, IsUnit (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (ω k)) := by
    intro k
    refine IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_)
    intro h0
    apply hdet
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro m
    simp [frobMat, h0]
  have hsp' : Submodule.span ℚ_[l] (Set.range fun (jk : n × Fin r) (i : n) =>
        algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (ω jk.2) * a jk.1 i) =
      Submodule.span ℚ_[l] (Set.range fun (c : n × Fin r) (i : n) =>
        ∑ k, algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (ω k) * (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B) (i, k) c) := by
    have e4 : (fun (jk : n × Fin r) (i : n) => algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (ω jk.2) * a jk.1 i) =
        fun jk => ω jk.2 • a jk.1 := by
      funext jk i
      rw [Pi.smul_apply, Algebra.smul_def]
    rw [e4]
    exact hsp
  have hAι : (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B).map ι =
      ((pGL⁻¹ : GL (n × Fin r) P.R.B) : Matrix (n × Fin r) (n × Fin r) P.R.B).map ι *
        Matrix.blockDiagonal (fun m => (U m : Matrix n n P.R.BdR)) *
        Matrix.diagonal (fun j : n × Fin r => tz P (eps x y (j.2, j.1))) *
        (W₀ : Matrix (n × Fin r) (n × Fin r) P.R.BdR) := by
    have e1 : (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B).map ι =
        (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B).map (ev P 0) := by
      ext i j
      rfl
    have e3 : ((pGL⁻¹ : GL (n × Fin r) P.R.B) : Matrix (n × Fin r) (n × Fin r) P.R.B).map ι =
        ((((resGL n ω hdet)⁻¹ : GL (n × Fin r) ↥(MaximalUnramifiedExtension l)) : Matrix (n × Fin r) (n × Fin r) ↥(MaximalUnramifiedExtension l))).map (kd P) := by
      ext i j
      rw [Matrix.map_apply, Matrix.map_apply, hqv]
      exact iota_kur P _
    have e2 : (U0 P ω hdet U : Matrix (n × Fin r) (n × Fin r) P.R.BdR) =
        ((pGL⁻¹ : GL (n × Fin r) P.R.B) : Matrix (n × Fin r) (n × Fin r) P.R.B).map ι *
          Matrix.blockDiagonal (fun m => (U m : Matrix n n P.R.BdR)) := by
      rw [e3]
      rfl
    rw [e1, hA, e2]
  obtain ⟨A, hA1, hA2⟩ := abstract (F := ℚ_[l]) (B := P.R.B) (R := P.R.BdR) (n := n) hr P.φB ι (S0 P)
    (fun q => by
      rw [mem_S0_of_sum_eq]
      show P.ιB (algebraMap ℚ_[l] P.R.B q) ∈ Fil P 0
      rw [AlgHom.commutes]
      exact q_mem_Fil P q)
    (fun k => algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (ω k))
    (fun k => by rw [hcoe, phi_iter_kur, hω])
    hwu
    (pGL : Matrix (n × Fin r) (n × Fin r) P.R.B)
    ((pGL⁻¹ : GL (n × Fin r) P.R.B) : Matrix (n × Fin r) (n × Fin r) P.R.B)
    (fun a b => by
      rw [hpv, hres, resMat_apply]
      split_ifs
      · rw [hcoe, phi_iter_kur]
      · exact map_zero _)
    (Units.mul_inv pGL)
    (fun a b => by
      rw [mem_S0_of_sum_eq]
      show P.ιB ((pGL : Matrix (n × Fin r) (n × Fin r) P.R.B) a b) ∈ Fil P 0
      rw [hpv, iota_kur]
      exact kd_mem_Fil P _)
    (fun a b => by
      rw [mem_S0_of_sum_eq]
      show P.ιB (((pGL⁻¹ : GL (n × Fin r) P.R.B) : Matrix (n × Fin r) (n × Fin r) P.R.B) a b) ∈ Fil P 0
      rw [hqv, iota_kur]
      exact kd_mem_Fil P _)
    U (fun j : n × Fin r => tz P (eps x y (j.2, j.1)))
    (fun j => by
      unfold tz
      exact (Units.isUnit _).map P.ιB)
    A₀ hA₀ W₀ (fun i j => (mem_S0_of_sum_eq P).mpr (hWu.1 i j)) (fun i j => (mem_S0_of_sum_eq P).mpr (hWu.2 i j)) hAι a hsp'
  refine ⟨A, fun i j => by rw [← hcoe]; exact hA1 i j, fun m => ?_⟩
  obtain ⟨V, hV1, hV2, hV3⟩ := hA2 m
  refine ⟨V, by unfold UnitM; exact ⟨fun i j => (mem_S0_of_sum_eq P).mp (hV1 i j), fun i j => (mem_S0_of_sum_eq P).mp (hV2 i j)⟩, ?_⟩
  rw [← hV3]
  ext i j
  show P.ιB (P.φB^[(m : ℕ)] _) = P.ιB ((P.φB ^ (m : ℕ)) _)
  rw [hcoe]
end GlobalTheory.PMon.Extract
