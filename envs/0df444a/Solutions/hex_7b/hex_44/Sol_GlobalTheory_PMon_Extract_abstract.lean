-- Prove2me | solution 1 for GlobalTheory.PMon.Extract.abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:58.504975+00:00
-- url     : https://prove2.me/submissions/3fdca233-6515-403f-b64f-b3486c2e2d94

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis
import Theorems.hex_e3.hex_27.Thm_GlobalTheory_PMon_Extract_exists_matrix_of_span
import Theorems.hex_2b.hex_e7.Thm_GlobalTheory_PMon_Extract_mul_mem_sub
import Theorems.hex_31.hex_cc.Thm_GlobalTheory_PMon_Extract_blocks
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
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
theorem _root_.solution {F B R n : Type} [Field F] [CommRing B] [Algebra F B] [CommRing R] [Fintype n] [DecidableEq n]
    {r : ℕ} (hr : 0 < r) (φ : B →ₐ[F] B) (ι : B →+* R) (S : Subring R) (hS : ∀ q : F, ι (algebraMap F B q) ∈ S)
    (w : Fin r → B) (hw : ∀ k, (φ ^ r) (w k) = w k) (hwu : ∀ k, IsUnit (w k))
    (p q : Matrix (n × Fin r) (n × Fin r) B) (hp : ∀ a b, p a b = if a.1 = b.1 then (φ ^ (a.2 : ℕ)) (w b.2) else 0)
    (hpq : p * q = 1) (hpS : ∀ a b, ι (p a b) ∈ S) (hqS : ∀ a b, ι (q a b) ∈ S)
    (U : Fin r → GL n R) (d : n × Fin r → R) (hd : ∀ x, IsUnit (d x))
    (A₀ : GL (n × Fin r) B)
    (hA₀ : ∀ i j, φ ((A₀ : Matrix (n × Fin r) (n × Fin r) B) i j) = (A₀ : Matrix (n × Fin r) (n × Fin r) B) i j)
    (W₀ : GL (n × Fin r) R) (hW₀ : ∀ i j, (W₀ : Matrix (n × Fin r) (n × Fin r) R) i j ∈ S)
    (hW₀' : ∀ i j, ((W₀⁻¹ : GL (n × Fin r) R) : Matrix (n × Fin r) (n × Fin r) R) i j ∈ S)
    (hA : (A₀ : Matrix (n × Fin r) (n × Fin r) B).map ι =
      q.map ι * Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d *
        (W₀ : Matrix (n × Fin r) (n × Fin r) R))
    (a : n → n → B)
    (hsp : Submodule.span F (Set.range fun (jk : n × Fin r) (i : n) => w jk.2 * a jk.1 i) =
      Submodule.span F (Set.range fun (c : n × Fin r) (i : n) =>
        ∑ k, w k * (A₀ : Matrix (n × Fin r) (n × Fin r) B) (i, k) c)) :
    ∃ A : GL n B, (∀ i j, (φ ^ r) ((A : Matrix n n B) i j) = (A : Matrix n n B) i j) ∧
      ∀ m : Fin r, ∃ V : GL n R, (∀ i j, (V : Matrix n n R) i j ∈ S) ∧
        (∀ i j, ((V⁻¹ : GL n R) : Matrix n n R) i j ∈ S) ∧
        (A : Matrix n n B).map (fun b => ι ((φ ^ (m : ℕ)) b)) =
          (U m : Matrix n n R) * Matrix.diagonal (fun j => d (j, m)) * (V : Matrix n n R) := by
  classical
  have hfix : ∀ (m : ℕ) (x : B), φ x = x → (φ ^ m) x = x := by
    intro m x hx
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgHom.mul_apply, hx, ih]
  obtain ⟨G, hG⟩ := exists_matrix_of_span (F := F)
    (fun (jk : n × Fin r) (i : n) => w jk.2 * a jk.1 i)
    (fun (c : n × Fin r) (i : n) => ∑ k, w k * (A₀ : Matrix (n × Fin r) (n × Fin r) B) (i, k) c) hsp.le
  obtain ⟨G', hG'⟩ := exists_matrix_of_span (F := F)
    (fun (c : n × Fin r) (i : n) => ∑ k, w k * (A₀ : Matrix (n × Fin r) (n × Fin r) B) (i, k) c)
    (fun (jk : n × Fin r) (i : n) => w jk.2 * a jk.1 i) hsp.ge
  set A : Matrix n n B := Matrix.of fun i j => a j i with hAdef
  set Gm : Matrix (n × Fin r) (n × Fin r) B := G.map (algebraMap F B) with hGm
  set G'm : Matrix (n × Fin r) (n × Fin r) B := G'.map (algebraMap F B) with hG'm
  set D : Matrix (n × Fin r) (n × Fin r) B := Matrix.blockDiagonal fun m : Fin r => A.map ⇑(φ ^ (m : ℕ)) with hDdef
  have hY : ∀ (i : n) (m : Fin r) (e : n × Fin r), (p * (A₀ : Matrix (n × Fin r) (n × Fin r) B)) (i, m) e =
      (φ ^ (m : ℕ)) (∑ k, w k * (A₀ : Matrix (n × Fin r) (n × Fin r) B) (i, k) e) := by
    intro i m e
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, hfix _ _ (hA₀ _ _)]
  have hZ : ∀ (i : n) (m : Fin r) (c : n × Fin r), (D * p) (i, m) c = (φ ^ (m : ℕ)) (w c.2 * a c.1 i) := by
    intro i m c
    have hinner : ∀ x : n, ∑ k : Fin r, D (i, m) (x, k) * p (x, k) c =
        (φ ^ (m : ℕ)) (a x i) * (if x = c.1 then (φ ^ (m : ℕ)) (w c.2) else 0) := by
      intro x
      rw [Fintype.sum_eq_single m]
      · simp only [hDdef, Matrix.blockDiagonal_apply_eq, Matrix.map_apply, hAdef, Matrix.of_apply, hp]
      · intro k hk
        rw [hDdef, Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm hk), zero_mul]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul]
    rw [mul_comm]
  have hZY : D * p = p * (A₀ : Matrix (n × Fin r) (n × Fin r) B) * Gm := by
    ext ⟨i, m⟩ c
    rw [hZ, hG (φ ^ (m : ℕ)) c i, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hY]
    rfl
  have hYZ : p * (A₀ : Matrix (n × Fin r) (n × Fin r) B) = D * p * G'm := by
    ext ⟨i, m⟩ c
    rw [hY, hG' (φ ^ (m : ℕ)) c i, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hZ]
    rfl
  have hqp : q * p = 1 := mul_eq_one_comm.mp hpq
  have hL : ((A₀⁻¹ : GL (n × Fin r) B) : Matrix (n × Fin r) (n × Fin r) B) * q *
      (p * (A₀ : Matrix (n × Fin r) (n × Fin r) B)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc q, hqp, Matrix.one_mul]
    exact Units.inv_mul A₀
  have hGG : Gm * G'm = 1 := by
    calc Gm * G'm = (((A₀⁻¹ : GL (n × Fin r) B) : Matrix (n × Fin r) (n × Fin r) B) * q *
          (p * (A₀ : Matrix (n × Fin r) (n × Fin r) B))) * (Gm * G'm) := by rw [hL, Matrix.one_mul]
      _ = ((A₀⁻¹ : GL (n × Fin r) B) : Matrix (n × Fin r) (n × Fin r) B) * q *
          (p * (A₀ : Matrix (n × Fin r) (n × Fin r) B) * Gm * G'm) := by simp only [Matrix.mul_assoc]
      _ = ((A₀⁻¹ : GL (n × Fin r) B) : Matrix (n × Fin r) (n × Fin r) B) * q *
          (p * (A₀ : Matrix (n × Fin r) (n × Fin r) B)) := by rw [← hZY, ← hYZ]
      _ = 1 := hL
  have hD : D = p * (A₀ : Matrix (n × Fin r) (n × Fin r) B) * Gm * q := by
    calc D = D * (p * q) := by rw [hpq, Matrix.mul_one]
      _ = D * p * q := by rw [Matrix.mul_assoc]
      _ = p * (A₀ : Matrix (n × Fin r) (n × Fin r) B) * Gm * q := by rw [hZY]
  have hDinv : D * (p * G'm * ((A₀⁻¹ : GL (n × Fin r) B) : Matrix (n × Fin r) (n × Fin r) B) * q) = 1 := by
    rw [hD]
    calc p * (A₀ : Matrix (n × Fin r) (n × Fin r) B) * Gm * q *
          (p * G'm * ((A₀⁻¹ : GL (n × Fin r) B) : Matrix (n × Fin r) (n × Fin r) B) * q) =
        p * ((A₀ : Matrix (n × Fin r) (n × Fin r) B) * ((Gm * (q * p) * G'm) *
          (((A₀⁻¹ : GL (n × Fin r) B) : Matrix (n × Fin r) (n × Fin r) B) * q))) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hqp, Matrix.mul_one, hGG, Matrix.one_mul, ← Matrix.mul_assoc (A₀ : Matrix (n × Fin r) (n × Fin r) B),
            Units.mul_inv, Matrix.one_mul, hpq]
  have hdetD : IsUnit D.det := Matrix.isUnit_det_of_right_inverse hDinv
  rw [hDdef, Matrix.det_blockDiagonal] at hdetD
  have hdetA : IsUnit A.det := by
    have h0 := isUnit_of_dvd_unit
      (Finset.dvd_prod_of_mem (fun m : Fin r => (A.map ⇑(φ ^ (m : ℕ))).det) (Finset.mem_univ ⟨0, hr⟩)) hdetD
    have hm0 : A.map ⇑(φ ^ ((⟨0, hr⟩ : Fin r) : ℕ)) = A := by
      ext i j
      simp
    simpa only [hm0] using h0
  refine ⟨Matrix.nonsingInvUnit A hdetA, ?_, ?_⟩
  · intro i j
    change (φ ^ r) (a j i) = a j i
    have hyfix : ∀ e : n × Fin r, (φ ^ r) (∑ k, w k * (A₀ : Matrix (n × Fin r) (n × Fin r) B) (i, k) e) =
        ∑ k, w k * (A₀ : Matrix (n × Fin r) (n × Fin r) B) (i, k) e := by
      intro e
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hw k, hfix _ _ (hA₀ _ _)]
    have h1 := hG (φ ^ r) (j, ⟨0, hr⟩) i
    have h2 := hG (AlgHom.id F B) (j, ⟨0, hr⟩) i
    simp only [hyfix, AlgHom.id_apply] at h1 h2
    rw [← h2, map_mul, hw] at h1
    exact (hwu _).mul_left_cancel h1
  · intro m
    set Wm : Matrix (n × Fin r) (n × Fin r) R := (W₀ : Matrix (n × Fin r) (n × Fin r) R) * Gm.map ι * q.map ι with hWm
    set W'm : Matrix (n × Fin r) (n × Fin r) R :=
      p.map ι * G'm.map ι * ((W₀⁻¹ : GL (n × Fin r) R) : Matrix (n × Fin r) (n × Fin r) R) with hW'm
    have hGS : ∀ i j, (Gm.map ι) i j ∈ S := fun i j => hS (G i j)
    have hG'S : ∀ i j, (G'm.map ι) i j ∈ S := fun i j => hS (G' i j)
    have hWS : ∀ i j, Wm i j ∈ S := fun i j =>
      mul_mem_sub S (fun i j => mul_mem_sub S hW₀ hGS i j) hqS i j
    have hW'S : ∀ i j, W'm i j ∈ S := fun i j =>
      mul_mem_sub S (fun i j => mul_mem_sub S hpS hG'S i j) hW₀' i j
    have hWW : Wm * W'm = 1 := by
      calc Wm * W'm = (W₀ : Matrix (n × Fin r) (n × Fin r) R) * ((Gm * (q * p) * G'm).map ι) *
            ((W₀⁻¹ : GL (n × Fin r) R) : Matrix (n × Fin r) (n × Fin r) R) := by
            simp only [hWm, hW'm, Matrix.map_mul, Matrix.mul_assoc]
        _ = 1 := by
            rw [hqp, Matrix.mul_one, hGG, Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.mul_one, Units.mul_inv]
    have hpqι : p.map ι * q.map ι = 1 := by
      rw [← Matrix.map_mul, hpq, Matrix.map_one _ (map_zero ι) (map_one ι)]
    let E : Fin r → GL n R := fun m =>
      Units.map (ι.comp ((φ ^ (m : ℕ) : B →ₐ[F] B) : B →+* B)).mapMatrix.toMonoidHom (Matrix.nonsingInvUnit A hdetA)
    have hEm : (E m : Matrix n n R) = (Matrix.nonsingInvUnit A hdetA : Matrix n n B).map
        (fun b => ι ((φ ^ (m : ℕ)) b)) := by
      ext i j
      rfl
    have hblk : Matrix.blockDiagonal (fun m => (E m : Matrix n n R)) =
        Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d * Wm := by
      calc Matrix.blockDiagonal (fun m => (E m : Matrix n n R)) = D.map ι := by
            rw [hDdef, Matrix.blockDiagonal_map _ _ (map_zero ι)]
            rfl
        _ = p.map ι * (A₀ : Matrix (n × Fin r) (n × Fin r) B).map ι * Gm.map ι * q.map ι := by
            rw [hD]
            simp only [Matrix.map_mul]
        _ = p.map ι * (q.map ι * Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d *
            (W₀ : Matrix (n × Fin r) (n × Fin r) R)) * Gm.map ι * q.map ι := by rw [hA]
        _ = (p.map ι * q.map ι) * Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d *
            ((W₀ : Matrix (n × Fin r) (n × Fin r) R) * Gm.map ι * q.map ι) := by simp only [Matrix.mul_assoc]
        _ = Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d * Wm := by
            rw [hpqι, Matrix.one_mul]
    obtain ⟨V, hV1, hV2, hV3⟩ := blocks S E U d hd Wm W'm hWS hW'S hWW hblk m
    exact ⟨V, hV1, hV2, by rw [← hEm]; exact hV3⟩
end GlobalTheory.PMon.Extract
