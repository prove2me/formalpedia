-- Prove2me | solution 1 for UpperTheory.RealTr.clifEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:30:39.734079+00:00
-- url     : https://prove2.me/submissions/aa93e285-330c-4c2f-83f2-09b9edc51e65

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_7b.hex_87.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SgMulSelf
import Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_9b.hex_90.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifEx
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_60.hex_87.Thm_UpperTheory_RealTr_carEx
import Theorems.hex_6d.hex_95.Thm_UpperTheory_RealTr_cfBasic
import Theorems.hex_2a.hex_f4.Thm_UpperTheory_RealTr_chRF
import Theorems.hex_7b.hex_d0.Thm_UpperTheory_RealTr_sig_coe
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
attribute [local simp] UpperTheory.RealTr.sig_coe


section
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
namespace UpperTheory.RealTr.ClifP
variable {n : ℕ}
private lemma rr_sq : rr * rr = 1 / 2 := by
  unfold rr
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num
private lemma rr_conj : star rr = rr := by
  unfold rr
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
private lemma pr_comm (a b : Fin n) : pr a b = pr b a := by
  unfold pr
  simp only [min_comm a b, max_comm a b]
private lemma cs_conj (a b : Fin n) : star (cs a b) = cs a b := by
  unfold cs; split_ifs <;> simp [rr_conj]
private lemma cs_lt {a b : Fin n} (h : a < b) : cs a b = 0 := by simp [cs, h]
private lemma cs_gt {a b : Fin n} (h : b < a) : cs a b = 1 := by
  simp [cs, h, not_lt.mpr h.le]
private lemma anti {R : Type} [Ring R] [Algebra ℂ R] (u u' v v' e : R) (s t s' t' : ℂ)
    (h1 : u * u' + u' * u = 0) (h2 : u * v' + v' * u = e) (h3 : v * u' + u' * v = e)
    (h4 : v * v' + v' * v = 0) :
    (s • u + t • v) * (s' • u' + t' • v') + (s' • u' + t' • v') * (s • u + t • v)
      = (s * t' + t * s') • e := by
  calc (s • u + t • v) * (s' • u' + t' • v') + (s' • u' + t' • v') * (s • u + t • v)
      = (s * s') • (u * u' + u' * u) + (s * t') • (u * v' + v' * u)
        + (t * s') • (v * u' + u' * v) + (t * t') • (v * v' + v' * v) := by
        simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add, mul_comm s' s, mul_comm t' t,
          mul_comm s' t, mul_comm t' s]
        abel
    _ = (s * t' + t * s') • e := by
        rw [h1, h2, h3, h4, smul_zero, smul_zero, zero_add, add_zero, add_smul]
private lemma comb1 (a b d e : Fin n) (h : pr a b = pr d e) :
    cs a b * cs e d + cs b a * cs d e = if b = d ∧ a = e then 1 else 0 := by
  simp only [pr, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [min_def, min_def] at h1
  rw [max_def, max_def] at h2
  unfold cs
  split_ifs at h1 h2 <;> split_ifs <;> first | omega | (simp_all [rr_sq]; done) | (simp_all [rr_sq]; norm_num)
private lemma relC (α : Io n → Mt n) (h1 : ∀ i j, α i * α j + α j * α i = 0)
    (h2 : ∀ i j, α i * (α j)ᴴ + (α j)ᴴ * α i = if i = j then 1 else 0) : Clif (cM α) := by
  intro a b d e
  have k2 : α (pr a b) * (α (pr d e))ᴴ + (α (pr d e))ᴴ * α (pr a b)
      = if pr a b = pr d e then 1 else 0 := h2 _ _
  have k3 : (α (pr a b))ᴴ * α (pr d e) + α (pr d e) * (α (pr a b))ᴴ
      = if pr a b = pr d e then 1 else 0 := by
    rw [add_comm, h2]
    simp only [eq_comm]
  have k4 : (α (pr a b))ᴴ * (α (pr d e))ᴴ + (α (pr d e))ᴴ * (α (pr a b))ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose (h1 (pr d e) (pr a b))
    simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul] using this
  unfold cM
  rw [anti _ _ _ _ _ _ _ _ _ (h1 _ _) k2 k3 k4]
  by_cases hp : pr a b = pr d e
  · rw [comb1 a b d e hp, if_pos hp]
    split_ifs <;> simp
  · rw [if_neg hp, smul_zero, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hp (pr_comm _ _)
private lemma adjC (α : Io n → Mt n) (a b : Fin n) : (cM α a b)ᴴ = cM α b a := by
  unfold cM
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, cs_conj, cs_conj, pr_comm b a, add_comm]
private lemma sg_sum (a : Fin n) : ∑ d, sg a d = 2 * rhoV n a := by
  simp only [sg, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
  simp only [rhoV]
  have := a.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring
private lemma rt_eq (i : Io n) (a : Fin n) :
    rt i.1.1 i.1.2 a = ∑ d, if pr a d = i then sg a d else 0 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := i
  dsimp only at hpq
  simp only [pr, Subtype.mk.injEq, Prod.mk.injEq, rt, Pi.sub_apply, Pi.single_apply]
  rw [Finset.sum_eq_single_of_mem (if a = p then q else p) (Finset.mem_univ _)]
  · simp only [sg, min_def, max_def]
    split_ifs <;> first | omega | norm_num
  · intro d _ hd
    simp only [sg, min_def, max_def]
    split_ifs at hd <;> split_ifs <;> first | rfl | omega | norm_num
private lemma sgN (A : Finset (Io n)) (a : Fin n) :
    ∑ d, sg a d * (if pr a d ∈ A then 1 else 0) = ∑ i ∈ A, rt i.1.1 i.1.2 a := by
  simp_rw [rt_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp
private lemma Dlt (α : Io n → Mt n)
    (h3 : ∀ i, (α i)ᴴ * α i = Matrix.diagonal fun A => if i ∈ A then 1 else 0)
    {a d : Fin n} (h : a < d) :
    cM α a d * cM α d a = Matrix.diagonal fun A => if pr a d ∈ A then 1 else 0 := by
  unfold cM
  rw [cs_lt h, cs_gt h, pr_comm d a]
  simp only [zero_smul, one_smul, zero_add, add_zero]
  exact h3 _
private lemma Dall (α : Io n → Mt n) (hc : Clif (cM α))
    (h3 : ∀ i, (α i)ᴴ * α i = Matrix.diagonal fun A => if i ∈ A then 1 else 0)
    (a d : Fin n) :
    cM α a d * cM α d a = Matrix.diagonal fun A =>
      1 / 2 + (sg a d : ℂ) * ((if pr a d ∈ A then 1 else 0) - 1 / 2) := by
  rcases lt_trichotomy a d with h | h | h
  · rw [Dlt α h3 h]
    congr 1
    funext A
    simp [sg, h, not_lt.mpr h.le]
  · subst h
    have hcl := hc a a a a
    simp only [and_self, if_true] at hcl
    have hX : cM α a a * cM α a a = (1 / 2 : ℂ) • (1 : Mt n) := by
      have h2 : (2 : ℂ) • (cM α a a * cM α a a) = 1 := by
        rw [two_smul]
        exact hcl
      calc cM α a a * cM α a a = (1 / 2 : ℂ) • ((2 : ℂ) • (cM α a a * cM α a a)) := by
            rw [smul_smul]
            norm_num
        _ = _ := by rw [h2]
    rw [hX]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, sg]
  · have hcl := hc a d d a
    simp only [and_self, if_true] at hcl
    have e := Dlt α h3 h
    have hs : cM α a d * cM α d a = 1 - cM α d a * cM α a d := eq_sub_of_add_eq hcl
    rw [hs, e, pr_comm d a]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, sg, h, not_lt.mpr h.le]
    split_ifs <;> norm_num
private lemma diagC (α : Io n → Mt n) (hc : Clif (cM α))
    (h3 : ∀ i, (α i)ᴴ * α i = Matrix.diagonal fun A => if i ∈ A then 1 else 0) (a : Fin n) :
    spn (cM α) a a = Matrix.diagonal fun A => ((eta A a : ℝ) : ℂ) := by
  have key : ∀ A : Finset (Io n), (∑ d, ((1 / 2 : ℂ) + (sg a d : ℂ) * ((if pr a d ∈ A then 1 else 0) - 1 / 2)))
      - (n : ℂ) / 2 = ((eta A a : ℝ) : ℂ) := by
    intro A
    have c1 : ∑ d, (sg a d : ℂ) = 2 * (rhoV n a : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) (sg_sum a)
      push_cast at this
      exact this
    have c2 : ∑ d, (sg a d : ℂ) * (if pr a d ∈ A then 1 else 0)
        = ((∑ i ∈ A, rt i.1.1 i.1.2 a : ℝ) : ℂ) := by
      rw [← sgN A a]
      push_cast
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> simp
    have e : eta A a = -rhoV n a + ∑ i ∈ A, rt i.1.1 i.1.2 a := by
      simp [eta, Finset.sum_apply]
    rw [e]
    push_cast
    push_cast at c2
    simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c1, c2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold spn
  simp only [if_true]
  simp_rw [Dall α hc h3 a]
  ext i j
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.algebraMap_matrix_apply]
  split_ifs with hij
  · subst hij
    exact key i
  · simp
private lemma ex_sum {κ : Type} (s : Finset κ) (f : κ → Wt n) :
    ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cfBasic n).2.1
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, (cfBasic n).1, ih]
private lemma chrC : ∑ A : Finset (Io n), ex (eta A) = (2 : ℂ) ^ n • chR n := by
  obtain ⟨hadd, h0, -⟩ := cfBasic n
  obtain ⟨-, -, -, -, -, -, -, hw, hwB⟩ := chRF n
  have s1 : ∀ A : Finset (Io n), ex (eta A) = ex (-rhoV n) * ∏ i ∈ A, ex (rt i.1.1 i.1.2) := by
    intro A
    rw [eta, hadd, ex_sum]
  simp_rw [s1]
  rw [← Finset.mul_sum, ← Finset.powerset_univ, ← Finset.prod_one_add,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Io n => i.1.1 = i.1.2)]
  have hcard' : (Finset.univ.filter (fun i : Io n => i.1.1 = i.1.2)).card
      = (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_nbij' (fun i => i.1.1) (fun a => ⟨(a, a), le_refl a⟩) ?_ ?_ ?_ ?_
    · intro i _
      simp
    · intro a _
      simp
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      apply Subtype.ext
      ext <;> simp [h]
    · intro a _
      rfl
  have hcard : (Finset.univ.filter (fun i : Io n => i.1.1 = i.1.2)).card = n := by
    rw [hcard', Finset.card_univ, Fintype.card_fin]
  have d1 : ∏ i ∈ Finset.univ.filter (fun i : Io n => i.1.1 = i.1.2), (1 + ex (rt i.1.1 i.1.2))
      = (2:ℂ) ^ n • (1 : FR n) := by
    rw [Finset.prod_congr rfl (g := fun _ => (1 : FR n) + 1)]
    · rw [Finset.prod_const, hcard, ← two_mul, mul_one]
      rw [show (2 : FR n) = (2:ℂ) • (1 : FR n) by rw [two_smul, one_add_one_eq_two]]
      rw [smul_pow, one_pow]
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      rw [h]
      simp [rt, h0]
  have d2 : ∏ i ∈ Finset.univ.filter (fun i : Io n => ¬ i.1.1 = i.1.2), (1 + ex (rt i.1.1 i.1.2))
      = ∏ p ∈ posP n, (1 + ex (rt p.1 p.2)) := by
    refine Finset.prod_nbij' (fun i => i.1) (fun p => pr p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      simp only [posP, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_ne i.2 h
    · intro p hp
      simp only [posP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [pr, min_eq_left hp.le, max_eq_right hp.le, hp.ne]
    · intro i hi
      apply Subtype.ext
      simp [pr, min_eq_left i.2, max_eq_right i.2]
    · intro p hp
      simp only [posP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [pr, min_eq_left hp.le, max_eq_right hp.le]
    · intro i _
      rfl
  rw [d1, d2]
  have d3 : ∏ p ∈ posP n, (1 + ex (rt p.1 p.2))
      = ex (wtB (posP n)) * ∏ p ∈ posP n, (1 + ex (-rt p.1 p.2)) := by
    rw [hwB, ex_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [mul_add, mul_one, ← hadd, add_neg_cancel, h0, add_comm]
  rw [d3, hw]
  unfold chR
  rw [smul_mul_assoc, one_mul, mul_smul_comm, ← mul_assoc, ← hadd]
  congr 3
  rw [two_smul]
  abel
end UpperTheory.RealTr.ClifP
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
namespace UpperTheory.RealTr
theorem _root_.solution :
    ∀ n : ℕ, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (c : Fin n → Fin n → Matrix J J ℂ) (η : J → Wt n), ClifMod c η := by
  intro n
  obtain ⟨α, h1, h2, h3⟩ := carEx (ClifP.Io n)
  exact ⟨Finset (ClifP.Io n), inferInstance, inferInstance, ClifP.cM α, ClifP.eta,
    ⟨ClifP.relC α h1 h2, ClifP.adjC α, ClifP.diagC α (ClifP.relC α h1 h2) h3, ClifP.chrC⟩⟩
end UpperTheory.RealTr
