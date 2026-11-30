-- Prove2me | solution 1 for UpperTheory.RealTr.lapForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:30:20.074872+00:00
-- url     : https://prove2.me/submissions/b02a7e0a-459d-4c29-8533-ab4d94335ac7

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_07.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SgSmul
import Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
import Definitions.hex_5d.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PartialDerivMonomialLaplace
import Definitions.hex_1b.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LapForm
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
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
import Theorems.hex_6d.hex_95.Thm_UpperTheory_RealTr_cfBasic
import Theorems.hex_2a.hex_f4.Thm_UpperTheory_RealTr_chRF
import Theorems.hex_d6.hex_1a.Thm_UpperTheory_RealTr_denom
import Theorems.hex_7b.hex_d0.Thm_UpperTheory_RealTr_sig_coe
import Theorems.hex_43.hex_b6.Thm_UpperTheory_Reformulated_B_Gs1_lapD_mul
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
variable {n : ℕ}
private theorem cf_ex_mul (f : FR n) (x y : Wt n) : cf (ex y * f) x = cf f (x - y) :=
  (cfBasic n).2.2.2.2.1 f x y
private theorem cf_zero' (x : Wt n) : cf (0 : FR n) x = 0 := by
  simpa using cf_smul' 0 (0 : FR n) x
private theorem cf_sub' (f g : FR n) (x : Wt n) : cf (f - g) x = cf f x - cf g x := by
  have h : f - g = f + (-1 : ℂ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, cf_add', cf_smul']; ring
private theorem cf_sum' {ι : Type*} (s : Finset ι) (g : ι → FR n) (x : Wt n) :
    cf (∑ i ∈ s, g i) x = ∑ i ∈ s, cf (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cf_zero']
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, cf_add', ih]
private theorem cf_lapD (a : Fin n) (f : FR n) (x : Wt n) :
    cf (lapD a f) x = (x a : ℂ) * cf f x := coeff_laplacian_diagonal a f x
private theorem lapD_single (a : Fin n) (m : Wt n) (r : ℂ) :
    lapD a (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single m ((m a : ℂ) * r) := by
  refine cf_ext' fun x => ?_
  rw [cf_lapD]
  by_cases h : m = x
  · subst h; simp [cf]
  · simp [cf, Finsupp.single_apply, h]
private theorem lapD_ex (a : Fin n) (m : Wt n) : lapD a (ex m) = (m a : ℂ) • ex m := by
  simp [ex, lapD_single]
private theorem lapD_one (a : Fin n) : lapD a (1 : FR n) = 0 := by
  have h := lapD_ex a (0 : Wt n)
  rw [(cfBasic n).2.1] at h
  simpa using h
private theorem lapD_mul (a : Fin n) (f g : FR n) :
    lapD a (f * g) = lapD a f * g + f * lapD a g :=
  _root_.UpperTheory.Reformulated.B.Gs1.lapD_mul a f g
private theorem lapD_prod {ι : Type*} [DecidableEq ι] (a : Fin n) (s : Finset ι) (g : ι → FR n) :
    lapD a (∏ i ∈ s, g i) = ∑ i ∈ s, lapD a (g i) * ∏ j ∈ s.erase i, g j := by
  induction s using Finset.induction_on with
  | empty => simp [lapD_one]
  | insert i s hi ih =>
    rw [prod_insert hi, lapD_mul, ih, sum_insert hi, erase_insert hi, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hik : i ≠ k := fun h => hi (h ▸ hk)
    rw [erase_insert_of_ne hik, prod_insert (by simp [hi])]
    ring
private theorem cf_lapL (f : FR n) (x : Wt n) : cf (lapL f) x = (nsq x : ℂ) * cf f x := by
  rw [lapL, cf_sum']
  simp only [cf_lapD, nsq]
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun a _ => by ring
private theorem alt_rho : alt (rhoV n) = ex (rhoV n) * ∏ p ∈ posP n, lapP p := by
  simpa [lapP, lapE] using denom n 1
private theorem alt_q {p : Fin n × Fin n} (hp : p ∈ posP n) : alt (rhoV n) = lapP p * lapQ p := by
  rw [alt_rho, lapQ, ← mul_prod_erase (posP n) lapP hp]
  ring
private theorem rho_sum (a : Fin n) :
    (rhoV n a : ℂ) = ∑ p ∈ posP n, ((rt p.1 p.2 a : ℝ) : ℂ) / 2 := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2⟩ := chRF n
  have h := congrFun (h1.symm.trans (h2 (posP n))) a
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  have h' : rhoV n a = ∑ p ∈ posP n, rt p.1 p.2 a / 2 := by
    rw [← sum_div, ← h]; ring
  rw [h']
  push_cast
  rfl
private theorem lapD_P (a : Fin n) (p : Fin n × Fin n) :
    lapD a (lapP p) = ((rt p.1 p.2 a : ℝ) : ℂ) • lapE p := by
  simp [lapP, lapE, map_sub, lapD_one, lapD_ex]
private theorem lapD_alt (a : Fin n) :
    lapD a (alt (rhoV n)) =
      ∑ p ∈ posP n, (((rt p.1 p.2 a : ℝ) : ℂ) / 2) • ((1 + lapE p) * lapQ p) := by
  have h1 : lapD a (ex (rhoV n) * ∏ p ∈ posP n, lapP p) =
      (rhoV n a : ℂ) • (ex (rhoV n) * ∏ p ∈ posP n, lapP p) +
        ∑ p ∈ posP n, ((rt p.1 p.2 a : ℝ) : ℂ) • (lapE p * lapQ p) := by
    rw [lapD_mul, lapD_ex, lapD_prod, mul_sum, smul_mul_assoc]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [lapD_P, lapQ]
    simp only [smul_mul_assoc, mul_smul_comm]
    congr 1
    ring
  rw [← alt_rho] at h1
  rw [h1, rho_sum, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [alt_q hp, lapP]
  have e1 : (1 - lapE p) * lapQ p = lapQ p - lapE p * lapQ p := by ring
  have e2 : (1 + lapE p) * lapQ p = lapQ p + lapE p * lapQ p := by ring
  rw [e1, e2]
  module
private theorem lapL_alt : lapL (alt (rhoV n)) = (nsq (rhoV n) : ℂ) • alt (rhoV n) :=
  cf_ext' fun x => by
    rw [cf_lapL, cf_smul']
    by_cases h : cf (alt (rhoV n)) x = 0
    · simp [h]
    · obtain ⟨w, rfl⟩ := (cfBasic n).2.2.2.2.2.2.2.2.2.2.1 (rhoV n) x h
      have e : nsq (rhoV n ∘ w) = nsq (rhoV n) := by
        simp only [nsq, Function.comp]
        exact Equiv.sum_comp w fun a => rhoV n a ^ 2
      rw [e]
private theorem lapL_mul (f g : FR n) :
    lapL (f * g) = lapL f * g + ∑ a, 2 * (lapD a f * lapD a g) + f * lapL g := by
  simp only [lapL]
  rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [lapD_mul, map_add]
  ring
private theorem rt_sum (g : Fin n → FR n) (i j : Fin n) :
    ∑ a, ((rt i j a : ℝ) : ℂ) • g a = g i - g j := by
  have h : ∀ a, ((rt i j a : ℝ) : ℂ) • g a =
      (if a = i then g a else 0) - (if a = j then g a else 0) := by
    intro a
    simp only [rt, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [sum_congr rfl fun a _ => h a, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
private theorem lap_cross (c : FR n) :
    ∑ a, 2 * (lapD a (alt (rhoV n)) * lapD a c) =
      ∑ p ∈ posP n, (1 + lapE p) * lapQ p * (lapD p.1 c - lapD p.2 c) := by
  have h : ∀ a, 2 * (lapD a (alt (rhoV n)) * lapD a c) =
      ∑ p ∈ posP n, ((rt p.1 p.2 a : ℝ) : ℂ) • ((1 + lapE p) * lapQ p * lapD a c) := by
    intro a
    rw [lapD_alt, sum_mul, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc, two_mul, ← add_smul, add_halves]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← rt_sum (fun a => lapD a c) p.1 p.2, mul_sum]
  exact sum_congr rfl fun a _ => (mul_smul_comm _ _ _).symm
private theorem laplacian_difference_eq_mul (c u : FR n) (p : Fin n × Fin n)
    (h : ∀ μ, cf u μ - cf u (μ + rt p.1 p.2) = ((μ p.1 - μ p.2 : ℝ) : ℂ) * cf c μ) :
    lapD p.1 c - lapD p.2 c = lapP p * u :=
  cf_ext' fun μ => by
    have e : lapP p * u = u - ex (-rt p.1 p.2) * u := by
      rw [lapP, lapE, sub_mul, one_mul]
    rw [e, cf_sub', cf_sub', cf_lapD, cf_lapD, cf_ex_mul, sub_neg_eq_add, h]
    push_cast
    ring
private theorem laplacian_sum_decomposition (c : FR n) (t : Fin n × Fin n → FR n) (s : ℂ)
    (h : ∀ μ, s * cf c μ = (nsq μ : ℂ) * cf c μ +
      ∑ p ∈ posP n, (cf (t p) μ + cf (t p) (μ + rt p.1 p.2))) :
    s • c = lapL c + ∑ p ∈ posP n, (1 + lapE p) * t p :=
  cf_ext' fun μ => by
    rw [cf_smul', cf_add', cf_lapL, cf_sum', h]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    have e : (1 + lapE p) * t p = t p + ex (-rt p.1 p.2) * t p := by
      rw [lapE, add_mul, one_mul]
    rw [e, cf_add', cf_ex_mul, sub_neg_eq_add]
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
variable {n : ℕ}
namespace UpperTheory.RealTr
theorem _root_.solution :
    ∀ (n : ℕ) (c : FR n) (t : Fin n × Fin n → FR n) (s : ℂ),
      (∀ p ∈ posP n, ∀ μ, cf (t p) μ - cf (t p) (μ + rt p.1 p.2) = ((μ p.1 - μ p.2 : ℝ) : ℂ) * cf c μ) →
      (∀ μ, s * cf c μ = (nsq μ : ℂ) * cf c μ + ∑ p ∈ posP n, (cf (t p) μ + cf (t p) (μ + rt p.1 p.2))) →
      ∀ x, cf (alt (rhoV n) * c) x ≠ 0 → (nsq x : ℂ) = s + (nsq (rhoV n) : ℂ) := by
  intro n c t s h1 h2 x hx
  have hq : lapL (alt (rhoV n) * c) = ((nsq (rhoV n) : ℂ) + s) • (alt (rhoV n) * c) := by
    have e1 : ∑ p ∈ posP n, (1 + lapE p) * lapQ p * (lapD p.1 c - lapD p.2 c) =
        alt (rhoV n) * ∑ p ∈ posP n, (1 + lapE p) * t p := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [laplacian_difference_eq_mul c (t p) p (h1 p hp), alt_q hp]
      ring
    rw [lapL_mul, lapL_alt, lap_cross, e1, add_smul, smul_mul_assoc, ← mul_smul_comm s,
      laplacian_sum_decomposition c t s h2]
    ring
  have h := congrArg (fun f => cf f x) hq
  simp only [cf_lapL, cf_smul'] at h
  rw [add_comm s]
  exact mul_right_cancel₀ hx h
end UpperTheory.RealTr
