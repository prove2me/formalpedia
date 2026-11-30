-- Prove2me | solution 1 for UpperTheory.RealTr.cfBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:21:04.02416+00:00
-- url     : https://prove2.me/submissions/04754620-b061-4891-b8ee-51e745e18369

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
namespace UpperTheory.RealTr.CfB
variable {n : ℕ}
private theorem ex_add (x y : Wt n) : ex (x + y) = ex x * ex y := by
  simp [ex, AddMonoidAlgebra.single_mul_single]
private theorem ex_zero : ex (0 : Wt n) = 1 := rfl
private theorem cf_ext {f g : FR n} (h : ∀ x, cf f x = cf g x) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)
private theorem cf_add (f g : FR n) (x : Wt n) : cf (f + g) x = cf f x + cf g x := rfl
private theorem cf_smul (c : ℂ) (f : FR n) (x : Wt n) : cf (c • f) x = c * cf f x := rfl
private theorem cf_sum {ι : Type} (s : Finset ι) (f : ι → FR n) (x : Wt n) :
    cf (∑ i ∈ s, f i) x = ∑ i ∈ s, cf (f i) x := by
  simp [cf, Finsupp.finset_sum_apply]
private theorem cf_ex (y x : Wt n) : cf (ex y) x = if y = x then 1 else 0 := by
  classical
  simp [cf, ex, Finsupp.single_apply]
private theorem eq_sum (f : FR n) : f = ∑ y ∈ f.coeff.support, cf f y • ex y := by
  classical
  apply cf_ext
  intro x
  rw [cf_sum]
  simp only [cf_smul, cf_ex, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' f.coeff.support x]
  split_ifs with h
  · rfl
  · simpa [cf] using h
private theorem cf_ex_mul (f : FR n) (x y : Wt n) : cf (ex y * f) x = cf f (x - y) := by
  classical
  conv_lhs => rw [eq_sum f]
  conv_rhs => rw [eq_sum f]
  rw [Finset.mul_sum, cf_sum, cf_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_smul_comm, cf_smul, cf_smul, ← ex_add, cf_ex, cf_ex]
  congr 2
  simp only [eq_iff_iff]
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [h]; abel
private theorem cf_mul (f g : FR n) (x : Wt n) :
    cf (f * g) x = ∑ y ∈ f.coeff.support, cf f y * cf g (x - y) := by
  conv_lhs => rw [eq_sum f]
  rw [Finset.sum_mul, cf_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_assoc, cf_smul, cf_ex_mul]
private theorem sg_mul (a b : Equiv.Perm (Fin n)) : sg (a * b) = sg a * sg b := by
  simp [sg, Equiv.Perm.sign_mul]
private theorem sg_one : sg (1 : Equiv.Perm (Fin n)) = 1 := by simp [sg]
private theorem sg_symm (a : Equiv.Perm (Fin n)) : sg a.symm = sg a := by
  simp [sg, Equiv.Perm.sign_symm]
private theorem sg_sq (a : Equiv.Perm (Fin n)) : sg a * sg a = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [sg, h]
private theorem cf_act (v : Equiv.Perm (Fin n)) (f : FR n) (x : Wt n) :
    cf (act v f) x = cf f (x ∘ v.symm) :=
  AddMonoidAlgebra.coeff_domCongr (pe v) f x
private theorem act_ex (v : Equiv.Perm (Fin n)) (x : Wt n) : act v (ex x) = ex (x ∘ v) :=
  AddMonoidAlgebra.domCongr_single (pe v) x 1
private theorem sym_iff (f : FR n) : UpperTheory.RealTr.Sym f ↔ ∀ v, act v f = f := by
  constructor
  · intro h v
    apply cf_ext
    intro x
    rw [cf_act]
    exact h v.symm x
  · intro h w x
    have e := cf_act w.symm f x
    rw [h w.symm] at e
    exact e.symm
private theorem asym_iff (f : FR n) : ASym f ↔ ∀ v, act v f = sg v • f := by
  constructor
  · intro h v
    apply cf_ext
    intro x
    rw [cf_act, cf_smul, h v.symm x, sg_symm]
  · intro h w x
    have e := cf_act w.symm f x
    rw [h w.symm, cf_smul, sg_symm] at e
    exact e.symm
private theorem alt_comp (x : Wt n) (w : Equiv.Perm (Fin n)) : alt (x ∘ w) = sg w • alt x := by
  unfold alt
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun u => ?_
  have e : (x ∘ w) ∘ u = x ∘ (Equiv.mulLeft w u) := rfl
  rw [e, smul_smul]
  congr 1
  simp only [Equiv.coe_mulLeft, sg_mul]
  rw [← mul_assoc, sg_sq, one_mul]
private theorem act_alt (x : Wt n) (v : Equiv.Perm (Fin n)) : act v (alt x) = sg v • alt x := by
  unfold alt
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u => ?_
  have e : (x ∘ u) ∘ v = x ∘ (Equiv.mulRight v u) := rfl
  rw [map_smul, act_ex, e, smul_smul]
  congr 1
  simp only [Equiv.coe_mulRight, sg_mul]
  rw [mul_comm (sg v), mul_assoc, sg_sq, mul_one]
private theorem cf_alt (x y : Wt n) :
    cf (alt x) y = ∑ w : Equiv.Perm (Fin n), sg w * if x ∘ w = y then 1 else 0 := by
  unfold alt
  rw [cf_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cf_smul, cf_ex]
private theorem cf_alt_mul (f : FR n) (x y : Wt n) :
    cf (alt y * f) x = ∑ w : Equiv.Perm (Fin n), sg w * cf f (x - y ∘ w) := by
  unfold alt
  rw [Finset.sum_mul, cf_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_mul_assoc, cf_smul, cf_ex_mul]
private theorem alt_supp (x y : Wt n) (h : cf (alt x) y ≠ 0) :
    ∃ w : Equiv.Perm (Fin n), y = x ∘ w := by
  by_contra hc
  push_neg at hc
  apply h
  rw [cf_alt]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [if_neg fun e => hc w e.symm, mul_zero]
private theorem alt_top (x : Wt n) (hx : StrictAnti x) : cf (alt x) x = 1 := by
  rw [cf_alt, Finset.sum_eq_single 1]
  · simp [sg_one]
  · intro w _ hw
    rw [if_neg, mul_zero]
    intro e
    apply hw
    ext a
    have h : x (w a) = x a := congrFun e a
    simp [hx.injective h]
  · simp
private theorem alt_other (x y : Wt n) (hx : StrictAnti x) (hy : StrictAnti y) (hne : y ≠ x) :
    cf (alt x) y = 0 := by
  by_contra h
  obtain ⟨w, rfl⟩ := alt_supp x y h
  have hw : StrictMono w := fun a b hab => by
    by_contra hc
    exact absurd (hx.antitone (not_lt.1 hc)) (not_le.2 (hy hab))
  have e : ∀ a, w a = a := fun a => by
    have k := congrArg (fun g : Fin n ≃o Fin n => g a)
      (Subsingleton.elim (hw.orderIsoOfSurjective w w.surjective) (OrderIso.refl _))
    simpa using k
  apply hne
  funext a
  simp [e]
private theorem alt_zero (x : Wt n) (h : ¬ Function.Injective x) : alt x = 0 := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 h
  have e : x ∘ (Equiv.swap a b) = x := by
    ext c
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hab]
    · rw [h2, hab]
    · rfl
  have s : sg (Equiv.swap a b) = -1 := by simp [sg, Equiv.Perm.sign_swap hne]
  have k := alt_comp x (Equiv.swap a b)
  rw [e, s] at k
  apply cf_ext
  intro z
  have c : cf (alt x) z = (-1) * cf (alt x) z := by
    conv_lhs => rw [k]
    rfl
  have d : cf (0 : FR n) z = 0 := rfl
  rw [d]
  linear_combination (1 / 2 : ℂ) * c
end UpperTheory.RealTr.CfB
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
open UpperTheory.RealTr.CfB
namespace UpperTheory.RealTr
theorem _root_.solution :
    ∀ n : ℕ, (∀ x y : Wt n, ex (x + y) = ex x * ex y) ∧ ex (0 : Wt n) = 1 ∧ (∀ f g : FR n, (∀ x, cf f x = cf g x) → f = g) ∧
      (∀ (f g : FR n) (c : ℂ) x, cf (f + g) x = cf f x + cf g x ∧ cf (c • f) x = c * cf f x) ∧
      (∀ (f : FR n) x y, cf (ex y * f) x = cf f (x - y)) ∧ (∀ (f g : FR n) x, cf (f * g) x ≠ 0 → ∃ y, cf f y ≠ 0 ∧ cf g (x - y) ≠ 0) ∧
      (∀ (f : FR n) x y, cf (alt y * f) x = ∑ w : Equiv.Perm (Fin n), sg w * cf f (x - y ∘ w)) ∧
      (∀ (x : Wt n) (w : Equiv.Perm (Fin n)), alt (x ∘ w) = sg w • alt x) ∧ (∀ x : Wt n, ASym (alt x)) ∧
      (∀ f g : FR n, Sym f → (ASym g → ASym (f * g)) ∧ (Sym g → Sym (f * g))) ∧
      (∀ x y : Wt n, cf (alt x) y ≠ 0 → ∃ w : Equiv.Perm (Fin n), y = x ∘ w) ∧
      (∀ x : Wt n, StrictAnti x → cf (alt x) x = 1 ∧ ∀ y, StrictAnti y → y ≠ x → cf (alt x) y = 0) ∧
      ∀ x : Wt n, ¬ Function.Injective x → alt x = 0 := by
  intro n
  refine ⟨ex_add, ex_zero, fun f g h => cf_ext h, fun f g c x => ⟨cf_add f g x, cf_smul c f x⟩,
    cf_ex_mul, ?_, cf_alt_mul, alt_comp, fun x => (asym_iff _).2 (act_alt x), ?_, alt_supp,
    fun x hx => ⟨alt_top x hx, fun y hy hne => alt_other x y hx hy hne⟩, alt_zero⟩
  · intro f g x h
    by_contra hc
    push_neg at hc
    apply h
    rw [cf_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : cf f y = 0
    · rw [hy, zero_mul]
    · rw [hc y hy, mul_zero]
  · intro f g hf
    have hf' := (sym_iff f).1 hf
    refine ⟨fun hg => (asym_iff _).2 fun v => ?_, fun hg => (sym_iff _).2 fun v => ?_⟩
    · rw [map_mul, hf', (asym_iff g).1 hg v, mul_smul_comm]
    · rw [map_mul, hf', (sym_iff g).1 hg v]
end UpperTheory.RealTr
