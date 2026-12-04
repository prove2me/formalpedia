-- Prove2me | solution 1 for Formalism.L2.Ker.nm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:14:18.120083+00:00
-- url     : https://prove2.me/submissions/28170cac-ba4d-4494-af88-97372da68d5f

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_b7.hex_d5.Thm_Formalism_L2_Ker_cBr_ne_zero
import Theorems.hex_c9.hex_65.Thm_Formalism_L2_Ker_lm_extremal_ne
import Theorems.hex_ff.hex_df.Thm_Formalism_L2_Ker_xiBr_ne
import Theorems.hex_49.hex_8d.Thm_Formalism_L2_Ker_fockF_smul_smul
import Theorems.hex_f2.hex_06.Thm_Formalism_L2_Ker_brOne_mem
import Theorems.hex_04.hex_5d.Thm_Formalism_L2_Ker_nmJ_fockF
import Theorems.hex_1e.hex_4e.Thm_Formalism_L2_Ker_nm_br_fockF
import Theorems.hex_6b.hex_ff.Thm_Formalism_L2_Ker_nm_fockF_nonneg
import Theorems.hex_34.hex_aa.Thm_Formalism_L2_Ker_nm_fockF_self
import Theorems.hex_fa.hex_13.Thm_Formalism_L2_Ker_nm_cs_real
import Theorems.hex_fb.hex_3f.Thm_Formalism_L2_Ker_nmJ_iso
import Theorems.hex_67.hex_f6.Thm_Formalism_L2_Ker_nmJ_h
import Theorems.hex_e0.hex_9a.Thm_Formalism_L2_Ker_nm_kap
import Theorems.hex_b5.hex_92.Thm_Formalism_L2_Ker_nm_kapR
import Theorems.hex_e3.hex_a2.Thm_Formalism_L2_Ker_nm_ioConst
import Theorems.hex_e6.hex_68.Thm_Formalism_L2_Ker_nm_alg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a3.hex_11.Thm_Formalism_REAL_fischerInner_eq_star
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (hI : Interlace hN l s) (hS : SameShift l s) (f : MvPolynomial (Fin N × Fin N) ℂ) (hf : f ∈ nablaSq ℂ N l) :
    (normFock s (brOne ℂ hN l s f) (brOne ℂ hN l s f)).re ≤
      (((cBr hN l s : ℤ) : ℝ) ^ 2 * kapBr ℝ hN l s) * (normFock l f f).re := by
  set w := brOne ℂ hN l s f with hw
  have hwm : w ∈ nablaSq ℂ n s := brOne_mem hN l s f
  set x := (fockF (xiBr ℂ hN l s) (xiBr ℂ hN l s)).re with hx
  set hs := (fockF (extremal ℂ n s) (extremal ℂ n s)).re with hhs
  set hl := (fockF (extremal ℂ N l) (extremal ℂ N l)).re with hhl
  set b := ((bFac (fun _ : Unit => nmB hN l s) : ℕ) : ℝ) with hb
  set cR := ((cBr hN l s : ℤ) : ℝ) with hcR
  set W := (fockF w w).re with hW
  set Fv := (fockF f f).re with hFv
  set JW := (fockF (nmJ hN l (nmB hN l s) w) (nmJ hN l (nmB hN l s) w)).re with hJW
  set JH := (fockF (nmJ hN l (nmB hN l s) (extremal ℂ n s)) (nmJ hN l (nmB hN l s) (extremal ℂ n s))).re with hJH
  have xpos : 0 < x := (fockPos _ _ (xiBr_ne hN l s hI hS)).1
  have hspos : 0 < hs := (fockPos _ _ (lm_extremal_ne s)).1
  have hlpos : 0 < hl := (fockPos _ _ (lm_extremal_ne l)).1
  have bpos : 0 < b := by
    rw [hb]
    have : bFac (fun _ : Unit => nmB hN l s) ≠ 0 := by
      unfold bFac
      exact Finset.prod_ne_zero_iff.mpr fun τ _ => Finset.prod_ne_zero_iff.mpr fun s _ => Nat.factorial_ne_zero _
    exact_mod_cast Nat.pos_of_ne_zero this
  have cne : cR ≠ 0 := by rw [hcR]; exact_mod_cast cBr_ne_zero hN l s hI
  have W0 : 0 ≤ W := nm_fockF_nonneg w
  have F0 : 0 ≤ Fv := nm_fockF_nonneg f

  have E1 := nm_br_fockF hN l s f w hwm
  have E1' : fockF f (raiseOne hN (nmB hN l s) w) = fockF f (nmJ hN l (nmB hN l s) w) := by
    rw [fischerInner_eq_star, fischerInner_eq_star f, nmJ_fockF hN l _ w f hf]
  rw [← hw, E1', nm_fockF_self w, ← hW, nm_kap, ← hx, ← hhl] at E1
  have hr : fockF f (nmJ hN l (nmB hN l s) w) = ((W * b / (cR * (x / hl)) : ℝ) : ℂ) := by
    have hne : ((cBr hN l s : ℤ) : ℂ) * ((x / hl : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · exact_mod_cast cBr_ne_zero hN l s hI
      · exact_mod_cast (div_pos xpos hlpos).ne'
    have : fockF f (nmJ hN l (nmB hN l s) w) = ((W : ℝ) : ℂ) * ((bFac (fun _ : Unit => nmB hN l s) : ℕ) : ℂ) /
        (((cBr hN l s : ℤ) : ℂ) * ((x / hl : ℝ) : ℂ)) := by
      rw [eq_div_iff hne, E1]; ring
    rw [this, hb, hcR]
    push_cast
    rfl
  have e2 := nm_cs_real f _ _ hr
  rw [← hFv, ← hJW] at e2

  have E3 := nmJ_iso hN l s (nmB hN l s) w hwm
  rw [nm_fockF_self (nmJ hN l (nmB hN l s) w), nm_fockF_self (extremal ℂ n s),
    nm_fockF_self (nmJ hN l (nmB hN l s) (extremal ℂ n s)), nm_fockF_self w, ← hJW, ← hhs, ← hJH, ← hW] at E3
  have e3 : JW * hs = JH * W := by exact_mod_cast E3

  have E4 := congrArg (fun y => fockF y y) (nmJ_h hN l s hI hS)
  simp only [fockF_smul_smul] at E4
  rw [nm_ioConst, ← hx, ← hhs, ← hb, ← hcR, nm_fockF_self (nmJ hN l (nmB hN l s) (extremal ℂ n s)), ← hJH,
    nm_fockF_self (xiBr ℂ hN l s), ← hx] at E4
  have e4 : (cR * x / (hs * b)) * (cR * x / (hs * b)) * JH = cR * cR * x := by
    have s1 : star ((cR * x / (hs * b) : ℝ) : ℂ) = ((cR * x / (hs * b) : ℝ) : ℂ) := by simp
    have s2 : star ((cBr hN l s : ℤ) : ℂ) = ((cBr hN l s : ℤ) : ℂ) := by simp
    rw [s1, s2] at E4
    have c2 : ((cBr hN l s : ℤ) : ℂ) = ((cR : ℝ) : ℂ) := by rw [hcR]; push_cast; rfl
    rw [c2] at E4
    exact_mod_cast E4

  have g1 : (normFock s w w).re = W / hs := by
    unfold normFock
    rw [nm_fockF_self w, nm_fockF_self (extremal ℂ n s), ← hW, ← hhs, ← Complex.ofReal_div, Complex.ofReal_re]
  have g2 : (normFock l f f).re = Fv / hl := by
    unfold normFock
    rw [nm_fockF_self f, nm_fockF_self (extremal ℂ N l), ← hFv, ← hhl, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [g1, g2, nm_kapR, ← hx, ← hhl]
  exact nm_alg W Fv JW JH x hs hl b cR xpos hspos hlpos bpos cne W0 F0 e2 e3 e4
end Formalism.L2.Ker
