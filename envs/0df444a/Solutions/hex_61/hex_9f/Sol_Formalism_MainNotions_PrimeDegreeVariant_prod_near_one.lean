-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.prod_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:40:59.636237+00:00
-- url     : https://prove2.me/submissions/55db2cb8-6af8-4fca-a780-c7d034fe469b

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution {ι : Type} (s : Finset ι) (a : ι → ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx : (s.card : ℝ) * x ≤ 1)
    (ha : ∀ i ∈ s, 1 - x ≤ a i ∧ a i ≤ 1 + x) : |∏ i ∈ s, a i - 1| ≤ 2 * s.card * x := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp
  have hn1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos
  have hx1 : x ≤ 1 := by nlinarith
  have hpos : ∀ i ∈ s, 0 ≤ a i := fun i hi => by linarith [(ha i hi).1]
  have hup : ∏ i ∈ s, a i ≤ (1 + x) ^ s.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hpos fun i hi => (ha i hi).2
  have hlo : (1 - x) ^ s.card ≤ ∏ i ∈ s, a i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith) fun i hi => (ha i hi).1
  have hbern : 1 + (s.card : ℝ) * (-x) ≤ (1 + -x) ^ s.card := one_add_mul_le_pow (by linarith) _
  have hneg : (1 + -x) = 1 - x := by ring
  rw [hneg] at hbern
  have key : ∀ j : ℕ, (j : ℝ) * x ≤ 1 → (1 + x) ^ j ≤ 1 + j * x + (j * x) ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hjx : (j : ℝ) * x ≤ 1 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right (ih hjx) (by linarith : (0 : ℝ) ≤ 1 + x)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h2 : 0 ≤ x ^ 2 * ((j : ℝ) + 1 - (j : ℝ) ^ 2 * x) :=
        mul_nonneg (sq_nonneg x) (by nlinarith [mul_le_mul_of_nonneg_left hjx hj0])
      rw [pow_succ]
      nlinarith [h1, h2]
  have hk := key s.card hx
  have hnx0 : 0 ≤ (s.card : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx0
  rw [abs_sub_le_iff]
  constructor
  · nlinarith [hup, hk, mul_nonneg hnx0 (by linarith : (0 : ℝ) ≤ 1 - s.card * x)]
  · nlinarith [hlo, hbern]
end Formalism.MainNotions.PrimeDegreeVariant
