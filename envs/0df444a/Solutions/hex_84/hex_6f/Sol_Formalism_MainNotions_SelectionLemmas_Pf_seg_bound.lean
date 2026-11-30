-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.seg_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:34:19.862607+00:00
-- url     : https://prove2.me/submissions/efe9dd4d-7830-4079-ba85-b3e147eceb82

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_4f.hex_e0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_supp_aeval_pow
import Theorems.hex_ab.hex_d0.Thm_P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__supported_9f1be87e9e51
import Theorems.hex_ce.hex_9f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vs_img_le
import Theorems.hex_d4.hex_4c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_pow_mul_o_le
import Theorems.hex_ec.hex_1e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_a_one_le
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (O : Type) [CommRing O] (hX : X.Hyp p K) (j : ℤ) {x : SegRing O r K} (hx : x ∈ X.XXs p K O j)
    {m' : Fin n' × Fin (r + K) →₀ ℕ} (hm' : m' ∈ (phSeg O K p X.F j x).support) :
    (vsDeg m' : ℝ) ≤ ((nonW X.F j).card : ℝ) * B1 X p K := by
  classical
  unfold Dat.XXs at hx
  have hV := hX.valid
  have hsupp := XX'_supported O X.F j (X.mg p K j) (X.th p j) (X.o p K j) hx
  unfold XX' at hx
  have hres0 := (Submodule.mem_inf.mp hx).2
  rw [MvPolynomial.mem_restrictSupport_iff] at hres0
  unfold phSeg at hm'
  obtain ⟨mm, hmm, rfl⟩ := supp_aeval_pow (fun v : ℤ × Fin (r + K) => (posOf n' v.1, v.2)) (fun v => p ^ X.F.dist j v.1) x hm'
  have hres : ∀ y ∈ X.F.letters j, ¬ X.F.IsW j y → (ordDeg mm y : ℝ) ≤ X.o p K j y :=
    hres0 (Finset.mem_coe.mpr hmm)
  have hsupp' := MvPolynomial.mem_supported.mp hsupp
  have hm : ∀ v ∈ mm.support, v ∈ okVars X.F K j := fun v hv =>
    hsupp' (Finset.mem_coe.mpr ((MvPolynomial.mem_vars v).mpr ⟨mm, hmm, hv⟩))
  have hmain := vs_img_le hX.even hV p j mm hm
  have hmain' := (Nat.cast_le (α := ℝ)).mpr hmain
  have hp : 0 < p := hX.prime.pos
  have hr : 0 < r := NeZero.pos r
  have ha : 0 ≤ X.a := le_trans zero_le_one (a_one_le hX)
  have hsum : ((∑ y ∈ nonW X.F j, p ^ X.F.dist j y * ordDeg mm y : ℕ) : ℝ) ≤ ∑ y ∈ nonW X.F j, B1 X p K := by
    push_cast
    refine Finset.sum_le_sum fun y hy => ?_
    have hy' : y ∈ X.F.letters j ∧ ¬ X.F.IsW j y := by simpa [nonW] using hy
    have h1 : (ordDeg mm y : ℝ) ≤ X.o p K j y := hres y hy'.1 hy'.2
    have h2 := pow_mul_o_le X p K hp hr ha j y
    have h3 : (0:ℝ) ≤ (p:ℝ) ^ X.F.dist j y := by positivity
    calc (p:ℝ) ^ X.F.dist j y * (ordDeg mm y : ℝ) ≤ (p:ℝ) ^ X.F.dist j y * X.o p K j y :=
          mul_le_mul_of_nonneg_left h1 h3
      _ ≤ B1 X p K := h2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact le_trans hmain' hsum
end Formalism.MainNotions.SelectionLemmas.Pf
