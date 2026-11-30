-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_kappa_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:29:27.117727+00:00
-- url     : https://prove2.me/submissions/9e74cb25-1ace-4dee-b81d-046c0794188c

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_71.Thm_Formalism_HermitianLatticeCounting_Final_NearFarVolumeBounds_kappaAssembly
import Theorems.hex_18.hex_3d.Thm_Formalism_HermitianLatticeCounting_Final_S7_dimIdentity
import Theorems.hex_1c.hex_67.Thm_Formalism_HermitianLatticeCounting_P_vsph_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_78.Thm_Formalism_MainNotions_LeviCoordinates_cn_kappaBoundAbs
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (Cv Cres : ℝ) (hCv : 1 ≤ Cv) : ∃ n₁ : ℕ, ∀ (a p q n0 f : ℕ) (j : Fin a → ℕ) (rd res : ℝ),
    n₁ ≤ p + q → q ≤ p → q ^ 2 ≤ p + q → (∀ x, 1 ≤ j x) → 1 ≤ a → ∑ x, j x ≤ q → p + q = n0 + 2 * ∑ x, j x → 1 ≤ f →
    1 < rd → Real.log (Real.log rd) ≤ ((p + q : ℕ) : ℝ) → 0 ≤ res → res ≤ (Cres * Real.log rd) ^ (2 * f) →
    cn_kapBd Cv j p q n0 f (rd / 2) res ≤
      Real.exp (-(1 / 8 * ((∑ x, j x : ℕ) : ℝ) * ((p + q : ℕ) : ℝ) * (f : ℝ) * Real.log ((p + q : ℕ) : ℝ))) := by
  obtain ⟨C', hC', hA⟩ := Formalism.HermitianLatticeCounting.Final.NearFarVolumeBounds.kappaAssembly Cv hCv
  set C : ℝ := max C' (max |Cres| 1) with hC
  have hCC' : C' ≤ C := le_max_left _ _
  have hCres : |Cres| ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨n₀, hK⟩ := cn_kappaBoundAbs C hC1
  refine ⟨n₀, fun a p q n0 f j rd res hn hqp hq2 hj ha hJq hpq hf hrd hll hres0 hres => ?_⟩
  have hv : (1 : ℝ) / 2 ≤ rd / 2 := by linarith
  have hv0 : 0 < rd / 2 := by linarith
  have hCv0 : 0 < Cv := by linarith
  have hV : ∀ i, 0 < Vsph i := Formalism.HermitianLatticeCounting.P.vsph_pos
  have hℓ : 0 < Real.log rd := Real.log_pos hrd
  have h1 := hA a p q n0 f j (rd / 2) res
    ((Cv ^ dimN j n0 * (Vsph p * Vsph q / (Vsph (p - ∑ x, j x) * Vsph (q - ∑ x, j x) * ∏ x, Vsph (j x)))) ^ f)
    ((Cv * (rd / 2)) ^ ((f : ℝ) * (dimN j n0 : ℝ) / 2))
    ((rd / 2) ^ (-(((p + q : ℕ) : ℝ) ^ 2 - (n0 : ℝ) ^ 2) * (f : ℝ) / 2) * Cv ^ ((p + q) * f))
    (fun x => (Cv * (rd / 2)) ^ (j x ^ 2 * f) * res * Cv ^ f) hj ha hJq hqp hpq hf hv hres0
    (by positivity) le_rfl (fun x => ⟨by positivity, le_rfl⟩) (by positivity) le_rfl
    (by
      have := hV p; have := hV q; have := hV (p - ∑ x, j x); have := hV (q - ∑ x, j x)
      have : 0 < ∏ x, Vsph (j x) := Finset.prod_pos fun x _ => hV _
      positivity) le_rfl
  have haJ : a ≤ ∑ x, j x := by
    calc a = ∑ _x : Fin a, 1 := by simp
      _ ≤ ∑ x, j x := Finset.sum_le_sum fun x _ => hj x
  have hdN : dimN j n0 ≤ 2 * (∑ x, j x) * (p + q) := by
    rw [hpq]
    exact (Formalism.HermitianLatticeCounting.Final.S7.dimIdentity a j n0).2.1
  have hres' : res ≤ (C * Real.log rd) ^ (2 * f) := by
    refine le_trans hres ?_
    rw [← Even.pow_abs ⟨f, two_mul f⟩ (Cres * Real.log rd), abs_mul, abs_of_pos hℓ]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCres hℓ.le) _
  have h2 := hK (p + q) p q (∑ x, j x) a f (dimN j n0) (rd / 2) res (Real.log rd) hn rfl hq2 ha haJ hJq hf hdN hv hℓ hll
    hres0 hres'
  refine le_trans ?_ h2
  unfold cn_kapBd
  refine le_trans h1 ?_
  have hC'0 : 0 < C' := by linarith
  gcongr
end Formalism.MainNotions.LeviCoordinates
