-- Prove2me | solution 1 for GlobalTheory.GLm.ResInd.fR_conj_diag1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:03.890166+00:00
-- url     : https://prove2.me/submissions/88f33e84-efc9-4eb4-8b2e-b01cb4939db0

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
import Theorems.hex_c3.hex_07.Thm_GlobalTheory_GLm_ResInd_coe_toG
import Theorems.hex_e5.hex_e5.Thm_GlobalTheory_GLm_ResInd_toG_coe
import Theorems.hex_9c.hex_8a.Thm_GlobalTheory_GLm_ResInd_conj_par
import Theorems.hex_e7.hex_57.Thm_GlobalTheory_GLm_ResInd_entN_tl
import Theorems.hex_87.hex_c9.Thm_GlobalTheory_GLm_ResInd_tl_apply_succ
import Theorems.hex_41.hex_56.Thm_GlobalTheory_GLm_ResInd_inMir_iff
import Theorems.hex_ed.hex_f7.Thm_P2M_GlobalTheory_GLm_ResInd_inMir_iff__ba42607bb003
import Theorems.hex_b6.hex_c4.Thm_GlobalTheory_GLm_ResInd_dM_cc
import Theorems.hex_b5.hex_98.Thm_GlobalTheory_GLm_ResInd_dM_cl
import Theorems.hex_b8.hex_a7.Thm_GlobalTheory_GLm_ResInd_dM_lc
import Theorems.hex_55.hex_de.Thm_GlobalTheory_GLm_ResInd_dM_ll
import Theorems.hex_d1.hex_d7.Thm_GlobalTheory_GLm_ResInd_coe_diag1
import Theorems.hex_7b.hex_7d.Thm_GlobalTheory_GLm_ResInd_inR_iff_ent
import Theorems.hex_15.hex_7a.Thm_GlobalTheory_GLm_ResInd_inR_iff_tl
import Theorems.hex_2d.hex_ee.Thm_GlobalTheory_GLm_ResInd_tl_tl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_blockParabolic_unitriangular_subgroups_GLnPrimeField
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


section
noncomputable section
namespace GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
private theorem entN_eq_zero_of_mul_eq_of_inR {k i : ℕ} (hik : i < k) (X Yi Dm : Mt g (k + 1))
    (hXY : X * Yi = Yi * Dm) (hR : InR i X) (hYl : Yi (Fin.last k) (Fin.last k) = 1)
    (hD : ∀ c : Fin k, Dm c.castSucc (Fin.last k) = 0) (hDl : Dm (Fin.last k) (Fin.last k) = 1) :
    entN X (k - 1) k = 0 := by
  rw [inR_iff_ent] at hR
  have e := congrFun (congrFun hXY ⟨k - 1, by omega⟩) (Fin.last k)
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hD, hDl, hYl, mul_zero, Finset.sum_const_zero,
    zero_add, mul_one] at e
  have hrow : ∀ c : Fin k, X ⟨k - 1, by omega⟩ c.castSucc = if (c : ℕ) = k - 1 then 1 else 0 := by
    intro c
    have hc := c.isLt
    have hX : X ⟨k - 1, by omega⟩ c.castSucc = entN X (k - 1) c := by
      rw [entN, dif_pos ⟨by omega, by omega⟩]
      rfl
    rw [hX]
    split_ifs with hck
    · rw [hck]
      exact (hR.2 (k - 1) (k - 1) (by omega) (by omega)).2 rfl
    · rcases lt_or_ge (c : ℕ) i with hci | hci
      · exact hR.1 (k - 1) c hci (by omega)
      · exact (hR.2 (k - 1) c hci (by omega)).1 (by omega)
  simp only [hrow, ite_mul, one_mul, zero_mul] at e
  have hs : (∑ c : Fin k, if (c : ℕ) = k - 1 then Yi c.castSucc (Fin.last k) else 0) =
      Yi ⟨k - 1, by omega⟩ (Fin.last k) := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · rw [if_pos rfl]
      rfl
    · intro c _ hc
      rw [if_neg (fun hh => hc (Fin.ext hh))]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  rw [hs] at e
  rw [entN, dif_pos ⟨by omega, by omega⟩]
  show X ⟨k - 1, by omega⟩ (Fin.last k) = 0
  linear_combination e
end GlobalTheory.GLm.ResInd
namespace GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm.ResInd
open scoped Classical
end GlobalTheory.GLm
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.ResInd
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (i k : ℕ) (hi : i ≤ k) (ρ : Gn g i → ℂ) (h : Gn g k)
    (y : Gn g (k + 1)) (hy : InMir (y : Mt g (k + 1))) :
    fR ψ i ρ (y⁻¹ * diag1 h (k + 1) * y) =
      fR ψ i ρ ((toG (tl k (y : Mt g (k + 1))))⁻¹ * h * toG (tl k (y : Mt g (k + 1)))) := by
  obtain ⟨-, -, hU, -, -, -⟩ := GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g k 1 (k + 1) rfl
  have hDm : InMir ((diag1 h (k + 1) : Gn g (k + 1)) : Mt g (k + 1)) := by
    rw [coe_diag1]
    exact (inMir_iff _).2 ⟨fun b => dM_lc _ b, dM_ll _⟩
  obtain ⟨hDP, hDb⟩ := (inMir_iff' _).1 hDm
  obtain ⟨hyP, hyb⟩ := (inMir_iff' _).1 hy
  obtain ⟨hiff, hbl⟩ := conj_par k 1 (k + 1) rfl y (diag1 h (k + 1)) hyP
  obtain ⟨htl, hbr⟩ := hbl hDP
  have hXP : InPar k ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1)) := hiff.2 hDP
  have htoG1 : toG (1 : Mt g 1) = 1 := by
    have := toG_coe (1 : Gn g 1)
    rwa [Units.val_one] at this
  have htlD : toG (tl k ((diag1 h (k + 1) : Gn g (k + 1)) : Mt g (k + 1))) = h := by
    have e : tl k (dM (h : Mt g k)) = (h : Mt g k) := by
      ext a b
      rw [tl_apply_succ, dM_cc]
    rw [coe_diag1, e, toG_coe]
  rw [hyb, hDb, htoG1, inv_one, one_mul, mul_one] at hbr
  have hXb : br k 1 ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1)) = 1 := by
    rw [← coe_toG (hU _ hXP).2, hbr, Units.val_one]
  have hXm : InMir ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1)) :=
    (inMir_iff' _).2 ⟨hXP, hXb⟩
  have hT : tl k ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1)) =
      (((toG (tl k (y : Mt g (k + 1))))⁻¹ * h * toG (tl k (y : Mt g (k + 1))) : Gn g k) : Mt g k) := by
    rw [← coe_toG (hU _ hXP).1, htl, htlD]
  have hyrow := (inMir_iff _).1 hy
  have hYl : ((y⁻¹ : Gn g (k + 1)) : Mt g (k + 1)) (Fin.last k) (Fin.last k) = 1 := by
    have e := congrFun (congrFun (Units.mul_inv y) (Fin.last k)) (Fin.last k)
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hyrow.1, hyrow.2, zero_mul,
      Finset.sum_const_zero, zero_add, one_mul, Matrix.one_apply_eq] at e
    exact e
  have hsup : InR i (((toG (tl k (y : Mt g (k + 1))))⁻¹ * h * toG (tl k (y : Mt g (k + 1))) : Gn g k) : Mt g k) →
      supFrom i ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1)) =
        supFrom i (((toG (tl k (y : Mt g (k + 1))))⁻¹ * h * toG (tl k (y : Mt g (k + 1))) : Gn g k) : Mt g k) := by
    intro hR
    have hRX : InR i ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1)) := by
      rw [inR_iff_tl hi hXm, hT]
      exact hR
    unfold supFrom
    rw [← hT]
    rcases Nat.lt_or_ge i k with hik | hik
    · have hz := entN_eq_zero_of_mul_eq_of_inR hik ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1))
        ((y⁻¹ : Gn g (k + 1)) : Mt g (k + 1)) ((diag1 h (k + 1) : Gn g (k + 1)) : Mt g (k + 1))
        (by simp only [Units.val_mul, mul_assoc, Units.mul_inv, mul_one]) hRX hYl
        (by intro c; rw [coe_diag1]; exact dM_cl _ c) (by rw [coe_diag1]; exact dM_ll _)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
        Finset.sum_Ico_succ_top (by omega : i ≤ m)]
      rw [show m + 1 - 1 = m by omega] at hz
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact (entN_tl _ (by omega) (by omega)).symm
    · rw [Finset.Ico_eq_empty_of_le (show k + 1 - 1 ≤ i by omega),
        Finset.Ico_eq_empty_of_le (show k - 1 ≤ i by omega), Finset.sum_empty, Finset.sum_empty]
  unfold fR
  rw [inR_iff_tl hi hXm, ← tl_tl hi ((y⁻¹ * diag1 h (k + 1) * y : Gn g (k + 1)) : Mt g (k + 1)), hT]
  split_ifs with hR
  · rw [hsup hR]
  · rfl
end GlobalTheory.GLm.ResInd
