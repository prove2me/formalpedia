-- Prove2me | solution 1 for GlobalTheory.CellDens.DNorm.dchart_skew_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:59:10.562249+00:00
-- url     : https://prove2.me/submissions/d0567e1b-bf77-4ee0-8dc1-589c79671e92

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_1b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobenius
import Theorems.hex_47.hex_67.Thm_GlobalTheory_CellDens_DNorm_sw_sw
import Theorems.hex_69.hex_39.Thm_GlobalTheory_CellDens_DNorm_lev_sw
import Theorems.hex_ce.hex_11.Thm_GlobalTheory_CellDens_DNorm_conj_apply
import Theorems.hex_c1.hex_33.Thm_GlobalTheory_CellDens_DNorm_skew_conj
import Theorems.hex_a7.hex_4f.Thm_GlobalTheory_CellDens_DNorm_skew_torD
import Theorems.hex_d0.hex_9c.Thm_GlobalTheory_CellDens_DNorm_norm_um
import Theorems.hex_1a.hex_19.Thm_GlobalTheory_CellDens_DNorm_norm_torD
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f1.hex_4f.Thm_GlobalTheory_CellDens_LieN_lieE_Nset
import Theorems.hex_3b.hex_1c.Thm_GlobalTheory_CellLieAlg_lie_entries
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.DNorm
variable {k r : ℕ}
namespace GlobalTheory.CellDens.DNorm
theorem _root_.solution : ∀ (k r : ℕ) (v : EE k r),
    ((dchart k r v)ᴴ * Hpk k r + Hpk k r * dchart k r v = 0) ∧
    (∑ i, ∑ j, ‖dchart k r v i j‖ ^ 2) =
      ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + 2 * (∑ a, ‖v.2.1 a‖ ^ 2) + ‖v.2.2‖ ^ 2 := by
  intro k r v
  obtain ⟨⟨X, X'⟩, ⟨x, Y⟩⟩ := v
  have hX := (GlobalTheory.CellDens.LieN.lieE_Nset k r (X : EuclideanSpace ℝ _)).1.1 X.2
  have hX' := (GlobalTheory.CellDens.LieN.lieE_Nset k r (X' : EuclideanSpace ℝ _)).1.1 X'.2
  have hY := (GlobalTheory.CellLieAlg.lie_entries k r (Y : EuclideanSpace ℝ _)).2.1.1 Y.2
  change (um X)ᴴ * Hpk k r + Hpk k r * um X = 0 ∧
    ∀ i j : Fin (2 * r + k + 1), lev k r j ≤ lev k r i → um X i j = 0 at hX
  change (um X')ᴴ * Hpk k r + Hpk k r * um X' = 0 ∧
    ∀ i j : Fin (2 * r + k + 1), lev k r j ≤ lev k r i → um X' i j = 0 at hX'
  change (um Y)ᴴ * Hpk k r + Hpk k r * um Y = 0 ∧ ∀ i j : Fin (2 * r + k + 1),
    ¬ ((r ≤ i.val ∧ i.val ≤ r + k) ∧ (r ≤ j.val ∧ j.val ≤ r + k)) → um Y i j = 0 at hY
  show (-(wC k r * um X * wC k r) + torD k r x + um Y + um X')ᴴ * Hpk k r +
      Hpk k r * (-(wC k r * um X * wC k r) + torD k r x + um Y + um X') = 0 ∧
    (∑ i, ∑ j, ‖(-(wC k r * um X * wC k r) + torD k r x + um Y + um X') i j‖ ^ 2) =
      ‖X‖ ^ 2 + ‖X'‖ ^ 2 + 2 * (∑ a, ‖x a‖ ^ 2) + ‖Y‖ ^ 2
  refine ⟨?_, ?_⟩
  · have e : ∀ A T B C : Mat k r, (-A + T + B + C)ᴴ * Hpk k r + Hpk k r * (-A + T + B + C) =
        -(Aᴴ * Hpk k r + Hpk k r * A) + (Tᴴ * Hpk k r + Hpk k r * T) + (Bᴴ * Hpk k r + Hpk k r * B) +
          (Cᴴ * Hpk k r + Hpk k r * C) := by
      intro A T B C
      simp only [conjTranspose_add, conjTranspose_neg, add_mul, mul_add, neg_mul, mul_neg]
      abel
    rw [e, skew_conj hX.1, skew_torD x, hY.1, hX'.1]
    simp
  · have hmid : ∀ i : Fin (2 * r + k + 1), r ≤ i.val ∧ i.val ≤ r + k → lev k r i = r := fun i h => by
      unfold lev
      rw [if_neg (by omega), if_pos h.2]
    have hToff : ∀ i j : Fin (2 * r + k + 1), i ≠ j → torD k r x i j = 0 := fun i j h => by
      unfold torD
      exact Matrix.diagonal_apply_ne _ h
    have hTmid : ∀ i : Fin (2 * r + k + 1), r ≤ i.val ∧ i.val ≤ r + k → torD k r x i i = 0 := fun i h => by
      unfold torD
      rw [Matrix.diagonal_apply_eq, dif_neg (by omega), dif_neg (by omega)]
    have hentry : ∀ i j, ‖(-(wC k r * um X * wC k r) + torD k r x + um Y + um X') i j‖ ^ 2 =
        ‖um X (sw k r i) (sw k r j)‖ ^ 2 + ‖um X' i j‖ ^ 2 + ‖torD k r x i j‖ ^ 2 + ‖um Y i j‖ ^ 2 := by
      intro i j
      simp only [Matrix.add_apply, Matrix.neg_apply, conj_apply]
      have li := lev_sw (k := k) (r := r) i
      have lj := lev_sw (k := k) (r := r) j
      rcases lt_trichotomy (lev k r j) (lev k r i) with h | h | h
      · have h1 : um X' i j = 0 := hX'.2 i j h.le
        have h2 : torD k r x i j = 0 := hToff i j (by rintro rfl; omega)
        have h3 : um Y i j = 0 := hY.2 i j (by
          rintro ⟨hi, hj⟩
          rw [hmid i hi, hmid j hj] at h
          omega)
        rw [h1, h2, h3]
        simp
      · have h0 : um X (sw k r i) (sw k r j) = 0 := hX.2 _ _ (by omega)
        have h1 : um X' i j = 0 := hX'.2 i j h.le
        rw [h0, h1]
        by_cases hm : (r ≤ i.val ∧ i.val ≤ r + k) ∧ (r ≤ j.val ∧ j.val ≤ r + k)
        · have h2 : torD k r x i j = 0 := by
            by_cases e : i = j
            · subst e
              exact hTmid i hm.1
            · exact hToff i j e
          rw [h2]
          simp
        · rw [hY.2 i j hm]
          simp
      · have h0 : um X (sw k r i) (sw k r j) = 0 := hX.2 _ _ (by omega)
        have h2 : torD k r x i j = 0 := hToff i j (by rintro rfl; omega)
        have h3 : um Y i j = 0 := hY.2 i j (by
          rintro ⟨hi, hj⟩
          rw [hmid i hi, hmid j hj] at h
          omega)
        rw [h0, h2, h3]
        simp
    have hswX : ∑ i, ∑ j, ‖um X (sw k r i) (sw k r j)‖ ^ 2 = ∑ i, ∑ j, ‖um X i j‖ ^ 2 := by
      have h1 : ∀ i, ∑ j, ‖um X i (sw k r j)‖ ^ 2 = ∑ j, ‖um X i j‖ ^ 2 := fun i =>
        Equiv.sum_comp (Function.Involutive.toPerm (sw k r) (fun j => sw_sw j)) (fun j => ‖um X i j‖ ^ 2)
      simp only [h1]
      exact Equiv.sum_comp (Function.Involutive.toPerm (sw k r) (fun j => sw_sw j))
        (fun i => ∑ j, ‖um X i j‖ ^ 2)
    simp only [hentry, Finset.sum_add_distrib]
    rw [hswX, norm_um, norm_um, norm_torD, norm_um]
end GlobalTheory.CellDens.DNorm
