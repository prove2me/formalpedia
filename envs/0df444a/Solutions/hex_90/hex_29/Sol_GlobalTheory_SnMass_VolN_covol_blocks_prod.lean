-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.covol_blocks_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:43.54513+00:00
-- url     : https://prove2.me/submissions/35f3f07f-04a4-49f9-bc62-37bb4b47556a

import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockCovolumesProd
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_SnMass_VolN_Covol_sum_UTr
import Theorems.hex_ac.hex_a0.Thm_GlobalTheory_SnMass_VolN_Covol_sum_fin_quad
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open Covol
namespace GlobalTheory.SnMass.VolN
theorem _root_.solution : ∀ (d : ℝ) (f k r : ℕ) (s : Fin r → ℝ), 0 < d → (∀ a, 0 < s a) → (2 : ℝ) ^ (f * (r * (r - 1) + r * (k + 1))) * ((∏ p : UTr r, (2⁻¹ : ℝ) ^ f * d ^ (1 - 2 * ((r - p.1.1.val : ℕ) : ℝ) + 2 * ((r - p.1.2.val : ℕ) : ℝ)) * (s p.1.1 / s p.1.2) ^ (2 * f)) * (∏ a : Fin r, ((2⁻¹ : ℝ) ^ f * d ^ (1 - 2 * ((r - a.val : ℕ) : ℝ)) * s a ^ (2 * f)) ^ (k + 1)) * (∏ p : UTr r, (2⁻¹ : ℝ) ^ f * d ^ (1 - 2 * ((r - p.1.1.val : ℕ) : ℝ) - 2 * ((r - p.1.2.val : ℕ) : ℝ)) * (s p.1.1 * s p.1.2) ^ (2 * f)) * ∏ a : Fin r, d ^ (1 / 2 - 2 * ((r - a.val : ℕ) : ℝ)) * (s a ^ 2) ^ f) = d ^ (-(((k : ℝ) + 1) * (r : ℝ) ^ 2) - 4 * ((r : ℝ) ^ 3 - r) / 3 - 3 * (r : ℝ) / 2) * (∏ a : Fin r, s a ^ (4 * (r - (a : ℕ)) + 2 * k)) ^ f := by
  intro d f k r s hd hs
  obtain ⟨δ, rfl⟩ : ∃ δ, d = Real.exp δ := ⟨Real.log d, (Real.exp_log hd).symm⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : Fin r → ℝ, s = fun a => Real.exp (σ a) :=
    ⟨fun a => Real.log (s a), funext fun a => (Real.exp_log (hs a)).symm⟩
  beta_reduce
  have h2i : (2⁻¹ : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos]
  have e1 : ∀ p : UTr r, (2⁻¹ : ℝ) ^ f * Real.exp δ ^ (1 - 2 * ((r - p.1.1.val : ℕ) : ℝ) +
      2 * ((r - p.1.2.val : ℕ) : ℝ)) * (Real.exp (σ p.1.1) / Real.exp (σ p.1.2)) ^ (2 * f) =
      Real.exp ((-(f : ℝ) * Real.log 2 + δ * (1 - 2 * ((r - p.1.1.val : ℕ) : ℝ)) + 2 * f * σ p.1.1) +
        (2 * δ * ((r - p.1.2.val : ℕ) : ℝ) - 2 * f * σ p.1.2)) := by
    intro p
    rw [h2i]
    simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_sub, ← Real.exp_add]
    congr 1; push_cast; ring
  have e3 : ∀ p : UTr r, (2⁻¹ : ℝ) ^ f * Real.exp δ ^ (1 - 2 * ((r - p.1.1.val : ℕ) : ℝ) -
      2 * ((r - p.1.2.val : ℕ) : ℝ)) * (Real.exp (σ p.1.1) * Real.exp (σ p.1.2)) ^ (2 * f) =
      Real.exp ((-(f : ℝ) * Real.log 2 + δ * (1 - 2 * ((r - p.1.1.val : ℕ) : ℝ)) + 2 * f * σ p.1.1) +
        (-(2 * δ * ((r - p.1.2.val : ℕ) : ℝ)) + 2 * f * σ p.1.2)) := by
    intro p
    rw [h2i]
    simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have e2 : ∀ a : Fin r, ((2⁻¹ : ℝ) ^ f * Real.exp δ ^ (1 - 2 * ((r - a.val : ℕ) : ℝ)) *
      Real.exp (σ a) ^ (2 * f)) ^ (k + 1) =
      Real.exp (((k : ℝ) + 1) * (-(f : ℝ) * Real.log 2 + δ * (1 - 2 * ((r - a.val : ℕ) : ℝ)) + 2 * f * σ a)) := by
    intro a
    rw [h2i]
    simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have e4 : ∀ a : Fin r, Real.exp δ ^ (1 / 2 - 2 * ((r - a.val : ℕ) : ℝ)) * (Real.exp (σ a) ^ 2) ^ f =
      Real.exp (δ * (1 / 2 - 2 * ((r - a.val : ℕ) : ℝ)) + 2 * f * σ a) := by
    intro a
    simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have e5 : ∀ a : Fin r, Real.exp (σ a) ^ (4 * (r - (a : ℕ)) + 2 * k) =
      Real.exp (((4 * (r - (a : ℕ)) + 2 * k : ℕ) : ℝ) * σ a) := fun a => (Real.exp_nat_mul _ _).symm
  rw [Finset.prod_congr rfl (fun p _ => e1 p), Finset.prod_congr rfl (fun a _ => e2 a),
    Finset.prod_congr rfl (fun p _ => e3 p), Finset.prod_congr rfl (fun a _ => e4 a),
    Finset.prod_congr rfl (fun a _ => e5 a)]
  have hu1 := sum_UTr r
    (fun a => -(f : ℝ) * Real.log 2 + δ * (1 - 2 * ((r - a.val : ℕ) : ℝ)) + 2 * f * σ a)
    (fun b => 2 * δ * ((r - b.val : ℕ) : ℝ) - 2 * f * σ b)
  have hu3 := sum_UTr r
    (fun a => -(f : ℝ) * Real.log 2 + δ * (1 - 2 * ((r - a.val : ℕ) : ℝ)) + 2 * f * σ a)
    (fun b => -(2 * δ * ((r - b.val : ℕ) : ℝ)) + 2 * f * σ b)
  beta_reduce at hu1 hu3
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, hu1, hu3]
  rw [show (2 : ℝ) ^ (f * (r * (r - 1) + r * (k + 1))) =
      Real.exp (((f * (r * (r - 1) + r * (k + 1)) : ℕ) : ℝ) * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]]
  simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
  rw [Real.exp_eq_exp]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← sub_eq_zero, show ∀ x y z w : ℝ, x + y - (z + w) = (y - w) + (x - z) from fun _ _ _ _ => by ring,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (g := fun a : Fin r =>
      (δ * (2 * ((r : ℝ) - 1) * (1 - 2 * r) + ((k : ℝ) + 1) * (1 - 2 * r) + 1 / 2 - 2 * r) -
        Real.log 2 * f * (2 * r + k - 1)) +
      (δ * (8 * r + 2 * k - 2) + 2 * f * Real.log 2) * ((a : ℕ) : ℝ) + (-4 * δ) * ((a : ℕ) : ℝ) ^ 2) ?hc,
    sum_fin_quad]
  · have hN : ((f * (r * (r - 1) + r * (k + 1)) : ℕ) : ℝ) = f * (r * ((r : ℝ) - 1) + r * (k + 1)) := by
      rcases r with _ | n
      · simp
      · push_cast [Nat.add_sub_cancel]; ring
    rw [hN]; ring
  · intro a _
    have ha := a.isLt
    have h1 : ((r - (a : ℕ) : ℕ) : ℝ) = r - (a : ℕ) := by rw [Nat.cast_sub ha.le]
    have h2 : ((r - 1 - (a : ℕ) : ℕ) : ℝ) = r - 1 - (a : ℕ) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : ((4 * (r - (a : ℕ)) + 2 * k : ℕ) : ℝ) = 4 * ((r : ℝ) - (a : ℕ)) + 2 * k := by
      push_cast [Nat.cast_sub ha.le]; ring
    rw [h3, h2, h1]; ring
end GlobalTheory.SnMass.VolN
