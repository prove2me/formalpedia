-- Prove2me | solution 1 for GlobalTheory.GLm.MirStep.indV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:33:14.248851+00:00
-- url     : https://prove2.me/submissions/b605380d-be28-4a08-8b3d-16e18955c348

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail
import Theorems.hex_63.hex_f2.Thm_GlobalTheory_GLm_MirStep_inMir_iff_row
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_GLm_MirStep_inMir_Em
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_GLm_MirStep_E_coe
import Theorems.hex_0d.hex_02.Thm_GlobalTheory_GLm_MirStep_E_conj
import Theorems.hex_bb.hex_6a.Thm_GlobalTheory_GLm_MirStep_sum_mir
import Theorems.hex_3d.hex_b5.Thm_GlobalTheory_GLm_MirStep_toG_coe
import Theorems.hex_9d.hex_ab.Thm_GlobalTheory_GLm_MirStep_fc_conj
import Theorems.hex_1e.hex_d0.Thm_GlobalTheory_GLm_MirStep_fc_eq_zero
import Theorems.hex_3b.hex_72.Thm_GlobalTheory_GLm_MirStep_entN_Em
import Theorems.hex_75.hex_a1.Thm_GlobalTheory_GLm_MirStep_tail_eq
import Theorems.hex_e7.hex_0c.Thm_GlobalTheory_GLm_MirStep_sum_rows
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_0a.Thm_GlobalTheory_GLm_inMir_one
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


attribute [local simp] GlobalTheory.GLm.MirStep.E_coe

set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace GlobalTheory.GLm.MirStep
theorem _root_.solution (l : Fin m) (hl : (l : ℕ) + 1 = m) {ψ : AddChar (ZMod g) ℂ} (hψ : ψ ≠ 1)
    {F : Gn g (m + 1) → ℂ} (hF : IsMirClass F) (h : Gn g m) (v) :
    indV ψ m (tail ψ m F) (E h v) = ∑ r, if r = 0 then 0 else fc ψ F h r * ψ (r ⬝ᵥ v) := by
  unfold indV
  rw [Finset.natCast_card_filter, sum_mir _ fun y hy => if_neg fun hh => hy hh.1,
    sum_mir _ fun y hy => if_neg fun hh => hy hh.1]
  simp only [E_conj]
  simp only [E_coe, inMir_Em, tl_Em, true_and, toG_coe, tail_eq l hl, fc_conj ψ hF, entN_Em l hl]
  have key : ∀ (k : Gn g m) (w : Fin m → ZMod g),
      (if InMir ((k⁻¹ * h * k : Gn g m) : Mt g m) then fc ψ F h (Pi.single l 1 ᵥ* ((k⁻¹ : Gn g m) : Mt g m)) *
        ψ (Pi.single l 1 ⬝ᵥ ((k⁻¹ : Gn g m) : Mt g m) *ᵥ ((h : Mt g m) *ᵥ w + v - w)) else 0) =
      fc ψ F h (Pi.single l 1 ᵥ* ((k⁻¹ : Gn g m) : Mt g m)) *
        ψ ((Pi.single l 1 ᵥ* ((k⁻¹ : Gn g m) : Mt g m)) ⬝ᵥ v) := by
    intro k w
    have hiff : InMir ((k⁻¹ * h * k : Gn g m) : Mt g m) ↔
        (Pi.single l 1 ᵥ* ((k⁻¹ : Gn g m) : Mt g m)) ᵥ* (h : Mt g m) =
          Pi.single l 1 ᵥ* ((k⁻¹ : Gn g m) : Mt g m) := by
      rw [inMir_iff_row l hl, Units.val_mul, Units.val_mul]
      constructor
      · intro e
        have := congrArg (fun v => v ᵥ* ((k⁻¹ : Gn g m) : Mt g m)) e
        simpa only [Matrix.vecMul_vecMul, Units.mul_inv, mul_assoc, mul_one] using this
      · intro e
        have := congrArg (fun v => v ᵥ* (k : Mt g m)) e
        simpa only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] using this
    split_ifs with hk
    · rw [dotProduct_mulVec, dotProduct_sub, dotProduct_add, dotProduct_mulVec, hiff.1 hk, add_sub_cancel_left]
    · rw [fc_eq_zero hψ hF h _ (fun e => hk (hiff.2 e)), zero_mul]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_rows l hl fun r => fc ψ F h r * ψ (r ⬝ᵥ v)]
  have h2 : (Fintype.card (Fin m → ZMod g) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : (∑ k : Gn g m, if InMir (k : Mt g m) then (1 : ℂ) else 0) ≠ 0 := by
    rw [← Finset.natCast_card_filter, Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨1, by simp [inMir_one]⟩
  field_simp
end GlobalTheory.GLm.MirStep
