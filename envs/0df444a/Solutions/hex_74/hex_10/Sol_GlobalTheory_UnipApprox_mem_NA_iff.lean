-- Prove2me | solution 1 for GlobalTheory.UnipApprox.mem_NA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:39:18.549833+00:00
-- url     : https://prove2.me/submissions/2c26cb57-51a2-4315-b8cd-610e00dbcdc0

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_c5.hex_5c.Thm_GlobalTheory_UnipApprox_rad_iff
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_UnipApprox_mem_span_iff
import Theorems.hex_44.hex_14.Thm_GlobalTheory_UnipApprox_herm_map
import Theorems.hex_dd.hex_5e.Thm_GlobalTheory_UnipApprox_phi_star
import Theorems.hex_25.hex_df.Thm_GlobalTheory_UnipApprox_inc_star
import Theorems.hex_39.hex_2f.Thm_GlobalTheory_UnipApprox_sf_sf
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_UnipApprox_cond_iff
import Theorems.hex_65.hex_e6.Thm_GlobalTheory_UnipApprox_frame_cancel
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
variable {I}
namespace GlobalTheory.UnipApprox
theorem _root_.solution {W : Submodule I.E (Fin I.n → I.E)} {e : Matrix (Fin I.n) (Fin I.n) I.E} (he : e * e = e)
    (hW : ∀ x, x ∈ W ↔ e *ᵥ x = x) (x : I.GA) : x ∈ I.NA W ↔ Cond (adjA I) (diag I e) (toMA I x) := by
  rw [cond_iff]
  refine and_congr (forall_congr' fun v => ?_) ?_
  · have h1 : cT (starRingEnd ℂ) (I.P v * uMat (x.1 v) * (I.P v)⁻¹) * I.J.map (I.φ v) *
        (I.P v * uMat (x.1 v) * (I.P v)⁻¹) = I.J.map (I.φ v) :=
      (unitary_conj_iff (frame_mul_inv I v) (I.P_spec v) _).1 (by rw [frame_cancel]; exact (x.1 v).2)
    have h2 := rad_iff (e := e.map (I.φ v)) Complex.conj_conj (herm_map I _ (phi_star I v)) (mul_inv_J_map I _)
      (by rw [← Matrix.map_mul, he]) _ (mem_span_iff (I.φ v) he W hW) h1
    exact h2
  · have h1 : cT (sf I) (I.fmat x.2) * I.J.map (inc I) * I.fmat x.2 = I.J.map (inc I) := x.2.2
    have h2 := rad_iff (e := e.map (inc I)) (sf_sf I) (herm_map I _ (inc_star I)) (mul_inv_J_map I _)
      (by rw [← Matrix.map_mul, he]) _ (mem_span_iff (inc I) he W hW) h1
    exact h2
end GlobalTheory.UnipApprox
