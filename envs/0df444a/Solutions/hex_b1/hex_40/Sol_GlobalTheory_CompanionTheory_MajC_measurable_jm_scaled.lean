-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.measurable_jm_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:37.447452+00:00
-- url     : https://prove2.me/submissions/fd133ac8-51fe-45c4-a0fb-c7dd88450095

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_3a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorant
import Theorems.hex_0f.hex_94.Thm_GlobalTheory_CompanionTheory_MajC_measurable_det_of_M22
import Theorems.hex_bc.hex_af.Thm_GlobalTheory_CompanionTheory_MajC_measurable_eta
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC
namespace GlobalTheory.CompanionTheory.MajC
theorem _root_.solution (N : ℕ) (a b : ℂ) :
    Measurable (fun p : M22 × ℂ => (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ * jm N p.1 p.2 a b) := by
  have hd : Measurable (fun p : M22 × ℂ => ‖(Matrix.of p.1).det‖) :=
    (measurable_det_of_M22.comp measurable_fst).norm
  have he : Measurable (fun p : M22 × ℂ => ‖eta p.1‖) :=
    (measurable_eta.comp measurable_fst).norm
  have hh : Measurable (fun p : M22 × ℂ => ‖p.1‖) := measurable_fst.norm
  have ht : Measurable (fun p : M22 × ℂ => ‖p.2‖) := measurable_snd.norm
  unfold jm
  have c1 : Measurable (fun _ : M22 × ℂ => (1 : ℝ)) := measurable_const
  have ca : Measurable (fun _ : M22 × ℂ => ‖a‖) := measurable_const
  have cb : Measurable (fun _ : M22 × ℂ => ‖b‖) := measurable_const
  refine ((hd.pow_const 2).inv).mul ?_
  refine Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_) ?_
  · exact (((hd.pow_const 2).mul (ht.pow_const 2)).mul (he.pow_const 2)).inv
  · exact ((c1.add hh).pow_const N).inv
  · exact ((c1.add (cb.mul he)).pow_const N).inv
  · exact ((ht.mul he).div (ca.add (ht.mul he))).pow_const N
  · exact ((c1.add (ht.div (hd.mul he))).pow_const N).inv
end GlobalTheory.CompanionTheory.MajC
