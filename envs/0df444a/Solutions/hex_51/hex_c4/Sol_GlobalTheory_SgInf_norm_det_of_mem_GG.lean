-- Prove2me | solution 1 for GlobalTheory.SgInf.norm_det_of_mem_GG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:39.382127+00:00
-- url     : https://prove2.me/submissions/d763f6e1-7ce2-4498-9031-c99b716115e4

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Theorems.hex_4c.hex_ba.Thm_GlobalTheory_SgInf_isUnit_det_Hpk
import Theorems.hex_04.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x5_isUnit_det_Hpk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
variable {k r : ℕ}
namespace GlobalTheory.SgInf
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) : ‖g.det‖ = 1 := by
  have h1 : gᴴ * Hpk k r * g = Hpk k r := hg
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at h2
  have h3 : star g.det * g.det = 1 := by
    have h4 : (star g.det * g.det) * (Hpk k r).det = 1 * (Hpk k r).det := by
      rw [one_mul]; linear_combination h2
    exact (isUnit_det_Hpk (k := k) (r := r)).mul_right_cancel h4
  have h5 : Complex.normSq g.det = 1 := by
    have h6 := Complex.normSq_eq_conj_mul_self (z := g.det)
    rw [starRingEnd_apply, h3] at h6
    exact_mod_cast h6
  have h7 : ‖g.det‖ ^ 2 = 1 := by rw [Complex.sq_norm, h5]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h7
end GlobalTheory.SgInf
