-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3dx6.unit_of_uh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:41:25.355822+00:00
-- url     : https://prove2.me/submissions/005afda8-f3b7-497f-81e6-018b70dcf5cc

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_2c.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
theorem hpk_sq_aux (k r : ℕ) : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  set c : ℕ := if i.val < r ∨ r + k < i.val then 2 * r + k - i.val else i.val with hc
  have hcl : c < 2 * r + k + 1 := by rw [hc]; split_ifs <;> omega
  have key : ∀ l : Fin (2 * r + k + 1), Hpk k r i l * Hpk k r l j =
      if l.val = c then (if i = j then 1 else 0) else 0 := by
    intro l
    unfold Hpk
    rw [hc]
    simp only [Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  simp_rw [key]
  rw [Finset.sum_eq_single ⟨c, hcl⟩]
  · simp
  · intro l _ hl
    have : l.val ≠ c := fun h => hl (Fin.ext h)
    simp [this]
  · simp

theorem uh_left_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : Hpk k r * gᴴ * Hpk k r * g = 1 := by
  calc Hpk k r * gᴴ * Hpk k r * g = Hpk k r * (gᴴ * Hpk k r * g) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hg, hpk_sq_aux]

theorem uh_inv_eq_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : g⁻¹ = Hpk k r * gᴴ * Hpk k r :=
  Matrix.inv_eq_left_inv (uh_left_aux hg)

theorem uh_right_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : g * (Hpk k r * gᴴ * Hpk k r) = 1 :=
  mul_eq_one_comm.mp (uh_left_aux hg)

theorem solution {g : Mx k r} (hg : g ∈ UH (Hpk k r)) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  rw [uh_inv_eq_aux hg]
  exact ⟨uh_right_aux hg, uh_left_aux hg⟩

