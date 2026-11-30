-- Prove2me | solution 1 for PI.WBL.Cv.herm_esI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:52:01.462896+00:00
-- url     : https://prove2.me/submissions/08d172a0-2220-4a6c-8c43-f0e24fc07d0e

import Definitions.hex_40.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SfiniteMuN
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}

theorem solution (y : Fin (2 * r + k + 1) → ℂ) (b : Fin r) :
    herm (Hpk k r) y (bvec (esI k r b)) = y (eI k r b) := by
  have hrow : ∀ l, Hpk k r (esI k r b) l = if l = eI k r b then 1 else 0 := by
    intro l
    unfold Hpk
    simp only [esI, eI, Fin.ext_iff]
    have hb := b.isLt
    split_ifs <;> first | (exfalso; omega) | norm_num
  unfold herm bvec
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply, hrow]
  simp
  calc ∑ x, Hpk k r (esI k r b) x * y x = ∑ x, (if x = eI k r b then (1:ℂ) else 0) * y x :=
        Finset.sum_congr rfl (fun x _ => by rw [hrow x])
    _ = y (eI k r b) := by simp

