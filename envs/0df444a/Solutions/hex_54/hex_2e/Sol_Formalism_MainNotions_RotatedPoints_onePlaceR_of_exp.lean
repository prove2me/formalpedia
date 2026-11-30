-- Prove2me | solution 1 for Formalism.MainNotions.RotatedPoints.onePlaceR_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:18.845618+00:00
-- url     : https://prove2.me/submissions/f3bea280-3efb-47cd-963a-e28ca7caddc5

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Theorems.hex_4c.hex_cf.Thm_Formalism_MainNotions_RotatedPoints_sqrt_sq_enn
import Theorems.hex_8f.hex_08.Thm_Formalism_MainNotions_RotatedPoints_b_pos_of_dataR
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.RotatedPoints
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.MainNotions.RotatedPoints
theorem _root_.solution {Ch Cg dist dist' C1 C2 p : ℝ} {A e : ℕ} {P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop}
    (hCg : 2 ≤ Cg) (hQ : QExpAtR D Ch Cg dist P dist' A C1 e p) (hB : BpRealR D Ch Cg dist' A C2 e) :
    OnePlaceR D Ch Cg dist P A (2 * C1 + C2) e p := by
  intro T T' b X hP γ hγ v
  obtain ⟨n, a, L', f', μ', ha0, hasum, hok, hjn, hle⟩ := hQ T T' b X hP γ hγ v
  have hb : 0 < b := b_pos_of_dataR hCg X v
  set s : ℝ := ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e with hs
  set Mx : ℝ := max 1 (1 / absV D v (Gglob D T T' γ)) ^ A with hMx
  set K : ENNReal := ENNReal.ofReal (b ^ (C2 * s) * Mx) * jNorm2 (X.L v) (X.f v) (X.μsec v) with hK
  have hi : ∀ i, ENNReal.ofReal (nLoc D T T' v γ) * orbSq (L' i) (f' i) (turnPt (ptLoc D v γ)) ≤ K := by
    intro i
    refine (hB T T' b v (L' i) (f' i) (μ' i) (hok i) γ hγ).trans ?_
    rw [hK]
    gcongr
    exact hjn i
  have hsa : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  have hsum : (∑ i, ENNReal.ofReal (a i) *
        (ENNReal.ofReal (nLoc D T T' v γ) * orbSq (L' i) (f' i) (turnPt (ptLoc D v γ))) ^ ((1 : ℝ) / 2)) ≤
      ENNReal.ofReal (∑ i, a i) * K ^ ((1 : ℝ) / 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ha0 i), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
    exact hi i
  refine hle.trans ?_
  calc (∑ i, ENNReal.ofReal (a i) *
        (ENNReal.ofReal (nLoc D T T' v γ) * orbSq (L' i) (f' i) (turnPt (ptLoc D v γ))) ^ ((1 : ℝ) / 2)) ^ 2
      ≤ (ENNReal.ofReal (∑ i, a i) * K ^ ((1 : ℝ) / 2)) ^ 2 := by gcongr
    _ = ENNReal.ofReal (∑ i, a i) ^ 2 * K := by rw [mul_pow, sqrt_sq_enn]
    _ ≤ ENNReal.ofReal ((b ^ (C1 * s)) ^ 2) * K := by
        gcongr
        rw [← ENNReal.ofReal_pow hsa]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hsa hasum 2)
    _ = ENNReal.ofReal (b ^ ((2 * C1 + C2) * s) * Mx) * jNorm2 (X.L v) (X.f v) (X.μsec v) := by
        have e1 : (b ^ (C1 * s)) ^ 2 * (b ^ (C2 * s) * Mx) = b ^ ((2 * C1 + C2) * s) * Mx := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← mul_assoc, ← Real.rpow_add hb]
          congr 2
          push_cast
          ring
        rw [hK, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e1]
end Formalism.MainNotions.RotatedPoints
