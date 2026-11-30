-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx3.key_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:32:38.594775+00:00
-- url     : https://prove2.me/submissions/f82c7c93-f2a0-4dba-898d-2282c895a9be

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_36.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialMapProper
import Definitions.hex_d7.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SectionDecomposition
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Theorems.hex_2b.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_Gg__2bb78f
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_2f.hex_20.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_intN
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
namespace Formalism.FourierDecayAlt.P.Dx3
section weight
variable {k r : ℕ}
end weight
private theorem rpa_lemma {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hz : 0 ≤ z) : b ^ (-z) ≤ a ^ (-z) := by
  rw [Real.rpow_neg ha.le, Real.rpow_neg (ha.le.trans hab)]
  gcongr
section norms
variable {k r : ℕ}
end norms
section intN
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end intN
section omega
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {γ : B.Mat k r} {μR : Measure (Mt k r)}
end omega
section geom
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end geom
end Formalism.FourierDecayAlt.P.Dx3
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx3
namespace Formalism.FourierDecayAlt.P.Dx3
theorem _root_.solution {N N' X Y Gg S θv Fv cR cF CP K1 Kγ A bN M : ℝ} {c : ℕ}
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hSX : S ≤ X) (hY : 1 ≤ Y) (hGg : 0 < Gg)
    (hc : 1 ≤ c) (hXY : X ≤ CP * Y ^ c) (hN'le : N' ≤ Kγ * N * X ^ 2) (hN' : 1 ≤ N') (hYG : Y ≤ K1 * Gg)
    (hθ : θv ≤ N ^ (-M) * S ^ M / cR) (hθ0 : 0 ≤ θv) (hF : Fv ≤ cF * Gg ^ (-A)) (hF0 : 0 ≤ Fv)
    (hcR : 0 < cR) (hcF : 0 ≤ cF) (hCP : 0 < CP) (hK1 : 0 < K1) (hKγ : 0 < Kγ)
    (hM : M = A / c - 2 * bN) (hbN : 0 ≤ bN) (hA : 4 * bN ≤ A / c) :
    θv * Fv ≤ (cF * K1 ^ A * CP ^ (A / c) * Kγ ^ bN / cR) * (N ^ (-(A / c - 3 * bN)) * N' ^ (-bN)) := by
  have hc0 : (0:ℝ) < c := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ A / c := le_trans (by positivity) hA
  have hA0 : 0 ≤ A := by
    have h := mul_nonneg ha0 hc0.le
    rwa [div_mul_cancel₀ A hc0.ne'] at h
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hS0 : 0 ≤ S := by linarith
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 < N := by linarith
  have hN'0 : 0 < N' := by linarith
  have hGgY : Y / K1 ≤ Gg := by rw [div_le_iff₀ hK1]; linarith
  have s1 : θv * Fv ≤ (N ^ (-M) * S ^ M / cR) * (cF * Gg ^ (-A)) :=
    mul_le_mul hθ hF hF0 (le_trans hθ0 hθ)
  have s2 : S ^ M ≤ X ^ M := Real.rpow_le_rpow hS0 hSX hM0
  have s3 : Gg ^ (-A) ≤ K1 ^ A * Y ^ (-A) := by
    calc Gg ^ (-A) ≤ (Y / K1) ^ (-A) := rpa_lemma (div_pos hY0 hK1) hGgY hA0
      _ = K1 ^ A * Y ^ (-A) := by
        rw [Real.div_rpow hY0.le hK1.le, Real.rpow_neg hK1.le, div_inv_eq_mul, mul_comm]
  have s4 : Y ^ (-A) ≤ CP ^ (A / c) * X ^ (-(A / c)) := by
    have hYc : (Y ^ c) ^ (A / c) = Y ^ A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, mul_comm, div_mul_cancel₀ A hc0.ne']
    have hXa : X ^ (A / c) ≤ CP ^ (A / c) * Y ^ A := by
      rw [← hYc, ← Real.mul_rpow hCP.le (pow_nonneg hY0.le c)]
      exact Real.rpow_le_rpow hX0.le hXY ha0
    have hXa0 : 0 < X ^ (A / c) := by positivity
    have hYA0 : 0 < Y ^ A := by positivity
    rw [Real.rpow_neg hY0.le, Real.rpow_neg hX0.le, ← div_eq_mul_inv, le_div_iff₀ hXa0,
      ← div_eq_inv_mul, div_le_iff₀ hYA0]
    exact hXa
  have s5 : X ^ (-(2 * bN)) ≤ Kγ ^ bN * N ^ bN * N' ^ (-bN) := by
    have hX2 : X ^ (2 * bN) = (X ^ 2) ^ bN := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    have hN'b : N' ^ bN ≤ Kγ ^ bN * N ^ bN * X ^ (2 * bN) := by
      rw [hX2, ← Real.mul_rpow hKγ.le hN0.le, ← Real.mul_rpow (mul_nonneg hKγ.le hN0.le) (sq_nonneg X)]
      exact Real.rpow_le_rpow hN'0.le hN'le hbN
    have hNb : 0 < N' ^ bN := by positivity
    have hXb : 0 < X ^ (2 * bN) := by positivity
    rw [Real.rpow_neg hX0.le, Real.rpow_neg hN'0.le, ← div_eq_mul_inv, le_div_iff₀ hNb,
      ← div_eq_inv_mul, div_le_iff₀ hXb]
    exact hN'b
  have e2 : Gg ^ (-A) ≤ K1 ^ A * CP ^ (A / c) * X ^ (-(A / c)) := by
    rw [mul_assoc]; exact s3.trans (mul_le_mul_of_nonneg_left s4 (by positivity))
  have e3 : X ^ M * X ^ (-(A / c)) = X ^ (-(2 * bN)) := by
    rw [← Real.rpow_add hX0]; congr 1; rw [hM]; ring
  have e4 : N ^ (-M) * N ^ bN = N ^ (-(A / c - 3 * bN)) := by
    rw [← Real.rpow_add hN0]; congr 1; rw [hM]; ring
  calc θv * Fv ≤ (N ^ (-M) * S ^ M / cR) * (cF * Gg ^ (-A)) := s1
    _ ≤ (N ^ (-M) * X ^ M / cR) * (cF * (K1 ^ A * CP ^ (A / c) * X ^ (-(A / c)))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · gcongr
        · gcongr
    _ = (cF * K1 ^ A * CP ^ (A / c) / cR) * N ^ (-M) * X ^ (-(2 * bN)) := by rw [← e3]; ring
    _ ≤ (cF * K1 ^ A * CP ^ (A / c) / cR) * N ^ (-M) * (Kγ ^ bN * N ^ bN * N' ^ (-bN)) := by
        gcongr
    _ = (cF * K1 ^ A * CP ^ (A / c) * Kγ ^ bN / cR) * (N ^ (-(A / c - 3 * bN)) * N' ^ (-bN)) := by
        rw [← e4]; ring
end Formalism.FourierDecayAlt.P.Dx3
