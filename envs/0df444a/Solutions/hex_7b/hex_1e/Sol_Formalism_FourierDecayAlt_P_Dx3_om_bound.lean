-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx3.om_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:57:30.451742+00:00
-- url     : https://prove2.me/submissions/00f2b588-7151-4001-b5d3-de99253fc4cb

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
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_a6.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_gN_pos
import Theorems.hex_11.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_pos
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_f1.hex_b6.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_gN_mul_le
import Theorems.hex_2f.hex_20.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_intN
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_4f.hex_ff.Thm_PI_PolynomialProperness_GN_gN_inv
import Theorems.hex_6f.hex_c5.Thm_PI_PolynomialProperness_GN_gN_mul_le
import Theorems.hex_53.hex_c3.Thm_PI_PolynomialProperness_GN_gN_pos
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv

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
private theorem ae_R_lemma_6 (hR : B.IsHaarOn (C6.Rset γ) μR) : ∀ᵐ x ∂μR, Matrix.of x ∈ C6.Rset γ := by
  have h0 : μR (@id (Set (Mt k r)) (C6.Rset γ))ᶜ = 0 := hR.conc
  filter_upwards [mem_ae_iff.mpr h0] with x hx
  exact hx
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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {γ : B.Mat k r} {μR : Measure (Mt k r)}
namespace Formalism.FourierDecayAlt.P.Dx3
theorem _root_.solution (hR : B.IsHaarOn (C6.Rset γ) μR) {M : ℝ} (hM : 0 ≤ M) {n : Mt k r}
    (hn : Matrix.of n ∈ B.GV k r) :
    ∀ᵐ x ∂μR, B.gN (Matrix.of x * Matrix.of n) ^ (-M) ≤ B.gN (Matrix.of n)⁻¹ ^ M * B.gN (Matrix.of x) ^ (-M) := by
  filter_upwards [ae_R_lemma_6 hR] with x hx
  have hxG : Matrix.of x ∈ B.GV k r := hx.1.1
  have hc := PI.PolynomialProperness.GN.gN_pos hxG
  have hb : 0 < B.gN (Matrix.of n)⁻¹ := by
    rw [PI.PolynomialProperness.GN.gN_inv hn]; exact PI.PolynomialProperness.GN.gN_pos hn
  have hle : B.gN (Matrix.of x) ≤ B.gN (Matrix.of x * Matrix.of n) * B.gN (Matrix.of n)⁻¹ := by
    calc B.gN (Matrix.of x) = B.gN (Matrix.of x * Matrix.of n * (Matrix.of n)⁻¹) := by
          rw [Matrix.mul_assoc, PI.PolynomialProperness.GN.mul_inv hn, Matrix.mul_one]
      _ ≤ _ := PI.PolynomialProperness.GN.gN_mul_le _ _
  have hle' : B.gN (Matrix.of x) / B.gN (Matrix.of n)⁻¹ ≤ B.gN (Matrix.of x * Matrix.of n) := by
    rw [div_le_iff₀ hb]; exact hle
  calc B.gN (Matrix.of x * Matrix.of n) ^ (-M)
      ≤ (B.gN (Matrix.of x) / B.gN (Matrix.of n)⁻¹) ^ (-M) := rpa_lemma (div_pos hc hb) hle' hM
    _ = B.gN (Matrix.of n)⁻¹ ^ M * B.gN (Matrix.of x) ^ (-M) := by
        rw [Real.div_rpow hc.le hb.le, Real.rpow_neg hb.le, div_inv_eq_mul, mul_comm]
end Formalism.FourierDecayAlt.P.Dx3
