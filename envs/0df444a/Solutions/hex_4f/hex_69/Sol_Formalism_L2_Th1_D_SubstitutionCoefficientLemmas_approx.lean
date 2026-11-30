-- Prove2me | solution 1 for Formalism.L2.Th1.D.SubstitutionCoefficientLemmas.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:28:55.521151+00:00
-- url     : https://prove2.me/submissions/6d53812c-1faa-43aa-80c0-5eb49492f9d4

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c6.hex_29.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IntegralPartAtVariable
import Theorems.hex_b2.hex_b4.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_inS_add
import Theorems.hex_8a.hex_cf.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_inS_zero
import Theorems.hex_05.hex_d5.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_inS_nat
import Theorems.hex_45.hex_92.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_approx_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp frobVar)
open MvPowerSeries
open Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
open Pair InverseCommuting
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {l : ℕ} {σ : K →+* K} {F be0 : MvPowerSeries (Fin 2) K}
namespace Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
theorem _root_.solution (hU : UnrOK K l σ) (hF : IsLawOfLog l F) (hB : BetaHyp l F be0) {ζ0 : K}
    (hζ0 : IsPrimitiveRoot ζ0 (l ^ 2 - 1)) (k : ℕ) : ∀ α : K, ‖α‖ ≤ 1 → σ (σ α) = α →
    ∃ z, InS l σ be0 z ∧ ‖α - z‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  have hp := hU.1
  have hpn := hU.2.2.1
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have hlK : (l : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  induction k with
  | zero =>
    intro α hα _
    exact ⟨0, inS_zero hU hF hB, by simpa using hα⟩
  | succ k ih =>
    intro α hα hfix
    obtain ⟨z0, hz0, hn0⟩ := approx_one hU hF hB hζ0 hα hfix
    have hy : ‖(α - z0) / (l : K)‖ ≤ 1 := by
      rw [norm_div, hpn, div_inv_eq_mul]
      calc ‖α - z0‖ * l ≤ (l : ℝ)⁻¹ * l := by gcongr
        _ = 1 := inv_mul_cancel₀ hl0
    have hyf : σ (σ ((α - z0) / (l : K))) = (α - z0) / (l : K) := by
      rw [map_div₀, map_div₀, map_sub, map_sub, map_natCast, map_natCast, hfix, hz0.2.1]
    obtain ⟨m, hm, hnm⟩ := ih _ hy hyf
    refine ⟨z0 + (l : K) * m, inS_add hU hF ⟨hB.1, hB.2.1, hB.2.2.1⟩ hz0 (inS_nat hU hF hB hm l), ?_⟩
    have e : α - (z0 + (l : K) * m) = (l : K) * ((α - z0) / (l : K) - m) := by
      field_simp
      ring
    rw [e, norm_mul, hpn, pow_succ, mul_inv, mul_comm]
    gcongr
end Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
