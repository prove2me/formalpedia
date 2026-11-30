-- Prove2me | solution 1 for Formalism.L2.Th1.H.FormalGroupLawNegation.norm_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:53:02.902056+00:00
-- url     : https://prove2.me/submissions/431547b9-746c-4ed0-9711-d41a28cfa080

import Definitions.hex_16.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactVersion
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.Th1.E (tensor4 matCoord thetaProd)
open Formalism.L2.Th1.H.FormalGroupLawNegation
namespace Formalism.L2.Th1.H.FormalGroupLawNegation
theorem _root_.solution {l : ℕ} [Fact l.Prime] (ι : ℂ ≃+* ℂ_[l]) {V : Type} [AddCommGroup V] [Module ℂ V]
    (H : Sesq V) (Λb : AddSubgroup V) (hsd : IsSelfDual H Λb) (β : V → ℂ) (hβ : IsSemiChar H Λb β)
    (n' : ℕ) (hn' : ¬ l ∣ n') (ε : ℂ) (hε : ‖ι ε‖ ≤ 1) (s x : V) (N : ℕ) (hN : 0 < N)
    (hs : (N : ℂ) • s ∈ Λb) (hx : x ∈ Λb) :
    ‖ι (ε * ((Real.sqrt n' : ℝ) : ℂ)⁻¹ * β x
      * Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE H s x : ℂ)))‖ ≤ 1 := by
  have h1 : ‖ι (((Real.sqrt n' : ℝ) : ℂ)⁻¹)‖ = 1 := by
    rw [map_inv₀, norm_inv]
    have h2 : ‖ι ((Real.sqrt n' : ℝ) : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast, map_natCast]
      exact Formalism.L2.Th1.E.Tor.norm_natCast l hn'
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2, inv_one]
  have h2 : ‖ι (β x)‖ = 1 := by
    rcases hβ.1 x hx with h | h <;> simp [h]
  have h3 : ‖ι (Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE H s x : ℂ)))‖ = 1 := by
    have hs' : (N : ℂ) • s ∈ dualLat H Λb := by rw [hsd]; exact hs
    obtain ⟨m, hm⟩ := hs' x hx
    have hE : altE H ((N : ℂ) • s) x = N * altE H s x := by simp [altE]
    have hc : (N : ℂ) * (altE H s x : ℂ) = (m : ℂ) := by
      rw [hE] at hm
      exact_mod_cast hm
    have h4 : ‖ι (Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE H s x : ℂ)))‖ ^ (2 * N) = 1 := by
      rw [← norm_pow, ← map_pow, ← Complex.exp_nat_mul]
      have h5 : ((2 * N : ℕ) : ℂ) * (-(Real.pi : ℂ) * Complex.I * (altE H s x : ℂ))
          = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * hc
      rw [h5, Complex.exp_int_mul_two_pi_mul_I, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h4
  rw [map_mul, map_mul, map_mul, norm_mul, norm_mul, norm_mul, h1, h2, h3, mul_one, mul_one, mul_one]
  exact hε
end Formalism.L2.Th1.H.FormalGroupLawNegation
