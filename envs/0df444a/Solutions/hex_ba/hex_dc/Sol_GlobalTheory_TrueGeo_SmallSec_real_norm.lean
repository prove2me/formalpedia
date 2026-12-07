-- Prove2me | solution 1 for GlobalTheory.TrueGeo.SmallSec.real_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:46:50.840513+00:00
-- url     : https://prove2.me/submissions/6ed5a6ac-281e-489e-ba53-d0dfa2f845e1

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.SmallSec
theorem _root_.solution {β P c T : ℝ} {τ k n : ℕ} (hn : 0 < n) (hT : 0 ≤ T)
    (e : T = β ^ 2 * (Real.exp (-(2 * k * n * c)) * P ^ k) ^ τ) :
    Real.exp (-(((τ * k * n : ℕ) : ℝ) * c)) * ((β ^ n) ^ 2 * P ^ (τ * k * n)) ^ (1 / (2 * (n : ℝ))) =
      Real.sqrt T := by
  have h₁ : (β ^ n) ^ 2 * P ^ (τ * k * n) =
      (Real.sqrt T * Real.exp (((τ * k * n : ℕ) : ℝ) * c)) ^ (2 * n) := by
    have h₂ : Real.exp (-(2 * k * n * c)) ^ (τ * n) * Real.exp (((τ * k * n : ℕ) : ℝ) * c) ^ (2 * n) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      push_cast
      ring
    rw [mul_pow, pow_mul (Real.sqrt T), Real.sq_sqrt hT, e]
    calc _ = (β ^ n) ^ 2 * P ^ (τ * k * n) * 1 := (mul_one _).symm
      _ = _ := by rw [← h₂]; ring
  have h₃ : 1 / (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  rw [h₁, h₃, Real.pow_rpow_inv_natCast (by positivity) (by omega), mul_left_comm, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one]
end GlobalTheory.TrueGeo.SmallSec
