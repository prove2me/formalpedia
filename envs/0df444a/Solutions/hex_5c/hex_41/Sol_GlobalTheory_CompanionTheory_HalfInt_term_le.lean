-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:46.740937+00:00
-- url     : https://prove2.me/submissions/c62490d2-02b4-4309-8b8d-029352521e48

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd
import Theorems.hex_6b.hex_12.Thm_GlobalTheory_CompanionTheory_HalfInt_norm_euler_factor_le_radius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution (hN : N2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ} (hn : n ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpM : ¬ p ∣ M) {s : ℂ} (hs : s ∈ HP (1 / 4)) (j : ℕ) :
    ‖(NN n (p ^ j) : ℂ) * (c (p : ZMod M) * (p : ℂ) ^ (-s)) ^ j‖ ≤
      2 * (p : ℝ) ^ n.natAbs.factorization p * r0 ^ j := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpM h2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h1 : (NN n (p ^ j) : ℝ) ≤ 2 * (p : ℝ) ^ n.natAbs.factorization p := by
    have := ((hN n).2.2.2 p j hp hp2).2.1 hn
    exact_mod_cast this
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (norm_euler_factor_le_radius c hp3 hs) j)
    (by positivity) (by positivity)
end GlobalTheory.CompanionTheory.HalfInt
