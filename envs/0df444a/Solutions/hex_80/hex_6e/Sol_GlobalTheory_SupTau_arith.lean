-- Prove2me | solution 1 for GlobalTheory.SupTau.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:28:48.081151+00:00
-- url     : https://prove2.me/submissions/62ece498-5f1c-466a-a1ae-9dc659f1cf9a

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSidesStatement
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosureStatement
import Definitions.hex_cd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsqNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SupTau
namespace GlobalTheory.SupTau
theorem _root_.solution (a a' d e A A' : ℝ) (n : ℕ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hd : 0 < d) (he : 0 < e) (hA : 0 ≤ A)
    (hA' : 0 ≤ A') (h : a ^ 2 * d / e ≤ A ^ n) (h' : a' ^ 2 * d / e ≤ A' ^ n) :
    a' * a * d / e ≤ Real.sqrt (A * A') ^ n := by
  have h2 : (Real.sqrt (A * A') ^ n) ^ 2 = A ^ n * A' ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (mul_nonneg hA hA'), mul_pow]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
  rw [h2]
  calc (a' * a * d / e) ^ 2 = (a ^ 2 * d / e) * (a' ^ 2 * d / e) := by ring
    _ ≤ A ^ n * A' ^ n := mul_le_mul h h' (by positivity) (by positivity)
end GlobalTheory.SupTau
