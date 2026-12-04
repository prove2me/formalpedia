-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpConvB.one_add_inv_pow_mul_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:49:46.818066+00:00
-- url     : https://prove2.me/submissions/c3d9ebad-56cb-423a-89bf-9576aa2b0653

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpConvB
theorem _root_.solution {s : ℝ} (hs : 0 < s) (x : ℝ) (n : ℕ) :
    (1 + s⁻¹) ^ n * s ^ x ≤ 2 ^ n * (s ^ x + s ^ (x - n)) := by
  have hx : 0 < s ^ x := by positivity
  have hy : 0 < s ^ (x - n) := by positivity
  rcases le_or_gt 1 s with h | h
  · have h1 : 1 + s⁻¹ ≤ 2 := by
      have := inv_le_one_of_one_le₀ h
      linarith
    calc (1 + s⁻¹) ^ n * s ^ x ≤ 2 ^ n * s ^ x := by gcongr
      _ ≤ 2 ^ n * (s ^ x + s ^ (x - n)) := by gcongr; linarith
  · have h1 : 1 + s⁻¹ ≤ 2 * s⁻¹ := by
      have := (one_le_inv₀ hs).2 h.le
      linarith
    have h2 : s ^ (x - n) = (s⁻¹) ^ n * s ^ x := by
      rw [Real.rpow_sub hs, Real.rpow_natCast, inv_pow]
      field_simp
    calc (1 + s⁻¹) ^ n * s ^ x ≤ (2 * s⁻¹) ^ n * s ^ x := by gcongr
      _ = 2 ^ n * s ^ (x - n) := by rw [h2, mul_pow]; ring
      _ ≤ 2 ^ n * (s ^ x + s ^ (x - n)) := by gcongr; linarith
end GlobalTheory.CompanionTheory.EpConvB
