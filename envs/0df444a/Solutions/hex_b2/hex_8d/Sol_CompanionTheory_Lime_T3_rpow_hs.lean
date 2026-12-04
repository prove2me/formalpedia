-- Prove2me | solution 1 for CompanionTheory.Lime.T3.rpow_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:38:01.818482+00:00
-- url     : https://prove2.me/submissions/6666cfa5-ce95-4aba-916f-27094afa80ae

import Definitions.hex_bb.hex_e6.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OrbitDeriv
import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HIntegrability
import Theorems.hex_63.hex_ec.Thm_CompanionTheory_Lime_T3_nG_sq
import Theorems.hex_04.hex_2c.Thm_CompanionTheory_Lime_T3_one_le_nG
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
namespace CompanionTheory.Lime.T3
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) {η : Fin m → Bool} (g : UJ η) (k : ℕ) {a : ℝ} (ha : (k : ℝ) ≤ 2 * a) :
    hs (uMat g) ^ (-a) ≤ (nG g)⁻¹ ^ k := by
  have h1 := one_le_nG hm g
  rw [← nG_sq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
end CompanionTheory.Lime.T3
