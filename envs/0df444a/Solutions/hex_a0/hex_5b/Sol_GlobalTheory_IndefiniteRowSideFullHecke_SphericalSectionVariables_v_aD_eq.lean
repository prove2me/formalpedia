-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables.v_aD_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:57:49.416466+00:00
-- url     : https://prove2.me/submissions/836a6771-d19d-49fe-9c90-8fb04a5af95d

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Theorems.hex_6e.hex_12.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalSectionVariables_v_aD_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
open MeasureTheory Formalism.UG GlobalTheory.Doubling GlobalTheory.PRep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
theorem _root_.solution {σ : L →+* L} {n : ℕ} (p : PD σ n) (hp : (p : GD σ n) ∈ KD σ n) : Valued.v (aD σ n p : L) = 1 := by
  have h := v_aD_le p⁻¹ (inv_mem hp)
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Units.ne_zero _)))] at h
  exact le_antisymm (v_aD_le p hp) h
end GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
