-- Prove2me | solution 1 for GlobalTheory.HeckeFinTriv.valued_natCast_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:48:26.288488+00:00
-- url     : https://prove2.me/submissions/c3094871-42ed-4f32-97f1-8046a4ec1aea

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
import Definitions.hex_ec.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealSubfieldHeckeCharFinitePartEqOne
import Theorems.hex_ba.hex_0b.Thm_GlobalTheory_HeckeFinTriv_valued_natCast_le_one
import Theorems.hex_27.hex_46.Thm_GlobalTheory_AdLat_valued_natCast_le_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj finiteCompletionMap)
open GlobalTheory GlobalTheory.HeckeFinTriv
namespace GlobalTheory.HeckeFinTriv
theorem _root_.solution {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {M N : ℕ}
    (h : M ∣ N) : Valued.v (N : v.adicCompletion K) ≤ Valued.v (M : v.adicCompletion K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right' (valued_natCast_le_one v k)
end GlobalTheory.HeckeFinTriv
