-- Prove2me | solution 1 for GlobalTheory.LogDR.ofCard_symm_apply_eq_sort
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:27:46.294239+00:00
-- url     : https://prove2.me/submissions/89f0c3c6-30e0-4b93-9cc8-371866917c34

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_90.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTop
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR
namespace GlobalTheory.LogDR
theorem _root_.solution {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (hk : k < s.card) :
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : s.card = s.card)) ⟨k, hk⟩ =
      (s.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk) := by
  show s.orderEmbOfFin rfl ⟨k, hk⟩ = _
  rw [Finset.orderEmbOfFin_apply]
  rfl
end GlobalTheory.LogDR
