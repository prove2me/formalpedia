-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.sle_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:59:44.310546+00:00
-- url     : https://prove2.me/submissions/e12d2ca5-4f59-4136-b67d-4a240fec26e0

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Theorems.hex_26.hex_b8.Thm_GlobalTheory_CompanionTheory_SignChain_eq_of_rk_le
import Theorems.hex_ef.hex_15.Thm_GlobalTheory_CompanionTheory_SignChain_sle_refl
import Theorems.hex_10.hex_e0.Thm_GlobalTheory_CompanionTheory_SignChain_hi_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.SignChain
theorem _root_.solution {S : Finset (Fin m → SignType)} (h : S.Nonempty)
    (hc : IsChain SLe (↑S : Set (Fin m → SignType))) {x} (hx : x ∈ S) : SLe x (hi S) := by
  have hmax : rk x ≤ rk (hi S) := by
    rw [hi, dif_pos h]; exact (S.exists_max_image rk h).choose_spec.2 x hx
  by_cases hne : hi S = x
  · rw [hne]; exact sle_refl x
  · rcases hc (Finset.mem_coe.mpr (hi_mem h)) (Finset.mem_coe.mpr hx) hne with h' | h'
    · rw [eq_of_rk_le h' hmax]; exact sle_refl _
    · exact h'
end GlobalTheory.CompanionTheory.SignChain
