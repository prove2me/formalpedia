-- Prove2me | solution 1 for GlobalTheory.LFun.CellBound.tExp_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:03.00576+00:00
-- url     : https://prove2.me/submissions/f30d6d6a-8f24-4957-8ce9-fc03a3576a9c

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.InertThetaCompare
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.CellBound
namespace GlobalTheory.LFun.CellBound
theorem _root_.solution {n : ℕ} (a : Fin (n / 2) → ℤ) (i : Fin (n / 2)) :
    tExp n (n / 2) a ⟨n - 1 - i.1, by omega⟩ = -a i := by
  have hi := i.2
  have e : n - 1 - (n - 1 - i.1) = i.1 := by omega
  unfold tExp
  split_ifs with h h'
  · exfalso
    have h2 : n - 1 - i.1 < n / 2 := h
    omega
  · rw [neg_inj]
    congr 1
    apply Fin.ext
    exact e
  · exfalso
    exact h' ⟨by show n - n / 2 ≤ n - 1 - i.1; omega, by show n - 1 - (n - 1 - i.1) < n / 2; omega⟩
end GlobalTheory.LFun.CellBound
