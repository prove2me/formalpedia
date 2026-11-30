-- Prove2me | solution 1 for RootFieldNumerics.MS.det_head
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:21:13.015948+00:00
-- url     : https://prove2.me/submissions/8fe9531a-85d3-447c-8c04-68f6e63dd59a

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.MS
namespace RootFieldNumerics.MS
theorem _root_.solution {N k : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hd : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ)
    (e : α ≃ {a : Fin N // (a : ℕ) < k}) :
    (gramHead hd k g).det = ((gramOf hd g).submatrix (fun a => (e a).1) fun a => (e a).1).det := by
  rw [← det_submatrix_equiv_self e]
  rfl
end RootFieldNumerics.MS
