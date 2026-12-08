-- Prove2me | solution 2 for RootFieldNumerics.MS.gram_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:24:59.164091+00:00
-- url     : https://prove2.me/submissions/6e522951-c8ba-49cf-8f49-178f7bd927f5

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
theorem solution {N : ℕ} {α β : Type} (hd : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (f : α → Fin N) (f' : β → Fin N) :
    (gramOf hd g).submatrix f f' = (g.submatrix id f)ᴴ * diagonal (fun i => (hd i : ℂ)) * g.submatrix id f' := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
