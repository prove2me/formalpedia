-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.genU_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:02:58.364981+00:00
-- url     : https://prove2.me/submissions/f2532930-19de-403c-a391-81af07dd71f7

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
theorem _root_.solution (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (s : S) (l k : Fin (r s)) (h : l < k) :
    genU Ω r s l k = 0 := by
  unfold genU
  rw [dif_neg (not_lt.2 h.le), if_neg h.ne]
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
