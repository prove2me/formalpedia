-- Prove2me | solution 1 for GlobalTheory.PsType.BlockTheta.ev_of_triv_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:34:10.690143+00:00
-- url     : https://prove2.me/submissions/bf38c050-bda0-488c-9b7c-ed3a4afb3b46

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PsType.BlockTheta
theorem _root_.solution (χ : kˣ →* ℂˣ) (h : Triv χ 1) (x : k) : ev χ x = 1 := by
  unfold ev
  split_ifs with hx
  · have hu : χ (Units.mk0 x fun h0 => by simp [h0] at hx) = 1 := by
      refine h _ (by simpa using hx) ?_
      calc valuation k ((Units.mk0 x fun h0 => by simp [h0] at hx : kˣ) - 1 : k)
          ≤ max (valuation k x) (valuation k 1) := by rw [Units.val_mk0]; exact Valuation.map_sub _ _ _
        _ = valuation k 1 := by rw [hx, map_one, max_self]
    simp [hu]
  · rfl
end GlobalTheory.PsType.BlockTheta
