-- Prove2me | solution 1 for GlobalTheory.KerRangeCount.gaussBin_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:53:32.122498+00:00
-- url     : https://prove2.me/submissions/150e3c01-ae9d-4a39-9327-0c0854c5a6ae

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_9e.hex_26.Thm_GlobalTheory_KerRangeCount_gaussBin_zero_right
import Theorems.hex_89.hex_4f.Thm_GlobalTheory_KerRangeCount_gaussBin_self
import Theorems.hex_8f.hex_ef.Thm_P2M_GlobalTheory_KerRangeCount_gaussBin_succ_succ__0fabb09c5ef3
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
namespace GlobalTheory.KerRangeCount
theorem _root_.solution {q : ℕ} (hq : q ≠ 0) : ∀ N a b : ℕ, a + b = N → gaussBin q N a = gaussBin q N b := by
  intro N
  induction N with
  | zero =>
    intro a b h
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rfl
  | succ N ih =>
    intro a b h
    cases a with
    | zero =>
      obtain rfl : b = N + 1 := by omega
      rw [gaussBin_zero_right, gaussBin_self]
    | succ a =>
      cases b with
      | zero =>
        obtain rfl : a = N := by omega
        rw [gaussBin_zero_right, gaussBin_self]
      | succ b =>
        rw [gaussBin, gaussBin_succ_succ' hq, ih a (b + 1) (by omega), ih (a + 1) b (by omega),
          show N - b = a + 1 by omega, add_comm]
end GlobalTheory.KerRangeCount
