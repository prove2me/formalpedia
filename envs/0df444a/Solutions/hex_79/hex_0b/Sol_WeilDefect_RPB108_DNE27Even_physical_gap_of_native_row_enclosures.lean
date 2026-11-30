-- Prove2me | solution 1 for WeilDefect.RPB108.DNE27Even.physical_gap_of_native_row_enclosures
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-11T04:35:19.323988+00:00
-- url     : https://prove2.me/submissions/82256908-1b27-46a0-b6f9-c75a4e093b00

import Theorems.hex_fa.hex_19.Thm_WeilDefect_RPB108_DNE27Even_native_pairing_square_of_enclosures
import Theorems.hex_56.hex_0b.Thm_WeilDefect_RPB108_DNE27Even_physical_gap_of_enclosures_and_pairings
import Mathlib
import Definitions.hex_1a.hex_da.Def_RPB108_DNE27Gram_Even
import Definitions.hex_c7.hex_99.Def_RPB108_DNE27MixedEnergy_Even
import Definitions.hex_22.hex_11.Def_RPB108_DNE27NativePairing_Even
import Definitions.hex_86.hex_e1.Def_RPB108_DNE27Numerics_Even
import Definitions.hex_85.hex_53.Def_RPB108_ThreeGram
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open WeilDefect.RPB108
open WeilDefect.RPB108.DNE27Even

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (x source : Fin 4 → E)
    (hT : ‖T‖ ≤ 1/highFloor)
    (hx : ∀ i, ‖x i‖ ≤ nativeMass i)
    (hsource : ∀ i, ‖source i‖^2 ≤ sourceSquare i)
    (V G : Fin 3 → Fin 3 → ℝ)
    (hV : ∀ i j, nativeLower i j ≤ V i j ∧ V i j ≤ nativeUpper i j)
    (hG : ∀ i j, gramLower i j ≤ G i j ∧ G i j ≤ gramUpper i j)
    (a : Fin 3 → ℝ)
    (ha : ∀ i, nativePairingLower i ≤ a i ∧ a i ≤ nativePairingUpper i)
    (z : Fin 4 → ℂ) (h : E) (energy : ℝ) (q : ℂ)
    (hq : ‖q‖^2 ≤ (rawSourceSquare 0/highFloor^2)*complexGram G
      (fun i => (gramScales i : ℂ)*z i.succ))
    (hcompletion : nativeLow*‖z 0‖^2-2*‖z 0‖*‖nativePairing a z-q‖+
      complexGram V (fun i => (gramScales i : ℂ)*z i.succ)+
      highFloor*‖h‖^2 ≤ energy) :
    (4/(10^36) : ℝ)*‖(∑ i, z i • (x i-T (source i)))+h‖^2 ≤ energy := by
  exact physical_gap_of_enclosures_and_pairings T x source hT hx hsource
    V G hV hG z h energy (nativePairing a z) q
    (native_pairing_square_of_enclosures a ha V hV z) hq hcompletion
