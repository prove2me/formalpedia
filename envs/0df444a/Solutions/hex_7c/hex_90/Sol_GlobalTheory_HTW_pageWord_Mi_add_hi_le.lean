-- Prove2me | solution 1 for GlobalTheory.HTW.pageWord_Mi_add_hi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:56:36.6829+00:00
-- url     : https://prove2.me/submissions/ba008cb7-c043-48d5-a859-6429fc4becd7

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLeParametersPageHeightStatement
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickOrStatement
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordMiAddHiLeTwoHeight
import Theorems.hex_fa.hex_2b.Thm_GlobalTheory_HTW_WordData_Mi_add_hi_le_two_mul
import Theorems.hex_a4.hex_8a.Thm_GlobalTheory_T_sum_roundedSizes_le_height
import Theorems.hex_3f.hex_ce.Thm_GlobalTheory_T_twistedDualOrbitPageWord_box
import Theorems.hex_02.hex_a9.Thm_GlobalTheory_T_twistedDualOrbitPageWord_thickOr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW
namespace GlobalTheory.HTW
theorem _root_.solution {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG)
    (hR : Roomy L C) (i : ZMod (orderOf φ)) :
    (((pageWord L j ε τ φ).Mi i + (pageWord L j ε τ φ).hi i : ℕ) : ℝ) ≤ 2 * hPage L := by
  have h1 := WordData.Mi_add_hi_le_two_mul _ (GlobalTheory.T.twistedDualOrbitPageWord_box L C j ε τ φ hR) (GlobalTheory.T.twistedDualOrbitPageWord_thickOr L C j ε τ φ hR) i
  have h2 := GlobalTheory.T.sum_roundedSizes_le_height L C hR
  have h3 : (((pageWord L j ε τ φ).Mi i + (pageWord L j ε τ φ).hi i : ℕ) : ℝ)
      ≤ ((2 * (bHat L + etaHat L + sHat L) : ℕ) : ℝ) := Nat.cast_le.mpr h1
  refine h3.trans ?_
  push_cast
  linarith
end GlobalTheory.HTW
