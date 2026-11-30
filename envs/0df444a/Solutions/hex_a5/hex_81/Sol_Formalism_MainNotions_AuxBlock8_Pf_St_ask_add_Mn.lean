-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.ask_add_Mn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:43.178466+00:00
-- url     : https://prove2.me/submissions/aacfe9bc-57ab-41ee-900c-7fda37d7e82d

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_e2.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_fill_ge_one
import Theorems.hex_e2.hex_44.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_a_bounds
import Theorems.hex_d1.hex_d9.Thm_Formalism_MainNotions_AuxBlock8_Pf_tsum_pos_add_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) (P : ParameterChoice' D L) {a b : HH D → ℤ} (hW : InWin L a b) {p : ℕ} (hp : p.Prime)
    (j : ℕ) {s : HH D} (hs : s ∈ D.host.TT) : askP X a b p j s + Mn X a b p j s = gam p * (a s : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨h1, _, _⟩ := a_bounds P hW hs
  obtain ⟨_, _, _, hc, _⟩ := base P
  unfold askP Mn gam
  exact tsum_pos_add_min (p : ℝ) (a s) hp2 (by linarith) (fun e => fill X b j (partner D p s e))
    (fun e => by have := fill_ge_one X P hW j (partner D p s e); linarith) (fun e => Odd e) (fun e => Iff.rfl)
end Formalism.MainNotions.AuxBlock8.Pf.St
