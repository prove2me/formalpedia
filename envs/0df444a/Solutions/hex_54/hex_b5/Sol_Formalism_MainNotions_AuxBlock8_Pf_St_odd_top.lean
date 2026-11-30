-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.odd_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:51:07.115843+00:00
-- url     : https://prove2.me/submissions/8182343e-d52a-445e-8cdb-0a3be3e72fab

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_e2.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_fill_ge_one
import Theorems.hex_94.hex_60.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_kaJ_nonneg
import Theorems.hex_e2.hex_44.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_a_bounds
import Theorems.hex_98.hex_a8.Thm_Formalism_MainNotions_AuxBlock8_Pf_kaJ_le
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_d1.hex_d9.Thm_Formalism_MainNotions_AuxBlock8_Pf_tsum_pos_add_min
import Theorems.hex_e7.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_tsum_truncated_shift_le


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
    {j : ℕ} (hj : j ∈ SizeData₂.lifts D) {s : HH D} (hs : s ∈ D.host.TT) :
    askP X a b p j s - 3 * cG L * Real.logb p (2 * L.sc.a) ≤ gam p * al L a s -
      ∑' e : ℕ, (if Odd e then min (al L a s / (p : ℝ) ^ e) (capU X b p j s e) else 0) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨h1, h2, _⟩ := a_bounds P hW hs
  obtain ⟨_, _, _, hc, hSc⟩ := base P
  have ha := sc_one_lt_a L.sc
  have hk0 := kaJ_nonneg D j hj
  have hk1 := kaJ_le P j hj
  have hcap0 : ∀ e, 0 ≤ capU X b p j s e := by
    intro e
    have := fill_ge_one X P hW j (partner D p s e)
    unfold capU fillG
    linarith
  have hcap1 : ∀ e, capU X b p j s e ≤ fill X b j (partner D p s e) + cG L := by
    intro e
    unfold capU fillG
    linarith
  have e1 := tsum_pos_add_min (p : ℝ) (al L a s) hp2 (by unfold al; linarith) (fun e => capU X b p j s e) hcap0
    (fun e => Odd e) (fun e => Iff.rfl)
  have e2 := tsum_truncated_shift_le (p : ℝ) (a s) (cG L) (2 * L.sc.a) hp2 hc h1 h2 (by linarith)
    (fun e => fill X b j (partner D p s e)) (fun e => capU X b p j s e)
    (fun e => fill_ge_one X P hW j _) hcap0 hcap1 (fun e => Odd e) (fun e h => h)
  unfold askP gam
  unfold al at e1 ⊢
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.St
