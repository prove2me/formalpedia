-- Prove2me | solution 1 for Formalism.MainNotions.J.entry_top_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:03:27.396517+00:00
-- url     : https://prove2.me/submissions/9d5bcd83-84a6-4a92-b678-8af2e1fb9b82

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Theorems.hex_36.hex_c0.Thm_Formalism_MainNotions_J_lam_entryR
import Theorems.hex_6d.hex_f6.Thm_Formalism_MainNotions_J_wJ_mono
import Theorems.hex_44.hex_13.Thm_Formalism_MainNotions_J_top_not_thick
import Theorems.hex_ea.hex_80.Thm_Formalism_MainNotions_J_nums_basic
import Theorems.hex_7b.hex_f6.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_wJ_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : NumsL D L Cn cL) (hW : WtsL D L Cn)
    (u : D.what₂.Word) (τ : D.what₂.Tau) (hτ : τ ∈ topsOf D.host D.eTau) (i : ℕ) (hi' : i ≤ D.R.m) (a : Fin (D.R.N i))
    (ha0 : a.1 ≠ 0) : |((((D.fm u).lam i τ).w a : ℤ) : ℝ)| ≤ 2 * L.sc.b' := by
  have htop : flipTwoThree.IsTop D τ := by
    unfold topsOf at hτ
    exact (Finset.mem_filter.mp hτ).2
  obtain ⟨hScb, -, hb'pos, -, -⟩ := nums_basic hcL u hN
  obtain ⟨-, hTop, -, hmono, hthin, -, hk1, -⟩ := hW u τ
  obtain ⟨-, -, hb1, hb2, hmid⟩ := hTop htop
  have hthick : ¬ flipTwoThree.IsThick D τ := top_not_thick D τ htop
  rw [lam_entryR D u i hi' τ a]
  unfold flipTwoThree.lamLiftN
  split_ifs with hak
  · by_cases hlast : a.1 = D.R.k - 1
    · rw [hlast]
      rw [abs_le]
      constructor <;> linarith
    · have h0 : 0 < a.1 := Nat.pos_of_ne_zero ha0
      have hlt : a.1 < D.R.k - 1 := by omega
      obtain ⟨hl, hu⟩ := hmid a.1 h0 hlt
      rw [abs_le]
      constructor <;> linarith
  · set j := (a.1 - D.R.k) / (D.R.t + 1) with hj
    have hjm : j < D.R.m := D.R.blk_lt hi' a hak
    have hup : (flipTwoThree.wJ D u τ j : ℝ) ≤ 2 * L.sc.b' := hthin hthick j hjm
    have hmon : flipTwoThree.wJ D u τ 0 ≤ flipTwoThree.wJ D u τ j := wJ_mono hmono j hjm
    have hlowR : ((-(flipTwoThree.lamCol D u τ (D.R.k - 1)) : ℚ) : ℝ) ≤ (flipTwoThree.wJ D u τ j : ℝ) := by
      exact_mod_cast hk1.trans hmon
    push_cast at hlowR ⊢
    rw [abs_le]
    constructor <;> linarith
end Formalism.MainNotions.J
