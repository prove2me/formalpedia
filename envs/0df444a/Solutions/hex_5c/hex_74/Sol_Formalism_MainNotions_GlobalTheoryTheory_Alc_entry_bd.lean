-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Alc.entry_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:23.077136+00:00
-- url     : https://prove2.me/submissions/684ce095-ac13-4054-8739-dbefad4e10a6

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Theorems.hex_d7.hex_10.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_entryR
import Theorems.hex_7b.hex_f6.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_wJ_mono
import Theorems.hex_a3.hex_ac.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_nums
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Alc
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory.Alc
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : J.NumsL D L Cn cL) (hW : J.WtsL D L Cn)
    (u : D.what₂.Word) (τ : D.what₂.Tau) (i : ℕ) (hi : i ≤ D.R.m) (a : Fin (D.R.N i)) :
    -(2 * L.sc.b + L.sc.b') ≤ ((((D.fm u).lam i τ).w a : ℤ) : ℝ) ∧
      ((((D.fm u).lam i τ).w a : ℤ) : ℝ) ≤ 2 * (L.sc.x * L.sc.b) + L.sc.b' * L.sc.b' / 64 := by
  classical
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := nums hcL u hN
  have hx1 := L.sc.one_lt_alt
  have hb0 : 0 < L.sc.b' := by linarith
  have hxb : 0 ≤ L.sc.x * L.sc.b := mul_nonneg (by linarith) (by linarith)
  have hsq : 0 ≤ L.sc.b' * L.sc.b' / 64 := by positivity
  have hxb1 : L.sc.b ≤ L.sc.x * L.sc.b := le_mul_of_one_le_left (by linarith) hx1.le

  have hCS : Cn * L.Sc ≤ L.sc.b' * L.sc.b' / 64 := by
    by_cases hC : Cn ≤ 0
    · have : Cn * L.Sc ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by linarith)
      linarith
    · have hC' : 0 < Cn := not_le.1 hC
      have : (32 * Cn) * (2 * L.Sc) ≤ L.sc.b' * L.sc.b' := mul_le_mul s7 s4 (by linarith) hb0.le
      linarith
  obtain ⟨_, w2, w3, w4, w5, w6, w7, _⟩ := hW u τ
  have hk := D.R.m_add_three_le_k
  have w7' : -((flipTwoThree.lamCol D u τ (D.R.k - 1) : ℚ) : ℝ) ≤ ((flipTwoThree.wJ D u τ 0 : ℚ) : ℝ) := by exact_mod_cast w7

  have hlast : ((flipTwoThree.lamCol D u τ (D.R.k - 1) : ℚ) : ℝ) ≤ L.sc.b' * L.sc.b' / 64 := by
    by_cases hT : flipTwoThree.IsTop D τ
    · have := (w2 hT).2.2.1
      linarith
    · have := (w3 hT (D.R.k - 1) (by omega)).2
      linarith
  rw [entryR D u i hi τ a]
  unfold flipTwoThree.lamLiftN
  by_cases hak : a.1 < D.R.k
  · rw [if_pos hak]
    by_cases hT : flipTwoThree.IsTop D τ
    · obtain ⟨t1, t2, t3, t4, t5⟩ := w2 hT
      by_cases h0 : a.1 = 0
      · rw [h0]; constructor <;> linarith
      · by_cases hl : a.1 < D.R.k - 1
        · obtain ⟨e1, e2⟩ := t5 a.1 (Nat.pos_of_ne_zero h0) hl
          constructor <;> linarith
        · have : a.1 = D.R.k - 1 := by omega
          rw [this]
          constructor <;> linarith
    · obtain ⟨e1, e2⟩ := w3 hT a.1 hak
      constructor <;> linarith
  · rw [if_neg hak]
    have hb := D.R.blk_lt hi a hak
    have e2 : ((flipTwoThree.wJ D u τ 0 : ℚ) : ℝ) ≤ ((flipTwoThree.wJ D u τ ((a.1 - D.R.k) / (D.R.t + 1)) : ℚ) : ℝ) := by
      exact_mod_cast wJ_mono w4 _ hb
    have e1 : ((flipTwoThree.wJ D u τ ((a.1 - D.R.k) / (D.R.t + 1)) : ℚ) : ℝ) ≤ 2 * L.sc.b + L.sc.b' := by
      by_cases hK : flipTwoThree.IsThick D τ
      · have := (w6 hK _ hb).2
        linarith
      · have := w5 hK _ hb
        linarith
    push_cast
    constructor <;> linarith
end Formalism.MainNotions.GlobalTheoryTheory.Alc
