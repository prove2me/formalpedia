-- Prove2me | solution 1 for MindUploadingTheory.mut22_recovery_time_is_visible
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:08:11.293615+00:00
-- url     : https://prove2.me/submissions/d99ae1ac-c6ff-4a6e-8bb3-65881840cc68

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MindUploadingTheory

theorem solution (p q : MUT_STPParameter) (hp : MUT_STPValid p) (hq : MUT_STPValid q)
    (hw : 0 < p.weight) (hU : 0 < p.release)
    (hweight : p.weight = q.weight) (hrelease : p.release = q.release)
    (hinitial : p.initial = q.initial) (htau : p.recovery ≠ q.recovery)
    (d : ℝ) (hd : 0 < d) :
    MUT_STPAmplitude p p.initial = MUT_STPAmplitude q q.initial ∧
    MUT_STPAmplitude p (MUT_STPNext p p.initial d) ≠
      MUT_STPAmplitude q (MUT_STPNext q q.initial d) := by
  obtain ⟨_, _, hUle, hτp, _, hr1⟩ := hp
  have hτq : 0 < q.recovery := hq.2.2.2.1
  have hb : 0 < 1 - (1 - p.release) * p.initial := by
    have hm := mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hUle)
    linarith
  constructor
  · simp [MUT_STPAmplitude, hweight, hrelease, hinitial]
  · intro he
    unfold MUT_STPAmplitude MUT_STPNext at he
    rw [← hweight, ← hrelease, ← hinitial] at he
    have hm := mul_left_cancel₀ (mul_pos hw hU).ne' he
    have heq : (1 - (1 - p.release) * p.initial) * Real.exp (-d / p.recovery) =
        (1 - (1 - p.release) * p.initial) * Real.exp (-d / q.recovery) := by
      linarith only [hm]
    have harg := Real.exp_injective (mul_left_cancel₀ hb.ne' heq)
    have hcross := (div_eq_div_iff hτp.ne' hτq.ne').mp harg
    exact htau (mul_left_cancel₀ (neg_ne_zero.mpr hd.ne') hcross).symm
