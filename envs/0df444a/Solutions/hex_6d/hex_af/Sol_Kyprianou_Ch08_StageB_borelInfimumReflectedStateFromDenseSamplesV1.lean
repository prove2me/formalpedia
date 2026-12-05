-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.borelInfimumReflectedStateFromDenseSamplesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:17:29.888662+00:00
-- url     : https://prove2.me/submissions/65a712a4-4550-4658-aa5a-941aaf0831ca

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution (d : ℕ → ℝ≥0) (hd : DenseRange d) (x : ℝ) (hx : 0 ≤ x) :
    ∃ R : ℝ≥0 × (ℕ → ℝ) → ℝ, Measurable R ∧
      ∀ (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) →
        ∀ t, R (t, fun k => f (d k)) = reflectAtInf (fun s (_ : Unit) => f s) x t () := by
  obtain ⟨E, hEm, hE⟩ := borelRightContinuousEvaluationFromDenseSamplesV1 d hd
  let G (k : ℕ) (p : ℝ≥0 × (ℕ → ℝ)) : ℝ≥0∞ :=
    if d k < p.1 then ENNReal.ofReal (-p.2 k) else 0
  have hG (k : ℕ) : Measurable (G k) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd).neg.ennreal_ofReal measurable_const
  let C (p : ℝ≥0 × (ℕ → ℝ)) : ℝ≥0∞ :=
    max (ENNReal.ofReal (-E p)) (⨆ k, G k p)
  have hC : Measurable C := hEm.neg.ennreal_ofReal.max (Measurable.iSup hG)
  refine ⟨fun p => E p + max x (C p).toReal,
    hEm.add (measurable_const.max hC.ennreal_toReal), ?_⟩
  intro f hf hB t
  let p : ℝ≥0 × (ℕ → ℝ) := (t, fun k => f (d k))
  let A : Set ℝ := {y | ∃ s : ℝ≥0, s ≤ t ∧ y = f s}
  have hNE : A.Nonempty := ⟨f t, t, le_rfl, rfl⟩
  have heval : E p = f t := hE f hf t
  have hCupper : C p ≤ ENNReal.ofReal (-sInf A) := by
    apply max_le
    · rw [heval]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (csInf_le (hB t) ⟨t, le_rfl, rfl⟩))
    · refine iSup_le fun k => ?_
      by_cases hk : d k < t
      · rw [show G k p = ENNReal.ofReal (-f (d k)) by simp only [G, p, if_pos hk]]
        exact ENNReal.ofReal_le_ofReal (neg_le_neg (csInf_le (hB t) ⟨d k, hk.le, rfl⟩))
      · simp only [G, p, if_neg hk, zero_le]
  have hfin : C p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCupper
  have hEnd : -f t ≤ (C p).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).1
    rw [← heval]
    exact le_max_left _ _
  have hGrid (k : ℕ) (hk : d k < t) : -f (d k) ≤ (C p).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).1
    calc
      ENNReal.ofReal (-f (d k)) = G k p := by simp only [G, p, if_pos hk]
      _ ≤ ⨆ j, G j p := le_iSup (fun j => G j p) k
      _ ≤ C p := le_max_right _ _
  have hLeft : -(C p).toReal ≤ sInf A := by
    apply le_csInf hNE
    rintro y ⟨s, hst, rfl⟩
    rcases eq_or_lt_of_le hst with h | hst
    · subst s
      linarith only [hEnd]
    · by_contra! hbad
      have hval : (C p).toReal < -f s := by linarith only [hbad]
      have hh : {v | (C p).toReal < -f v} ∈ 𝓝[>] s :=
        (((hf s).mono Ioi_subset_Ici_self).neg).tendsto (Ioi_mem_nhds hval)
      obtain ⟨r, hr, hr'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hst).1 hh
      obtain ⟨k, hk⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hr.1)
      exact (not_lt_of_ge (hGrid k (hk.2.trans_le hr.2))) (hr' hk)
  have hLower : ENNReal.ofReal (-sInf A) ≤ C p :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).2 (by linarith only [hLeft])
  have hCeq : C p = ENNReal.ofReal (-sInf A) := le_antisymm hCupper hLower
  change E p + max x (C p).toReal = f t - min (sInf A) (-x)
  rw [heval, hCeq, ENNReal.toReal_ofReal']
  rw [max_comm (-sInf A) 0, ← max_assoc, max_eq_left hx, sub_eq_add_neg, ← max_neg_neg]
  simp [max_comm]
