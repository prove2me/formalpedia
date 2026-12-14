-- Prove2me | solution 1 for StochDepartSec.observation_6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:27.878143+00:00
-- url     : https://prove2.me/submissions/9b29f756-b6e8-4ca9-8229-c793e95fdf54

import Mathlib
import Definitions.hex_43.hex_62.Def_StochDepartSec_Outcome
import Definitions.hex_85.hex_88.Def_StochDepartSec_dep
import Definitions.hex_37.hex_84.Def_StochDepartSec_BestSoFar
import Definitions.hex_4c.hex_a6.Def_StochDepartSec_Policy
import Definitions.hex_7c.hex_a6.Def_StochDepartSec_Policy_Admissible
import Definitions.hex_00.hex_18.Def_StochDepartSec_Policy_successProb

open MeasureTheory StochDepartSec

private noncomputable def keepBest {n : ℕ} (pol : Policy n) : Policy n := by
  classical
  exact ⟨fun ω t => (pol.decide ω t).bind fun i =>
    if BestSoFar ω t i then some i else none⟩

private lemma keepBest_accepts {n : ℕ} (pol : Policy n) (ω : Outcome n) (i : Fin n) :
    (keepBest pol).Accepts ω i ↔ pol.Accepts ω i ∧ BestSoFar ω (dep ω i) i := by
  classical
  unfold Policy.Accepts keepBest
  cases h : pol.decide ω (dep ω i) with
  | none => simp [h]
  | some j =>
    by_cases he : j = i
    · subst j
      by_cases hb : BestSoFar ω (dep ω i) i <;> simp [h, hb]
    · by_cases hb : BestSoFar ω (dep ω i) j <;> simp [h, hb, he]

private lemma best_visible {n : ℕ} {t : ℝ} {ω ω' : Outcome n} (h : HistEq t ω ω')
    (i : Fin n) : BestSoFar ω t i ↔ BestSoFar ω' t i := by
  obtain ⟨_, ha, _, hr⟩ := h
  constructor
  · rintro ⟨hi, hb⟩
    refine ⟨(ha i).mp hi, fun j hj hji => ?_⟩
    have hj' := (ha j).mpr hj
    exact (hr i j hi hj').mp (hb j hj' hji)
  · rintro ⟨hi, hb⟩
    have hi' := (ha i).mpr hi
    exact ⟨hi', fun j hj hji => (hr i j hi' hj).mpr (hb j ((ha j).mp hj) hji)⟩

private lemma best_measurable {n : ℕ} (i : Fin n) :
    MeasurableSet {ω : Outcome n | BestSoFar ω (dep ω i) i} := by
  have ha (j : Fin n) : Measurable (fun ω : Outcome n => arrival ω j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hw : Measurable (fun ω : Outcome n => waiting ω i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hd : Measurable (fun ω : Outcome n => dep ω i) :=
    ((ha i).add hw).min measurable_const
  have hr : Measurable (rank (n := n)) := measurable_snd.snd.fst
  have hc (j : Fin n) : Measurable (fun ω : Outcome n => j ≠ i → rank ω i < rank ω j) :=
    (show Measurable (fun σ : Equiv.Perm (Fin n) => j ≠ i → σ i < σ j) from
      Measurable.of_discrete).comp hr
  exact (((ha i).le' hd).and (Measurable.forall fun j => ((ha j).le' hd).imp (hc j))).setOf

private lemma keepBest_admissible {n : ℕ} (pol : Policy n) (hpol : pol.Admissible) :
    (keepBest pol).Admissible := by
  classical
  constructor
  · intro t ω ω' h
    simp only [keepBest, hpol.1 t ω ω' h, best_visible h]
  · intro i
    simp only [keepBest_accepts, Set.ofPred_and]
    exact (hpol.2 i).inter (best_measurable i)

private lemma arrived_by_dep {n : ℕ} (A L : Measure ℝ) [IsProbabilityMeasure A]
    [IsProbabilityMeasure L] (hA : A (Set.Icc 0 1) = 1) (hL : L (Set.Ici 0) = 1) :
    ∀ᵐ ω ∂outcomeLaw n A L, ∀ i, arrival ω i ≤ dep ω i := by
  have ha : ∀ᵐ a ∂A, a ∈ Set.Icc 0 1 := (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr hA
  have hl : ∀ᵐ l ∂L, l ∈ Set.Ici 0 := (mem_ae_iff_prob_eq_one measurableSet_Ici).mpr hL
  rw [ae_all_iff]
  intro i
  have pa : Measure.QuasiMeasurePreserving (fun ω : Outcome n => arrival ω i)
      (outcomeLaw n A L) A := by
    unfold outcomeLaw
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => A) i).comp
      Measure.quasiMeasurePreserving_fst
  have pl : Measure.QuasiMeasurePreserving (fun ω : Outcome n => waiting ω i)
      (outcomeLaw n A L) L := by
    unfold outcomeLaw
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => L) i).comp
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
  filter_upwards [pa.ae ha, pl.ae hl] with ω hωa hωl
  exact le_min (le_add_of_nonneg_right hωl) hωa.2

theorem solution {n : ℕ} (A L : Measure ℝ) [IsProbabilityMeasure A]
    [IsProbabilityMeasure L] (hA : A (Set.Icc 0 1) = 1) (hL : L (Set.Ici 0) = 1)
    (pol : Policy n) (hpol : pol.Admissible) :
    ∃ pol' : Policy n, pol'.Admissible ∧
      (∀ (ω : Outcome n) (i : Fin n), pol'.Accepts ω i → BestSoFar ω (dep ω i) i) ∧
      pol.successProb A L ≤ pol'.successProb A L := by
  refine ⟨keepBest pol, keepBest_admissible pol hpol,
    fun ω i hi => ((keepBest_accepts pol ω i).mp hi).2, ?_⟩
  unfold Policy.successProb
  have : IsFiniteMeasure (outcomeLaw n A L) := by unfold outcomeLaw; infer_instance
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [arrived_by_dep (n := n) A L hA hL] with ω harr
  rintro ⟨i, hi, hacc, hfirst⟩
  refine ⟨i, hi, (keepBest_accepts pol ω i).mpr ⟨hacc, harr i, ?_⟩,
    fun j hj => hfirst j ((keepBest_accepts pol ω j).mp hj).1⟩
  intro j _ hji
  refine lt_of_le_of_ne ?_ (fun he => hji ((rank ω).injective he.symm))
  exact Fin.le_def.mpr (hi ▸ Nat.zero_le _)
