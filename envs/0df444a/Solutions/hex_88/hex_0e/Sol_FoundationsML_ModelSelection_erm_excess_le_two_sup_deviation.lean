-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_excess_le_two_sup_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:56:19.946055+00:00
-- url     : https://prove2.me/submissions/737b1a48-fed6-4f70-b6d9-76fbd9f705f6

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory Classical

namespace FoundationsML.ModelSelection.ERMDAux

lemma gen_mem {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) : 0 ≤ GeneralizationError D c h ∧ GeneralizationError D c h ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold GeneralizationError
  calc (D {x | h x ≠ c x}).toReal ≤ (1 : ENNReal).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    _ = 1 := ENNReal.toReal_one

lemma emp_mem {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by
  refine ⟨by unfold EmpiricalError; positivity, ?_⟩
  unfold EmpiricalError
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

end FoundationsML.ModelSelection.ERMDAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.ERMDAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (H : Set (X → Y)) (hH : H.Nonempty) (m : ℕ) (S : Fin m → X)
    (hS : X → Y) (hS_mem : hS ∈ H)
    (hS_min : ∀ h ∈ H, EmpiricalError S c hS ≤ EmpiricalError S c h) :
    GeneralizationError D c hS - sInf (GeneralizationError D c '' H) ≤
      2 * ⨆ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| := by
  set f : (X → Y) → ℝ := fun h => |GeneralizationError D c h - EmpiricalError S c h|
  have hf1 : ∀ h, f h ≤ 1 := fun h => by
    obtain ⟨a, b⟩ := gen_mem D c h; obtain ⟨a', b'⟩ := emp_mem S c h
    simp only [f]; rw [abs_le]; constructor <;> linarith
  have hbdd : BddAbove (Set.range fun h => ⨆ (_ : h ∈ H), f h) :=
    ⟨1, by rintro _ ⟨h, rfl⟩; exact Real.iSup_le (fun _ => hf1 h) zero_le_one⟩
  have hle : ∀ h ∈ H, f h ≤ ⨆ h ∈ H, f h := fun h hh => by
    have := le_ciSup hbdd h
    rwa [ciSup_pos hh] at this
  have hbddR : BddBelow (GeneralizationError D c '' H) :=
    ⟨0, by rintro _ ⟨h, _, rfl⟩; exact (gen_mem D c h).1⟩
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨_, ⟨hε', hmem, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (hH.image _) (lt_add_of_pos_right (sInf (GeneralizationError D c '' H)) hε)
  have h1 : GeneralizationError D c hS - EmpiricalError S c hS ≤ f hS := le_abs_self _
  have h2 : EmpiricalError S c hε' - GeneralizationError D c hε' ≤ f hε' := by
    simp only [f]; rw [abs_sub_comm]; exact le_abs_self _
  have h3 := hle hS hS_mem
  have h4 := hle hε' hmem
  have h5 := hS_min hε' hmem
  linarith
