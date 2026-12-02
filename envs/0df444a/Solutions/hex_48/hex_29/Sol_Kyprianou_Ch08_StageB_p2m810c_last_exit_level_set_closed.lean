-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810c_last_exit_level_set_closed
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T21:56:03.199195+00:00
-- url     : https://prove2.me/submissions/2316d18c-5d6f-4f37-9867-bfcb76367d05

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
# The sublevel sets of the last-exit time are closed in the path space

Reusable capability behind the round-11 target p2m810_last_exit_functional_borel_measurable.

Step 1 is the level-set characterisation: for c : NNReal,
lastNegativeVisit g ≤ c iff for all u > c, 0 ≤ g u.
Step 2 turns it into closedness: the sublevel set is the arbitrary intersection of the
closed sets {g | 0 ≤ g u} over u > c, because u ↦ (g ↦ g u) is continuous.
-/

/-! ## Step 1 — the level-set characterisation -/

private theorem lastNegativeVisit_le_iff (g : ℝ≥0 → ℝ) (c : ℝ≥0) :
    lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0) ↔
      ∀ u : ℝ≥0, c < u → 0 ≤ g u := by
  classical
  set S : Set (WithTop ℝ≥0) :=
    {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ g u < 0} with hSdef
  set A : Set ℝ≥0 := {u : ℝ≥0 | 0 < u ∧ g u < 0} with hAdef
  have hS : sSup S = lastNegativeVisit (fun s (_ : Unit) => g s) () := by rfl
  have hpre : ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) = A := by
    ext u
    constructor
    · intro hu
      rw [mem_preimage] at hu
      obtain ⟨t, ht, hv2, hv3⟩ := hu
      have htu : t = u := WithTop.coe_injective hv2
      subst htu
      exact ⟨ht, hv3⟩
    · rintro ⟨ht, hv3⟩
      refine mem_preimage.mpr ?_
      rw [hSdef, Set.mem_ofPred_eq]
      exact ⟨u, ht, rfl, hv3⟩
  have hnotop : ⊤ ∉ S := by
    rintro ⟨u, hu0, hut, hneg⟩
    exact (WithTop.top_ne_coe (a := u)) hut.symm
  constructor
  · intro h u hu
    by_contra hcon
    have hneg : g u < 0 := lt_of_not_ge hcon
    have hu0 : (0 : ℝ≥0) < u := lt_of_le_of_lt bot_le hu
    have hmem : (u : WithTop ℝ≥0) ∈ S := by
      rw [hSdef, Set.mem_ofPred_eq]
      exact ⟨u, hu0, rfl, hneg⟩
    have hle : (u : WithTop ℝ≥0) ≤ sSup S :=
      le_csSup (⟨⊤, fun b _ => le_top⟩) hmem
    have hle' : (u : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) := hle.trans h
    have huc : u ≤ c := WithTop.coe_le_coe.1 hle'
    exact absurd huc (not_le_of_gt hu)
  · intro h
    have hs : sSup S ≤ (c : WithTop ℝ≥0) := by
      have hup : ∀ b ∈ A, b ≤ c := by
        intro b hb
        rw [hAdef, Set.mem_ofPred_eq] at hb
        obtain ⟨hb0, hneg⟩ := hb
        have hnlt : ¬ (c < b) := fun hcb => absurd (h b hcb) (not_le_of_gt hneg)
        exact le_of_not_gt hnlt
      have hbdd : BddAbove ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) := by
        rw [hpre]
        exact ⟨c, hup⟩
      have hEq : sSup S = ↑(sSup ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S) : ℝ≥0) :=
        WithTop.sSup_eq hnotop hbdd
      rw [hEq, hpre]
      by_cases hne : ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) = ∅
      · have hAempty : A = ∅ := hpre.symm.trans hne
        rw [hAempty]
        have hz : sSup (∅ : Set ℝ≥0) = 0 := by simp
        rw [hz]
        exact WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ c)
      · have hneA : A.Nonempty := by
          rw [← hpre]
          exact Set.nonempty_iff_ne_empty.mpr hne
        have hcs : sSup A ≤ c :=
          csSup_le hneA (fun x hx => hup x (hpre.symm ▸ hx))
        exact WithTop.coe_le_coe.2 hcs
    rw [← hS]
    exact hs

/-! ## Step 2 — the sublevel sets are closed -/

private theorem isClosed_lastNegativeVisit_le (c : ℝ≥0) :
    IsClosed {g : ℝ≥0 → ℝ |
      lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)} := by
  have key : {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)}
      = ⋂ u : {u : ℝ≥0 | c < u}, {g : ℝ≥0 → ℝ | 0 ≤ g u.1} := by
    ext g
    constructor
    · intro h
      refine Set.mem_iInter.mpr ?_
      intro u
      exact Set.mem_ofPred_eq.mp ((lastNegativeVisit_le_iff g c).mp h u.1 u.2)
    · intro h
      refine Set.mem_ofPred_eq.mpr ?_
      refine (lastNegativeVisit_le_iff g c).mpr ?_
      intro u hu
      exact Set.mem_ofPred_eq.mp (Set.mem_iInter.mp h ⟨u, hu⟩)
  rw [key]
  refine isClosed_iInter fun u => ?_
  have h2 : {g : ℝ≥0 → ℝ | 0 ≤ g u.1}
      = (fun g : ℝ≥0 → ℝ => g u.1) ⁻¹' Set.Ici (0 : ℝ) := by
    ext g
    simp [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
  rw [h2]
  exact isClosed_Ici.preimage (continuous_apply u.1)

theorem solution (c : ℝ≥0) :
    IsClosed {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)} := by
  exact isClosed_lastNegativeVisit_le c
