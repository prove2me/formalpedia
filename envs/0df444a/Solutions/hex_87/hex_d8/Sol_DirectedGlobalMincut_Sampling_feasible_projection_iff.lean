-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.feasible_projection_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:52.605137+00:00
-- url     : https://prove2.me/submissions/668fa9af-1e7e-4767-9b3e-8d92fb1201ee

import Mathlib
import Theorems.hex_16.hex_a9.Thm_DirectedGlobalMincut_Sampling_claim_4_1_converse
import Theorems.hex_79.hex_6a.Thm_DirectedGlobalMincut_Sampling_demand_flow_projection
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace FFI

variable {n m : ℕ}

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) (h : Fin m → ℝ) :
    (∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = h) ↔
    ((∀ e, 0 ≤ h e) ∧ (∀ e, h e ≤ q e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h0, _, htot, hcap⟩ := demand_flow_projection G r T q g hg.1
    refine ⟨h0, hcap hq hg, ?_, claim_4_1 G r T hT q g hg.1⟩
    rw [htot, Nat.cast_sub (Fin.pos r), Nat.cast_one]
  · rintro ⟨h0, hdom, htot, hcut⟩
    obtain ⟨g, hg, hproj⟩ := claim_4_1_converse G r T hT q h h0 htot hcut
    refine ⟨g, ⟨hg, ?_⟩, hproj⟩
    intro a ha
    have ha' : warmAdj G r T a.1 a.2 := by simpa [warmNetwork] using ha
    rcases a with ⟨v | e | f, v' | e' | f'⟩
    · simp [warmAdj] at ha'
    · simp only [warmAdj] at ha'
      obtain ⟨_, hhd⟩ := ha'
      have hne : G.head e' ≠ r := hhd ▸ v.2
      have hgv : g (Sum.inl v, Sum.inr (Sum.inl e')) = h e' := by
        rw [← hproj]
        unfold warmProjection
        rw [dif_pos hne]
        congr 3
        exact Subtype.ext hhd.symm
      simp only [warmNetwork]
      rw [hgv]
      exact ENNReal.ofReal_le_ofReal (hdom e')
    all_goals (simp only [warmNetwork]; exact le_top)

end FFI

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) (h : Fin m → ℝ) :
    (∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = h) ↔
    ((∀ e, 0 ≤ h e) ∧ (∀ e, h e ≤ q e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :=
  FFI.main G r T hT q hq h
