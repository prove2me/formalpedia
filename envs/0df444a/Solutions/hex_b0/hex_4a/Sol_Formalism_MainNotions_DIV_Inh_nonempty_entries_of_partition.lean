-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_entries_of_partition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:06:45.579888+00:00
-- url     : https://prove2.me/submissions/03438b05-a043-4f8e-9e4c-521b9139f805

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Theorems.hex_b0.hex_f0.Thm_Formalism_MainNotions_DIV_Inh_rowLen_ydOf
import Theorems.hex_49.hex_2d.Thm_Formalism_MainNotions_DIV_Inh_colLen_ydOf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (h : NuIsPart D) : Nonempty (Ent D) := by
  classical
  have key : ∀ (u : D.what₂.Word) (i : ℕ) (z : OrbitPlaces.Pl D), ∃ ν : YoungDiagram,
      (i < D.R.m → ∀ r, ((ν.rowLen r : ℕ) : ℝ) = if r < D.R.N i then DV.nuRow D u (i + 1) (tauPl D z) r else 0) ∧
      ν.colLen 0 ≤ D.R.N i := by
    intro u i z
    by_cases hi : i < D.R.m
    · obtain ⟨f, hf, hr⟩ := h u i hi (tauPl D z)
      have h0 : ∀ r, D.R.N i ≤ r → f r = 0 := by
        intro r hN
        have := hr r
        rw [if_neg (not_lt.2 hN)] at this
        exact_mod_cast this
      exact ⟨ydOf f hf (D.R.N i), fun _ r => by rw [rowLen_ydOf f hf _ h0]; exact hr r, colLen_ydOf f hf _⟩
    · refine ⟨⊥, fun h' => absurd h' hi, ?_⟩
      by_contra hc
      have := (YoungDiagram.mem_iff_lt_colLen (μ := (⊥ : YoungDiagram)) (i := D.R.N i) (j := 0)).2 (not_le.1 hc)
      exact absurd this (YoungDiagram.notMem_bot _)
  choose ν h1 h2 using key
  exact ⟨{ nu := ν
           nu_row := fun u i hi z r => h1 u i z hi r
           nu_rows := h2
           Th := fun _ _ _ _ _ _ => 0
           ep := fun _ => 0
           be := fun _ _ => 0
           sg := fun _ _ => 0 }⟩
end Formalism.MainNotions.DIV.Inh
