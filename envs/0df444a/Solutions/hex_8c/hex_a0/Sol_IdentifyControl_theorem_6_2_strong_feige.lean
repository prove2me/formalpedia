-- Prove2me | solution 1 for IdentifyControl.theorem_6_2_strong_feige
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:40:57.25622+00:00
-- url     : https://prove2.me/submissions/ed0348a5-016d-49a9-8e73-7af9724d9a6c

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_00.hex_c5.Def_SetCoverThreshold_SetCover_Complexity
import Definitions.hex_84.hex_66.Def_SetCoverThreshold_SetCover_Formula
import Definitions.hex_54.hex_c5.Def_SetCoverThreshold_SetCover_ProofSystem
import Definitions.hex_d7.hex_d4.Def_SetCoverThreshold_SetCover_PartitionSystem
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance
import Theorems.hex_4a.hex_56.Thm_SetCoverThreshold_SetCover_set_cover_threshold
import Theorems.hex_6a.hex_34.Thm_IdentifyControl_SCY_ident_approx_to_setCoverY

set_option autoImplicit false

open IdentifyControl SetCoverThreshold.SetCover

theorem theorem_6_2_strong_feige_main (h211 : Thm211) (hRaz : RazRepetition)
    (hNaor : NaorPartitionSystems) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    (hA : ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
        IsIdentifying I.toSet S ∧
        (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
          (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'], CookPvsNP.NP Sym' ⊆ LogLogTime Sym' := by
  obtain ⟨A, hAp, hspec⟩ := hA
  have happ := SCY.ident_approx_to_setCoverY c hc hc1 n₀ A hAp hspec
  have heq : (fun n : ℕ => (1 + c) / 2 * Real.log n) = (fun n : ℕ => (1 - (1 - c) / 2) * Real.log n) := by
    funext n; ring
  rw [heq] at happ
  exact set_cover_threshold h211 hRaz hNaor ((1 - c) / 2) (by linarith) happ

theorem solution (h211 : Thm211) (hRaz : RazRepetition)
    (hNaor : NaorPartitionSystems) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    (hA : ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
        IsIdentifying I.toSet S ∧
        (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
          (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'], CookPvsNP.NP Sym' ⊆ LogLogTime Sym' :=
  theorem_6_2_strong_feige_main h211 hRaz hNaor c hc hc1 n₀ hA
