-- Prove2me | solution 1 for GlobalTheory.SteepSpan.filt_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:35.017412+00:00
-- url     : https://prove2.me/submissions/aea95bd6-dc19-4301-a761-7f430f1a7aee

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustive
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_BlockReps_mem_gen
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_BlockReps_stable_gen
import Theorems.hex_c3.hex_41.Thm_GlobalTheory_SteepSpan_act_word
import Theorems.hex_ee.hex_13.Thm_GlobalTheory_SteepSpan_filt_mono
import Theorems.hex_98.hex_a8.Thm_GlobalTheory_SteepSpan_le_wordSpan
import Theorems.hex_99.hex_40.Thm_GlobalTheory_SteepSpan_word_mem_filt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepSpan
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution : ∀ (R S : ℕ) (M : GKMod R S) (Λ : Ix R S → ℚ) (v : M.V), IsHW M.act Λ v →
    genSub M.act {v} = ⊤ → ∀ w, ∃ k, w ∈ filt M.act (GlobalTheory.BlockReps.gen M.act v) k := by
  intro R S M Λ v _ hgen w
  have hle : genSub M.act {v} ≤ wordSpan M.act (GlobalTheory.BlockReps.gen M.act v) := by
    refine sInf_le ⟨Set.singleton_subset_iff.2 (le_wordSpan _ _ (GlobalTheory.BlockReps.mem_gen v)), fun Z => ?_⟩
    have : wordSpan M.act (GlobalTheory.BlockReps.gen M.act v) ≤
        (wordSpan M.act (GlobalTheory.BlockReps.gen M.act v)).comap (M.act Z) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, g, n, hn, rfl⟩
      exact act_word M.act M.lie _ (GlobalTheory.BlockReps.stable_gen v) hn k g Z
    exact fun y hy => this hy
  have hw : w ∈ wordSpan M.act (GlobalTheory.BlockReps.gen M.act v) := hle (hgen ▸ Submodule.mem_top)
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, g, n, hn, rfl⟩ := hy
    exact ⟨k, word_mem_filt _ _ g hn⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact ⟨max k l, add_mem (filt_mono _ _ (le_max_left _ _) hk) (filt_mono _ _ (le_max_right _ _) hl)⟩
  | smul c x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, Submodule.smul_mem _ _ hk⟩
