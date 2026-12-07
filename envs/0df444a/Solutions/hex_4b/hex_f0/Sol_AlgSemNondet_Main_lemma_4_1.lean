-- Prove2me | solution 1 for AlgSemNondet.Main.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:19:59.385622+00:00
-- url     : https://prove2.me/submissions/8baf19b1-55b0-4100-84f7-31191cd64e3f

import Mathlib
import Definitions.hex_17.hex_e0.Def_AlgSemNondet_Main_TuringMachine
import Definitions.hex_0d.hex_bd.Def_AlgSemNondet_Main_relabel

open AlgSemNondet.Main

theorem solution {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {B : Γ} (M : TuringMachine Q Γ B) (π : Equiv.Perm Γ) (hπB : π B = B)
    (hπInput : π '' M.inputAlphabet = M.inputAlphabet) (w : List Γ) (n : ℕ) :
    (M.relabel π).run (w.map π) n = (M.run w n).map (Config.relabel π) := by
  have hHead : TuringMachine.initHead B (w.map π) = TuringMachine.initHead B w := by
    unfold TuringMachine.initHead
    have : (w.map π).findIdx? (fun c => decide (c ≠ B)) = w.findIdx? (fun c => decide (c ≠ B)) := by
      rw [List.findIdx?_map]
      congr 1
      funext c
      simp only [Function.comp_apply]
      congr 1
      apply propext
      constructor
      · intro h hc; exact h (by rw [hc, hπB])
      · intro h hc; exact h (π.injective (hc.trans hπB.symm))
    rw [this]
  have hStep : ∀ C : Config Q Γ,
      (M.relabel π).step (C.relabel π) = (M.step C).map (Config.relabel π) := by
    intro C
    unfold TuringMachine.step
    simp only [TuringMachine.relabel, Config.relabel]
    by_cases h : C.state = M.qaccept ∨ C.state = M.qreject
    · simp only [h, if_true, Option.map_none]
    · simp only [h, if_false, Equiv.symm_apply_apply, Option.map_map]
      cases M.δ C.state (C.tape C.head) with
      | none => rfl
      | some t =>
        simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Config.relabel]
        congr 1
        funext i
        by_cases hi : i = C.head
        · subst hi; simp
        · simp [Function.update_of_ne hi]
  induction n with
  | zero =>
    simp only [TuringMachine.run, Option.map_some, Option.some.injEq]
    simp only [TuringMachine.initConfig, Config.relabel, TuringMachine.relabel, hHead,
      List.length_map]
    congr 1
    funext i
    split_ifs with h
    · simp
    · exact hπB.symm
  | succ n ih =>
    simp only [TuringMachine.run, ih]
    cases M.run w n with
    | none => rfl
    | some C => simpa using hStep C
