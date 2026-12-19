-- Prove2me | solution 1 for LinearSAT.linear_of_account
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:07:21.196293+00:00
-- url     : https://prove2.me/submissions/d9f868b1-9490-4f30-9733-5219a05c7bfa

import Definitions.hex_5a.hex_f2.Def_LinearSAT_Credits

open AtlasA LinearSAT

private theorem run_of_account (M : Machine) (L : Lang) (a : LinearAccount M L)
    (x : Bits) :
    ∀ (fuel : Nat) (s : AtlasA.RAM.State (M.width x)),
      a.inv x s → a.credit x s ≤ fuel →
      ∃ b out, AtlasA.RAM.run M.prog fuel (fun _ => 0) s = some (b, out) ∧ (b = true ↔ L x)
  | 0, s, hinv, hcred => by
    have hpos := (a.progress x s hinv).1
    omega
  | fuel + 1, s, hinv, hcred => by
    have ⟨hpos, hstep_prop⟩ := a.progress x s hinv
    dsimp only [AtlasA.RAM.run]
    cases hst : AtlasA.RAM.step M.prog s with
    | halt b =>
      simp only [hst] at hstep_prop
      exact ⟨b, s.outRev.reverse.map BitVec.toNat, rfl, hstep_prop⟩
    | go u =>
      simp only [hst] at hstep_prop
      have hcred' : a.credit x u ≤ fuel := by omega
      exact run_of_account M L a x fuel u hstep_prop.1 hcred'
    | draw _ =>
      simp only [hst] at hstep_prop

theorem solution (M : Machine) (L : Lang) (a : LinearAccount M L) :
    L ∈ DTIME (fun n => n) := by
  refine ⟨M, a.C, a.positive, ?_⟩
  intro x
  have ⟨hinv, hcred⟩ := a.initial x
  exact run_of_account M L a x (a.C * (x.length + 1)) (M.start x) hinv hcred
