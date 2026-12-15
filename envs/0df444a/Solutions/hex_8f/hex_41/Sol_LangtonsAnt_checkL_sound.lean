-- Prove2me | solution 1 for LangtonsAnt.checkL_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:11.581319+00:00
-- url     : https://prove2.me/submissions/ae1e8e79-bffa-46b6-8f30-3e3d49173a3b

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_02.hex_e0.Thm_LangtonsAnt_Clear_safeStep
import Theorems.hex_68.hex_c6.Thm_LangtonsAnt_clearChkS_sound
import Theorems.hex_8a.hex_2e.Thm_LangtonsAnt_crossBwdChkS_sound
import Theorems.hex_5d.hex_57.Thm_LangtonsAnt_crossFwdChkS_sound
import Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
import Theorems.hex_cf.hex_6a.Thm_LangtonsAnt_finishL_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_79.hex_e3.Thm_LangtonsAnt_insertionL_highway
import Theorems.hex_c0.hex_73.Thm_LangtonsAnt_memberL_eq
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_2c.hex_4d.Thm_LangtonsAnt_pick_eq
import Theorems.hex_6b.hex_ea.Thm_LangtonsAnt_safeChk_soundQ
import Theorems.hex_c5.hex_cd.Thm_LangtonsAnt_seamChkS_down
import Theorems.hex_34.hex_3e.Thm_LangtonsAnt_seamChkS_up
import Theorems.hex_e5.hex_4c.Thm_LangtonsAnt_sideChk_soundQ
import Theorems.hex_df.hex_3b.Thm_LangtonsAnt_stackedChk_sound
import Theorems.hex_08.hex_67.Thm_LangtonsAnt_transpChk_sound

/-
A checker for guards of stacks of stretches (`StretchMany.lean`).

`Checker.lean` tests the guards of one stretch and of two stretches. Here the number of stretches
is arbitrary, and two of them may have opposite directions. The function `checkL` reads the
stretches (the drift and the white interval of each, the outermost first), the black cells of the
base state and a guard (the drift of the final highway, the number of the block of the
certificate, and the rules with the numbers of their blocks), and tests every hypothesis of every
rule of `GuardedL`. Soundness (`checkL_sound`): if the function returns `true`, every member of
the family reaches the highway, whatever the numbers of periods of the stretches are.

The tests of the single rules are those of `Checker.lean`, in the form of `Lanes.lean`: for a block of
any length, and for a stretch by several periods at a time (an `SDrift`). What is new are the tests
of the mutual position of the stretches: `transpChk` (transparency), `stackedChk`, `safeChk` and
`sideChk`. Two stretches may be perpendicular, with any numbers of periods; equal, as drifts and in
the number of periods; or opposite, if both are stretches by one period.
-/

namespace LangtonsAnt

/-! ### Stretches, as the checker sees them -/

/-! ### The mutual position of two stretches -/

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)

include hb

end

theorem safeChk_sound {d : SDrift} {b : Block} {τ : State} (hb : b.Ok τ) {s : Int}
    (h : safeChk d b.ps b.c'.pos s = true) : Safe d.lvl s P τ := safeChk_soundQ hb.toQ h

theorem sideChk_sound {c : Spec} {d : SDrift} {b : Block} {τ : State} (hb : b.Ok τ)
    (h : sideChk c d b.ps b.c'.pos = true) : Side c.d.lvl c.s d.lvl.u P τ := sideChk_soundQ hb.toQ h

/-! ### The rules -/

section Rules

variable {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {σ : State} {As₀ : List Layer} {K : Nat}
  {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

include hb

theorem seamOk_sound (h : seamOk b bs a inner t = true)
    (hg : GuardedL P σ As₀ τ (layers ν (bs ++ a :: inner)) K) :
    GuardedL P σ As₀ τ (layers ν (bs ++ a.withSeam t :: inner)) K := by
  unfold seamOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hst := stackedChk_sound ν h3
  rw [layers_split] at hg hst ⊢
  by_cases hs : a.s ≤ t
  · rw [if_pos hs] at h2
    obtain ⟨hper, hant⟩ := seamChkS_up hb.toQ hs h1
    exact GuardedL.seamUp (A := a.layer ν) t hg hs hper hant
      (all_layers ν (fun _ hc => transpChk_sound ν hc) h2) hst
  · rw [if_neg hs] at h2
    obtain ⟨hper, hant⟩ := seamChkS_down hb.toQ hs h1
    exact GuardedL.seamDown (A := a.layer ν) t hg (by show t ≤ a.s; omega) hper hant
      (all_layers ν (fun _ hc => transpChk_sound ν hc) h2) hst

theorem fwdOk_sound (h : fwdOk b bs a inner t = true)
    (hg : GuardedL P σ As₀ τ (layers ν (bs ++ a :: inner)) K) :
    GuardedL P σ As₀ τ (layers ν (bs ++ a.withSeam t :: inner)) (K + P * ν a.id) := by
  unfold fwdOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hst := stackedChk_sound ν h5
  rw [layers_split] at hg hst ⊢
  exact GuardedL.forward (A := a.layer ν) t hg (crossFwdChkS_sound hb.toQ h1)
    (all_layers ν (fun _ hc => safeChk_sound hb hc) h2)
    (all_layers ν (fun _ hc => transpChk_sound ν hc) h3)
    (all_layers ν (fun _ hc => sideChk_sound hb hc) h4) hst

theorem bwdOk_sound (h : bwdOk b bs a inner t = true)
    (hg : GuardedL P σ As₀ τ (layers ν (bs ++ a :: inner)) K) :
    GuardedL P σ As₀ τ (layers ν (bs ++ a.withSeam t :: inner)) (K + P * ν a.id) := by
  unfold bwdOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hst := stackedChk_sound ν h5
  rw [layers_split] at hg hst ⊢
  exact GuardedL.backward (A := a.layer ν) t hg (crossBwdChkS_sound hb.toQ h1)
    (all_layers ν (fun _ hc => safeChk_sound hb hc) h2)
    (all_layers ν (fun _ hc => transpChk_sound ν hc) h3)
    (all_layers ν (fun _ hc => sideChk_sound hb hc) h4) hst

end Rules

theorem applyEv_sound {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
    {e : Ev} {cs cs' : List Spec} (h : applyEv b cs e = some cs')
    (hg : ∃ K, GuardedL P σ As₀ τ (layers ν cs) K) : ∃ K, GuardedL P σ As₀ τ (layers ν cs') K := by
  obtain ⟨K, hg⟩ := hg
  cases e with
  | seam k t =>
    cases hp : pick k cs with
    | none => simp [applyEv, hp] at h
    | some x =>
      obtain ⟨bs, a, inner⟩ := x
      rw [pick_eq k cs hp] at hg
      by_cases hc : seamOk b bs a inner t = true
      · have e' : bs ++ a.withSeam t :: inner = cs' := by simpa [applyEv, hp, hc] using h
        rw [← e']
        exact ⟨K, seamOk_sound hb ν hc hg⟩
      · simp [applyEv, hp, hc] at h
  | fwd k t =>
    cases hp : pick k cs with
    | none => simp [applyEv, hp] at h
    | some x =>
      obtain ⟨bs, a, inner⟩ := x
      rw [pick_eq k cs hp] at hg
      by_cases hc : fwdOk b bs a inner t = true
      · have e' : bs ++ a.withSeam t :: inner = cs' := by simpa [applyEv, hp, hc] using h
        rw [← e']
        exact ⟨_, fwdOk_sound hb ν hc hg⟩
      · simp [applyEv, hp, hc] at h
  | bwd k t =>
    cases hp : pick k cs with
    | none => simp [applyEv, hp] at h
    | some x =>
      obtain ⟨bs, a, inner⟩ := x
      rw [pick_eq k cs hp] at hg
      by_cases hc : bwdOk b bs a inner t = true
      · have e' : bs ++ a.withSeam t :: inner = cs' := by simpa [applyEv, hp, hc] using h
        rw [← e']
        exact ⟨_, bwdOk_sound hb ν hc hg⟩
      · simp [applyEv, hp, hc] at h

theorem applyEvsL_sound {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {σ : State} {As₀ : List Layer} :
    ∀ (evs : List Ev) (cs cs' : List Spec), applyEvsL b evs cs = some cs' →
      (∃ K, GuardedL P σ As₀ τ (layers ν cs) K) → ∃ K, GuardedL P σ As₀ τ (layers ν cs') K
  | [], cs, cs', h, hg => by
    have e : cs = cs' := by simpa [applyEvsL] using h
    rw [← e]
    exact hg
  | e :: rest, cs, cs', h, hg => by
    cases he : applyEv b cs e with
    | none => simp [applyEvsL, he] at h
    | some cs₁ =>
      have h' : applyEvsL b rest cs₁ = some cs' := by simpa [applyEvsL, he] using h
      exact applyEvsL_sound hb ν rest cs₁ cs' h' (applyEv_sound hb ν he hg)

/-! ### The loop -/

/-- The 104 steps of a block are steps of the guard, if the ant keeps clear of every seam. -/
theorem GuardedL.block {Q : Nat} {σ : State} {As₀ : List Layer} {τ : State} {As : List Layer} {K : Nat}
    (hg : GuardedL Q σ As₀ τ As K) (hc : All (fun A => Clear A.L A.s Q τ) As) :
    GuardedL Q σ As₀ (run Q τ) As K := by
  have key : ∀ k, k ≤ Q → GuardedL Q σ As₀ (run k τ) As K := by
    intro k
    induction k with
    | zero => intro _; exact hg
    | succ k ih =>
      intro hk
      rw [run_succ']
      exact GuardedL.step (ih (by omega)) (hc.imp (fun _ h => h.safeStep k (by omega)))
  exact key Q (Nat.le_refl Q)

theorem loopL_sound (w : Drift) (final : Nat) (ν : Nat → Nat) {σ : State} {As₀ : List Layer} :
    ∀ (fuel B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × Ev)),
      loopL w final fuel B c cs evs = true → (∃ K, GuardedL P σ As₀ c.abs (layers ν cs) K) →
      GoalL w ν σ As₀
  | 0, _, _, _, _, h, _ => by simp [loopL] at h
  | fuel + 1, B, c, cs, evs, h, hg => by
    have hb := mkBlock_ok c
    unfold loopL at h
    by_cases hB : B = final
    · rw [if_pos hB] at h
      cases hm : applyEvsL (mkBlock c) (eventsOf B evs).1 cs with
      | none => simp [hm] at h
      | some cs' =>
        simp only [hm] at h
        obtain ⟨K, hg'⟩ := applyEvsL_sound hb ν _ cs cs' hm hg
        obtain ⟨r, hcert, hside⟩ := finishL_sound hb ν h
        exact ⟨c.abs, cs', K, r, hg', hcert, hside⟩
    · rw [if_neg hB] at h
      by_cases hE : (eventsOf B evs).1.isEmpty = true
      · rw [if_pos hE] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨K, hg⟩ := hg
        have hc : All (fun A => Clear A.L A.s P c.abs) (layers ν cs) :=
          all_layers ν (fun _ ha => clearChkS_sound hb.toQ ha) h.1
        have hg' : GuardedL P σ As₀ (crun P c).1.abs (layers ν cs) K := by
          rw [crun_fst]
          exact hg.block hc
        exact loopL_sound w final ν fuel (B + 1) _ cs _ h.2 ⟨K, hg'⟩
      · rw [if_neg hE] at h
        cases hm : applyEvsL (mkBlock c) (eventsOf B evs).1 cs with
        | none => simp [hm] at h
        | some cs' =>
          simp only [hm, Bool.and_eq_true] at h
          obtain ⟨K, hg'⟩ := applyEvsL_sound hb ν _ cs cs' hm hg
          have hc : All (fun A => Clear A.L A.s P c.abs) (layers ν cs') :=
            all_layers ν (fun _ ha => clearChkS_sound hb.toQ ha) h.1
          have hg'' : GuardedL P σ As₀ (mkBlock c).c'.abs (layers ν cs') K := by
            rw [hb.stop]
            exact hg'.block hc
          exact loopL_sound w final ν fuel (B + 1) _ cs' _ h.2 ⟨K, hg''⟩

/-! ### Families -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × Ev)} (h : checkL ds cells w final evs = true) (ν : Nat → Nat) :
    ReachesHighway w (memberL ν (specs0 0 ds) cells) := by
  unfold checkL at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hst := stackedChk_sound ν h2
  rw [← memberL_eq ν _ cells hst h1]
  obtain ⟨τ, cs, K, r, hg, hcert, hside⟩ :=
    loopL_sound w final ν (σ := (initC cells).abs) (As₀ := layers ν (specs0 0 ds)) (final + 1) 0 (initC cells)
      (specs0 0 ds) evs h3 ⟨0, GuardedL.start hst⟩
  rw [initC_abs] at hg
  exact insertionL_highway P_pos hg P_pos hcert hside
