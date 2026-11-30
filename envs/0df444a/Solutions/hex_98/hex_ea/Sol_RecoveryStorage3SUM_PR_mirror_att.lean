-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.mirror_att
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:19.609565+00:00
-- url     : https://prove2.me/submissions/80c42cbc-5c99-4179-bb17-1b18ae821a1c

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR3M

open MatroidSensOracle RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps swapL vecS primeS attemptS partS retry seqOpt labelOf)

/-- `s₁` runs like `s₂` followed by `f`. -/
def RunMap {α β : Type} (f : β → α) (s₁ : Sampler α) (s₂ : Sampler β) : Prop :=
  ∀ ω c, s₁.run ω c = (f (s₂.run ω c).1, (s₂.run ω c).2)

lemma run_map {α β : Type} (f : α → β) (s : Sampler α) (ω : Coins) (c : ℕ) :
    (s.map f).run ω c = (f (s.run ω c).1, (s.run ω c).2) := by
  unfold Sampler.map; rw [Sampler.run_bind]; rfl

lemma RunMap.map_map {α β γ : Type} (f : β → α) (h₁ : γ → α) (h₂ : γ → β) (s : Sampler γ)
    (h : ∀ x, h₁ x = f (h₂ x)) : RunMap f (s.map h₁) (s.map h₂) := by
  intro ω c; rw [run_map, run_map, h]

lemma RunMap.bind {α β γ δ : Type} {f : β → α} {g : δ → γ} {s₁ : Sampler α} {s₂ : Sampler β}
    {k₁ : α → Sampler γ} {k₂ : β → Sampler δ} (h : RunMap f s₁ s₂)
    (hk : ∀ b, RunMap g (k₁ (f b)) (k₂ b)) : RunMap g (s₁.bind k₁) (s₂.bind k₂) := by
  intro ω c; rw [Sampler.run_bind, Sampler.run_bind, h ω c]; exact hk _ ω _

lemma RunMap.id' {α : Type} (s : Sampler α) : RunMap id s s := fun _ _ => rfl

lemma rm_retry {α β : Type} {f : β → α} {s₁ : Sampler α} {s₂ : Sampler β}
    (h : RunMap f s₁ s₂) (ok : α → Prop) :
    ∀ m, RunMap (Option.map f) (retry s₁ ok m) (retry s₂ (fun x => ok (f x)) m)
  | 0 => fun _ _ => rfl
  | m + 1 => by
    unfold RecoveryStorage3SUM.Variant.retry
    refine RunMap.bind h fun b => ?_
    by_cases hb : ok (f b)
    · simp only [if_pos hb]; intro ω c; rfl
    · simp only [if_neg hb]; exact rm_retry h ok m

lemma rm_seqOpt {α β : Type} {f : β → α} {s₁ : Sampler (Option α)} {s₂ : Sampler (Option β)}
    (h : RunMap (Option.map f) s₁ s₂) (J : ℕ) :
    RunMap (Option.map fun g j => f (g j)) (seqOpt J s₁) (seqOpt J s₂) := by
  induction J with
  | zero =>
    intro ω c; simp only [RecoveryStorage3SUM.Variant.seqOpt, Sampler.run]
    refine Prod.ext ?_ rfl; simp only [Option.map_some]; congr 1; funext j; exact j.elim0
  | succ J ih =>
    unfold RecoveryStorage3SUM.Variant.seqOpt
    refine RunMap.bind h fun o => ?_
    rcases o with _ | x
    · intro ω c; rfl
    · intro ω c
      simp only [Option.map_some, run_map]
      rw [ih ω c]
      refine Prod.ext ?_ rfl
      rcases ((seqOpt J s₂).run ω c).1 with _ | g
      · rfl
      · simp only [Option.map_some]; congr 1; funext j; refine Fin.cases rfl (fun i => rfl) j

lemma rm_vecS {α β : Type} {f : β → α} {s₁ : Sampler α} {s₂ : Sampler β}
    (h : RunMap f s₁ s₂) (K : ℕ) : RunMap (fun g k => f (g k)) (vecS K s₁) (vecS K s₂) := by
  induction K with
  | zero =>
    intro ω c; simp only [RecoveryStorage3SUM.Variant.vecS, Sampler.run]
    refine Prod.ext ?_ rfl; funext k; exact k.elim0
  | succ K ih =>
    unfold RecoveryStorage3SUM.Variant.vecS
    refine RunMap.bind h fun b => ?_
    intro ω c
    simp only [run_map]
    rw [ih ω c]
    refine Prod.ext ?_ rfl
    funext k; refine Fin.cases rfl (fun i => rfl) k

lemma swapL_map_same (g : ℤ → ℤ) (l : List ℤ) (t : ℕ) :
    swapL (l.map g) t t = (swapL l t t).map g := by
  unfold swapL
  rcases lt_or_ge t l.length with ht | ht
  · have e : (l.map g).getD t 0 = (l.map g)[t]'(by simpa using ht) := by
      simp [List.getD_eq_getElem?_getD, ht]
    have e2 : l.getD t 0 = l[t] := by simp [List.getD_eq_getElem?_getD, ht]
    rw [e, e2]; simp only [List.set_getElem_self]
  · rw [List.set_eq_of_length_le (by simpa using ht), List.set_eq_of_length_le (by simpa using ht),
      List.set_eq_of_length_le ht, List.set_eq_of_length_le ht]

lemma swapL_map (g : ℤ → ℤ) (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    swapL (l.map g) i j = (swapL l i j).map g := by
  unfold swapL
  simp [List.getD_eq_getElem?_getD, hi, hj, List.map_set]

lemma fySteps_map (g : ℤ → ℤ) : ∀ (k : ℕ) (l : List ℤ) (t : ℕ),
    RunMap (List.map g) (fySteps k (l.map g) t) (fySteps k l t)
  | 0, _, _ => fun _ _ => rfl
  | k + 1, l, t => by
    intro ω c
    simp only [fySteps, Sampler.run, List.length_map]
    set v := draw (ω c) (l.length - t)
    have hs : swapL (l.map g) t (t + v) = (swapL l t (t + v)).map g := by
      rcases Nat.eq_zero_or_pos (l.length - t) with h0 | hpos
      · have hv : v = 0 := by simp [v, h0, draw]
        rw [hv, Nat.add_zero, swapL_map_same]
      · have := RS3_RR.draw_lt (ω c) hpos
        exact swapL_map g l t (t + v) (by omega) (by omega)
    rw [hs]; exact fySteps_map g k _ _ ω _

theorem idxL_eq (m : ℕ) : idxL m = (List.range m).map (fun i : ℕ => (i : ℤ)) := by
  unfold idxL; simp; induction (List.range m) <;> simp_all

lemma valsOf_idxL (as : List ℤ) : (idxL as.length).map (fun i => as.getD i.toNat 0) = as := by
  apply List.ext_getElem
  · simp [idxL]
  · intro i h1 h2
    have hi : i < (idxL as.length).length := by simpa [idxL] using h2
    rw [List.getElem_map]
    have : (idxL as.length)[i] = (i : ℤ) := by simp [idxL_eq]
    rw [this]; simp [List.getD_eq_getElem?_getD, h2]

lemma partS_runMap (as : List ℤ) (L : ℕ) (hL : 0 < L) :
    RunMap (fun x a => labelOf L hL (valsOf as x.1) x.2 a.1) (partS as L hL) (partL as.length L) := by
  have e : partS as L hL = (fySteps as.length ((idxL as.length).map
      (fun i => as.getD i.toNat 0)) 0).bind fun σ =>
      (fySteps L ((List.range L).map fun i => (i : ℤ)) 0).map fun ρ =>
        fun (a : as.toFinset) => labelOf L hL σ ρ a.1 := by
    rw [valsOf_idxL]; rfl
  rw [e]
  refine RunMap.bind (fySteps_map _ _ _ _) fun ι => ?_
  exact RunMap.map_map _ _ _ _ (fun ρ => rfl)

lemma attempt_runMap (as : List ℤ) (Rp K L : ℕ) (hL : 0 < L) :
    RunMap (convA as hL) (attemptS as Rp K L hL) (attemptL as.length Rp K L) := by
  refine RunMap.bind (RunMap.id' _) fun p => ?_
  intro ω c
  simp only [run_map, id]
  rw [rm_vecS (partS_runMap as L hL) K ω c]
  rfl

end RS3_PR3M

open MatroidSensOracle RS3_PR3M in
theorem solution (as : List ℤ) (Rp K L : ℕ) (hL : 0 < L)
    (ok : ℕ × (Fin K → as.toFinset → Fin L) → Prop) (J NA : ℕ) (ω : Coins) (c : ℕ) :
    (RecoveryStorage3SUM.Variant.seqOpt J (RecoveryStorage3SUM.Variant.retry
        (RecoveryStorage3SUM.Variant.attemptS as Rp K L hL) ok NA)).run ω c =
      (((RecoveryStorage3SUM.Variant.seqOpt J (RecoveryStorage3SUM.Variant.retry
          (RecoveryStorage3SUM.PR.attemptL as.length Rp K L)
          (fun x => ok (RecoveryStorage3SUM.PR.convA as hL x)) NA)).run ω c).1.map
          (fun f j => RecoveryStorage3SUM.PR.convA as hL (f j)),
        ((RecoveryStorage3SUM.Variant.seqOpt J (RecoveryStorage3SUM.Variant.retry
          (RecoveryStorage3SUM.PR.attemptL as.length Rp K L)
          (fun x => ok (RecoveryStorage3SUM.PR.convA as hL x)) NA)).run ω c).2) :=
  rm_seqOpt (rm_retry (attempt_runMap as Rp K L hL) ok NA) J ω c
