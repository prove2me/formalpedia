-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.mealy_polyTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.863389+00:00
-- url     : https://prove2.me/submissions/555b8f4f-dcfe-441d-b666-b16e86b37418

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Theorems.hex_25.hex_66.Thm_CookPvsNP_stack_polytime

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_MEALY

open CookPvsNP

variable {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq A] [DecidableEq B]
  [DecidableEq Q]

/-- Bound on the output length per symbol. -/
def bnd (δ : Q → A → Q × List B) : ℕ := Finset.univ.sup fun p : Q × A => (δ p.1 p.2).2.length

theorem le_bnd (δ : Q → A → Q × List B) (q : Q) (a : A) : (δ q a).2.length ≤ bnd δ :=
  Finset.le_sup (f := fun p : Q × A => (δ p.1 p.2).2.length) (Finset.mem_univ (q, a))

abbrev St (A Q : Type) (N : ℕ) := Q ⊕ (Q × A × Fin (N + 1)) ⊕ Bool

def keepAll {X : Type} : Fin 3 → StackAct X := fun _ => .keep

def nxt (δ : Q → A → Q × List B) : St A Q (bnd δ) → (Fin 3 → Option (A ⊕ B)) →
    St A Q (bnd δ) × (Fin 3 → StackAct (A ⊕ B))
  | .inl q, h =>
    match h 0 with
    | none => (.inr (.inr false), keepAll)
    | some (.inl a) => (.inr (.inl (q, a, 0)), fun k => if k = 0 then .pop else .keep)
    | some (.inr _) => (.inl q, fun k => if k = 0 then .pop else .keep)
  | .inr (.inl (q, a, i)), _ =>
    if hi : i.val < (δ q a).2.length then
      (.inr (.inl (q, a, ⟨i.val + 1, by have := le_bnd δ q a; omega⟩)),
        fun k => if k = 1 then .push (.inr ((δ q a).2.get ⟨i.val, hi⟩)) else .keep)
    else (.inl (δ q a).1, keepAll)
  | .inr (.inr false), h =>
    match h 1 with
    | none => (.inr (.inr true), keepAll)
    | some x => (.inr (.inr false), fun k => if k = 1 then .pop else if k = 2 then .push x else .keep)
  | .inr (.inr true), _ => (.inr (.inr true), keepAll)

def mach (δ : Q → A → Q × List B) (q₀ : Q) : StackMachine (Fin 3) (A ⊕ B) (St A Q (bnd δ)) where
  initial := .inl q₀
  done := fun s => decide (s = .inr (.inr true))
  next := nxt δ

def st3 {X : Type} (a b c : List X) : Fin 3 → List X := fun k => if k = 0 then a else if k = 1 then b else c

/-- Variables for configurations. -/
abbrev cfg (δ : Q → A → Q × List B) (s : St A Q (bnd δ)) (a b c : List (A ⊕ B)) :
    StackCfg (Fin 3) (A ⊕ B) (St A Q (bnd δ)) := ⟨s, st3 a b c⟩

theorem step_scan_nil (δ : Q → A → Q × List B) (q₀ q : Q) (T O : List (A ⊕ B)) :
    (mach δ q₀).step (cfg δ (.inl q) [] T O) = cfg δ (.inr (.inr false)) [] T O := by
  rw [StackMachine.step, if_neg (by simp [mach])]
  simp only [mach, cfg, StackCfg.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [st3, nxt]
  · funext k; fin_cases k <;> simp [st3, nxt, StackAct.apply, keepAll]

theorem step_scan_inl (δ : Q → A → Q × List B) (q₀ q : Q) (a : A) (w T O : List (A ⊕ B)) :
    (mach δ q₀).step (cfg δ (.inl q) (.inl a :: w) T O) = cfg δ (.inr (.inl (q, a, 0))) w T O := by
  rw [StackMachine.step, if_neg (by simp [mach])]
  simp only [mach, cfg, StackCfg.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [st3, nxt]
  · funext k; fin_cases k <;> simp [st3, nxt, StackAct.apply, keepAll]

theorem step_scan_inr (δ : Q → A → Q × List B) (q₀ q : Q) (b : B) (w T O : List (A ⊕ B)) :
    (mach δ q₀).step (cfg δ (.inl q) (.inr b :: w) T O) = cfg δ (.inl q) w T O := by
  rw [StackMachine.step, if_neg (by simp [mach])]
  simp only [mach, cfg, StackCfg.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [st3, nxt]
  · funext k; fin_cases k <;> simp [st3, nxt, StackAct.apply, keepAll]

theorem step_emit_lt (δ : Q → A → Q × List B) (q₀ q : Q) (a : A) (i : ℕ) (hi : i < (δ q a).2.length)
    (hN : i < bnd δ + 1) (I T O : List (A ⊕ B)) :
    (mach δ q₀).step (cfg δ (.inr (.inl (q, a, ⟨i, hN⟩))) I T O) =
      cfg δ (.inr (.inl (q, a, ⟨i + 1, by have := le_bnd δ q a; omega⟩))) I
        (.inr ((δ q a).2.get ⟨i, hi⟩) :: T) O := by
  rw [StackMachine.step, if_neg (by simp [mach])]
  simp only [mach, cfg, StackCfg.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [st3, nxt, hi]
  · funext k; fin_cases k <;> simp [st3, nxt, StackAct.apply, keepAll, hi]

theorem step_emit_ge (δ : Q → A → Q × List B) (q₀ q : Q) (a : A) (i : ℕ) (hi : ¬ i < (δ q a).2.length)
    (hN : i < bnd δ + 1) (I T O : List (A ⊕ B)) :
    (mach δ q₀).step (cfg δ (.inr (.inl (q, a, ⟨i, hN⟩))) I T O) =
      cfg δ (.inl (δ q a).1) I T O := by
  rw [StackMachine.step, if_neg (by simp [mach])]
  simp only [mach, cfg, StackCfg.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [st3, nxt, hi]
  · funext k; fin_cases k <;> simp [st3, nxt, StackAct.apply, keepAll, hi]

theorem step_xfer_nil (δ : Q → A → Q × List B) (q₀ : Q) (O : List (A ⊕ B)) :
    (mach δ q₀).step (cfg δ (.inr (.inr false)) [] [] O) = cfg δ (.inr (.inr true)) [] [] O := by
  rw [StackMachine.step, if_neg (by simp [mach])]
  simp only [mach, cfg, StackCfg.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [st3, nxt]
  · funext k; fin_cases k <;> simp [st3, nxt, StackAct.apply, keepAll]

theorem step_xfer_cons (δ : Q → A → Q × List B) (q₀ : Q) (x : A ⊕ B) (T O : List (A ⊕ B)) :
    (mach δ q₀).step (cfg δ (.inr (.inr false)) [] (x :: T) O) =
      cfg δ (.inr (.inr false)) [] T (x :: O) := by
  rw [StackMachine.step, if_neg (by simp [mach])]
  simp only [mach, cfg, StackCfg.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [st3, nxt]
  · funext k; fin_cases k <;> simp [st3, nxt, StackAct.apply, keepAll]

theorem emit_run (δ : Q → A → Q × List B) (q₀ q : Q) (a : A) (I O : List (A ⊕ B)) :
    ∀ r i (T : List (A ⊕ B)) (hN : i < bnd δ + 1), i + r = (δ q a).2.length →
      ((mach δ q₀).step^[r + 1]) (cfg δ (.inr (.inl (q, a, ⟨i, hN⟩))) I T O) =
        cfg δ (.inl (δ q a).1) I ((((δ q a).2.drop i).reverse.map Sum.inr) ++ T) O := by
  intro r
  induction r with
  | zero =>
    intro i T hN hr
    simp only [Nat.add_zero] at hr
    subst hr
    rw [Function.iterate_one, step_emit_ge δ q₀ q a _ (lt_irrefl _)]
    simp
  | succ r ih =>
    intro i T hN hr
    have hi : i < (δ q a).2.length := by omega
    rw [Function.iterate_succ_apply, step_emit_lt δ q₀ q a i hi hN, ih (i + 1) _ _ (by omega)]
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.get_eq_getElem]

theorem xfer_run (δ : Q → A → Q × List B) (q₀ : Q) :
    ∀ (T O : List (A ⊕ B)), ((mach δ q₀).step^[T.length + 1]) (cfg δ (.inr (.inr false)) [] T O) =
      cfg δ (.inr (.inr true)) [] [] (T.reverse ++ O) := by
  intro T
  induction T with
  | nil => intro O; rw [List.length_nil, Function.iterate_one, step_xfer_nil]; simp
  | cons x T ih =>
    intro O
    rw [List.length_cons, Function.iterate_succ_apply, step_xfer_cons, ih]
    simp

theorem mealy_length (δ : Q → A → Q × List B) : ∀ (w : List A) (q : Q),
    (mealy δ q w).length ≤ bnd δ * w.length := by
  intro w
  induction w with
  | nil => intro q; simp [mealy]
  | cons a w ih =>
    intro q
    simp only [mealy, List.length_append, List.length_cons]
    have := le_bnd δ q a
    have := ih (δ q a).1
    rw [Nat.mul_succ]; omega

theorem scan_run (δ : Q → A → Q × List B) (q₀ : Q) : ∀ (w : List (A ⊕ B)) (q : Q) (T : List (A ⊕ B)),
    ∃ m ≤ (bnd δ + 2) * w.length + 1, ((mach δ q₀).step^[m]) (cfg δ (.inl q) w T []) =
      cfg δ (.inr (.inr false)) []
        (((mealy δ q (w.filterMap Sum.getLeft?)).reverse.map Sum.inr) ++ T) [] := by
  intro w
  induction w with
  | nil =>
    intro q T
    refine ⟨1, by omega, ?_⟩
    rw [Function.iterate_one, step_scan_nil]; simp [mealy]
  | cons x w ih =>
    intro q T
    rcases x with a | b
    · obtain ⟨m, hm, hrun⟩ := ih (δ q a).1 ((((δ q a).2).reverse.map Sum.inr) ++ T)
      refine ⟨m + ((δ q a).2.length + 1) + 1, ?_, ?_⟩
      · have := le_bnd δ q a
        simp only [List.length_cons]; rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
          step_scan_inl]
        have he := emit_run δ q₀ q a w [] ((δ q a).2.length) 0 T (by omega) (by omega)
        simp only [List.drop_zero] at he
        rw [show ((0 : Fin (bnd δ + 1))) = ⟨0, by omega⟩ from rfl, he, hrun]
        simp [mealy, List.filterMap_cons]
    · obtain ⟨m, hm, hrun⟩ := ih q T
      refine ⟨m + 1, ?_, ?_⟩
      · simp only [List.length_cons]; rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply, Function.iterate_one, step_scan_inr, hrun]
        simp [List.filterMap_cons]

theorem poly_absorb (c n : ℕ) : c * n + 2 ≤ n ^ (c + 2) + (c + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h1 : c ≤ n ^ (c + 1) := by
      calc c ≤ 2 ^ c := (Nat.lt_two_pow_self).le
        _ ≤ n ^ c := Nat.pow_le_pow_left h c
        _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : c * n ≤ n ^ (c + 2) := by
      rw [pow_succ]; exact Nat.mul_le_mul_right n h1
    omega

theorem mach_spec (δ : Q → A → Q × List B) (q₀ : Q) :
    PolyTimeComputable (fun w : List (A ⊕ B) =>
      (mealy δ q₀ (w.filterMap Sum.getLeft?)).map (Sum.inr : B → A ⊕ B)) := by
  apply stack_polytime (mach δ q₀) 0 2 _ (2 * bnd δ + 2 + 2)
  intro w
  have hinit : (mach δ q₀).init 0 w = cfg δ (.inl q₀) w [] [] := by
    simp only [StackMachine.init, mach, cfg]
    congr 1; funext k; fin_cases k <;> simp [st3]
  obtain ⟨m, hm, hrun⟩ := scan_run δ q₀ w q₀ []
  set out := (mealy δ q₀ (w.filterMap Sum.getLeft?)).reverse.map (Sum.inr (α := A)) ++ []
  have hx := xfer_run δ q₀ out []
  refine ⟨(out.length + 1) + m, ?_, ?_, ?_⟩
  · have h1 : out.length ≤ bnd δ * w.length := by
      simp only [out, List.append_nil, List.length_map, List.length_reverse]
      exact (mealy_length δ _ q₀).trans (Nat.mul_le_mul_left _ (List.length_filterMap_le _ _))
    have := poly_absorb (2 * bnd δ + 2) w.length
    nlinarith
  · rw [hinit, Function.iterate_add_apply, hrun, hx]; simp [mach]
  · rw [hinit, Function.iterate_add_apply, hrun, hx]
    simp [out, st3, List.map_reverse]

end SetCoverThreshold.SetCover.SCT.P_MEALY

open CookPvsNP SetCoverThreshold.SetCover.SCT.P_MEALY in
theorem SetCoverThreshold.SetCover.SCT.mealy_polyTime_pf {A B Q : Type} [Fintype A] [Fintype B]
    [Fintype Q] [DecidableEq A] [DecidableEq B] [DecidableEq Q] (δ : Q → A → Q × List B) (q₀ : Q) :
    PolyTimeComputable (SetCoverThreshold.SetCover.SCT.mealy δ q₀) := by
  obtain ⟨Γ, hΓ, ι₁, ι₂, M, k, hM⟩ := mach_spec δ q₀
  refine ⟨Γ, hΓ, Function.Embedding.inl.trans ι₁, Function.Embedding.inr.trans ι₂, M, k, ?_⟩
  intro x
  have h := hM (x.map Sum.inl)
  have e1 : (x.map Sum.inl).map ι₁ = x.map (Function.Embedding.inl.trans ι₁) := by
    simp [List.map_map]
  have e2 : (x.map Sum.inl : List (A ⊕ B)).filterMap Sum.getLeft? = x := by
    clear h hM e1
    induction x with
    | nil => rfl
    | cons a x ih => simp [ih]
  rw [List.length_map, e1] at h
  simp only [e2] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, List.map_map]
  rfl


open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq A]
    [DecidableEq B] [DecidableEq Q] (δ : Q → A → Q × List B) (q₀ : Q) :
    PolyTimeComputable (mealy δ q₀) := by
  apply SetCoverThreshold.SetCover.SCT.mealy_polyTime_pf <;> assumption
