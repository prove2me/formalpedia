-- Prove2me | solution 1 for CycleCanceling.MinMean.epsOpt_cancel_le
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:09:38.747691+00:00
-- url     : https://prove2.me/submissions/e5742e25-327e-4fd0-a916-5a48c80b36d9

import Mathlib
import Definitions.hex_e5.hex_71.Def_CycleCanceling_MinMean_Network
import Definitions.hex_7a.hex_9a.Def_CycleCanceling_MinMean_EpsOptimal
import Definitions.hex_68.hex_dc.Def_CycleCanceling_MinMean_Algorithm
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PotAux
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

def cw (wt : V → V → ℝ) : List V → ℝ
  | a :: b :: l => wt a b + cw wt (b :: l)
  | _ => 0

def Ch (R : V → V → Prop) : List V → Prop
  | a :: b :: l => R a b ∧ Ch R (b :: l)
  | _ => True

theorem cw_append (wt : V → V → ℝ) (l m : List V) (x : V) :
    cw wt (l ++ x :: m) = cw wt (l ++ [x]) + cw wt (x :: m) := by
  induction l with
  | nil => simp [cw]
  | cons a l ih =>
    cases l with
    | nil => simp [cw]
    | cons b l =>
      simp only [List.cons_append, cw] at ih ⊢
      rw [ih]; ring

theorem Ch_left (R : V → V → Prop) (l m : List V) (h : Ch R (l ++ m)) : Ch R l := by
  induction l with
  | nil => simp [Ch]
  | cons a l ih =>
    cases l with
    | nil => simp [Ch]
    | cons b l =>
      simp only [List.cons_append, Ch] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem zipSum (wt : V → V → ℝ) (t : List V) : ∀ (x y : V),
    (((x :: t).zip (t ++ [y])).map (fun a => wt a.1 a.2)).sum = cw wt (x :: t ++ [y]) := by
  induction t with
  | nil => intro x y; simp [cw]
  | cons b t ih =>
    intro x y
    have := ih b y
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.sum_cons, cw] at this ⊢
    rw [this]

theorem zipCh (R : V → V → Prop) (t : List V) : ∀ (x y : V), Ch R (x :: t ++ [y]) →
    ∀ a ∈ (x :: t).zip (t ++ [y]), R a.1 a.2 := by
  induction t with
  | nil =>
    intro x y h a ha
    simp [Ch] at h ha
    subst ha; exact h
  | cons b t ih =>
    intro x y h a ha
    simp only [List.cons_append, Ch] at h
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact ih b y (by simpa using h.2) a ha

theorem Ch_cons (R : V → V → Prop) (u v : V) (Q : List V) (hq : Q.head? = some v)
    (huv : R u v) (hQ : Ch R Q) : Ch R (u :: Q) := by
  cases Q with
  | nil => simp at hq
  | cons b Q => simp at hq; subst hq; exact ⟨huv, hQ⟩

theorem cw_cons (wt : V → V → ℝ) (u v : V) (Q : List V) (hq : Q.head? = some v) :
    cw wt (u :: Q) = wt u v + cw wt Q := by
  cases Q with
  | nil => simp at hq
  | cons b Q => simp at hq; subst hq; simp [cw]

theorem potential (R : V → V → Prop) (wt : V → V → ℝ)
    (hcyc : ∀ (u : V) (A : List V), (u :: A).Nodup →
      (∀ a ∈ (u :: A).zip (A ++ [u]), R a.1 a.2) →
      0 ≤ (((u :: A).zip (A ++ [u])).map (fun a => wt a.1 a.2)).sum) :
    ∃ D : V → ℝ, ∀ u v, R u v → D u ≤ wt u v + D v := by
  classical
  have hex : ∀ v : V, ∃ P : List V, P.Nodup ∧ P.head? = some v ∧ Ch R P ∧
      ∀ Q : List V, Q.Nodup → Q.head? = some v → Ch R Q → cw wt P ≤ cw wt Q := by
    intro v
    let s : Set (List V) := {P | P.Nodup ∧ P.head? = some v ∧ Ch R P}
    have hfin : s.Finite :=
      (Set.finite_range (Subtype.val : {l : List V // l.Nodup} → List V)).subset
        (fun P hP => ⟨⟨P, hP.1⟩, rfl⟩)
    have hne : s.Nonempty := ⟨[v], by simp [s, Ch]⟩
    obtain ⟨P, hP, hmin⟩ := Set.exists_min_image s (cw wt) hfin hne
    exact ⟨P, hP.1, hP.2.1, hP.2.2, fun Q h1 h2 h3 => hmin Q ⟨h1, h2, h3⟩⟩
  choose P hPn hPh hPc hPm using hex
  refine ⟨fun v => cw wt (P v), ?_⟩
  intro u v huv
  by_cases hu : u ∈ P v
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem hu
    have hnd := hPn v
    have hch := hPc v
    have hhd := hPh v
    rw [hAB] at hnd hch hhd
    have hAu : (A ++ [u]).head? = some v := by
      cases A with
      | nil => simpa using hhd
      | cons a A => simpa using hhd
    have hnd2 : (u :: A).Nodup := by
      have : (A ++ [u]).Nodup := by
        have h2 : (A ++ u :: B) = (A ++ [u]) ++ B := by simp
        rw [h2] at hnd
        exact hnd.of_append_left
      have hp : (A ++ [u]).Perm (u :: A) := by
        simpa using (List.perm_append_singleton u A)
      exact hp.nodup_iff.mp this
    have hchA : Ch R (A ++ [u]) := by
      have h2 : (A ++ u :: B) = (A ++ [u]) ++ B := by simp
      rw [h2] at hch
      exact Ch_left R _ _ hch
    have hchC : Ch R (u :: A ++ [u]) := by
      have := Ch_cons R u v (A ++ [u]) hAu huv hchA
      simpa using this
    have hc := hcyc u A hnd2 (zipCh R A u u hchC)
    rw [zipSum] at hc
    have e1 : cw wt (u :: A ++ [u]) = wt u v + cw wt (A ++ [u]) := by
      have := cw_cons wt u v (A ++ [u]) hAu
      simpa using this
    have e2 : cw wt (P v) = cw wt (A ++ [u]) + cw wt (u :: B) := by
      rw [hAB]; exact cw_append wt A B u
    -- the path u :: B
    have hnd3 : (u :: B).Nodup := by
      have : (A ++ u :: B).Nodup := hnd
      exact (List.nodup_append.mp this).2.1
    have hch3 : Ch R (u :: B) := by
      have h2 : (A ++ u :: B) = A ++ u :: B := rfl
      clear hc
      -- suffix of a chain
      have : ∀ (l m : List V), Ch R (l ++ m) → Ch R m := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro m h
          cases l with
          | nil =>
            cases m with
            | nil => simp [Ch]
            | cons b m => simp only [List.cons_append, List.nil_append, Ch] at h; exact h.2
          | cons b l =>
            simp only [List.cons_append, Ch] at h
            exact ih m (by simpa using h.2)
      exact this A _ hch
    have := hPm u -- unused; D u is minimal
    have hm := this (u :: B) hnd3 (by simp) hch3
    have : cw wt (P u) ≤ cw wt (u :: B) := hm
    have e3 : wt u v + cw wt (P v) = (wt u v + cw wt (A ++ [u])) + cw wt (u :: B) := by
      rw [e2]; ring
    show cw wt (P u) ≤ wt u v + cw wt (P v)
    rw [e3, ← e1]; linarith
  · have hh := hPh v
    have hQ : (u :: P v).Nodup := List.nodup_cons.mpr ⟨hu, hPn v⟩
    have := hPm u (u :: P v) hQ (by simp) (Ch_cons R u v (P v) hh huv (hPc v))
    rw [cw_cons wt u v (P v) hh] at this
    exact this
end PotAux

namespace CycleCanceling.MinMean

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem list_sum_ge {α : Type*} (L : List α) (g : α → ℝ) (t : ℝ) (h : ∀ a ∈ L, t ≤ g a) :
    (L.length : ℝ) * t ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

theorem arcs_len (Γ : List V) : (cycleArcs Γ).length = Γ.length := by
  simp [cycleArcs]

theorem arcs_fst (Γ : List V) : (cycleArcs Γ).map Prod.fst = Γ := by
  unfold cycleArcs
  apply List.map_fst_zip
  simp

theorem arcs_snd (Γ : List V) : (cycleArcs Γ).map Prod.snd = Γ.rotate 1 := by
  unfold cycleArcs
  apply List.map_snd_zip
  simp

theorem arcs_nodup (Γ : List V) (h : Γ.Nodup) : (cycleArcs Γ).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [arcs_fst]; exact h

theorem arcs_tele (Γ : List V) (g : V → ℝ) :
    ((cycleArcs Γ).map (fun a => g a.1 - g a.2)).sum = 0 := by
  have e : ∀ L : List (V × V), (L.map (fun a => g a.1 - g a.2)).sum
      = ((L.map Prod.fst).map g).sum - ((L.map Prod.snd).map g).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  rw [e, arcs_fst, arcs_snd]
  have : ((Γ.rotate 1).map g).sum = (Γ.map g).sum :=
    ((List.rotate_perm Γ 1).map g).sum_eq
  rw [this]; ring

theorem arcs_rot (u : V) (A : List V) : cycleArcs (u :: A) = (u :: A).zip (A ++ [u]) := by
  simp [cycleArcs, List.rotate_cons_succ]

theorem cnt_sum_snd (L : List (V × V)) (w : V) :
    ∑ v : V, L.count (v, w) = (L.map Prod.snd).count w := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.count_cons, List.map_cons, Finset.sum_add_distrib, ih, beq_iff_eq,
      Prod.mk.injEq]
    congr 1
    by_cases h : a2 = w
    · simp [h]
    · simp [h]

theorem cnt_sum_fst (L : List (V × V)) (w : V) :
    ∑ v : V, L.count (w, v) = (L.map Prod.fst).count w := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.count_cons, List.map_cons, Finset.sum_add_distrib, ih, beq_iff_eq,
      Prod.mk.injEq]
    congr 1
    by_cases h : a1 = w
    · simp [h]
    · simp [h, eq_comm]


theorem foldr_min_le (r : V × V → ℝ) (l : List (V × V)) (x : ℝ) :
    l.foldr (fun b acc => min (r b) acc) x ≤ x ∧
    (∀ b ∈ l, l.foldr (fun b acc => min (r b) acc) x ≤ r b) ∧
    ((0 < x ∧ ∀ b ∈ l, 0 < r b) → 0 < l.foldr (fun b acc => min (r b) acc) x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons]
    refine ⟨le_trans (min_le_right _ _) h1, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (h2 b hb)
    · rintro ⟨hx, hb⟩
      exact lt_min (hb a (by simp)) (h3 ⟨hx, fun b h => hb b (by simp [h])⟩)

theorem cap_facts (N : CircNetwork V) (f : V → V → ℝ) (Γ : List V) (hΓ : IsResidualCycle N f Γ) :
    0 < cycleCap N f Γ ∧ ∀ a ∈ cycleArcs Γ, cycleCap N f Γ ≤ resCap N f a.1 a.2 := by
  have hne : cycleArcs Γ ≠ [] := by
    intro h
    have := arcs_len Γ
    rw [h] at this
    exact hΓ.1 (List.length_eq_zero_iff.mp (by simpa using this.symm))
  unfold cycleCap
  generalize hL : cycleArcs Γ = L at hne ⊢
  have hres : ∀ a ∈ L, 0 < resCap N f a.1 a.2 := by
    intro a ha; rw [← hL] at ha; exact (hΓ.2.2 a ha).2
  cases L with
  | nil => exact absurd rfl hne
  | cons a l =>
    simp only
    obtain ⟨h1, h2, h3⟩ := foldr_min_le (fun b => resCap N f b.1 b.2) l (resCap N f a.1 a.2)
    refine ⟨h3 ⟨hres a (by simp), fun b hb => hres b (by simp [hb])⟩, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1
    · exact h2 b hb


theorem sum_add_const {α : Type*} (L : List α) (g : α → ℝ) (e : ℝ) :
    (L.map (fun a => g a + e)).sum = (L.map g).sum + L.length * e := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]; ring

theorem rc_sum (N : CircNetwork V) (p : V → ℝ) (Γ : List V) :
    ((cycleArcs Γ).map (fun a => reducedCost N p a.1 a.2)).sum = cycleCost N Γ := by
  have := arcs_tele Γ p
  unfold cycleCost
  have e : ∀ L : List (V × V), (L.map (fun a => reducedCost N p a.1 a.2)).sum
      = (L.map (fun a => N.c a.1 a.2)).sum + (L.map (fun a => p a.1 - p a.2)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; unfold reducedCost; ring
  rw [e, this]; ring

theorem main {V : Type*} [Fintype V] [DecidableEq V]
    (N : CircNetwork V) (f : V → V → ℝ) (hf : IsCirculation N f)
    (Γ : List V) (hΓ : IsMinMeanResidualCycle N f Γ) (hneg : cycleCost N Γ < 0) :
    epsOpt N (cancel N f Γ) ≤ epsOpt N f := by
  obtain ⟨hres, hmin⟩ := hΓ
  have hlen : (0:ℝ) < Γ.length := by exact_mod_cast List.length_pos_iff.mpr hres.1
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = -(cycleCost N Γ) / Γ.length := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact div_pos (by linarith) hlen
  have hcost : cycleCost N Γ = -(ε * Γ.length) := by rw [hε]; field_simp
  have hA : ∀ ε' p, IsEpsOptimalWrt N f ε' p → ε ≤ ε' := by
    intro ε' p hp
    have hge : ∀ a ∈ cycleArcs Γ, -ε' ≤ reducedCost N p a.1 a.2 := fun a ha =>
      hp a.1 a.2 (hres.2.2 a ha).1 (hres.2.2 a ha).2
    have h1 := list_sum_ge (cycleArcs Γ) (fun a => reducedCost N p a.1 a.2) (-ε') hge
    rw [rc_sum, arcs_len, hcost] at h1
    by_contra hlt
    push Not at hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hlen]
  have hB : ∃ p : V → ℝ, IsEpsOptimalWrt N f ε p ∧
      ∀ a ∈ cycleArcs Γ, reducedCost N p a.1 a.2 = -ε := by
    obtain ⟨D, hD⟩ := PotAux.potential (fun u v => (u, v) ∈ N.E ∧ 0 < resCap N f u v)
      (fun u v => N.c u v + ε) (by
        intro u A hnd hR
        have hR' : ∀ a ∈ cycleArcs (u :: A), a ∈ N.E ∧ 0 < resCap N f a.1 a.2 := by
          rw [arcs_rot]; exact hR
        have hC : IsResidualCycle N f (u :: A) := ⟨by simp, hnd, hR'⟩
        have hm := hmin _ hC
        unfold meanCost at hm
        have hlen2 : (0:ℝ) < (u :: A).length := by exact_mod_cast List.length_pos_iff.mpr (by simp)
        have hm2 : -ε ≤ cycleCost N (u :: A) / ((u :: A).length : ℝ) := by
          have : cycleCost N Γ / (Γ.length : ℝ) = -ε := by rw [hε]; field_simp
          rw [← this]; exact hm
        rw [le_div_iff₀ hlen2] at hm2
        rw [← arcs_rot]
        have := sum_add_const (cycleArcs (u :: A)) (fun a => N.c a.1 a.2) ε
        show 0 ≤ ((cycleArcs (u :: A)).map (fun a => N.c a.1 a.2 + ε)).sum
        rw [this, arcs_len]
        unfold cycleCost at hm2
        nlinarith)
    refine ⟨fun v => -D v, ?_, ?_⟩
    · intro v w hvw hr
      have := hD v w ⟨hvw, hr⟩
      unfold reducedCost; simp only []; linarith
    · have hp : ∀ a ∈ cycleArcs Γ, 0 ≤ reducedCost N (fun v => -D v) a.1 a.2 + ε := by
        intro a ha
        have := hD a.1 a.2 (hres.2.2 a ha)
        unfold reducedCost; simp only []; linarith
      have hsum := sum_add_const (cycleArcs Γ) (fun a => reducedCost N (fun v => -D v) a.1 a.2) ε
      rw [rc_sum, arcs_len, hcost] at hsum
      intro a ha
      have h2 := List.single_le_sum (l := (cycleArcs Γ).map
        (fun a => reducedCost N (fun v => -D v) a.1 a.2 + ε))
        (by intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact hp b hb)
        (reducedCost N (fun v => -D v) a.1 a.2 + ε) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [hsum] at h2
      have := hp a ha
      linarith
  obtain ⟨p, hp, hpt⟩ := hB
  obtain ⟨hδpos, hδle⟩ := cap_facts N f Γ hres
  have hnd := arcs_nodup Γ hres.2.1
  have hc01 : ∀ a, (cycleArcs Γ).count a = 0 ∨ (cycleArcs Γ).count a = 1 := by
    intro a
    have := List.nodup_iff_count_le_one.mp hnd a
    omega
  have hcan : ∀ v w, cancel N f Γ v w = f v w + cycleCap N f Γ * (((cycleArcs Γ).count (v, w) : ℕ) : ℝ)
      - cycleCap N f Γ * (((cycleArcs Γ).count (w, v) : ℕ) : ℝ) := fun _ _ => rfl
  have hcirc : IsCirculation N (cancel N f Γ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v w hvw
      rw [hcan]
      have hu := hf.1 v w hvw
      rcases hc01 (v, w) with hx | hx
      · rw [hx]
        rcases hc01 (w, v) with hy | hy <;> rw [hy] <;>
          simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] <;> linarith
      · have hmem : (v, w) ∈ cycleArcs Γ := List.count_pos_iff.mp (by omega)
        have := hδle _ hmem
        unfold resCap at this
        rw [hx]
        rcases hc01 (w, v) with hy | hy <;> rw [hy] <;>
          simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] <;> linarith
    · intro v w hvw
      rw [hcan, hcan, hf.2.1 v w hvw]; ring
    · intro w
      have h0 := hf.2.2 w
      simp only [hcan]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h0, ← Finset.mul_sum, ← Finset.mul_sum]
      have hS1 : ∑ v : V, (((cycleArcs Γ).count (v, w) : ℕ) : ℝ) = (Γ.count w : ℝ) := by
        rw [← Nat.cast_sum, cnt_sum_snd, arcs_snd]
        exact_mod_cast (List.rotate_perm Γ 1).count_eq w
      have hS2 : ∑ v : V, (((cycleArcs Γ).count (w, v) : ℕ) : ℝ) = (Γ.count w : ℝ) := by
        rw [← Nat.cast_sum, cnt_sum_fst, arcs_fst]
      have e1 : ∑ v ∈ Finset.univ.filter (fun v => (w, v) ∈ N.E),
          (((cycleArcs Γ).count (v, w) : ℕ) : ℝ) = ∑ v : V, (((cycleArcs Γ).count (v, w) : ℕ) : ℝ) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v _ hv
        have : (cycleArcs Γ).count (v, w) = 0 := by
          apply List.count_eq_zero.mpr
          intro hm
          exact hv (by simpa using (N.symm v w).mp (hres.2.2 _ hm).1)
        simp [this]
      have e2 : ∑ v ∈ Finset.univ.filter (fun v => (w, v) ∈ N.E),
          (((cycleArcs Γ).count (w, v) : ℕ) : ℝ) = ∑ v : V, (((cycleArcs Γ).count (w, v) : ℕ) : ℝ) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v _ hv
        have : (cycleArcs Γ).count (w, v) = 0 := by
          apply List.count_eq_zero.mpr
          intro hm
          exact hv (by simpa using (hres.2.2 _ hm).1)
        simp [this]
      rw [e1, e2, hS1, hS2]; ring
  have hopt' : IsEpsOptimalWrt N (cancel N f Γ) ε p := by
    intro v w hvw hr
    by_cases hm : (w, v) ∈ cycleArcs Γ
    · have h1 := hpt (w, v) hm
      have hanti := N.cost_antisymm v w hvw
      simp only [reducedCost] at h1 ⊢
      linarith
    · have hy : (cycleArcs Γ).count (w, v) = 0 := List.count_eq_zero.mpr hm
      unfold resCap at hr
      rw [hcan, hy] at hr
      have hx : (0:ℝ) ≤ (((cycleArcs Γ).count (v, w) : ℕ) : ℝ) := Nat.cast_nonneg _
      have : 0 < resCap N f v w := by
        unfold resCap; simp only [Nat.cast_zero, mul_zero] at hr
        nlinarith [mul_nonneg hδpos.le hx]
      exact hp v w hvw this
  have hmem' : IsEpsOptimal N (cancel N f Γ) ε := ⟨hcirc, hεpos.le, p, hopt'⟩
  have hmem : IsEpsOptimal N f ε := ⟨hf, hεpos.le, p, hp⟩
  have h1 : epsOpt N (cancel N f Γ) ≤ ε := csInf_le ⟨0, fun x hx => hx.2.1⟩ hmem'
  have h2 : ε ≤ epsOpt N f :=
    le_csInf ⟨ε, hmem⟩ (fun x hx => by obtain ⟨_, _, q, hq⟩ := hx; exact hA x q hq)
  linarith

end CycleCanceling.MinMean

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (N : CycleCanceling.MinMean.CircNetwork V) (f : V → V → ℝ)
    (hf : CycleCanceling.MinMean.IsCirculation N f)
    (Γ : List V) (hΓ : CycleCanceling.MinMean.IsMinMeanResidualCycle N f Γ)
    (hneg : CycleCanceling.MinMean.cycleCost N Γ < 0) :
    CycleCanceling.MinMean.epsOpt N (CycleCanceling.MinMean.cancel N f Γ)
      ≤ CycleCanceling.MinMean.epsOpt N f :=
  CycleCanceling.MinMean.main N f hf Γ hΓ hneg
