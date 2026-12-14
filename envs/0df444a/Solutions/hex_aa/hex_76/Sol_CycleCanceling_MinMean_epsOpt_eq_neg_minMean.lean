-- Prove2me | solution 1 for CycleCanceling.MinMean.epsOpt_eq_neg_minMean
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:13:06.97108+00:00
-- url     : https://prove2.me/submissions/f40809b6-66bb-4762-9cf5-dc97c8f355f7

import Mathlib
import Definitions.hex_e5.hex_71.Def_CycleCanceling_MinMean_Network
import Definitions.hex_7a.hex_9a.Def_CycleCanceling_MinMean_EpsOptimal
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

theorem sum_E (N : CircNetwork V) (F : V × V → ℝ) :
    ∑ a ∈ N.E, F a = ∑ v : V, ∑ w : V, if (v, w) ∈ N.E then F (v, w) else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun v w => if (v, w) ∈ N.E then F (v, w) else 0)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem flow_p (N : CircNetwork V) (h : V → V → ℝ)
    (hanti : ∀ v w, (v, w) ∈ N.E → h v w = -h w v)
    (hcons : ∀ w, ∑ v ∈ Finset.univ.filter (fun v => (w, v) ∈ N.E), h v w = 0) (p : V → ℝ) :
    ∑ a ∈ N.E, (p a.1 - p a.2) * h a.1 a.2 = 0 := by
  rw [sum_E]
  have e : ∀ v w : V, (if (v, w) ∈ N.E then (p v - p w) * h v w else 0)
      = (if (v, w) ∈ N.E then p v * h v w else 0) - (if (v, w) ∈ N.E then p w * h v w else 0) := by
    intro v w; split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib]
  have t1 : ∀ v : V, ∑ w : V, (if (v, w) ∈ N.E then p v * h v w else 0) = 0 := by
    intro v
    rw [← Finset.sum_filter]
    have : ∀ w ∈ Finset.univ.filter (fun w => (v, w) ∈ N.E), p v * h v w = -(p v) * h w v := by
      intro w hw
      rw [hanti v w (by simpa using hw)]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hcons v]; ring
  have t2 : ∀ w : V, ∑ v : V, (if (v, w) ∈ N.E then p w * h v w else 0) = 0 := by
    intro w
    have : ∀ v : V, (if (v, w) ∈ N.E then p w * h v w else 0)
        = if (w, v) ∈ N.E then p w * h v w else 0 := by
      intro v; simp only [N.symm v w]
    simp only [this]
    rw [← Finset.sum_filter, ← Finset.mul_sum, hcons w]; ring
  simp only [t1]
  rw [Finset.sum_comm]
  simp only [t2]
  simp

theorem minCost_of_pot (N : CircNetwork V) (f : V → V → ℝ) (hf : IsCirculation N f) (p : V → ℝ)
    (hp : ∀ v w, (v, w) ∈ N.E → 0 < resCap N f v w → 0 ≤ reducedCost N p v w) :
    IsMinCost N f := by
  refine ⟨hf, fun g hg => ?_⟩
  have hflow := flow_p N (fun v w => g v w - f v w)
    (by intro v w hvw; rw [hg.2.1 v w hvw, hf.2.1 v w hvw]; ring)
    (by intro w; simp only [Finset.sum_sub_distrib, hg.2.2 w, hf.2.2 w]; ring) p
  have hterm : ∀ a ∈ N.E, 0 ≤ reducedCost N p a.1 a.2 * (g a.1 a.2 - f a.1 a.2) := by
    rintro ⟨v, w⟩ hvw
    simp only []
    rcases lt_trichotomy (g v w - f v w) 0 with hl | hz | hgt
    · have hwv : (w, v) ∈ N.E := (N.symm v w).mp hvw
      have h1 : 0 < resCap N f w v := by
        unfold resCap
        have := hg.1 w v hwv
        have a1 := hg.2.1 v w hvw
        have a2 := hf.2.1 v w hvw
        linarith
      have h2 := hp w v hwv h1
      have h3 := N.cost_antisymm v w hvw
      unfold reducedCost at h2 ⊢
      nlinarith
    · rw [hz]; simp
    · have h1 : 0 < resCap N f v w := by
        unfold resCap
        have := hg.1 v w hvw
        linarith
      exact mul_nonneg (hp v w hvw h1) hgt.le
  have hsum : 0 ≤ ∑ a ∈ N.E, N.c a.1 a.2 * (g a.1 a.2 - f a.1 a.2) := by
    have : ∀ a ∈ N.E, N.c a.1 a.2 * (g a.1 a.2 - f a.1 a.2)
        = reducedCost N p a.1 a.2 * (g a.1 a.2 - f a.1 a.2)
          - (p a.1 - p a.2) * (g a.1 a.2 - f a.1 a.2) := by
      intro a _; unfold reducedCost; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    rw [hflow]
    simpa using Finset.sum_nonneg hterm
  unfold cost
  have : ∑ a ∈ N.E, N.c a.1 a.2 * (g a.1 a.2 - f a.1 a.2)
      = ∑ a ∈ N.E, N.c a.1 a.2 * g a.1 a.2 - ∑ a ∈ N.E, N.c a.1 a.2 * f a.1 a.2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun a _ => by ring)
  linarith

theorem main {V : Type*} [Fintype V] [DecidableEq V]
    (N : CircNetwork V) (f : V → V → ℝ) (hf : IsCirculation N f) (hnopt : ¬ IsMinCost N f)
    (Γ : List V) (hΓ : IsMinMeanResidualCycle N f Γ) :
    epsOpt N f = -meanCost N Γ := by
  obtain ⟨hres, hmin⟩ := hΓ
  have hlen : (0:ℝ) < Γ.length := by exact_mod_cast List.length_pos_iff.mpr hres.1
  have hneg : cycleCost N Γ < 0 := by
    by_contra hnn
    push Not at hnn
    apply hnopt
    obtain ⟨D, hD⟩ := PotAux.potential (fun u v => (u, v) ∈ N.E ∧ 0 < resCap N f u v)
      (fun u v => N.c u v) (by
        intro u A hnd hR
        have hR' : ∀ a ∈ cycleArcs (u :: A), a ∈ N.E ∧ 0 < resCap N f a.1 a.2 := by
          rw [arcs_rot]; exact hR
        have hC : IsResidualCycle N f (u :: A) := ⟨by simp, hnd, hR'⟩
        have hm := hmin _ hC
        have hlen2 : (0:ℝ) < (u :: A).length := by exact_mod_cast List.length_pos_iff.mpr (by simp)
        have h0 : 0 ≤ meanCost N Γ := div_nonneg hnn hlen.le
        have h1 : 0 ≤ cycleCost N (u :: A) / ((u :: A).length : ℝ) := le_trans h0 hm
        have h2 : 0 ≤ cycleCost N (u :: A) := by
          by_contra hh; push Not at hh
          exact absurd h1 (not_le.mpr (div_neg_of_neg_of_pos hh hlen2))
        rw [← arcs_rot]
        exact h2)
    refine minCost_of_pot N f hf (fun v => -D v) ?_
    intro v w hvw hr
    have := hD v w ⟨hvw, hr⟩
    unfold reducedCost; simp only []; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = -(cycleCost N Γ) / Γ.length := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact div_pos (by linarith) hlen
  have hcost : cycleCost N Γ = -(ε * Γ.length) := by rw [hε]; field_simp
  have hmean : -meanCost N Γ = ε := by unfold meanCost; rw [hε]; ring
  rw [hmean]
  have hA : ∀ ε' p, IsEpsOptimalWrt N f ε' p → ε ≤ ε' := by
    intro ε' p hp
    have hge : ∀ a ∈ cycleArcs Γ, -ε' ≤ reducedCost N p a.1 a.2 := fun a ha =>
      hp a.1 a.2 (hres.2.2 a ha).1 (hres.2.2 a ha).2
    have h1 := list_sum_ge (cycleArcs Γ) (fun a => reducedCost N p a.1 a.2) (-ε') hge
    rw [rc_sum, arcs_len, hcost] at h1
    by_contra hlt
    push Not at hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hlen]
  have hB : ∃ p : V → ℝ, IsEpsOptimalWrt N f ε p := by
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
    refine ⟨fun v => -D v, ?_⟩
    intro v w hvw hr
    have := hD v w ⟨hvw, hr⟩
    unfold reducedCost; simp only []; linarith
  obtain ⟨p, hp⟩ := hB
  have hmem : IsEpsOptimal N f ε := ⟨hf, hεpos.le, p, hp⟩
  have h1 : epsOpt N f ≤ ε := csInf_le ⟨0, fun x hx => hx.2.1⟩ hmem
  have h2 : ε ≤ epsOpt N f :=
    le_csInf ⟨ε, hmem⟩ (fun x hx => by obtain ⟨_, _, q, hq⟩ := hx; exact hA x q hq)
  linarith

end CycleCanceling.MinMean

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (N : CycleCanceling.MinMean.CircNetwork V) (f : V → V → ℝ)
    (hf : CycleCanceling.MinMean.IsCirculation N f)
    (hnopt : ¬ CycleCanceling.MinMean.IsMinCost N f)
    (Γ : List V) (hΓ : CycleCanceling.MinMean.IsMinMeanResidualCycle N f Γ) :
    CycleCanceling.MinMean.epsOpt N f = -CycleCanceling.MinMean.meanCost N Γ :=
  CycleCanceling.MinMean.main N f hf hnopt Γ hΓ
