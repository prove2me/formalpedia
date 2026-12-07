-- Prove2me | solution 1 for AdaptiveRefresh.Main.counter_repairs
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-07T16:07:32.92957+00:00
-- url     : https://prove2.me/submissions/284fcfb7-cbbe-4ce2-ae2b-a9712f1c1c54

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess

set_option autoImplicit false
open MeasureTheory
open AdaptiveRefresh.Main

private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx

private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩

private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

private lemma incident_length_le_initialMaxDegree (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G := by
  have h1 : ((incident G u.val).length : ℝ) = degree n G u := by
    symm
    exact pairWeights_sum_eq_incident_length n G
      (fun e he =>
        let ⟨hu, hv, huv, _⟩ := hG.2 e he
        ⟨hu, hv, huv, hw e he⟩) u
  rw [h1]
  exact degree_le_initialMaxDegree n G u

private lemma sum_ite_val_le {n : ℕ} (v : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ w : Fin n, if w.val = v then c else 0) ≤ c := by
  by_cases hv : v < n
  · have hcongr : (∑ w : Fin n, if w.val = v then c else 0) =
        ∑ w : Fin n, if w = ⟨v, hv⟩ then c else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [Fin.ext_iff]
    rw [hcongr]
    simp
  · have hzero : ∀ w : Fin n, (if w.val = v then c else 0) = 0 := by
      intro w
      simp [Nat.ne_of_lt (lt_of_lt_of_le w.isLt (Nat.le_of_not_lt hv))]
    simp [hzero, hc]

private lemma sum_function_update_zero {n : ℕ} (f : Fin n → ℝ) (u : Fin n) :
    (∑ w : Fin n, Function.update f u 0 w) + f u = ∑ w : Fin n, f w := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update f u 0) (Finset.mem_univ u)]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]
  have hrest : ∑ w ∈ Finset.univ.erase u, Function.update f u 0 w =
      ∑ w ∈ Finset.univ.erase u, f w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hw) 0 f
  rw [Function.update_self, hrest]
  ring

private lemma contract_invariant {n : ℕ} (G : Graph) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ Δ)
    (u : Fin n) (isCounter : Bool) (x : ℝ) (s : RefreshState n)
    (hs_live : s.live.Sublist G)
    (hs_nonneg : ∀ w : Fin n, 0 ≤ s.estimated w)
    (hs_inv : (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) ≤ Δ * (s.refreshes : ℝ))
    (hcost : isCounter = true → 8 * Δ ≤ s.estimated u) :
    let s' := contract u isCounter false x s
    s'.live.Sublist G ∧
      (∀ w : Fin n, 0 ≤ s'.estimated w) ∧
      (∑ w : Fin n, s'.estimated w) + 8 * Δ * (s'.counterRepairs : ℝ) ≤ Δ * (s'.refreshes : ℝ) := by
  dsimp only [contract]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hs_live, ?_, ?_⟩
  · intro w
    have hac : 0 ≤ Function.update s.estimated u 0 w := by
      by_cases hw : w = u
      · subst hw; simp
      · simp [Function.update_of_ne hw, hs_nonneg w]
    cases incidentDraw (incident s.live u.val) x with
    | none => exact hac
    | some e =>
      dsimp only
      have hadd : (0 : ℝ) ≤ if w.val = (if e.u = u.val then e.v else e.u)
          then ((incident s.live u.val).length : ℝ) else 0 := by
        split_ifs <;> positivity
      exact add_nonneg hac hadd
  · have hE : ((incident s.live u.val).length : ℝ) ≤ Δ := by
      have hsub : (incident s.live u.val).Sublist (incident G u.val) :=
        hs_live.filter _
      exact le_trans (Nat.cast_le.mpr hsub.length_le) (hinc u)
    have hsum_ac : (∑ w : Fin n, Function.update s.estimated u 0 w) =
        (∑ w : Fin n, s.estimated w) - s.estimated u := by
      linarith [sum_function_update_zero s.estimated u]
    have hsum_est :
        (∑ w : Fin n,
          (match incidentDraw (incident s.live u.val) x with
          | none => Function.update s.estimated u 0
          | some e =>
            fun w => Function.update s.estimated u 0 w +
              if w.val = (if e.u = u.val then e.v else e.u)
              then ((incident s.live u.val).length : ℝ) else 0) w) ≤
          (∑ w : Fin n, s.estimated w) - s.estimated u + Δ := by
      cases hdraw : incidentDraw (incident s.live u.val) x with
      | none =>
        dsimp only
        rw [hsum_ac]
        linarith
      | some e =>
        dsimp only
        rw [Finset.sum_add_distrib, hsum_ac]
        have h1 : (∑ w : Fin n,
            if w.val = (if e.u = u.val then e.v else e.u)
            then ((incident s.live u.val).length : ℝ) else 0) ≤
            ((incident s.live u.val).length : ℝ) :=
          sum_ite_val_le _ _ (Nat.cast_nonneg _)
        linarith
    cases isCounter
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_zero]
      have hu : 0 ≤ s.estimated u := hs_nonneg u
      calc
        (∑ w : Fin n,
          (match incidentDraw (incident s.live u.val) x with
          | none => Function.update s.estimated u 0
          | some e =>
            fun w => Function.update s.estimated u 0 w +
              if w.val = (if e.u = u.val then e.v else e.u)
              then ((incident s.live u.val).length : ℝ) else 0) w) +
            8 * Δ * (s.counterRepairs : ℝ)
          ≤ ((∑ w : Fin n, s.estimated w) - s.estimated u + Δ) +
              8 * Δ * (s.counterRepairs : ℝ) := add_le_add hsum_est le_rfl
        _ ≤ (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) + Δ := by linarith
        _ ≤ Δ * (s.refreshes : ℝ) + Δ := add_le_add hs_inv le_rfl
        _ = Δ * ((s.refreshes : ℝ) + 1) := by ring
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hu : 8 * Δ ≤ s.estimated u := hcost rfl
      calc
        (∑ w : Fin n,
          (match incidentDraw (incident s.live u.val) x with
          | none => Function.update s.estimated u 0
          | some e =>
            fun w => Function.update s.estimated u 0 w +
              if w.val = (if e.u = u.val then e.v else e.u)
              then ((incident s.live u.val).length : ℝ) else 0) w) +
            8 * Δ * ((s.counterRepairs : ℝ) + 1)
          ≤ ((∑ w : Fin n, s.estimated w) - s.estimated u + Δ) +
              8 * Δ * ((s.counterRepairs : ℝ) + 1) := add_le_add hsum_est le_rfl
        _ ≤ (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) + Δ := by linarith
        _ ≤ Δ * (s.refreshes : ℝ) + Δ := add_le_add hs_inv le_rfl
        _ = Δ * ((s.refreshes : ℝ) + 1) := by ring

private lemma refreshRun_invariant (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    let Δ := initialMaxDegree n G
    s.live.Sublist G ∧
      (∀ w : Fin n, 0 ≤ s.estimated w) ∧
      (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) ≤ Δ * (s.refreshes : ℝ) := by
  have hG : ValidGraph n G := hctx.1
  have hw : ∀ e ∈ G, e.weight = 1 := hctx.2.1
  have hΔ : 0 ≤ initialMaxDegree n G := le_of_lt hctx.2.2.2.2.2.2.1
  have hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G :=
    incident_length_le_initialMaxDegree n G hG hw
  induction i with
  | zero =>
    simp [refreshRun]
  | succ i ih =>
    rcases ih with ⟨ih_live, ih_nonneg, ih_inv⟩
    dsimp only [refreshRun]
    set s := refreshRun n G η t false S ω i
    dsimp only [refreshStep]
    by_cases hstop : s.stopped = true
    · simp [hstop, ih_live, ih_nonneg, ih_inv]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        simp [ih_live, ih_nonneg, ih_inv]
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only
          refine contract_invariant G (initialMaxDegree n G) hΔ hinc u true (ω i) s
            ih_live ih_nonneg ih_inv ?_
          intro _
          have hmem : u ∈ (List.finRange n).filter
              (fun u => 8 * initialMaxDegree n G ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u) := by
            have := List.mem_of_mem_head? hcc
            simpa [counterChoice] using this
          have hf := (List.mem_filter.mp hmem).2
          simp only [decide_eq_true_eq] at hf
          exact hf.1
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only
            exact contract_invariant G (initialMaxDegree n G) hΔ hinc u false (ω i) s
              ih_live ih_nonneg ih_inv (by intro h; cases h)
          | none =>
            dsimp only
            split_ifs with hdel
            · exact ⟨ih_live, ih_nonneg, ih_inv⟩
            · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                  s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
              | mk fst snd =>
                cases fst with
                | nil => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                | cons a as =>
                  cases a with
                  | zero => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                  | succ k =>
                    cases k with
                    | succ _ => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                    | zero =>
                      cases as with
                      | nil => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                      | cons id bs =>
                        cases bs with
                        | cons _ _ => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                        | nil =>
                          cases snd with
                          | cons _ _ => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                          | nil =>
                            simp only [Nat.zero_add]
                            cases hfind : s.live.find? (fun e => e.id = id) with
                            | none => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                            | some e =>
                              dsimp only
                              split_ifs with hu
                              · have hs'_live : (s.live.filter (fun e => e.id ≠ id)).Sublist G :=
                                  (List.filter_sublist).trans ih_live
                                let s' : RefreshState n := { s with live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1, history := (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]) ++ [1, id], s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) }
                                exact contract_invariant G (initialMaxDegree n G) hΔ hinc
                                  ⟨e.u, hu⟩ false (ω i) s'
                                  hs'_live ih_nonneg ih_inv (by intro h; cases h)
                              · exact ⟨ih_live, ih_nonneg, ih_inv⟩

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    8 * ((refreshRun n G η t false S ω i).counterRepairs : ℝ) ≤ (refreshRun n G η t false S ω i).refreshes := by
  have hinv := refreshRun_invariant n G η t hctx S ω i
  rcases hinv with ⟨_, hnonneg, hpot⟩
  have hsum : 0 ≤ ∑ w : Fin n, (refreshRun n G η t false S ω i).estimated w :=
    Finset.sum_nonneg fun w _ => hnonneg w
  have hΔ : 0 < initialMaxDegree n G := hctx.2.2.2.2.2.2.1
  have hmul : initialMaxDegree n G * (8 * ((refreshRun n G η t false S ω i).counterRepairs : ℝ)) ≤
      initialMaxDegree n G * ((refreshRun n G η t false S ω i).refreshes : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left hmul hΔ
