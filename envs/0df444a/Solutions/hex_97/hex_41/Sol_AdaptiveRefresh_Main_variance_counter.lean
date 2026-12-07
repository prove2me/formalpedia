-- Prove2me | solution 1 for AdaptiveRefresh.Main.variance_counter
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-07T19:29:10.852245+00:00
-- url     : https://prove2.me/submissions/5c6ed242-7e33-49ad-8aca-a7df9d3a3046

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

private lemma incident_incident_eq_multiplicity {n : ℕ} (L : Graph) {u v : Fin n} (huv : v ≠ u) :
    (incident (incident L u.val) v.val).length = multiplicity L u.val v.val := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h.symm)
  unfold incident AdaptiveRefresh.Main.multiplicity
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases h1 : e.u = u.val <;> by_cases h2 : e.v = u.val <;>
    by_cases h3 : e.u = v.val <;> by_cases h4 : e.v = v.val <;>
    simp_all

private lemma contract_variance_invariant {n : ℕ} (G : Graph) (Δ p : ℝ) (hp : 0 ≤ p⁻¹)
    (hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ Δ)
    (u : Fin n) (isCounter exact : Bool) (x : ℝ) (s : RefreshState n)
    (hs_live : s.live.Sublist G)
    (hs_pend : s.pending = [])
    (hs_var : ∀ v : Fin n, s.variance v + p⁻¹ * ((incident s.pending v.val).length : ℝ) ≤
      p⁻¹ * (s.trueCounter v + Δ)) :
    let s' := contract u isCounter exact x s
    s'.live.Sublist G ∧
      ∀ v : Fin n, s'.variance v + p⁻¹ * ((incident s'.pending v.val).length : ℝ) ≤
        p⁻¹ * (s'.trueCounter v + Δ) := by
  dsimp only [contract]
  refine ⟨hs_live, ?_⟩
  intro v
  by_cases hv : v = u
  · subst hv
    simp only [Function.update_self, ↓reduceIte, zero_add]
    have hsub1 : (incident (incident s.live v.val) v.val).Sublist (incident s.live v.val) :=
      List.filter_sublist
    have hsub2 : (incident s.live v.val).Sublist (incident G v.val) :=
      hs_live.filter _
    have hlen : ((incident (incident s.live v.val) v.val).length : ℝ) ≤ Δ :=
      le_trans (Nat.cast_le.mpr (hsub1.trans hsub2).length_le) (hinc v)
    exact mul_le_mul_of_nonneg_left hlen hp
  · have ihv := hs_var v
    rw [hs_pend] at ihv
    simp only [incident, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at ihv
    simp only [Function.update_of_ne hv, hv, ↓reduceIte]
    rw [incident_incident_eq_multiplicity s.live hv]
    calc
      s.variance v + p⁻¹ * (multiplicity s.live u.val v.val : ℝ)
        ≤ p⁻¹ * (s.trueCounter v + Δ) + p⁻¹ * (multiplicity s.live u.val v.val : ℝ) :=
          add_le_add ihv le_rfl
      _ = p⁻¹ * (s.trueCounter v + (multiplicity s.live u.val v.val : ℝ) + Δ) := by ring

private lemma refreshRun_variance_invariant (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (exact : Bool) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t exact S ω i
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ G.length
    s.live.Sublist G ∧
      ∀ v : Fin n, s.variance v + p⁻¹ * ((incident s.pending v.val).length : ℝ) ≤
        p⁻¹ * (s.trueCounter v + Δ) := by
  have hG : ValidGraph n G := hctx.1
  have hw : ∀ e ∈ G, e.weight = 1 := hctx.2.1
  have hp : 0 ≤ (samplingRate η (initialMaxDegree n G) G.length)⁻¹ :=
    inv_nonneg.mpr (le_of_lt hctx.2.2.2.2.2.2.2.1)
  have hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G :=
    incident_length_le_initialMaxDegree n G hG hw
  induction i with
  | zero =>
    refine ⟨List.Sublist.refl G, ?_⟩
    intro v
    simp only [refreshRun, zero_add]
    exact mul_le_mul_of_nonneg_left (hinc v) hp
  | succ i ih =>
    rcases ih with ⟨ih_live, ih_var⟩
    dsimp only [refreshRun]
    set s := refreshRun n G η t exact S ω i
    dsimp only [refreshStep]
    by_cases hstop : s.stopped = true
    · simp only [hstop, ↓reduceIte]
      exact ⟨ih_live, ih_var⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        refine ⟨ih_live, ?_⟩
        intro v
        have ihv := ih_var v
        rw [hpend] at ihv
        dsimp only
        simp only [incident, List.filter_cons] at ihv ⊢
        have hve' : (v.val = e.u ∨ v.val = e.v) ↔ (e.u = v.val ∨ e.v = v.val) := by
          simp only [eq_comm]
        by_cases hve : e.u = v.val ∨ e.v = v.val
        · simp only [hve, hve', decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one] at ihv ⊢
          linarith
        · simp only [hve, hve', decide_false, Bool.false_eq_true, ↓reduceIte, add_zero] at ihv ⊢
          exact ihv
      | nil =>
        have ih_var_nil : ∀ v : Fin n,
            s.variance v + (samplingRate η (initialMaxDegree n G) G.length)⁻¹ *
              ((incident ([] : Graph) v.val).length : ℝ) ≤
            (samplingRate η (initialMaxDegree n G) G.length)⁻¹ *
              (s.trueCounter v + initialMaxDegree n G) := by
          simpa [hpend] using ih_var
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) exact s with
        | some u =>
          dsimp only
          exact contract_variance_invariant G (initialMaxDegree n G)
            (samplingRate η (initialMaxDegree n G) G.length) hp hinc u true exact (ω i) s
            ih_live hpend ih_var
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only
            exact contract_variance_invariant G (initialMaxDegree n G)
              (samplingRate η (initialMaxDegree n G) G.length) hp hinc u false exact (ω i) s
              ih_live hpend ih_var
          | none =>
            dsimp only
            split_ifs with hdel
            · exact ⟨ih_live, ih_var_nil⟩
            · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                  s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
              | mk fst snd =>
                cases fst with
                | nil => exact ⟨ih_live, ih_var_nil⟩
                | cons a as =>
                  cases a with
                  | zero => exact ⟨ih_live, ih_var_nil⟩
                  | succ k =>
                    cases k with
                    | succ _ => exact ⟨ih_live, ih_var_nil⟩
                    | zero =>
                      cases as with
                      | nil => exact ⟨ih_live, ih_var_nil⟩
                      | cons id bs =>
                        cases bs with
                        | cons _ _ => exact ⟨ih_live, ih_var_nil⟩
                        | nil =>
                          cases snd with
                          | cons _ _ => exact ⟨ih_live, ih_var_nil⟩
                          | nil =>
                            simp only [Nat.zero_add]
                            cases hfind : s.live.find? (fun e => e.id = id) with
                            | none => exact ⟨ih_live, ih_var_nil⟩
                            | some e =>
                              dsimp only
                              split_ifs with hu
                              · have hs'_live : (s.live.filter (fun e => e.id ≠ id)).Sublist G :=
                                  (List.filter_sublist).trans ih_live
                                let s' : RefreshState n := { s with live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1, history := (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]) ++ [1, id], s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) }
                                exact contract_variance_invariant G (initialMaxDegree n G)
                                  (samplingRate η (initialMaxDegree n G) G.length) hp hinc
                                  ⟨e.u, hu⟩ false exact (ω i) s' hs'_live hpend ih_var
                              · exact ⟨ih_live, ih_var_nil⟩

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (exact : Bool) (ω : ℕ → ℝ)
    (i : ℕ) (v : Fin n) :
    (refreshRun n G η t exact S ω i).variance v ≤
      (samplingRate η (initialMaxDegree n G) G.length)⁻¹ *
        ((refreshRun n G η t exact S ω i).trueCounter v + initialMaxDegree n G) := by
  have hinv := (refreshRun_variance_invariant n G η t hctx S exact ω i).2 v
  have hp : 0 ≤ (samplingRate η (initialMaxDegree n G) G.length)⁻¹ :=
    inv_nonneg.mpr (le_of_lt hctx.2.2.2.2.2.2.2.1)
  have hpend : 0 ≤ (samplingRate η (initialMaxDegree n G) G.length)⁻¹ *
      ((incident (refreshRun n G η t exact S ω i).pending v.val).length : ℝ) :=
    mul_nonneg hp (Nat.cast_nonneg _)
  linarith
