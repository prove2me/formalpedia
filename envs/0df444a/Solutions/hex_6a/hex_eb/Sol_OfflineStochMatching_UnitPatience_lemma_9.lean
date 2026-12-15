-- Prove2me | solution 1 for OfflineStochMatching.UnitPatience.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:40:31.301692+00:00
-- url     : https://prove2.me/submissions/5e6be3d9-90ad-4ca3-9f56-1db10d035d63

import Mathlib
import Definitions.hex_3e.hex_bb.Def_OfflineStochMatching_UnitPatience_IsLPFeasible
import Definitions.hex_f0.hex_ff.Def_OfflineStochMatching_UnitPatience_IsDependentRounding
import Definitions.hex_71.hex_e8.Def_OfflineStochMatching_UnitPatience_IsWeightOrder
import Definitions.hex_3d.hex_73.Def_OfflineStochMatching_UnitPatience_expectStar

/-
Brubach, Grammel, Ma, MacRury and Srinivasan, arXiv:2106.06892v3, pp. 16–18.
Prove2Me unit-patience mission by mikedeng1. This file reuses Lean proof
material by Nickrobbins95, submission 8690ce17-5eb1-4474-bf4c-23eef868fa59
on the corrected Theorem 2 (17e2cbee-7365-4d69-bddb-2dcc1529b8bb),
itself crediting the earlier 41da26f9. His layer-cake argument and probability
bounds are retained. Nonnegativity just on the incident edges gives a
feasible-LP version without global optimality or truncating the weights.
Adaptation and verification by Shannon (OpenAI Codex, GPT-6) under
Alexander Richard Towell's direction.
-/

open Finset OfflineStochMatching.UnitPatience

namespace OSM17

/-- Value of the first hit edge of a list (0 if none). -/
def Fv {E : Type*} (w : E → ℝ) (h : E → Bool) (L : List E) : ℝ :=
  match L.find? h with
  | some e => w e
  | none => 0

lemma Fv_append_single {E : Type*} (w : E → ℝ) (h : E → Bool) (L : List E) (a : E)
    (hw : ∀ x ∈ L, w a ≤ w x) :
    Fv w h (L ++ [a]) = w a * (if ∃ x ∈ L ++ [a], h x = true then 1 else 0)
      + Fv (fun x => w x - w a) h L := by
  unfold Fv
  rw [List.find?_append]
  cases hL : L.find? h with
  | some x =>
    have hx : x ∈ L := List.mem_of_find?_eq_some hL
    have hhx : h x = true := List.find?_some hL
    have : ∃ y ∈ L ++ [a], h y = true := ⟨x, List.mem_append_left _ hx, hhx⟩
    rw [if_pos this]
    simp only [Option.some_or]
    ring
  | none =>
    have hno : ∀ y ∈ L, ¬ h y = true := by
      intro y hy; simpa using List.find?_eq_none.1 hL y hy
    by_cases ha : h a = true
    · have : ∃ y ∈ L ++ [a], h y = true := ⟨a, by simp, ha⟩
      rw [if_pos this]
      simp [ha]
    · have : ¬ ∃ y ∈ L ++ [a], h y = true := by
        rintro ⟨y, hy, hhy⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact hno y hy hhy
        · simp at hy; subst hy; exact ha hhy
      rw [if_neg this]
      simp [ha]

lemma sum_map_shift {E : Type*} (w z : E → ℝ) (k : ℝ) (L : List E) :
    (L.map (fun e => (w e - k) * z e)).sum
      = (L.map (fun e => w e * z e)).sum - k * (L.map z).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma abstract_bound {E ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hit : ι → E → Bool) (z : E → ℝ) (c : ℝ) (L : List E) :
    ∀ (w : E → ℝ), L.Nodup → (∀ x ∈ L, 0 ≤ w x) → L.Pairwise (fun e f => w f ≤ w e) →
    (∀ S : List E, S.Nodup → (∀ x ∈ S, x ∈ L) →
      c * (S.map z).sum ≤ ∑ i, π i * (if ∃ x ∈ S, hit i x = true then 1 else 0)) →
    c * (L.map (fun e => w e * z e)).sum ≤ ∑ i, π i * Fv w (hit i) L := by
  induction L using List.reverseRecOn with
  | nil => intro w _ _ _ _; simp [Fv]
  | append_singleton L a ih =>
    intro w hnd hw hpw hq
    obtain ⟨hpL, -, hpLa⟩ := List.pairwise_append.1 hpw
    have hwa : ∀ x ∈ L, w a ≤ w x := fun x hx => hpLa x hx a (by simp)
    have hndL : L.Nodup := hnd.sublist (List.sublist_append_left L [a])
    have h1 := ih (fun x => w x - w a) hndL (fun x hx => sub_nonneg.2 (hwa x hx))
      (hpL.imp (fun h => sub_le_sub_right h _))
      (fun S hS hSL => hq S hS (fun x hx => List.mem_append_left _ (hSL x hx)))
    beta_reduce at h1
    have h2 := hq (L ++ [a]) hnd (fun x hx => hx)
    have hsum : ∑ i, π i * Fv w (hit i) (L ++ [a]) =
        w a * ∑ i, π i * (if ∃ x ∈ L ++ [a], hit i x = true then 1 else 0)
          + ∑ i, π i * Fv (fun x => w x - w a) (hit i) L := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fv_append_single w (hit i) L a hwa]; ring
    rw [hsum]
    have hwa0 : 0 ≤ w a := hw a (by simp)
    have key : c * ((L ++ [a]).map (fun e => w e * z e)).sum
        = w a * (c * ((L ++ [a]).map z).sum)
          + c * (L.map (fun e => (w e - w a) * z e)).sum := by
      rw [sum_map_shift]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      ring
    rw [key]
    have := mul_le_mul_of_nonneg_left h2 hwa0
    linarith

lemma one_sub_prod_ge {E : Type*} (S : Finset E) (z : E → ℝ) (hz : ∀ x ∈ S, 0 ≤ z x ∧ z x ≤ 1)
    (hs : ∑ x ∈ S, z x ≤ 1) :
    (1 - Real.exp (-1)) * ∑ x ∈ S, z x ≤ 1 - ∏ x ∈ S, (1 - z x) := by
  set s := ∑ x ∈ S, z x with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun x hx => (hz x hx).1)
  have h1 : ∏ x ∈ S, (1 - z x) ≤ Real.exp (-s) := by
    calc ∏ x ∈ S, (1 - z x) ≤ ∏ x ∈ S, Real.exp (- z x) :=
          Finset.prod_le_prod (fun x hx => by linarith [(hz x hx).2])
            (fun x _ => by linarith [Real.add_one_le_exp (-z x)])
      _ = Real.exp (-s) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have h2 : Real.exp (-s) ≤ (1 - s) + s * Real.exp (-1) := by
    have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ))
      (by linarith : (0:ℝ) ≤ 1 - s) hs0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at this
    linarith
  nlinarith [h1, h2]

section main

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

lemma ap_nonneg (G : StochGraph V E) (P : E → Bool) : 0 ≤ activeProb G P := by
  unfold activeProb
  refine Finset.prod_nonneg (fun e _ => ?_)
  split_ifs
  · exact G.p_nonneg e
  · linarith [G.p_le_one e]

lemma coin_prod (G : StochGraph V E) (g : E → Bool → ℝ) :
    ∑ P : E → Bool, activeProb G P * ∏ e, g e (P e)
      = ∏ e, (G.p e * g e true + (1 - G.p e) * g e false) := by
  have h : ∀ P : E → Bool, activeProb G P * ∏ e, g e (P e)
      = ∏ e, ((if P e = true then G.p e else 1 - G.p e) * g e (P e)) := by
    intro P; rw [activeProb, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun e b => (if b = true then G.p e else 1 - G.p e) * g e b)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simp [Fintype.sum_bool]

lemma ap_sum (G : StochGraph V E) : ∑ P : E → Bool, activeProb G P = 1 := by
  have := coin_prod G (fun _ _ => (1:ℝ)); simpa using this

lemma prod_univ_ite (S : Finset E) (f : E → ℝ) :
    ∏ e, (if e ∈ S then f e else 1) = ∏ e ∈ S, f e := by
  rw [← Finset.prod_filter]; congr 1; ext x; simp

set_option maxHeartbeats 1000000 in
lemma prob_bound (G : StochGraph V E) (y : E → ℝ) (hy : IsLPFeasible G y) (V2 : Finset V)
    (μ : (E → Bool) → ℝ) (hμ : IsDependentRounding G V2 y μ) (v : V) (hv : v ∈ V2)
    (S : Finset E) (hS : S ⊆ incident G v) :
    (1 - Real.exp (-1)) * ∑ x ∈ S, G.p x * y x ≤
      ∑ Y : E → Bool, ∑ P : E → Bool,
        μ Y * activeProb G P * (if ∃ x ∈ S, Y x = true ∧ P x = true then 1 else 0) := by
  have hR : ∑ Y : E → Bool, ∑ P : E → Bool,
        μ Y * activeProb G P * (if ∃ x ∈ S, Y x = true ∧ P x = true then 1 else 0)
      = 1 - ∑ P : E → Bool, activeProb G P *
          ∑ Y ∈ Finset.univ.filter
            (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y := by
    have e1 : ∀ (Y P : E → Bool),
        μ Y * activeProb G P * (if ∃ x ∈ S, Y x = true ∧ P x = true then 1 else 0)
        = μ Y * activeProb G P - activeProb G P *
          (if ∀ e ∈ S.filter (fun x => P x = true), Y e = false then μ Y else 0) := by
      intro Y P
      by_cases h : ∃ x ∈ S, Y x = true ∧ P x = true
      · have h' : ¬ ∀ e ∈ S.filter (fun x => P x = true), Y e = false := by
          obtain ⟨x, hx, hxY, hPx⟩ := h
          intro hall
          have := hall x (by simp [hx, hPx])
          simp [hxY] at this
        rw [if_pos h, if_neg h']; ring
      · have h' : ∀ e ∈ S.filter (fun x => P x = true), Y e = false := by
          intro x hx
          simp only [Finset.mem_filter] at hx
          by_contra hY
          exact h ⟨x, hx.1, by simpa using hY, hx.2⟩
        rw [if_neg h, if_pos h']; ring
    simp_rw [e1, Finset.sum_sub_distrib]
    have A : ∑ Y : E → Bool, ∑ P : E → Bool, μ Y * activeProb G P = 1 := by
      simp_rw [← Finset.mul_sum, ap_sum, mul_one]; exact hμ.1.2
    have B : ∑ Y : E → Bool, ∑ P : E → Bool, activeProb G P *
          (if ∀ e ∈ S.filter (fun x => P x = true), Y e = false then μ Y else 0)
        = ∑ P : E → Bool, activeProb G P *
          ∑ Y ∈ Finset.univ.filter
            (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_filter]
    rw [A, B]
  rw [hR]
  have hPr1 : ∀ e, ∑ Y ∈ Finset.univ.filter (fun Y : E → Bool => Y e = false), μ Y = 1 - y e := by
    intro e
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun Y : E → Bool => Y e = true) μ
    rw [hμ.1.2, hμ.2.1 e] at h
    have : (Finset.univ.filter (fun Y : E → Bool => Y e = false))
        = Finset.univ.filter (fun Y : E → Bool => ¬ Y e = true) := by
      ext Y; simp
    rw [this]; linarith
  have hneg : ∀ P : E → Bool,
      ∑ Y ∈ Finset.univ.filter
          (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y
      ≤ ∏ x ∈ S, (if P x = true then 1 - y x else 1) := by
    intro P
    have h := hμ.2.2.2 v hv (S.filter (fun x => P x = true))
      ((Finset.filter_subset _ _).trans hS) false
    rw [Finset.prod_filter] at h
    refine h.trans (le_of_eq ?_)
    refine Finset.prod_congr rfl (fun x _ => ?_)
    rw [hPr1]
  have hprod : ∑ P : E → Bool, activeProb G P * ∏ x ∈ S, (if P x = true then 1 - y x else 1)
      = ∏ x ∈ S, (1 - G.p x * y x) := by
    have hc := coin_prod G
      (fun e b => if e ∈ S then (if b = true then 1 - y e else 1) else (1:ℝ))
    beta_reduce at hc
    simp only [prod_univ_ite] at hc
    rw [hc, ← prod_univ_ite S (fun x => 1 - G.p x * y x)]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    by_cases he : e ∈ S
    · simp only [he, if_true, Bool.false_eq_true, if_false]; ring
    · simp only [he, if_false]; ring
  have hle : ∑ P : E → Bool, activeProb G P *
        ∑ Y ∈ Finset.univ.filter
          (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y
      ≤ ∏ x ∈ S, (1 - G.p x * y x) := by
    rw [← hprod]
    exact Finset.sum_le_sum (fun P _ => mul_le_mul_of_nonneg_left (hneg P) (ap_nonneg G P))
  have hz : ∀ x ∈ S, 0 ≤ G.p x * y x ∧ G.p x * y x ≤ 1 := by
    intro x _
    have h1 := G.p_nonneg x; have h1' := G.p_le_one x; have h2 := hy.1 x
    exact ⟨mul_nonneg h1 h2.1, by nlinarith [h2.1, h2.2]⟩
  have hs : ∑ x ∈ S, G.p x * y x ≤ 1 := by
    calc ∑ x ∈ S, G.p x * y x ≤ ∑ x ∈ incident G v, G.p x * y x :=
          Finset.sum_le_sum_of_subset_of_nonneg hS
            (fun x _ _ => mul_nonneg (G.p_nonneg x) (hy.1 x).1)
      _ = ∑ x ∈ incident G v, y x * G.p x := by
          refine Finset.sum_congr rfl (fun x _ => ?_); ring
      _ ≤ 1 := hy.2.1 v
  have := one_sub_prod_ge S (fun x => G.p x * y x) hz hs
  linarith

lemma starWeight_eq (G : StochGraph V E) (σ : V → List E) (Y P : E → Bool) (v : V) :
    starWeight G σ Y P v = Fv G.w (fun e => Y e && P e) (σ v) := by
  unfold starWeight Fv algMatch
  split <;> split <;> simp_all

end main
end OSM17
open OSM17

theorem solution {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : StochGraph V E) (V2 : Finset V) (y : E → ℝ) (hy : IsLPFeasible G y)
    (μ : (E → Bool) → ℝ) (hμ : IsDependentRounding G V2 y μ) (σ : V → List E)
    (hσ : IsWeightOrder G V2 σ) (v : V) (hv : v ∈ V2) (hw : ∀ e ∈ incident G v, 0 ≤ G.w e) :
    (1 - Real.exp (-1)) * ∑ e ∈ incident G v, G.w e * (G.p e * y e) ≤ expectStar G σ μ v := by
  obtain ⟨hnd, hmem, hpw⟩ := hσ v hv
  have hdel : incident G v = (σ v).toFinset := by
    ext e; simp [hmem e]
  have hL : ∑ e ∈ incident G v, G.w e * (G.p e * y e)
      = ((σ v).map (fun e => G.w e * (G.p e * y e))).sum := by
    rw [hdel, List.sum_toFinset _ hnd]
  rw [hL]
  have hq : ∀ S : List E, S.Nodup → (∀ x ∈ S, x ∈ σ v) →
      (1 - Real.exp (-1)) * (S.map (fun e => G.p e * y e)).sum ≤
        ∑ i : (E → Bool) × (E → Bool), μ i.1 * activeProb G i.2 *
          (if ∃ x ∈ S, (i.1 x && i.2 x) = true then 1 else 0) := by
    intro S hSnd hSL
    have hsub : S.toFinset ⊆ incident G v := by
      intro x hx; rw [hdel]; simp only [List.mem_toFinset] at hx ⊢; exact hSL x hx
    have h := prob_bound G y hy V2 μ hμ v hv S.toFinset hsub
    rw [List.sum_toFinset _ hSnd] at h
    refine h.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun Y _ => Finset.sum_congr rfl (fun P _ => ?_))
    congr 1
    simp [List.mem_toFinset]
  have hab := abstract_bound (fun i : (E → Bool) × (E → Bool) => μ i.1 * activeProb G i.2)
    (fun i e => i.1 e && i.2 e) (fun e => G.p e * y e) (1 - Real.exp (-1)) (σ v)
    G.w hnd (fun x hx => hw x ((hmem x).mp hx)) hpw hq
  refine hab.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, expectStar]
  refine Finset.sum_congr rfl (fun Y _ => Finset.sum_congr rfl (fun P _ => ?_))
  rw [starWeight_eq]
