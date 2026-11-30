-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.NetEOL.lag_nash
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:06.996942+00:00
-- url     : https://prove2.me/submissions/5678ff8d-9d0f-4483-b6cb-7f11196d0b76

import Mathlib
import Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL
import Theorems.hex_6c.hex_4a.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_sparse_nash_iff

open Finset

namespace NetworkEquilibriumCLS.LinearNash.NetEOL.LNAux

def lagE (G : Network) : Fin (G.players * G.edges + G.players * G.vertices) ≃
    (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

theorem lagCoord_eq (G : Network) (k) : lagCoord G k = lagE G k := rfl

theorem lagE_symm_inl (G : Network) (i e) : (lagE G).symm (Sum.inl (i, e)) = lxIdx G i e := rfl
theorem lagE_symm_inr (G : Network) (i v) : (lagE G).symm (Sum.inr (i, v)) = pIdx G i v := rfl
theorem lagE_lx (G : Network) (i e) : lagE G (lxIdx G i e) = Sum.inl (i, e) := by
  rw [← lagE_symm_inl, Equiv.apply_symm_apply]
theorem lagE_p (G : Network) (i v) : lagE G (pIdx G i v) = Sum.inr (i, v) := by
  rw [← lagE_symm_inr, Equiv.apply_symm_apply]

theorem sum_lag (G : Network) (f : Fin (G.players * G.edges + G.players * G.vertices) → ℝ) :
    ∑ k, f k = ∑ i, ∑ e, f (lxIdx G i e) + ∑ i, ∑ v, f (pIdx G i v) := by
  rw [← Equiv.sum_comp (lagE G).symm f, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rfl

theorem grad_x (G : Network) (B : ℚ) (w : Fin (G.players * G.edges + G.players * G.vertices) → ℝ)
    (i : Fin G.players) (e : Fin G.edges) :
    sourceGradient (lagQuad G B) w (lxIdx G i e) =
      (G.alpha e : ℝ) * (1 + ∑ j ∈ univ.erase i, w (lxIdx G j e)) +
        ∑ v, (inc G v e : ℝ) * (B * (2 * w (pIdx G i v) - 1)) := by
  unfold sourceGradient
  rw [sum_lag]
  simp only [lagQuad, lagCoord_eq, lagE_lx, lagE_p, lagQS, lagCS, phiQ]
  have h1 : ∑ j, ∑ e', ((if e = e' ∧ i ≠ j then G.alpha e else 0 : ℚ) : ℝ) * w (lxIdx G j e') =
      ∑ j ∈ univ.erase i, (G.alpha e : ℝ) * w (lxIdx G j e) := by
    rw [← Finset.sum_erase_add _ _ (mem_univ i)]
    simp only [ne_eq, not_true_eq_false, and_false, if_false, Rat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
    rw [Finset.sum_eq_single e]
    · simp [hji]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have h2 : ∑ j, ∑ v, ((if i = j then 2 * B * inc G v e else 0 : ℚ) : ℝ) * w (pIdx G j v) =
      ∑ v, 2 * (B : ℝ) * inc G v e * w (pIdx G i v) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [h1, h2]
  push_cast
  rw [mul_add, mul_one, Finset.mul_sum]
  have h3 : ∑ v, (inc G v e : ℝ) * (B * (2 * w (pIdx G i v) - 1)) =
      ∑ v, 2 * (B : ℝ) * inc G v e * w (pIdx G i v) - ∑ v, (B : ℝ) * inc G v e := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro v _; ring
  rw [h3, Finset.mul_sum]; ring

theorem grad_p (G : Network) (B : ℚ) (w : Fin (G.players * G.edges + G.players * G.vertices) → ℝ)
    (i : Fin G.players) (v : Fin G.vertices) :
    sourceGradient (lagQuad G B) w (pIdx G i v) =
      2 * B * (∑ e, (inc G v e : ℝ) * w (lxIdx G i e) - dem G i v) := by
  unfold sourceGradient
  rw [sum_lag]
  simp only [lagQuad, lagCoord_eq, lagE_lx, lagE_p, lagQS, lagCS]
  have h2 : ∑ j, ∑ e, ((if j = i then 2 * B * inc G v e else 0 : ℚ) : ℝ) * w (lxIdx G j e) =
      ∑ e, 2 * (B : ℝ) * inc G v e * w (lxIdx G i e) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h2]
  push_cast
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro e _; ring

end NetworkEquilibriumCLS.LinearNash.NetEOL.LNAux


open Finset

namespace NetworkEquilibriumCLS.LinearNash.NetEOL.LNAux

theorem path_aux {V E : Type} (tl hd : E → V) (f : V → ℝ) :
    ∀ (es : List E) (vs : List V), vs.Nodup → vs.length = es.length + 1 →
      (∀ j : Fin es.length, vs[j.val]? = some (tl es[j.val]) ∧ vs[j.val + 1]? = some (hd es[j.val])) →
      es.Nodup ∧ ∀ a b, vs.head? = some a → vs.getLast? = some b →
        (es.map fun e => f (tl e) - f (hd e)).sum = f a - f b := by
  intro es
  induction es with
  | nil =>
    intro vs _ hl _
    refine ⟨List.nodup_nil, ?_⟩
    intro a b ha hb
    match vs, hl with
    | [c], _ => simp at ha hb; subst ha; subst hb; simp
  | cons e es ih =>
    intro vs hnd hl hj
    match vs, hl, hnd with
    | v0 :: vs', hl', hnd' =>
      have hl2 : vs'.length = es.length + 1 := by simpa using hl'
      have hj' : ∀ j : Fin es.length, vs'[j.val]? = some (tl es[j.val]) ∧
          vs'[j.val + 1]? = some (hd es[j.val]) := by
        intro j
        have := hj ⟨j.val + 1, by simp⟩
        simpa using this
      have h0 := hj ⟨0, by simp⟩
      simp only [List.getElem?_cons_zero, List.getElem_cons_zero, Option.some.injEq,
        zero_add, List.getElem?_cons_succ] at h0
      obtain ⟨hv0, hv1⟩ := h0
      have hnd2 : vs'.Nodup := (List.nodup_cons.mp hnd').2
      have hnot : v0 ∉ vs' := (List.nodup_cons.mp hnd').1
      obtain ⟨ihn, ihs⟩ := ih vs' hnd2 hl2 hj'
      refine ⟨List.nodup_cons.mpr ⟨?_, ihn⟩, ?_⟩
      · intro hmem
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
        have := (hj' ⟨k, hk⟩).1
        apply hnot
        rw [hv0]
        exact List.mem_of_getElem? this
      · intro a b ha hb
        simp only [List.head?_cons, Option.some.injEq] at ha
        have hne : vs' ≠ [] := by intro h; rw [h] at hl2; simp at hl2
        have hb' : vs'.getLast? = some b := by
          rw [List.getLast?_cons] at hb
          rcases hlast : vs'.getLast? with _ | c
          · simp [List.getLast?_eq_none_iff] at hlast; exact absurd hlast hne
          · rw [hlast] at hb; simpa using hb
        have hh : vs'.head? = some (hd e) := by
          rw [List.head?_eq_getElem?]; exact hv1
        rw [List.map_cons, List.sum_cons, ihs _ _ hh hb', ← ha, hv0]
        ring

theorem isPath_props (G : Network) (i : Fin G.players) (es : List (Fin G.edges))
    (h : IsPath G i es) (f : Fin G.vertices → ℝ) :
    es.Nodup ∧ (es.map fun e => f (G.tail e) - f (G.head e)).sum = f (G.source i) - f (G.sink i) := by
  obtain ⟨vs, hnd, hl, hh, hlast, hj⟩ := h
  obtain ⟨h1, h2⟩ := path_aux G.tail G.head f es vs hnd hl hj
  exact ⟨h1, h2 _ _ hh hlast⟩

theorem sum_ite_list {E : Type} [Fintype E] [DecidableEq E] (es : List E) (hnd : es.Nodup)
    (g : E → ℝ) : ∑ e, (if e ∈ es then g e else 0) = (es.map g).sum := by
  rw [← List.sum_toFinset g hnd, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem inc_pot (G : Network) (e : Fin G.edges) (π : Fin G.vertices → ℝ) :
    ∑ v, (inc G v e : ℝ) * π v = π (G.tail e) - π (G.head e) := by
  simp only [inc, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem dem_pot (G : Network) (i : Fin G.players) (π : Fin G.vertices → ℝ) :
    ∑ v, π v * (dem G i v : ℝ) = π (G.source i) - π (G.sink i) := by
  simp only [dem, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

noncomputable def cR (G : Network) (W : Fin (G.players * G.edges + G.players * G.vertices) → ℝ)
    (i : Fin G.players) (e : Fin G.edges) : ℝ :=
  (G.alpha e : ℝ) * (1 + ∑ j ∈ univ.erase i, W (lxIdx G j e))

theorem flow_cons (G : Network) (B : ℚ) (hB : 0 < B)
    (W : Fin (G.players * G.edges + G.players * G.vertices) → ℝ)
    (hw : QuadraticKKT (lagQuad G B) W)
    (hint : ∀ i v, 0 < W (pIdx G i v) ∧ W (pIdx G i v) < 1) (i : Fin G.players) (v : Fin G.vertices) :
    ∑ e, (inc G v e : ℝ) * W (lxIdx G i e) = dem G i v := by
  obtain ⟨-, hs⟩ := hw
  obtain ⟨h1, h2⟩ := hs (pIdx G i v)
  have a1 := h1 (hint i v).1
  have a2 := h2 (hint i v).2
  rw [grad_p] at a1 a2
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have : 2 * (B : ℝ) * (∑ e, (inc G v e : ℝ) * W (lxIdx G i e) - dem G i v) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left (by positivity)
  linarith

theorem path_cost_ge (G : Network) (B : ℚ) (hB : 0 < B)
    (W : Fin (G.players * G.edges + G.players * G.vertices) → ℝ)
    (hw : QuadraticKKT (lagQuad G B) W)
    (hint : ∀ i v, 0 < W (pIdx G i v) ∧ W (pIdx G i v) < 1) (i : Fin G.players)
    (es : List (Fin G.edges)) (hp : IsPath G i es) :
    ∑ e, cR G W i e * W (lxIdx G i e) ≤ (es.map (cR G W i)).sum := by
  set π : Fin G.vertices → ℝ := fun v => B * (2 * W (pIdx G i v) - 1) with hπ
  obtain ⟨hnd, htel⟩ := isPath_props G i es hp π
  have hcube := hw.1
  have hs := hw.2
  set r : Fin G.edges → ℝ := fun e => sourceGradient (lagQuad G B) W (lxIdx G i e) with hr
  have hr' : ∀ e, r e = cR G W i e + (π (G.tail e) - π (G.head e)) := by
    intro e; rw [hr]; dsimp only; rw [grad_x, ← inc_pot]; rfl
  have term : ∀ e, r e * W (lxIdx G i e) ≤ r e * (if e ∈ es then 1 else 0) := by
    intro e
    obtain ⟨c0, c1⟩ := hcube (lxIdx G i e)
    obtain ⟨k1, k2⟩ := hs (lxIdx G i e)
    split_ifs with he
    · rcases lt_or_eq_of_le c1 with h | h
      · have := k2 h; simp only [neg_zero] at this; nlinarith
      · rw [h]
    · rcases lt_or_eq_of_le c0 with h | h
      · have := k1 h; nlinarith
      · rw [← h]; try simp
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ univ) => term e)
  have hR : ∑ e, r e * (if e ∈ es then (1:ℝ) else 0) = (es.map r).sum := by
    rw [← sum_ite_list es hnd r]; apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
  have hL : ∑ e, r e * W (lxIdx G i e) =
      ∑ e, cR G W i e * W (lxIdx G i e) + (π (G.source i) - π (G.sink i)) := by
    simp_rw [hr', add_mul, Finset.sum_add_distrib]
    congr 1
    rw [← dem_pot]
    simp_rw [← inc_pot, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [← flow_cons G B hB W hw hint i v, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _; ring
  have hRR : (es.map r).sum = (es.map (cR G W i)).sum + (π (G.source i) - π (G.sink i)) := by
    rw [← htel, ← List.sum_map_add]
    congr 1; apply List.map_congr_left; intro e _; exact hr' e
  linarith

end NetworkEquilibriumCLS.LinearNash.NetEOL.LNAux


open Finset

namespace NetworkEquilibriumCLS.LinearNash.NetEOL.LNAux

theorem eA_val (G : Network) (e : Fin G.edges) : DagCheck.eA (DagCheck.dataOf G) e.val = G.alpha e := by
  simp [DagCheck.eA, DagCheck.dataOf]

theorem filter_eq (l : List (List ℕ × ℚ)) (n : ℕ) :
    ((l.filter (fun en => decide (n ∈ en.1))).map Prod.snd).sum =
      (l.map fun f => if n ∈ f.1 then f.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.filter_cons]
    by_cases h : n ∈ hd.1
    · simp [h, ih]
    · simp [h, ih]

theorem sum_ite_listQ {E : Type} [Fintype E] [DecidableEq E] (es : List E) (hnd : es.Nodup)
    (g : E → ℚ) : ∑ e, (if e ∈ es then g e else 0) = (es.map g).sum := by
  rw [← List.sum_toFinset g hnd, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem dc {E : ℕ} (l : List (List ℕ × ℚ))
    (hl : ∀ en ∈ l, ∃ ps : List (Fin E), ps.Nodup ∧ ps.map Fin.val = en.1)
    (g : Fin E → ℚ) (gN : ℕ → ℚ) (hg : ∀ e : Fin E, gN e.val = g e) :
    (l.map fun en => en.2 * (en.1.map gN).sum).sum =
      ∑ e, g e * (l.map fun f => if e.val ∈ f.1 then f.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ih (fun en h => hl en (List.mem_cons_of_mem _ h))]
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    congr 1
    obtain ⟨ps, hnd, hps⟩ := hl hd List.mem_cons_self
    rw [← hps, List.map_map]
    have : (ps.map (gN ∘ Fin.val)).sum = (ps.map g).sum := by
      congr 1; apply List.map_congr_left; intro e _; exact hg e
    rw [this, ← sum_ite_listQ ps hnd, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    have hm : (e.val ∈ ps.map Fin.val) ↔ e ∈ ps := by
      simp [List.mem_map, Fin.val_inj]
    by_cases h : e ∈ ps
    · rw [if_pos h, if_pos (hm.mpr h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (hm.mp h'))]; ring

theorem castL {α : Type} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map (fun x => (f x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih]

end NetworkEquilibriumCLS.LinearNash.NetEOL.LNAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.NetEOL
  NetworkEquilibriumCLS.LinearNash.NetEOL.LNAux in
theorem solution (G : Network) (hG : NetworkValid G) (B : ℚ) (hB : 0 < B)
    (w : Fin (G.players * G.edges + G.players * G.vertices) → ℚ)
    (hw : QuadraticKKT (lagQuad G B) (fun k => (w k : ℝ)))
    (hint : ∀ i v, 0 < w (pIdx G i v) ∧ w (pIdx G i v) < 1)
    (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1 ∧
      ∀ e : Fin G.edges,
        (((a i).filter (fun en => decide (e.val ∈ en.1))).map Prod.snd).sum ≤ w (lxIdx G i e)) :
    SparseAnswerValid G a := by
  have hv : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1 :=
    fun i => ⟨(ha i).1, (ha i).2.1⟩
  refine ⟨hv, (DagCheck.sparse_nash_iff G a hv).2 ?_⟩
  set W : Fin (G.players * G.edges + G.players * G.vertices) → ℝ := fun k => (w k : ℝ) with hW
  have hintR : ∀ i v, 0 < W (pIdx G i v) ∧ W (pIdx G i v) < 1 := by
    intro i v; obtain ⟨h1, h2⟩ := hint i v
    exact ⟨by simp only [hW]; exact_mod_cast h1, by simp only [hW]; exact_mod_cast h2⟩
  set sg : Fin G.players → Fin G.edges → ℚ :=
    fun j e => ((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum with hsg
  set cQ : Fin G.players → Fin G.edges → ℚ :=
    fun i e => G.alpha e * (1 + ∑ j ∈ univ.erase i, w (lxIdx G j e)) with hcQ
  have hx0 : ∀ j e, 0 ≤ w (lxIdx G j e) := by
    intro j e; have : (0:ℝ) ≤ (w (lxIdx G j e) : ℝ) := (hw.1 (lxIdx G j e)).1; exact_mod_cast this
  have hα : ∀ e, 0 ≤ G.alpha e := hG.2.2.1
  have hcQ0 : ∀ i e, 0 ≤ cQ i e := by
    intro i e
    exact mul_nonneg (hα e) (by
      have := Finset.sum_nonneg (fun j (_ : j ∈ univ.erase i) => hx0 j e); linarith)
  have hsg0 : ∀ j e, 0 ≤ sg j e := by
    intro j e
    apply List.sum_nonneg
    intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · exact ((ha j).1 f hf).2
    · exact le_refl 0
  have hsgx : ∀ j e, sg j e ≤ w (lxIdx G j e) := by
    intro j e; have := (ha j).2.2 e; rw [LNAux.filter_eq] at this; exact this
  have F1 : ∀ i (es : List (Fin G.edges)), IsPath G i es →
      ∑ e, cQ i e * w (lxIdx G i e) ≤ (es.map (cQ i)).sum := by
    intro i es hp
    have h := path_cost_ge G B hB W hw hintR i es hp
    have e1 : ((∑ e, cQ i e * w (lxIdx G i e) : ℚ) : ℝ) = ∑ e, cR G W i e * W (lxIdx G i e) := by
      push_cast [hcQ, cR, hW]; rfl
    have e2 : (((es.map (cQ i)).sum : ℚ) : ℝ) = (es.map (cR G W i)).sum := by
      rw [castL]; congr 1; apply List.map_congr_left; intro e _
      simp only [hcQ, cR, hW]; push_cast; rfl
    have : ((∑ e, cQ i e * w (lxIdx G i e) : ℚ) : ℝ) ≤ (((es.map (cQ i)).sum : ℚ) : ℝ) := by
      rw [e1, e2]; exact h
    exact_mod_cast this
  have hpaths : ∀ j, ∀ en ∈ a j, ∃ ps : List (Fin G.edges), ps.Nodup ∧ ps.map Fin.val = en.1 ∧
      IsPath G j ps := by
    intro j en hen
    obtain ⟨ps, hps, hp⟩ := ((ha j).1 en hen).1
    exact ⟨ps, (isPath_props G j ps hp (fun _ => 0)).1, hps, hp⟩
  have gN_of : ∀ j (g : Fin G.edges → ℚ),
      (∀ en ∈ a j, ∃ ps : List (Fin G.edges), ps.Nodup ∧ ps.map Fin.val = en.1) := by
    intro j _ en hen
    obtain ⟨ps, h1, h2, -⟩ := hpaths j en hen
    exact ⟨ps, h1, h2⟩
  have K : ∀ j e, G.alpha e * sg j e = G.alpha e * w (lxIdx G j e) := by
    intro j
    set gN : ℕ → ℚ := fun n => if hn : n < G.edges then cQ j ⟨n, hn⟩ else 0 with hgN
    have hg : ∀ e : Fin G.edges, gN e.val = cQ j e := by
      intro e; simp [hgN, e.2]
    have T := dc (a j) (gN_of j (cQ j)) (cQ j) gN hg
    have lower : ∑ e, cQ j e * w (lxIdx G j e) ≤ ((a j).map fun en => en.2 * (en.1.map gN).sum).sum := by
      have h1 : ((a j).map fun en => en.2 * ∑ e, cQ j e * w (lxIdx G j e)).sum ≤
          ((a j).map fun en => en.2 * (en.1.map gN).sum).sum := by
        apply List.sum_le_sum
        intro en hen
        obtain ⟨ps, -, hps, hp⟩ := hpaths j en hen
        apply mul_le_mul_of_nonneg_left _ ((ha j).1 en hen).2
        rw [← hps, List.map_map]
        have : (ps.map (gN ∘ Fin.val)) = ps.map (cQ j) := by
          apply List.map_congr_left; intro e _; exact hg e
        rw [this]; exact F1 j ps hp
      rw [List.sum_map_mul_right, (ha j).2.1, one_mul] at h1
      exact h1
    have upper : ∑ e, cQ j e * sg j e ≤ ∑ e, cQ j e * w (lxIdx G j e) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hsgx j e) (hcQ0 j e))
    have hz : ∑ e, cQ j e * (w (lxIdx G j e) - sg j e) = 0 := by
      have : ∑ e, cQ j e * (w (lxIdx G j e) - sg j e) =
          ∑ e, cQ j e * w (lxIdx G j e) - ∑ e, cQ j e * sg j e := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e _; ring
      rw [this]; rw [T] at lower; linarith
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ =>
      mul_nonneg (hcQ0 j e) (sub_nonneg.mpr (hsgx j e)))).mp hz
    intro e
    have := hz' e (mem_univ e)
    simp only [hcQ] at this
    have hpos : 0 < 1 + ∑ k ∈ univ.erase j, w (lxIdx G k e) := by
      have := Finset.sum_nonneg (fun k (_ : k ∈ univ.erase j) => hx0 k e); linarith
    have : G.alpha e * (w (lxIdx G j e) - sg j e) * (1 + ∑ k ∈ univ.erase j, w (lxIdx G k e)) = 0 := by
      linarith [this]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hcost : ∀ i e, G.alpha e * (1 + ∑ j ∈ univ.erase i, sg j e) = cQ i e := by
    intro i e
    simp only [hcQ, mul_add, mul_one, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro j _; exact K j e
  intro i es hp
  set gN : ℕ → ℚ := fun n => DagCheck.eA (DagCheck.dataOf G) n *
    (1 + ∑ j ∈ univ.erase i, ((a j).map fun f => if n ∈ f.1 then f.2 else 0).sum) with hgN
  have hg : ∀ e : Fin G.edges, gN e.val = cQ i e := by
    intro e; rw [hgN]; dsimp only; rw [eA_val]; exact hcost i e
  have T := dc (a i) (gN_of i (cQ i)) (cQ i) gN hg
  rw [T]
  have hR : (es.map fun e => DagCheck.eA (DagCheck.dataOf G) e.val *
      (1 + ∑ j ∈ univ.erase i, ((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum)).sum =
      (es.map (cQ i)).sum := by
    congr 1; apply List.map_congr_left; intro e _; exact hg e
  rw [hR]
  calc ∑ e, cQ i e * sg i e ≤ ∑ e, cQ i e * w (lxIdx G i e) :=
        Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hsgx i e) (hcQ0 i e))
    _ ≤ _ := F1 i es hp
