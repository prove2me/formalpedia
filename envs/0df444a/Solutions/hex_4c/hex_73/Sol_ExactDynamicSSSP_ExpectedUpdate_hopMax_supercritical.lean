-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.hopMax_supercritical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:19:06.426555+00:00
-- url     : https://prove2.me/submissions/1d986914-830b-4719-8152-ea01e4ff2ab1

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel
import Theorems.hex_21.hex_1b.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_5
import Theorems.hex_ef.hex_59.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_8
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.SUPQ

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ' (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (par x).bind (fun y => anc par y k) := by
  induction k with
  | zero => simp [anc]
  | succ k ih =>
    show (anc par x (k + 1)).bind par = _
    rw [ih]
    cases par x with
    | none => rfl
    | some y => rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (i m : ℕ) :
    anc par x (i + m) = (anc par x i).bind (fun z => anc par z m) := by
  induction m with
  | zero => cases h : anc par x i <;> simp [anc, h]
  | succ m ih =>
    show (anc par x (i + m)).bind par = _
    rw [ih]
    cases h : anc par x i with
    | none => rfl
    | some z => rfl

theorem anc_none_of_source {s : Fin n} {par : Fin n → Option (Fin n)} (hs : par s = none)
    (k : ℕ) : anc par s (k + 1) = none := by
  rw [anc_succ', hs]; rfl

/-- walkWeight of a snoc. -/
theorem walkWeight_snoc (G : WDigraph n) :
    ∀ (l : List (Fin n)) (y x : Fin n),
      G.walkWeight (l ++ [y, x]) = G.walkWeight (l ++ [y]) + G.ewt y x
  | [], y, x => by simp [WDigraph.walkWeight]
  | [a], y, x => by simp [WDigraph.walkWeight]
  | a :: b :: l, y, x => by
    have := walkWeight_snoc G (b :: l) y x
    simp only [List.cons_append] at this ⊢
    rw [WDigraph.walkWeight, WDigraph.walkWeight, this, add_assoc]

/-- The ancestor list `[anc 0, …, anc D]` (all defined). -/
noncomputable def ancList (par : Fin n → Option (Fin n)) (x : Fin n) : ℕ → List (Fin n)
  | 0 => [x]
  | k + 1 => match par x with
    | none => [x]
    | some y => x :: ancList par y k

/-- Structure of the chain of a vertex whose ancestors reach `s` in exactly `D` steps. -/
theorem chain_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (∀ fuel, D ≤ fuel → parentChain par s fuel x = ancList par x D) ∧
      G.IsWalkFrom s x (ancList par x D).reverse ∧
      G.walkWeight (ancList par x D).reverse = G.dist s x ∧
      G.dist s x ≠ ⊤ := by
  intro D
  induction D with
  | zero =>
    intro x hx _
    simp [anc] at hx
    subst hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro fuel _
      cases fuel with
      | zero => simp [parentChain, ancList]
      | succ f => simp [parentChain, ancList]
    · simp [ancList, WDigraph.IsWalkFrom, WDigraph.IsWalk]
    · simp only [ancList, List.reverse_singleton, WDigraph.walkWeight]
      symm
      apply le_antisymm _ (zero_le)
      unfold WDigraph.dist
      exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
    · intro h
      have : G.dist x x ≤ 0 := by
        unfold WDigraph.dist
        exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
      rw [h] at this; exact absurd this (by simp)
  | succ D ih =>
    intro x hx hmin
    have hxs : x ≠ s := by
      intro h; exact hmin 0 (Nat.succ_pos _) (by simp [anc, h])
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hx' : anc par y D = some s := hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨h1, h2, h3, h4⟩ := ih y hx' hmin'
      obtain ⟨w, hw, hd⟩ := hT.tight x y hp
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      -- the list for y ends in y? its reverse starts at s and ends at y
      have hylast : (ancList par y D).reverse.getLast? = some y := h2.2.2
      have hne : (ancList par y D).reverse ≠ [] := h2.1.1
      obtain ⟨L, hL⟩ : ∃ L, (ancList par y D).reverse = L ++ [y] := by
        refine ⟨(ancList par y D).reverse.dropLast, ?_⟩
        have := List.dropLast_append_getLast hne
        rw [List.getLast?_eq_some_getLast hne] at hylast
        have hy : (ancList par y D).reverse.getLast hne = y := Option.some.inj hylast
        rw [hy] at this
        exact this.symm
      have hrev : (ancList par x (D + 1)).reverse = L ++ [y, x] := by
        rw [hl, List.reverse_cons, hL]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro fuel hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        simp only [parentChain, hxs, if_false, hp]
        rw [h1 f (by omega), hl]
      · rw [hrev]
        refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
        · have hc := h2.1.2
          rw [hL] at hc
          have : (L ++ [y, x]) = (L ++ [y]) ++ [x] := by simp
          rw [this, List.isChain_append]
          refine ⟨hc, by simp, ?_⟩
          intro a ha b hb
          simp at hb ha; subst hb; subst ha
          show (G.wt y x).isSome
          rw [hw]; rfl
        · have := h2.2.1
          rw [hL] at this
          rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.head?_append, this]; rfl
      · rw [hrev, walkWeight_snoc, ← hL, h3, hd]
        simp [WDigraph.ewt, hw]
      · rw [hd]; exact ENNReal.add_ne_top.2 ⟨h4, ENNReal.coe_ne_top⟩

/-- Ancestors before the first visit of `s` are distinct. -/
theorem ancList_nodup (s : Fin n) (par : Fin n → Option (Fin n)) (hs : par s = none) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (ancList par x D).Nodup ∧ ∀ k ≤ D, ∃ z, anc par x k = some z ∧ z ∈ ancList par x D := by
  intro D
  induction D with
  | zero =>
    intro x _ _
    refine ⟨by simp [ancList], ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    exact ⟨x, by simp [anc], by simp [ancList]⟩
  | succ D ih =>
    intro x hx hmin
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨hnd, hmem⟩ := ih y hx hmin'
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      refine ⟨?_, ?_⟩
      · rw [hl]
        refine List.nodup_cons.2 ⟨?_, hnd⟩
        -- if x = anc y k for some k ≤ D then the chain from x cycles and never reaches s in time
        intro hxm
        have : ∃ k ≤ D, anc par y k = some x := by
          clear hmem
          -- elements of ancList are ancestors
          have key : ∀ (D : ℕ) (z w : Fin n), w ∈ ancList par z D → ∃ k ≤ D, anc par z k = some w := by
            intro D
            induction D with
            | zero => intro z w hw; simp [ancList] at hw; exact ⟨0, le_refl _, by simp [anc, hw]⟩
            | succ D ih2 =>
              intro z w hw
              cases hz : par z with
              | none => simp [ancList, hz] at hw; exact ⟨0, by omega, by simp [anc, hw]⟩
              | some z' =>
                simp only [ancList, hz, List.mem_cons] at hw
                rcases hw with hw | hw
                · exact ⟨0, by omega, by simp [anc, hw]⟩
                · obtain ⟨k, hk, hk'⟩ := ih2 z' w hw
                  exact ⟨k + 1, by omega, by rw [anc_succ', hz]; exact hk'⟩
          exact key D y x hxm
        obtain ⟨k, hk, hkx⟩ := this
        -- anc x (k+1) = some x, so anc x (D+1) = anc x (D+1 - (k+1)) ... contradiction with minimality
        have hper : anc par x (k + 1) = some x := by rw [anc_succ', hp]; exact hkx
        have hsD : anc par x (D + 1) = some s := by rw [anc_succ', hp]; exact hx
        have : anc par x (D + 1 - (k + 1)) = some s := by
          have e : D + 1 = (k + 1) + (D + 1 - (k + 1)) := by omega
          rw [e, anc_add, hper] at hsD
          simpa using hsD
        exact hmin _ (by omega) this
      · intro k hk
        cases k with
        | zero => exact ⟨x, by simp [anc], by rw [hl]; simp⟩
        | succ k =>
          obtain ⟨z, hz, hzm⟩ := hmem k (by omega)
          exact ⟨z, by rw [anc_succ', hp]; exact hz, by rw [hl]; exact List.mem_cons_of_mem _ hzm⟩

end ExactDynamicSSSP.ExpectedUpdate.SUPQ

namespace ExactDynamicSSSP.ExpectedUpdate.SUPQ
open ExactDynamicSSSP.ExpectedUpdate
variable {n : ℕ}

theorem ancList_length (par : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (ancList par x D).length = D + 1 := by
  intro D
  induction D with
  | zero => intro x _; simp [ancList]
  | succ D ih =>
    intro x hx
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      simp [ancList, hp, ih y hx]

/-- The reported path of a reachable vertex. -/
theorem report_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) (v : Fin n) (hv : G.dist s v ≠ ⊤) :
    G.IsWalkFrom s v (parentChain par s n v).reverse ∧ (parentChain par s n v).reverse.Nodup ∧
      G.walkWeight (parentChain par s n v).reverse = G.dist s v := by
  classical
  have hex : ∃ k, anc par v k = some s := hT.reaches_src v hv
  set D := Nat.find hex with hD
  have hDs : anc par v D = some s := Nat.find_spec hex
  have hmin : ∀ k < D, anc par v k ≠ some s := fun k hk => Nat.find_min hex hk
  obtain ⟨hnd, -⟩ := ancList_nodup s par hT.src_none D v hDs hmin
  have hlen := ancList_length par s D v hDs
  have hDn : D ≤ n := by
    have := hnd.length_le_card
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨h1, h2, h3, -⟩ := chain_facts G s par hT D v hDs hmin
  rw [h1 n hDn]
  exact ⟨h2, List.nodup_reverse.2 hnd, h3⟩

end ExactDynamicSSSP.ExpectedUpdate.SUPQ


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.SUPH

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.SUPQ

variable {n : ℕ}

theorem relaxArc_graph (allowed : Bool) (x y : Fin n)
    (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)) :
    (relaxArc allowed x y acc).1.graph = acc.1.graph := by
  unfold relaxArc; dsimp only; split_ifs <;> rfl

theorem foldl_graph {β : Type} (F : DS n × β → Fin n → DS n × β)
    (hF : ∀ acc y, (F acc y).1.graph = acc.1.graph) :
    ∀ (L : List (Fin n)) (acc : DS n × β), (L.foldl F acc).1.graph = acc.1.graph
  | [], _ => rfl
  | y :: L, acc => by rw [List.foldl_cons, foldl_graph F hF L, hF]

theorem relaxLoop_graph (inc : Bool) (A : Finset (Fin n)) :
    ∀ (fuel : ℕ) (ds : DS n) (S : Finset (Fin n)) (c : ℕ) (P : Finset (Fin n))
      (E : Finset (Fin n × Fin n)), (relaxLoop inc A fuel ds S c P E).ds.graph = ds.graph
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, ds, S, c, P, E => by
    simp only [relaxLoop]
    split
    · rfl
    · rw [relaxLoop_graph, foldl_graph _ (fun acc y => relaxArc_graph _ _ _ _)]

theorem initDS_graph (G : WDigraph n) (s : Fin n) : (initDS G s).ds.graph = G := by
  unfold initDS
  simp only
  rw [relaxLoop_graph]

theorem spt_isSPT (G : WDigraph n) (s : Fin n) : IsSPT G s (spt G s) :=
  (reachable_inv G s (initDS G s).ds ⟨G, [], rfl, initDS_graph G s⟩).2.2.1

theorem walkWeight_prefix (G : WDigraph n) :
    ∀ (p q : List (Fin n)), G.walkWeight p ≤ G.walkWeight (p ++ q)
  | [], _ => by simp [WDigraph.walkWeight]
  | [a], _ => by simp [WDigraph.walkWeight]
  | a :: b :: p, q => by
    simp only [List.cons_append, WDigraph.walkWeight]
    exact add_le_add le_rfl (walkWeight_prefix G (b :: p) q)

/-- Structure of the tree path of a vertex at positive depth. -/
theorem tree_path (s : Fin n) (g : Sample n) (x : Fin n) (h : 1 ≤ hop s g x) :
    ∃ l : List (Fin n), l.Nodup ∧ g.graph.IsWalkFrom s x l ∧ l.length = hop s g x + 1 ∧
      g.graph.walkWeight l = g.graph.dist s x := by
  classical
  set par := spt g.graph s with hpar
  have hT : IsSPT g.graph s par := spt_isSPT g.graph s
  have hhop : hop s g x = sInf {k | anc par x k = some s} := rfl
  by_cases hex : ∃ D, anc par x D = some s
  · have hD : hop s g x = Nat.find hex := by
      rw [hhop]
      exact le_antisymm (Nat.sInf_le (Nat.find_spec hex))
        (le_csInf ⟨_, Nat.find_spec hex⟩ (fun m hm => Nat.find_min' hex hm))
    set D := Nat.find hex
    have hDs : anc par x D = some s := Nat.find_spec hex
    have hmin : ∀ k < D, anc par x k ≠ some s := fun k hk => Nat.find_min hex hk
    obtain ⟨hnd, -⟩ := ancList_nodup s par hT.src_none D x hDs hmin
    have hlen := ancList_length par s D x hDs
    obtain ⟨-, h2, h3, -⟩ := chain_facts g.graph s par hT D x hDs hmin
    exact ⟨(ancList par x D).reverse, List.nodup_reverse.2 hnd, h2, by
      rw [List.length_reverse, hlen, hD], h3⟩
  · have : {k | anc par x k = some s} = ∅ := by
      ext k; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hk => hex ⟨k, hk⟩
    rw [hhop, this, Nat.sInf_empty] at h
    omega

theorem hop_lt (s : Fin n) (g : Sample n) (x : Fin n) : hop s g x < n := by
  by_cases h : 1 ≤ hop s g x
  · obtain ⟨l, hnd, -, hlen, -⟩ := tree_path s g x h
    have := hnd.length_le_card
    simp only [Fintype.card_fin] at this
    omega
  · have : 0 < n := Fin.pos x
    omega

theorem hopMax_lt (s : Fin n) (g : Sample n) : hopMax s g < n := by
  have hn : 0 < n := Fin.pos s
  unfold hopMax
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    ⟨s, Finset.mem_univ _⟩ (hop s g)
  rw [hx]; exact hop_lt s g x

/-- Prefix argument: a vertex of depth `≥ k` yields a simple `k`-arc path from `s` of weight at
most its distance. -/
theorem prefix_path (s : Fin n) (g : Sample n) (x : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hkx : k ≤ hop s g x) :
    ∃ l : List (Fin n), l.Nodup ∧ g.graph.IsWalk l ∧ l.head? = some s ∧
      WDigraph.hops l = k ∧ g.graph.walkWeight l ≤ g.graph.dist s x := by
  obtain ⟨l, hnd, hw, hlen, hwt⟩ := tree_path s g x (hk.trans hkx)
  have hsplit := List.take_append_drop (k + 1) l
  have hc : (l.take (k + 1)).IsChain (fun a b => g.graph.Adj a b) := by
    have := hw.1.2
    rw [← hsplit] at this
    exact (List.isChain_append.1 this).1
  have hlt : (l.take (k + 1)).length = k + 1 := by
    rw [List.length_take]; omega
  refine ⟨l.take (k + 1), hnd.sublist (List.take_sublist _ _), ⟨?_, hc⟩, ?_, ?_, ?_⟩
  · intro h; rw [h] at hlt; simp at hlt
  · rw [List.head?_take]; simp [hw.2.1]
  · unfold WDigraph.hops; omega
  · rw [← hwt]
    calc g.graph.walkWeight (l.take (k + 1))
        ≤ g.graph.walkWeight (l.take (k + 1) ++ l.drop (k + 1)) := walkWeight_prefix _ _ _
      _ = g.graph.walkWeight l := by rw [hsplit]

theorem gnm_univ_le (C : ℝ) (hC : 0 < C) (j : ℕ) : gnm n C j Set.univ ≤ 1 := by
  have hpi : IsProbabilityMeasure (unifIco C) := by
    unfold unifIco
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ico]; simp [hC]
    · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  rw [gnm, ← Set.univ_prod_univ, Measure.prod_prod]
  have h2 : (Measure.pi fun _ : Fin n × Fin n => unifIco C) Set.univ = 1 := measure_univ
  rw [h2, mul_one]
  by_cases hne : (arcSetsOfSize n j).Nonempty
  · have := isProbabilityMeasure_uniformOn (Set.toFinite (arcSetsOfSize n j)) hne
    exact prob_le_one
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp

theorem clog_le (hn : 3 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 2 * Real.log n + 1 := by
  have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (show 1 < n by omega)
  have h' : ((2 : ℝ)) ^ (Nat.clog 2 n).pred < n := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow] at hl
  have hl2 := Real.log_two_gt_d9
  have hpred : ((Nat.clog 2 n : ℕ) : ℝ) ≤ ((Nat.clog 2 n).pred : ℝ) + 1 := by
    have : Nat.clog 2 n ≤ (Nat.clog 2 n).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
    exact_mod_cast this
  have hp0 : (0 : ℝ) ≤ ((Nat.clog 2 n).pred : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem log_ge_one (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_one_lt_d9
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos 1)
  norm_num at he; linarith

theorem tail_bound (a k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hak : Real.exp 2 * a ≤ k) (m : ℕ)
    (hm : (m : ℝ) = k) : a ^ m / (m.factorial : ℝ) ≤ Real.exp (-k) := by
  have hf := Real.pow_div_factorial_le_exp k hk.le m
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have e1 : a ^ m / (m.factorial : ℝ) = (a / k) ^ m * (k ^ m / m.factorial) := by
    rw [div_pow]; field_simp
  rw [e1]
  have hq0 : 0 ≤ a / k := div_nonneg ha hk.le
  calc (a / k) ^ m * (k ^ m / m.factorial) ≤ (a / k) ^ m * Real.exp k :=
        mul_le_mul_of_nonneg_left hf (pow_nonneg hq0 _)
    _ = (a / k * Real.exp 1) ^ m := by
        rw [mul_pow, ← Real.exp_nat_mul, hm, mul_one]
    _ ≤ (Real.exp (-1)) ^ m := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_mul_eq_mul_div, div_le_iff₀ hk]
        have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have he1 := Real.exp_pos 1
        nlinarith
    _ = Real.exp (-k) := by rw [← Real.exp_nat_mul, hm]; ring_nf

end ExactDynamicSSSP.ExpectedUpdate.SUPH

namespace ExactDynamicSSSP.ExpectedUpdate.SUPH

open ExactDynamicSSSP.ExpectedUpdate MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {n : ℕ}

theorem ewt_le (g : Sample n) (C : ℝ) (hw : ∀ e, g.2 e ≤ C) (x y : Fin n)
    (h : g.graph.Adj x y) : g.graph.ewt x y ≤ ENNReal.ofReal C := by
  have hwt : g.graph.wt x y = if (x, y) ∈ g.1 ∧ x ≠ y then some (g.2 (x, y)).toNNReal else none := rfl
  unfold WDigraph.Adj at h
  unfold WDigraph.ewt
  rw [hwt] at h ⊢
  split_ifs at h ⊢ with h1
  · exact ENNReal.ofReal_le_ofReal (hw _)
  · exact absurd h (by rw [Option.isSome_none]; exact Bool.false_ne_true)

theorem walkWeight_le (g : Sample n) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ e, g.2 e ≤ C) :
    ∀ l : List (Fin n), l.IsChain (fun a b => g.graph.Adj a b) →
      g.graph.walkWeight l ≤ ENNReal.ofReal (C * WDigraph.hops l)
  | [], _ => by simp [WDigraph.walkWeight]
  | [a], _ => by simp [WDigraph.walkWeight]
  | a :: b :: l, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := walkWeight_le g C hC hw (b :: l) hc.2
    have e1 := ewt_le g C hw a b hc.1
    have hh : WDigraph.hops (a :: b :: l) = WDigraph.hops (b :: l) + 1 := by
      simp [WDigraph.hops]
    rw [WDigraph.walkWeight, hh]
    calc g.graph.ewt a b + g.graph.walkWeight (b :: l)
        ≤ ENNReal.ofReal C + ENNReal.ofReal (C * WDigraph.hops (b :: l)) := add_le_add e1 ih
      _ = ENNReal.ofReal (C * ((WDigraph.hops (b :: l) + 1 : ℕ) : ℝ)) := by
        rw [← ENNReal.ofReal_add hC (by positivity)]; congr 1; push_cast; ring

theorem dist_le_udist (g : Sample n) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ e, g.2 e ≤ C) (a b : Fin n)
    (hR : g.graph.Reach a b) : g.graph.dist a b ≤ ENNReal.ofReal (C * g.graph.udist a b) := by
  classical
  have hne : {k | ∃ l, g.graph.IsWalkFrom a b l ∧ WDigraph.hops l = k}.Nonempty := by
    obtain ⟨l, hl⟩ := hR; exact ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl, hk⟩ := Nat.sInf_mem hne
  have hu : g.graph.udist a b = WDigraph.hops l := by
    unfold WDigraph.udist; rw [if_pos hR, hk]
  rw [hu]
  calc g.graph.dist a b ≤ g.graph.walkWeight l := by
        unfold WDigraph.dist; exact iInf₂_le l hl
    _ ≤ _ := walkWeight_le g C hC hw l hl.1.2

theorem unifIco_Ioi (C : ℝ) : unifIco C (Set.Ioi C) = 0 := by
  unfold unifIco
  rw [ProbabilityTheory.cond_apply measurableSet_Ico]
  have : Set.Ico 0 C ∩ Set.Ioi C = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]; intro h; exact h.2.le
  rw [this]; simp

theorem heavy_null (C : ℝ) (hC : 0 < C) (j : ℕ) : gnm n C j {g | ∃ e, C < g.2 e} = 0 := by
  have hP : IsProbabilityMeasure (unifIco C) := by
    unfold unifIco
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ico]; simp [hC]
    · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hset : {g : Sample n | ∃ e, C < g.2 e} =
      Set.univ ×ˢ (⋃ e : Fin n × Fin n, {w : Fin n × Fin n → ℝ | C < w e}) := by
    ext g; simp
  rw [hset, gnm, Measure.prod_prod]
  have : (Measure.pi fun _ : Fin n × Fin n => unifIco C)
      (⋃ e : Fin n × Fin n, {w : Fin n × Fin n → ℝ | C < w e}) = 0 := by
    apply measure_iUnion_null
    intro e
    have hb : {w : Fin n × Fin n → ℝ | C < w e} =
        Set.univ.pi (fun i => if i = e then Set.Ioi C else Set.univ) := by
      ext w; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h i; split_ifs with hi
        · subst hi; exact h
        · trivial
      · intro h; simpa using h e
    rw [hb, Measure.pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [unifIco_Ioi]
  rw [this, mul_zero]

end ExactDynamicSSSP.ExpectedUpdate.SUPH

namespace ExactDynamicSSSP.ExpectedUpdate.SUPH

open ExactDynamicSSSP.ExpectedUpdate MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

set_option maxHeartbeats 1000000 in
theorem hopMax_super (C : ℝ) (hC : 0 < C) (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ K' : ℝ, 0 < K' ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      (1 + ε) * n ≤ (j : ℝ) → (j : ℝ) ≤ K * n * Real.log n → j ≤ numPairs n →
        ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j) ≤ ENNReal.ofReal (K' * (j / n) * Real.log n) := by
  obtain ⟨b, c, hb, hc, n₁, h68⟩ := lemma_6_8 C hC ε K hε hK
  have h65 := (lemma_6_5 C hC).1
  refine ⟨15 * b + 32 + c, by positivity, max n₁ 3, ?_⟩
  intro n hn s j hj1 hj2 hjN
  have hn3 : 3 ≤ n := le_of_max_le_right hn
  have hn1 : n₁ ≤ n := le_of_max_le_left hn
  have hbad := h68 n hn1 hn3 j hj1 hj2 hjN
  set Lg := Real.log n with hLg
  have hLg1 : 1 ≤ Lg := log_ge_one hn3
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hjn : (n : ℝ) ≤ j := by nlinarith
  have hjpos : (0 : ℝ) < j := by linarith
  set t := C * b * Lg with ht
  have htpos : 0 < t := by positivity
  set a := n * ((j : ℝ) / numPairs n) * t / C with ha
  have hNcast : ((numPairs n : ℕ) : ℝ) = n * ((n : ℝ) - 1) := by
    unfold numPairs; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha_eq : a = j * b * Lg / ((n : ℝ) - 1) := by
    rw [ha, ht, hNcast]; field_simp
  have ha0 : 0 ≤ a := by rw [ha_eq]; positivity
  have hale : a ≤ 2 * (j / n) * b * Lg := by
    rw [ha_eq, div_le_iff₀ hn1']
    have : (j : ℝ) * b * Lg * n ≤ 2 * j * b * Lg * ((n : ℝ) - 1) := by
      have h0 : 0 ≤ (j : ℝ) * b * Lg := by positivity
      nlinarith
    calc (j : ℝ) * b * Lg = (j * b * Lg * n) / n := by field_simp
      _ ≤ (2 * j * b * Lg * ((n : ℝ) - 1)) / n := by gcongr
      _ = 2 * (j / n) * b * Lg * ((n : ℝ) - 1) := by field_simp
  set k := ⌈Real.exp 2 * a + 30 * Lg⌉₊ with hk
  have hkr : Real.exp 2 * a + 30 * Lg ≤ (k : ℝ) := Nat.le_ceil _
  have hkr' : (k : ℝ) < Real.exp 2 * a + 30 * Lg + 1 := Nat.ceil_lt_add_one (by positivity)
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hP : gnm n C j {g | k ≤ hopMax s g} ≤ ENNReal.ofReal ((c + 1) / n) := by
    by_cases hkn : k ≤ n - 1
    · have hsub : {g | k ≤ hopMax s g} ⊆
          ({g : Sample n | ∃ x y : Fin n, g.graph.Reach x y ∧
              b * Real.log n < (g.graph.udist x y : ℝ)} ∪ {g | ∃ e, C < g.2 e}) ∪
          {g | ∃ l : List (Fin n), l.Nodup ∧ g.graph.IsWalk l ∧ l.head? = some s ∧
            WDigraph.hops l = k ∧ g.graph.walkWeight l ≤ ENNReal.ofReal t} := by
        intro g hg
        simp only [Set.mem_ofPred_eq] at hg
        by_cases hgood : (∃ x y : Fin n, g.graph.Reach x y ∧
              b * Real.log n < (g.graph.udist x y : ℝ)) ∨ ∃ e, C < g.2 e
        · left; exact hgood
        · right
          push Not at hgood
          obtain ⟨hgd, hw⟩ := hgood
          obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
            ⟨s, Finset.mem_univ _⟩ (hop s g)
          have hkx : k ≤ hop s g x := by unfold hopMax at hg; rw [hx] at hg; exact hg
          obtain ⟨l, hnd, hw', hh, hhops, hwt⟩ := prefix_path s g x k hk1 hkx
          obtain ⟨l2, -, hl2, -, -⟩ := tree_path s g x (hk1.trans hkx)
          have hR : g.graph.Reach s x := ⟨l2, hl2⟩
          have hu := hgd s x hR
          have hd := dist_le_udist g C hC.le hw s x hR
          refine ⟨l, hnd, hw', hh, hhops, hwt.trans (hd.trans (ENNReal.ofReal_le_ofReal ?_))⟩
          rw [ht, mul_assoc]
          exact mul_le_mul_of_nonneg_left hu hC.le
      have h65' := h65 n hn3 s j hjN t htpos k hk1 hkn
      have hreal : c * (n : ℝ) ^ (-20 : ℝ) + 0 + a ^ k / (k.factorial : ℝ) ≤ (c + 1) / n := by
        have htail := tail_bound a k ha0 (by positivity) (by linarith) k rfl
        have hexpk : Real.exp (-(k : ℝ)) ≤ (n : ℝ)⁻¹ := by
          rw [← Real.exp_log hnpos, ← Real.exp_neg]
          apply Real.exp_le_exp.2
          rw [← hLg]; nlinarith
        have hrp : (n : ℝ) ^ (-20 : ℝ) ≤ (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have : c * (n : ℝ) ^ (-20 : ℝ) ≤ c * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrp hc.le
        have e : (c + 1) / (n : ℝ) = c * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ := by ring
        rw [e]; linarith [htail, hexpk, this]
      calc gnm n C j {g | k ≤ hopMax s g} ≤ gnm n C j _ := measure_mono hsub
        _ ≤ _ := measure_union_le _ _
        _ ≤ (gnm n C j {g : Sample n | ∃ x y : Fin n, g.graph.Reach x y ∧
              b * Real.log n < (g.graph.udist x y : ℝ)} + gnm n C j {g | ∃ e, C < g.2 e}) +
            gnm n C j {g | ∃ l : List (Fin n), l.Nodup ∧ g.graph.IsWalk l ∧ l.head? = some s ∧
              WDigraph.hops l = k ∧ g.graph.walkWeight l ≤ ENNReal.ofReal t} :=
          add_le_add (measure_union_le _ _) le_rfl
        _ ≤ (ENNReal.ofReal (c * (n : ℝ) ^ (-20 : ℝ)) + ENNReal.ofReal 0) +
            ENNReal.ofReal (a ^ k / (k.factorial : ℝ)) := by
          rw [heavy_null C hC j, ENNReal.ofReal_zero, add_zero, add_zero]
          exact add_le_add hbad h65'
        _ = ENNReal.ofReal (c * (n : ℝ) ^ (-20 : ℝ) + 0 + a ^ k / (k.factorial : ℝ)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) le_rfl]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
    · have : {g | k ≤ hopMax s g} = (∅ : Set (Sample n)) := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have := hopMax_lt s g
        omega
      rw [this, measure_empty]; exact zero_le
  have hpt : ∀ g : Sample n, (hopMax s g : ℝ≥0∞) ≤
      (k : ℝ≥0∞) + {g | k ≤ hopMax s g}.indicator (fun _ => (n : ℝ≥0∞)) g := by
    intro g
    by_cases h : k ≤ hopMax s g
    · rw [Set.indicator_of_mem (by exact h)]
      have := (hopMax_lt s g).le
      calc (hopMax s g : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast this
        _ ≤ _ := le_add_self
    · rw [Set.indicator_of_notMem (by exact h), add_zero]
      exact_mod_cast (not_le.1 h).le
  calc ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)
      ≤ ∫⁻ g, ((k : ℝ≥0∞) + {g | k ≤ hopMax s g}.indicator (fun _ => (n : ℝ≥0∞)) g)
          ∂(gnm n C j) := lintegral_mono hpt
    _ = (k : ℝ≥0∞) * gnm n C j Set.univ +
          ∫⁻ g, {g | k ≤ hopMax s g}.indicator (fun _ => (n : ℝ≥0∞)) g ∂(gnm n C j) := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ ≤ (k : ℝ≥0∞) * 1 + (n : ℝ≥0∞) * ENNReal.ofReal ((c + 1) / n) := by
        gcongr
        · exact gnm_univ_le C hC j
        · exact (lintegral_indicator_const_le _ _).trans (by gcongr)
    _ = ENNReal.ofReal ((k : ℝ) + (c + 1)) := by
        rw [mul_one, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hnpos.le,
          ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_add (by positivity)]
        · congr 2; field_simp
        · positivity
    _ ≤ ENNReal.ofReal ((15 * b + 32 + c) * (j / n) * Real.log n) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hLg]
        have hr1 : 1 ≤ (j : ℝ) / n := by rw [le_div_iff₀ hnpos]; linarith
        have he2' : Real.exp 2 ≤ 7.4 := by
          have h := Real.exp_one_lt_d9
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]; norm_num at h; nlinarith [Real.exp_pos 1]
        set r := (j : ℝ) / n
        have h1 : Real.exp 2 * a ≤ 15 * b * r * Lg := by
          have : Real.exp 2 * a ≤ 7.4 * (2 * r * b * Lg) := by
            apply mul_le_mul he2' hale ha0 (by norm_num)
          have : 0 ≤ b * r * Lg := by positivity
          nlinarith
        have h2 : 30 * Lg ≤ 30 * r * Lg := by nlinarith
        have h3 : c + 2 ≤ (c + 2) * r * Lg := by
          have : 1 ≤ r * Lg := by nlinarith
          nlinarith
        nlinarith

end ExactDynamicSSSP.ExpectedUpdate.SUPH

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution (C : ℝ) (hC : 0 < C) (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ K' : ℝ, 0 < K' ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      (1 + ε) * n ≤ (j : ℝ) → (j : ℝ) ≤ K * n * Real.log n → j ≤ numPairs n →
        ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j) ≤ ENNReal.ofReal (K' * (j / n) * Real.log n) :=
  ExactDynamicSSSP.ExpectedUpdate.SUPH.hopMax_super C hC ε K hε hK

