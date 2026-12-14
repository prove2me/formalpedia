-- Prove2me | solution 1 for DLevelNestedLogit.Pricing.gradient_expected_revenue
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:38.382315+00:00
-- url     : https://prove2.me/submissions/7e3c924e-2ccc-480a-82f3-622b372ba3ef

import Mathlib
import Definitions.hex_9d.hex_f6.Def_DLevelNestedLogit_Pricing_Revenue

open DLevelNestedLogit.Pricing

/- The adjusted derivative at a node with incoming scalar `a` is
   R' + (V'/V)(R - a). It obeys the same averaging rule as revenue. -/
private def Tracks (V R : ℝ → ℝ) (x a g : ℝ) : Prop :=
  0 < V x ∧ ∃ v r : ℝ, HasDerivAt V v x ∧ HasDerivAt R r x ∧
    r + v / V x * (R x - a) = g

private lemma combine_derivatives {S : ℝ} (hS : 0 < S) (N v r e a : ℝ) :
    (r * S - N * v) / S ^ 2 + (v * e * S ^ (e - 1)) / S ^ e * (N / S - a) =
      (r - v * (e * a + (1 - e) * (N / S))) / S := by
  rw [Real.rpow_sub_one hS.ne']
  have he := (Real.rpow_pos_of_pos hS e).ne'
  field_simp
  ring

private lemma tracks_average {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (V R : ι → ℝ → ℝ) (x e a u : ℝ) (g : ι → ℝ)
    (hu : u = e * a + (1 - e) * ((∑ i ∈ s, V i x * R i x) / ∑ i ∈ s, V i x))
    (h : ∀ i ∈ s, Tracks (V i) (R i) x u (g i)) :
    Tracks (fun y => (∑ i ∈ s, V i y) ^ e)
      (fun y => (∑ i ∈ s, V i y * R i y) / ∑ i ∈ s, V i y) x a
      ((∑ i ∈ s, V i x * g i) / ∑ i ∈ s, V i x) := by
  have hS : 0 < ∑ i ∈ s, V i x := Finset.sum_pos (fun i hi => (h i hi).1) hs
  choose! v r hv hr hg using fun i hi => (h i hi).2
  have dS := HasDerivAt.fun_sum hv
  have dN := HasDerivAt.fun_sum fun i hi => (hv i hi).fun_mul (hr i hi)
  refine ⟨Real.rpow_pos_of_pos hS e, _, _,
    dS.rpow_const (p := e) (Or.inl hS.ne'), dN.fun_div dS hS.ne', ?_⟩
  rw [combine_derivatives hS, ← hu, Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hg i hi]
  have hV := (h i hi).1.ne'
  field_simp
  ring

variable {n d : ℕ} {T : DLevelTree n d}

private def depth (T : DLevelTree n d) : T.Node → ℕ
  | .inl none => 1
  | .inl (some _) => d
  | .inr j => T.level j

private lemma depth_parent (c : T.Node) (hc : c ≠ Sum.inr T.root) :
    depth T c = T.level (T.parent c) + 1 := by
  rcases c with (_ | l) | j
  · simp [depth, T.parent_noPurchase, T.level_root]
  · exact (T.level_parent_product l).symm
  · exact T.level_parent j (fun hj => hc (congrArg Sum.inr hj))

private lemma path_step (T : DLevelTree n d) (l : Fin n) {k : ℕ} (hk : k < d) :
    ancestor T l k = Sum.inr (T.parent (ancestor T l (k + 1))) := by
  unfold ancestor
  rw [show d - k = d - (k + 1) + 1 by omega, Function.iterate_succ_apply']

private lemma path_depth (T : DLevelTree n d) (l : Fin n) {k : ℕ} (hk : k ≤ d) :
    depth T (ancestor T l k) = k := by
  induction hk using Nat.decreasingInduction with
  | self => simp [ancestor, DLevelTree.productNode, depth]
  | of_succ k hk ih =>
    have hn : ancestor T l (k + 1) ≠ Sum.inr T.root := by
      intro he
      rw [he] at ih
      simp [depth, T.level_root] at ih
    rw [depth_parent _ hn] at ih
    rw [path_step T l hk]
    exact Nat.succ.inj ih

private lemma path_root (T : DLevelTree n d) (l : Fin n) :
    ancestor T l 0 = Sum.inr T.root := by
  by_contra hn
  have h := path_depth T l (Nat.zero_le d)
  rw [depth_parent _ hn] at h
  omega

private lemma path_mem (T : DLevelTree n d) (l : Fin n) (j : T.Inner) :
    ancestor T l (T.level j + 1) ∈ T.children j ↔ Sum.inr j = ancestor T l (T.level j) := by
  have hn : ancestor T l (T.level j + 1) ≠ Sum.inr T.root := by
    intro he
    have h := path_depth T l (Nat.succ_le_of_lt (T.level_lt j))
    rw [he] at h
    simp [depth, T.level_root] at h
  rw [path_step T l (T.level_lt j)]
  simp [DLevelTree.children, hn, eq_comm]

/- At a node on the path, the contribution is the product of the remaining
   conditional probabilities times the adjusted derivative of the leaf. -/
private noncomputable def pathTail (P : Params T) (p : Fin n → ℝ) (l : Fin n) (k : ℕ) : ℝ :=
  ∏ h ∈ Finset.Icc (k + 1) d, weight P p (ancestor T l h) /
    ∑ c ∈ T.children (T.parent (ancestor T l h)), weight P p c

private lemma pathTail_step (P : Params T) (p : Fin n → ℝ) (l : Fin n)
    {k : ℕ} (hk : k < d) :
    pathTail P p l k = (weight P p (ancestor T l (k + 1)) /
      ∑ c ∈ T.children (T.parent (ancestor T l (k + 1))), weight P p c) *
      pathTail P p l (k + 1) := by
  unfold pathTail
  rw [← Finset.mul_prod_Ioc_eq_prod_Icc (Nat.succ_le_of_lt hk),
    show Finset.Ioc (k + 1) d = Finset.Icc (k + 1 + 1) d by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega]

private noncomputable def gain (P : Params T) (p : Fin n → ℝ) (l : Fin n)
    (A : ℝ) (c : T.Node) : ℝ :=
  if c = ancestor T l (depth T c) then pathTail P p l (depth T c) * A else 0

private lemma gain_inner (P : Params T) (p : Fin n → ℝ) (l : Fin n)
    (A : ℝ) (j : T.Inner) :
    gain P p l A (Sum.inr j) =
      (∑ c ∈ T.children j, weight P p c * gain P p l A c) /
        ∑ c ∈ T.children j, weight P p c := by
  have hg : ∀ c ∈ T.children j, weight P p c * gain P p l A c =
      if c = ancestor T l (T.level j + 1) then
        weight P p c * (pathTail P p l (T.level j + 1) * A) else 0 := by
    intro c hc
    obtain ⟨hn, hp⟩ := (Finset.mem_filter.mp hc).2
    rw [gain, depth_parent c hn, hp, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl hg, Finset.sum_ite_eq', gain, depth]
  simp only [path_mem]
  split_ifs with hj
  · rw [path_step T l (T.level_lt j)] at hj
    rw [pathTail_step P p l (T.level_lt j), ← Sum.inr.inj hj]
    ring
  · rw [zero_div]

private lemma gain_none (P : Params T) (p : Fin n → ℝ) (l : Fin n) (A : ℝ) :
    gain P p l A (Sum.inl none) = 0 := by
  have hn : (Sum.inl none : T.Node) ≠ ancestor T l 1 := by
    by_cases hd : 1 < d
    · rw [path_step T l hd]
      exact Sum.inl_ne_inr
    · simp [ancestor, Nat.sub_eq_zero_of_le (not_lt.mp hd), DLevelTree.productNode]
  rw [gain, depth, if_neg hn]

private lemma gain_product (P : Params T) (p : Fin n → ℝ) (l i : Fin n) (A : ℝ) :
    gain P p l A (Sum.inl (some i)) = if i = l then A else 0 := by
  simp [gain, depth, ancestor, DLevelTree.productNode, pathTail]

private noncomputable def incoming (P : Params T) (p : Fin n → ℝ) (c : T.Node) : ℝ :=
  if c = Sum.inr T.root then expectedRevenue P p else uScalar P p (T.parent c)

private lemma scalar_eq (P : Params T) (p : Fin n → ℝ) (j : T.Inner) :
    uScalar P p j = P.η j * incoming P p (Sum.inr j) +
      (1 - P.η j) * revenue P p (Sum.inr j) := by
  rw [uScalar, incoming]
  by_cases hj : j = T.root
  · subst j
    simp [expectedRevenue]
    ring
  · simp [hj]

private lemma weight_inner (P : Params T) (p : Fin n → ℝ) (j : T.Inner) :
    weight P p (Sum.inr j) = (∑ c ∈ T.children j, weight P p c) ^ P.η j := by
  rw [weight, Finset.sum_attach]

private lemma revenue_inner (P : Params T) (p : Fin n → ℝ) (j : T.Inner) :
    revenue P p (Sum.inr j) =
      (∑ c ∈ T.children j, weight P p c * revenue P p c) /
        ∑ c ∈ T.children j, weight P p c := by
  rw [revenue, Finset.sum_attach _ (fun c => weight P p c * revenue P p c)]

private lemma tracks_const (z b x a : ℝ) :
    Tracks (fun _ => Real.exp z) (fun _ => b) x a 0 := by
  exact ⟨Real.exp_pos _, 0, 0, hasDerivAt_const x _, hasDerivAt_const x _, by simp⟩

private lemma tracks_exp (z b x a : ℝ) (hb : 0 < b) :
    Tracks (fun y => Real.exp (z - b * y)) (fun y => y) x a (-b * (x - 1 / b - a)) := by
  have hx := hasDerivAt_id' x
  have hv := ((hx.const_mul b).const_sub z).exp
  refine ⟨Real.exp_pos _, _, _, hv, hx, ?_⟩
  have he := (Real.exp_pos (z - b * x)).ne'
  field_simp
  ring

private lemma tracks_tree (P : Params T) (hP : P.Standing) (p : Fin n → ℝ)
    (l : Fin n) (c : T.Node) :
    Tracks (fun x => weight P (Function.update p l x) c)
      (fun x => revenue P (Function.update p l x) c) (p l) (incoming P p c)
      (gain P p l (-P.β l * (p l - 1 / P.β l - uScalar P p (T.parentOf l))) c) := by
  induction c using (measure T.rank).wf.induction with
  | h c ih =>
    rcases c with (_ | i) | j
    · simp only [weight, revenue, gain_none]
      exact tracks_const _ _ _ _
    · rw [gain_product]
      by_cases hi : i = l
      · subst i
        simp only [weight, revenue, Function.update_self, incoming,
          Sum.inl_ne_inr, if_false]
        exact tracks_exp _ _ _ _ (hP.1 l)
      · simp only [weight, revenue, Function.update_of_ne hi, if_neg hi]
        exact tracks_const _ _ _ _
    · have hs : (T.children j).Nonempty := by
        obtain ⟨c, hn, hp⟩ := T.exists_child j
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hp⟩⟩
      let A := -P.β l * (p l - 1 / P.β l - uScalar P p (T.parentOf l))
      have step := tracks_average (T.children j) hs
        (fun c x => weight P (Function.update p l x) c)
        (fun c x => revenue P (Function.update p l x) c)
        (p l) (P.η j) (incoming P p (.inr j)) (uScalar P p j) (gain P p l A)
        (by
          simp only [Function.update_eq_self, ← revenue_inner]
          exact scalar_eq P p j)
        (by
          intro c hc
          obtain ⟨hn, hp⟩ := (Finset.mem_filter.mp hc).2
          have ht := ih c (T.rank_lt_of_mem_children hc)
          rw [incoming, if_neg hn, hp] at ht
          exact ht)
      rw [gain_inner]
      simpa only [weight_inner, revenue_inner, Function.update_eq_self] using step

theorem solution {n d : ℕ} (T : DLevelTree n d) (P : Params T)
    (hP : P.Standing) (p : Fin n → ℝ) (hp : ∀ l : Fin n, 0 ≤ p l) (l : Fin n) :
    HasDerivAt (fun x : ℝ => expectedRevenue P (Function.update p l x))
      (-(choiceProb P p l) * P.β l * (p l - 1 / P.β l - uScalar P p (T.parentOf l))) (p l) := by
  -- The weights stay positive even for real prices outside the orthant.
  clear hp
  obtain ⟨_, v, r, _, hr, he⟩ := tracks_tree P hP p l (Sum.inr T.root)
  simp only [Function.update_eq_self, incoming, if_true, expectedRevenue, sub_self,
    mul_zero, add_zero, gain, depth, T.level_root, path_root] at he
  rw [he] at hr
  rw [neg_mul, ← mul_neg, mul_assoc]
  exact hr
