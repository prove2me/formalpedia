-- Prove2me | solution 1 for MetricMatchingDistortion.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:38.814008+00:00
-- url     : https://prove2.me/submissions/57af0ec6-d0db-4af5-8ffd-dec14908fb54

import Mathlib
import Definitions.hex_50.hex_b8.Def_MetricMatchingDistortion_randRepPartition
import Definitions.hex_45.hex_92.Def_MetricMatchingDistortion_IsBalanced
import Definitions.hex_73.hex_f6.Def_MetricMatchingDistortion_IsConsistentPseudometric
import Definitions.hex_2f.hex_09.Def_MetricMatchingDistortion_matchingCost

open MetricMatchingDistortion Finset

namespace MMD_L32

/-! ### Expectations over finite PMFs -/

noncomputable def E {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (μ a).toReal * f a

lemma bind_toReal {α β : Type*} [Fintype α] (μ : PMF α) (f : α → PMF β) (b : β) :
    ((μ.bind f) b).toReal = ∑ a, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp_rw [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma E_bind {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (f : α → PMF β) (g : β → ℝ) :
    E (μ.bind f) g = ∑ a, (μ a).toReal * E (f a) g := by
  unfold E
  simp_rw [bind_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma E_pure {α : Type*} [Fintype α] (a : α) (g : α → ℝ) : E (PMF.pure a) g = g a := by
  classical
  unfold E
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · simp

lemma E_map {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (f : α → β) (g : β → ℝ) :
    E (μ.map f) g = E μ (g ∘ f) := by
  rw [← PMF.bind_pure_comp, E_bind]
  unfold E
  refine Finset.sum_congr rfl fun a _ => ?_
  have := E_pure (f a) g
  unfold E at this
  simp only [Function.comp_apply]
  rw [← this]

lemma E_mono {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ)
    (h : ∀ a ∈ μ.support, f a ≤ g a) : E μ f ≤ E μ g := by
  unfold E
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a ((PMF.mem_support_iff _ _).2 ha)) ENNReal.toReal_nonneg

lemma E_const_mul {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    E μ (fun a => c * f a) = c * E μ f := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-! ### Structure of the merge process -/

variable {n : ℕ}

def Inv (x : Fin n → Fin n) : Prop := ∀ a, x (x a) = x a

def reps (x : Fin n → Fin n) : Finset (Fin n) := univ.filter fun r => x r = r

def Terminal (rk : Ranking n) (x : Fin n → Fin n) : Prop := ¬ ∃ r r', Overlap rk x r r'

lemma mergeInto_inv (x : Fin n → Fin n) (hx : Inv x) (r r' keep : Fin n) (hk : x keep = keep)
    (hkr : keep = r ∨ keep = r') : Inv (mergeInto x r r' keep) := by
  intro a
  have hkk : mergeInto x r r' keep keep = keep := by
    unfold mergeInto; rw [hk]; simp [hkr]
  unfold mergeInto
  by_cases ha : x a = r ∨ x a = r'
  · rw [if_pos ha]
    have := hkk; unfold mergeInto at this; exact this
  · rw [if_neg ha, hx a, if_neg ha]

lemma mem_reps (x : Fin n → Fin n) (s : Fin n) : s ∈ reps x ↔ x s = s := by
  simp [reps]

lemma reps_mergeInto_lt (x : Fin n → Fin n) (r r' : Fin n) (hr : x r = r) (hr' : x r' = r')
    (hne : r ≠ r') (keep : Fin n) (hkr : keep = r ∨ keep = r') :
    (reps (mergeInto x r r' keep)).card < (reps x).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · rcases hkr with h | h
    · refine ⟨r', (mem_reps x r').2 hr', ?_⟩
      rw [mem_reps]; unfold mergeInto; rw [if_pos (Or.inr hr'), h]; exact hne
    · refine ⟨r, (mem_reps x r).2 hr, ?_⟩
      rw [mem_reps]; unfold mergeInto; rw [if_pos (Or.inl hr), h]; exact Ne.symm hne
  · intro s hs
    rw [mem_reps] at hs ⊢
    unfold mergeInto at hs
    by_cases h : x s = r ∨ x s = r'
    · rw [if_pos h] at hs
      rcases hkr with h' | h'
      · rw [← hs, h']; exact hr
      · rw [← hs, h']; exact hr'
    · rw [if_neg h] at hs; exact hs

lemma mergeStep_terminal (rk : Ranking n) (rule : SelectionRule n) (x : Fin n → Fin n)
    (hT : Terminal rk x) : mergeStep rk rule x = PMF.pure x := by
  cases h : rule x with
  | none => simp only [mergeStep, h]
  | some p =>
    obtain ⟨r, r'⟩ := p
    simp only [mergeStep, h]
    rw [if_neg]
    exact fun hv => hT ⟨r, r', hv.1⟩

lemma mergeStep_valid (rk : Ranking n) (rule : SelectionRule n) (x : Fin n → Fin n) (r r' : Fin n)
    (h : rule x = some (r, r')) (hv : ValidMerge rk x r r') :
    mergeStep rk rule x = (coin (zProb (clusterOf x r).card (clusterOf x r').card)).map
      fun keepT => mergeInto x r r' (if keepT then r' else r) := by
  simp only [mergeStep, h]
  rw [if_pos hv]

lemma mergeStep_invalid (rk : Ranking n) (rule : SelectionRule n) (x : Fin n → Fin n) (r r' : Fin n)
    (h : rule x = some (r, r')) (hv : ¬ ValidMerge rk x r r') :
    mergeStep rk rule x = PMF.pure x := by
  simp only [mergeStep, h]
  rw [if_neg hv]

lemma mergeStep_none (rk : Ranking n) (rule : SelectionRule n) (x : Fin n → Fin n)
    (h : rule x = none) : mergeStep rk rule x = PMF.pure x := by
  simp only [mergeStep, h]

noncomputable def iter (rk : Ranking n) (rule : SelectionRule n) (k : ℕ) : PMF (Fin n → Fin n) :=
  (fun μ : PMF (Fin n → Fin n) => μ.bind (mergeStep rk rule))^[k] (PMF.pure id)

lemma iter_succ (rk : Ranking n) (rule : SelectionRule n) (k : ℕ) :
    iter rk rule (k + 1) = (iter rk rule k).bind (mergeStep rk rule) := by
  unfold iter
  rw [Function.iterate_succ_apply']

def P (rk : Ranking n) (k : ℕ) (x : Fin n → Fin n) : Prop :=
  Inv x ∧ (Terminal rk x ∨ (reps x).card + k ≤ n)

lemma supp_iter (rk : Ranking n) (rule : SelectionRule n) (hrule : IsSelectionRule rk rule) :
    ∀ k, ∀ x ∈ (iter rk rule k).support, P rk k x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [iter, Function.iterate_zero, id_eq, PMF.mem_support_pure_iff] at hx
    subst hx
    refine ⟨fun a => rfl, Or.inr ?_⟩
    simp [reps]
  | succ k ih =>
    intro y hy
    rw [iter_succ, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    obtain ⟨hinv, hP⟩ := ih x hx
    by_cases hT : Terminal rk x
    · rw [mergeStep_terminal rk rule x hT, PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨hinv, Or.inl hT⟩
    · have hov : ∃ r r', Overlap rk x r r' := by
        by_contra hc; exact hT hc
      obtain ⟨r, r', hrr, hv⟩ := hrule x hov
      rw [mergeStep_valid rk rule x r r' hrr hv, PMF.mem_support_map_iff] at hy
      obtain ⟨b, _, rfl⟩ := hy
      have hkr : (if b then r' else r) = r ∨ (if b then r' else r) = r' := by
        cases b <;> simp
      have hk : x (if b then r' else r) = (if b then r' else r) := by
        cases b
        · exact hv.1.2.1
        · exact hv.1.2.2.1
      refine ⟨mergeInto_inv x hinv r r' _ hk hkr, Or.inr ?_⟩
      have hlt := reps_mergeInto_lt x r r' hv.1.2.1 hv.1.2.2.1 hv.1.1 _ hkr
      rcases hP with hP | hP
      · exact absurd hP hT
      · omega

lemma terminal_of_iter (rk : Ranking n) [NeZero n] (rule : SelectionRule n)
    (hrule : IsSelectionRule rk rule) (x : Fin n → Fin n) (hx : x ∈ (iter rk rule n).support) :
    Inv x ∧ Terminal rk x := by
  obtain ⟨hinv, hP⟩ := supp_iter rk rule hrule n x hx
  refine ⟨hinv, ?_⟩
  rcases hP with hP | hP
  · exact hP
  · exfalso
    have : x (x 0) = x 0 := hinv 0
    have hpos : 0 < (reps x).card :=
      Finset.card_pos.2 ⟨x 0, by simp [reps, this]⟩
    omega

/-! ### Top prefixes and radii -/

lemma card_Top (rk : Ranking n) (r : Fin n) (s : ℕ) (hs : s ≤ n) : (MetricMatchingDistortion.Top rk r s).card = s := by
  unfold MetricMatchingDistortion.Top
  rw [Finset.card_equiv (rk r) (t := univ.filter fun i : Fin n => (i : ℕ) < s) (by simp)]
  rw [Fin.card_filter_val_lt]
  omega

variable (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) (π : Equiv.Perm (Fin n))

/-- The radius `D_S` of the cluster represented by `r`. -/
noncomputable def D (x : Fin n → Fin n) (r : Fin n) : ℝ :=
  (clusterOf x r).fold max 0 fun a => max (d (Sum.inl r) (Sum.inl a)) (d (Sum.inl r) (Sum.inr (π a)))

lemma D_nonneg (x : Fin n → Fin n) (r : Fin n) : 0 ≤ D d π x r := by
  unfold D; rw [Finset.le_fold_max]; left; exact le_rfl

lemma le_D_agent (x : Fin n → Fin n) (r a : Fin n) (ha : a ∈ clusterOf x r) :
    d (Sum.inl r) (Sum.inl a) ≤ D d π x r := by
  unfold D; rw [Finset.le_fold_max]; right; exact ⟨a, ha, le_max_left _ _⟩

lemma le_D_item (x : Fin n → Fin n) (r a : Fin n) (ha : a ∈ clusterOf x r) :
    d (Sum.inl r) (Sum.inr (π a)) ≤ D d π x r := by
  unfold D; rw [Finset.le_fold_max]; right; exact ⟨a, ha, le_max_right _ _⟩

lemma D_le (x : Fin n → Fin n) (r : Fin n) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ a ∈ clusterOf x r, d (Sum.inl r) (Sum.inl a) ≤ M ∧ d (Sum.inl r) (Sum.inr (π a)) ≤ M) :
    D d π x r ≤ M := by
  unfold D; rw [Finset.fold_max_le]
  exact ⟨hM, fun a ha => max_le (h a ha).1 (h a ha).2⟩

lemma top_le_D (rk : Ranking n) (hd : IsConsistentPseudometric rk d) (x : Fin n → Fin n) (r b : Fin n)
    (hb : b ∈ claimed rk x r) : d (Sum.inl r) (Sum.inr b) ≤ D d π x r := by
  set S := clusterOf x r with hS
  set T := S.image π with hT
  have hTc : T.card = S.card := Finset.card_image_of_injective _ π.injective
  have hSn : S.card ≤ n := by
    calc S.card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hTop : (MetricMatchingDistortion.Top rk r S.card).card = S.card := card_Top rk r _ hSn
  unfold claimed at hb
  rw [← hS] at hb
  by_cases hbT : b ∈ T
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hbT
    exact le_D_item d π x r a ha
  · have hnsub : ¬ T ⊆ MetricMatchingDistortion.Top rk r S.card := by
      intro hsub
      have := Finset.eq_of_subset_of_card_le hsub (by rw [hTop, hTc])
      rw [this] at hbT
      exact hbT hb
    rw [Finset.not_subset] at hnsub
    obtain ⟨b', hb'T, hb'⟩ := hnsub
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'T
    have h1 : ((rk r b : Fin n) : ℕ) < S.card := by
      unfold MetricMatchingDistortion.Top at hb; simpa using hb
    have h2 : ¬ ((rk r (π a) : Fin n) : ℕ) < S.card := by
      unfold MetricMatchingDistortion.Top at hb'; simpa using hb'
    have hpref : Prefers rk r b (π a) := by
      unfold Prefers
      rw [Fin.lt_def]; omega
    exact (hd.2 r b (π a) hpref).trans (le_D_item d π x r a ha)

lemma D_union (rk : Ranking n) (hd : IsConsistentPseudometric rk d) (x y : Fin n → Fin n)
    (k1 k2 : Fin n) (hcl : ∀ a, y a = k1 → x a = k1 ∨ x a = k2) (b : Fin n)
    (hb1 : b ∈ claimed rk x k1) (hb2 : b ∈ claimed rk x k2) :
    D d π y k1 ≤ D d π x k1 + 2 * D d π x k2 := by
  have hA := D_nonneg d π x k1
  have hB := D_nonneg d π x k2
  have tri := hd.1.2.2.2
  have symm := hd.1.2.2.1
  have hbk1 := top_le_D d π rk hd x k1 b hb1
  have hbk2 := top_le_D d π rk hd x k2 b hb2
  apply D_le d π y k1 _ (by linarith)
  intro a ha
  have hya : y a = k1 := by simpa [clusterOf] using ha
  rcases hcl a hya with h | h
  · have ha' : a ∈ clusterOf x k1 := by simp [clusterOf, h]
    have e1 := le_D_agent d π x k1 a ha'
    have e2 := le_D_item d π x k1 a ha'
    constructor <;> linarith
  · have ha' : a ∈ clusterOf x k2 := by simp [clusterOf, h]
    have e1 := le_D_agent d π x k2 a ha'
    have e2 := le_D_item d π x k2 a ha'
    have hb2' : d (Sum.inr b) (Sum.inl k2) ≤ D d π x k2 := by rw [symm]; exact hbk2
    constructor
    · have t1 := tri (Sum.inl k1) (Sum.inl a) (Sum.inr b)
      have t2 := tri (Sum.inr b) (Sum.inl a) (Sum.inl k2)
      linarith
    · have t1 := tri (Sum.inl k1) (Sum.inr (π a)) (Sum.inr b)
      have t2 := tri (Sum.inr b) (Sum.inr (π a)) (Sum.inl k2)
      linarith

/-! ### The potential -/

noncomputable def phi (x : Fin n → Fin n) (s : Fin n) : ℝ :=
  if x s = s then D d π x s / ((clusterOf x s).card : ℝ) ^ theta else 0

noncomputable def Phi (x : Fin n → Fin n) : ℝ := ∑ s, phi d π x s

lemma mem_clusterOf (x : Fin n → Fin n) (r a : Fin n) : a ∈ clusterOf x r ↔ x a = r := by
  simp [clusterOf]

lemma clusterOf_mergeInto_other (x : Fin n → Fin n) (r r' keep s : Fin n)
    (hkr : keep = r ∨ keep = r') (hs : s ≠ r ∧ s ≠ r') :
    clusterOf (mergeInto x r r' keep) s = clusterOf x s := by
  ext a
  rw [mem_clusterOf, mem_clusterOf]
  unfold mergeInto
  by_cases h : x a = r ∨ x a = r'
  · rw [if_pos h]
    constructor
    · intro h'; rcases hkr with rfl | rfl <;> exact absurd h'.symm (by tauto)
    · intro h'; rcases h with h | h <;> (rw [h'] at h; exact absurd h (by tauto))
  · rw [if_neg h]

lemma clusterOf_mergeInto_keep (x : Fin n → Fin n) (r r' keep : Fin n)
    (hkr : keep = r ∨ keep = r') (hne : r ≠ r') :
    clusterOf (mergeInto x r r' keep) keep = clusterOf x r ∪ clusterOf x r' := by
  ext a
  rw [mem_clusterOf, mem_union, mem_clusterOf, mem_clusterOf]
  unfold mergeInto
  by_cases h : x a = r ∨ x a = r'
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]
    constructor
    · intro h'; rcases hkr with rfl | rfl <;> tauto
    · intro h'; exact absurd h' h

lemma card_clusterOf_merge (x : Fin n → Fin n) (r r' keep : Fin n)
    (hkr : keep = r ∨ keep = r') (hne : r ≠ r') :
    (clusterOf (mergeInto x r r' keep) keep).card = (clusterOf x r).card + (clusterOf x r').card := by
  rw [clusterOf_mergeInto_keep x r r' keep hkr hne]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro a ha ha'
  simp only [clusterOf, mem_filter, mem_univ, true_and] at ha ha'
  exact hne (ha.symm.trans ha')

lemma phi_mergeInto_other (x : Fin n → Fin n) (r r' keep s : Fin n)
    (hkr : keep = r ∨ keep = r') (hs : s ≠ r ∧ s ≠ r') :
    phi d π (mergeInto x r r' keep) s = phi d π x s := by
  have hcl := clusterOf_mergeInto_other x r r' keep s hkr hs
  have hrep : mergeInto x r r' keep s = s ↔ x s = s := by
    have := congrArg (fun S => s ∈ S) hcl
    simpa [clusterOf] using this
  have hD : D d π (mergeInto x r r' keep) s = D d π x s := by
    unfold D; rw [hcl]
  unfold phi
  rw [hD, hcl]
  by_cases h : x s = s
  · rw [if_pos h, if_pos (hrep.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hrep.1 h'))]

lemma Phi_mergeInto (x : Fin n → Fin n) (r r' keep : Fin n) (hkr : keep = r ∨ keep = r')
    (hne : r ≠ r') :
    Phi d π (mergeInto x r r' keep) = Phi d π x + (phi d π (mergeInto x r r' keep) r - phi d π x r)
      + (phi d π (mergeInto x r r' keep) r' - phi d π x r') := by
  have h : ∑ s, (phi d π (mergeInto x r r' keep) s - phi d π x s) =
      (phi d π (mergeInto x r r' keep) r - phi d π x r) +
        (phi d π (mergeInto x r r' keep) r' - phi d π x r') :=
    Fintype.sum_eq_add r r' hne fun s hs => by
      rw [phi_mergeInto_other d π x r r' keep s hkr hs, sub_self]
  unfold Phi
  rw [Finset.sum_sub_distrib] at h
  linarith

/-! ### Arithmetic -/

lemma two_rpow_theta : (2 : ℝ) ^ theta = 3 / 2 := by
  unfold theta; rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

lemma theta_nonneg : 0 ≤ theta := by
  unfold theta; exact (Real.logb_pos (by norm_num) (by norm_num)).le

lemma theta_le_one : theta ≤ 1 := by
  unfold theta
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  norm_num

lemma zProb_nonneg (p q : ℕ) (hp : 0 < p) : 0 ≤ zProb p q := by
  unfold zProb
  have : 1 ≤ (1 + (q : ℝ) / p) ^ theta := by
    apply Real.one_le_rpow _ theta_nonneg
    have : 0 ≤ (q : ℝ) / p := by positivity
    linarith
  linarith

lemma zProb_le_one (p q : ℕ) (hp : 0 < p) (hqp : q ≤ p) : zProb p q ≤ 1 := by
  unfold zProb
  have hqp' : (q : ℝ) / p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hp)]; exact_mod_cast hqp
  have : (1 + (q : ℝ) / p) ^ theta ≤ (2 : ℝ) ^ theta := by
    apply Real.rpow_le_rpow (by positivity) (by linarith) theta_nonneg
  rw [two_rpow_theta] at this
  linarith

lemma coin_true (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : (coin z true).toReal = z := by
  unfold coin
  rw [PMF.ofFintype_apply]
  simp only [if_true]
  rw [min_eq_left (ENNReal.ofReal_le_one.2 h1), ENNReal.toReal_ofReal h0]

lemma coin_false (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : (coin z false).toReal = 1 - z := by
  unfold coin
  rw [PMF.ofFintype_apply]
  simp only [Bool.false_eq_true, if_false]
  rw [min_eq_left (ENNReal.ofReal_le_one.2 h1),
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 h1) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_one]

lemma key_arith (p q A B : ℝ) (hq : 0 < q) (hqp : q ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (1 + ((1 + q / p) ^ theta - 1)) * A + (2 - ((1 + q / p) ^ theta - 1)) * B ≤
      (p + q) ^ theta * (A / p ^ theta + B / q ^ theta) := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  have hz : (1 + q / p) ^ theta = (p + q) ^ theta / p ^ theta := by
    rw [show 1 + q / p = (p + q) / p by field_simp]
    exact Real.div_rpow (by linarith) hp.le _
  set u := p ^ theta with hu
  set v := q ^ theta with hv
  set w := (p + q) ^ theta with hw
  have hu0 : 0 < u := Real.rpow_pos_of_pos hp _
  have hv0 : 0 < v := Real.rpow_pos_of_pos hq _
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by linarith) _
  -- concavity: u + v ≤ 2 ((p+q)/2)^θ = 4w/3
  have hconc := (Real.concaveOn_rpow theta_nonneg theta_le_one).2 (Set.mem_Ici.2 hp.le)
    (Set.mem_Ici.2 hq.le) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : ((1:ℝ)/2 * p + 1/2 * q) ^ theta = w / (3 / 2) := by
    rw [show (1:ℝ)/2 * p + 1/2 * q = (p + q) / 2 by ring, Real.div_rpow (by linarith) (by norm_num),
      two_rpow_theta]
  rw [hmid] at hconc
  have huv : u + v ≤ 4 * w / 3 := by
    have : 1/2 * u + 1/2 * v ≤ w / (3/2) := hconc
    linarith
  -- 3 ≤ w/u + w/v
  have h3 : 3 ≤ w / u + w / v := by
    rw [div_add_div _ _ hu0.ne' hv0.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u - v), mul_pos hu0 hv0]
  rw [hz]
  have e1 : (1 + (w / u - 1)) * A = w * (A / u) := by field_simp; ring
  have e2 : (2 - (w / u - 1)) * B ≤ w * (B / v) := by
    have : 2 - (w / u - 1) ≤ w / v := by linarith
    calc (2 - (w / u - 1)) * B ≤ w / v * B := mul_le_mul_of_nonneg_right this hB
      _ = w * (B / v) := by ring
  rw [e1, mul_add]
  linarith

/-! ### One step of the supermartingale -/

lemma step_E (rk : Ranking n) (hd : IsConsistentPseudometric rk d) (rule : SelectionRule n)
    (x : Fin n → Fin n) : E (mergeStep rk rule x) (Phi d π) ≤ Phi d π x := by
  rcases h : rule x with _ | ⟨r, r'⟩
  · rw [mergeStep_none rk rule x h, E_pure]
  by_cases hv : ValidMerge rk x r r'
  swap
  · rw [mergeStep_invalid rk rule x r r' h hv, E_pure]
  rw [mergeStep_valid rk rule x r r' h hv, E_map]
  obtain ⟨⟨hne, hr, hr', b, hb⟩, hqp⟩ := hv
  rw [Finset.mem_inter] at hb
  set p := (clusterOf x r).card with hpdef
  set q := (clusterOf x r').card with hqdef
  have hq1 : 1 ≤ q := Finset.card_pos.2 ⟨r', by simp [clusterOf, hr']⟩
  have hp1 : 1 ≤ p := le_trans hq1 hqp
  set z := zProb p q with hz
  have hz0 : 0 ≤ z := zProb_nonneg p q (by omega)
  have hz1 : z ≤ 1 := zProb_le_one p q (by omega) hqp
  unfold E
  rw [Fintype.sum_bool, coin_true z hz0 hz1, coin_false z hz0 hz1]
  simp only [Function.comp_apply, if_true, Bool.false_eq_true, if_false]
  set yr := mergeInto x r r' r with hyr
  set yr' := mergeInto x r r' r' with hyr'
  rw [Phi_mergeInto d π x r r' r' (Or.inr rfl) hne, Phi_mergeInto d π x r r' r (Or.inl rfl) hne]
  rw [← hyr, ← hyr']
  -- values of phi
  have hyr_r : yr r = r := by rw [hyr]; unfold mergeInto; rw [if_pos (Or.inl hr)]
  have hyr_r' : yr r' ≠ r' := by rw [hyr]; unfold mergeInto; rw [if_pos (Or.inr hr')]; exact hne
  have hyr'_r' : yr' r' = r' := by rw [hyr']; unfold mergeInto; rw [if_pos (Or.inr hr')]
  have hyr'_r : yr' r ≠ r := by
    rw [hyr']; unfold mergeInto; rw [if_pos (Or.inl hr)]; exact Ne.symm hne
  have cr : (clusterOf yr r).card = p + q := card_clusterOf_merge x r r' r (Or.inl rfl) hne
  have cr' : (clusterOf yr' r').card = p + q := card_clusterOf_merge x r r' r' (Or.inr rfl) hne
  have p1 : phi d π yr r = D d π yr r / ((p + q : ℕ) : ℝ) ^ theta := by
    unfold phi; rw [if_pos hyr_r, cr]
  have p2 : phi d π yr r' = 0 := by unfold phi; rw [if_neg hyr_r']
  have p3 : phi d π yr' r' = D d π yr' r' / ((p + q : ℕ) : ℝ) ^ theta := by
    unfold phi; rw [if_pos hyr'_r', cr']
  have p4 : phi d π yr' r = 0 := by unfold phi; rw [if_neg hyr'_r]
  have p5 : phi d π x r = D d π x r / (p : ℝ) ^ theta := by unfold phi; rw [if_pos hr]
  have p6 : phi d π x r' = D d π x r' / (q : ℝ) ^ theta := by unfold phi; rw [if_pos hr']
  rw [p1, p2, p3, p4, p5, p6]
  -- radius bounds
  have hDr : D d π yr r ≤ D d π x r + 2 * D d π x r' := by
    apply D_union d π rk hd x yr r r' _ b hb.1 hb.2
    intro a ha
    simp only [hyr, mergeInto] at ha
    by_cases h' : x a = r ∨ x a = r'
    · exact h'
    · rw [if_neg h'] at ha; exact Or.inl ha
  have hDr' : D d π yr' r' ≤ D d π x r' + 2 * D d π x r := by
    apply D_union d π rk hd x yr' r' r _ b hb.2 hb.1
    intro a ha
    simp only [hyr', mergeInto] at ha
    by_cases h' : x a = r ∨ x a = r'
    · exact h'.symm
    · rw [if_neg h'] at ha; exact Or.inl ha
  set A := D d π x r
  set B := D d π x r'
  have hA := D_nonneg d π x r
  have hB := D_nonneg d π x r'
  have hka := key_arith (p : ℝ) (q : ℝ) A B (by exact_mod_cast hq1) (by exact_mod_cast hqp) hA hB
  have hzdef : z = (1 + (q : ℝ) / p) ^ theta - 1 := rfl
  rw [← hzdef] at hka
  have hw0 : 0 < ((p + q : ℕ) : ℝ) ^ theta := Real.rpow_pos_of_pos (by positivity) _
  have hcast : ((p + q : ℕ) : ℝ) = (p : ℝ) + q := by push_cast; ring
  rw [hcast] at hw0 ⊢
  set w := ((p : ℝ) + q) ^ theta
  -- combine
  have hcomb : z * D d π yr' r' + (1 - z) * D d π yr r ≤ w * (A / (p : ℝ) ^ theta + B / (q : ℝ) ^ theta) := by
    have : z * D d π yr' r' + (1 - z) * D d π yr r ≤ z * (B + 2 * A) + (1 - z) * (A + 2 * B) := by
      have := mul_le_mul_of_nonneg_left hDr' hz0
      have := mul_le_mul_of_nonneg_left hDr (by linarith : 0 ≤ 1 - z)
      linarith
    linarith
  have key : z * (D d π yr' r' / w) + (1 - z) * (D d π yr r / w) ≤
      A / (p : ℝ) ^ theta + B / (q : ℝ) ^ theta := by
    rw [show z * (D d π yr' r' / w) + (1 - z) * (D d π yr r / w) =
      (z * D d π yr' r' + (1 - z) * D d π yr r) / w by ring, div_le_iff₀ hw0]
    linarith
  nlinarith [key]

/-! ### Iteration -/

lemma Phi_id (hd : IsPseudometric d) : Phi d π id = matchingCost π d := by
  unfold Phi matchingCost
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcl : clusterOf (id : Fin n → Fin n) s = {s} := by
    ext a; simp [clusterOf]
  unfold phi D
  simp only [id_eq, if_true]
  rw [hcl, Finset.fold_singleton, Finset.card_singleton, Nat.cast_one, Real.one_rpow, div_one,
    hd.2.1]
  rw [max_eq_right (hd.1 _ _), max_eq_left (hd.1 _ _)]

lemma E_iter (rk : Ranking n) (hd : IsConsistentPseudometric rk d) (rule : SelectionRule n) :
    ∀ k, E (iter rk rule k) (Phi d π) ≤ Phi d π id := by
  intro k
  induction k with
  | zero => simp [iter, E_pure]
  | succ k ih =>
    rw [iter_succ, E_bind]
    calc ∑ x, ((iter rk rule k) x).toReal * E (mergeStep rk rule x) (Phi d π)
        ≤ ∑ x, ((iter rk rule k) x).toReal * Phi d π x :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (step_E d π rk hd rule x) ENNReal.toReal_nonneg
      _ = E (iter rk rule k) (Phi d π) := rfl
      _ ≤ Phi d π id := ih

/-! ### Terminal states -/

section terminal

variable (rk : Ranking n) (x : Fin n → Fin n)

lemma sum_cluster_card (hx : Inv x) : ∑ r ∈ reps x, (clusterOf x r).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := univ) (t := reps x)
    (fun a _ => (mem_reps x (x a)).2 (hx a))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma claimed_card (r : Fin n) : (claimed rk x r).card = (clusterOf x r).card := by
  unfold claimed
  apply card_Top
  calc (clusterOf x r).card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

lemma claimed_unique (hT : Terminal rk x) (r1 r2 b : Fin n) (h1 : x r1 = r1) (h2 : x r2 = r2)
    (hb1 : b ∈ claimed rk x r1) (hb2 : b ∈ claimed rk x r2) : r1 = r2 := by
  by_contra hne
  exact hT ⟨r1, r2, hne, h1, h2, ⟨b, Finset.mem_inter.2 ⟨hb1, hb2⟩⟩⟩

lemma cover (hx : Inv x) (hT : Terminal rk x) (b : Fin n) : ∃ r, x r = r ∧ b ∈ claimed rk x r := by
  classical
  set U := (reps x).biUnion (claimed rk x) with hU
  have hdisj : ((reps x : Set (Fin n))).PairwiseDisjoint (claimed rk x) := by
    intro r1 h1 r2 h2 hne
    show Disjoint (claimed rk x r1) (claimed rk x r2)
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    exact hne (claimed_unique rk x hT r1 r2 b ((mem_reps x r1).1 h1) ((mem_reps x r2).1 h2) hb1 hb2)
  have hcard : U.card = n := by
    rw [hU, Finset.card_biUnion hdisj]
    simp_rw [claimed_card rk x]
    exact sum_cluster_card x hx
  have hUu : U = univ := Finset.eq_univ_of_card U (by rw [hcard, Fintype.card_fin])
  have hb : b ∈ U := by rw [hUu]; exact Finset.mem_univ b
  rw [hU, Finset.mem_biUnion] at hb
  obtain ⟨r, hr, hbr⟩ := hb
  exact ⟨r, (mem_reps x r).1 hr, hbr⟩

lemma label_item (hT : Terminal rk x) (b r : Fin n) (hr : x r = r) (hb : b ∈ claimed rk x r) :
    finalLabel rk x (Sum.inr b) = r := by
  have hne : (univ.filter fun r => x r = r ∧ b ∈ claimed rk x r).Nonempty := ⟨r, by simp [hr, hb]⟩
  simp only [finalLabel]
  rw [dif_pos hne]
  have hm := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hm
  exact claimed_unique rk x hT _ r b hm.2.1 hr hm.2.2 hb

lemma label_item_spec (hx : Inv x) (hT : Terminal rk x) (b j : Fin n) :
    finalLabel rk x (Sum.inr b) = j ↔ x j = j ∧ b ∈ claimed rk x j := by
  constructor
  · intro h
    obtain ⟨r, hr, hbr⟩ := cover rk x hx hT b
    rw [label_item rk x hT b r hr hbr] at h
    subst h
    exact ⟨hr, hbr⟩
  · intro ⟨hj, hb⟩
    exact label_item rk x hT b j hj hb

lemma balanced_final (hx : Inv x) (hT : Terminal rk x) : IsBalanced (finalLabel rk x) := by
  intro j
  have hA : (univ.filter fun a => finalLabel rk x (Sum.inl a) = j) = clusterOf x j := rfl
  rw [hA]
  by_cases hj : x j = j
  · have hB : (univ.filter fun b => finalLabel rk x (Sum.inr b) = j) = claimed rk x j := by
      ext b
      rw [Finset.mem_filter, label_item_spec rk x hx hT b j]
      simp [hj]
    rw [hB, claimed_card]
  · have hA0 : clusterOf x j = ∅ := by
      ext a
      rw [mem_clusterOf]
      simp only [Finset.notMem_empty, iff_false]
      intro ha
      apply hj
      rw [← ha]; exact hx a
    have hB0 : (univ.filter fun b => finalLabel rk x (Sum.inr b) = j) = ∅ := by
      ext b
      rw [Finset.mem_filter, label_item_spec rk x hx hT b j]
      simp [hj]
    rw [hA0, hB0]

lemma clusterWeight_le (hd : IsConsistentPseudometric rk d) (hx : Inv x) (hT : Terminal rk x)
    (j : Fin n) :
    clusterWeight (finalLabel rk x) d j ≤ if x j = j then 2 * D d π x j else 0 := by
  unfold clusterWeight
  rw [Finset.fold_max_le]
  constructor
  · split_ifs
    · linarith [D_nonneg d π x j]
    · exact le_rfl
  · intro pr hpr
    rw [Finset.mem_filter] at hpr
    obtain ⟨_, ha, hb⟩ := hpr
    have ha' : x pr.1 = j := ha
    rw [label_item_spec rk x hx hT] at hb
    rw [if_pos hb.1]
    have e1 := le_D_agent d π x j pr.1 ((mem_clusterOf x j pr.1).2 ha')
    have e2 := top_le_D d π rk hd x j pr.2 hb.2
    have t := hd.1.2.2.2 (Sum.inl pr.1) (Sum.inr pr.2) (Sum.inl j)
    have sy := hd.1.2.2.1 (Sum.inl pr.1) (Sum.inl j)
    linarith

lemma partitionCost_le (hd : IsConsistentPseudometric rk d) (hx : Inv x) (hT : Terminal rk x) :
    partitionCost (finalLabel rk x) d ≤ 2 * (n : ℝ) ^ theta * Phi d π x := by
  unfold partitionCost Phi
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (clusterWeight_le d π rk x hd hx hT j).trans ?_
  unfold phi
  split_ifs with hj
  · have hc1 : 1 ≤ (clusterOf x j).card := Finset.card_pos.2 ⟨j, (mem_clusterOf x j j).2 hj⟩
    have hcn : (clusterOf x j).card ≤ n := by
      calc (clusterOf x j).card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    set c : ℝ := ((clusterOf x j).card : ℝ)
    have hc0 : 0 < c := by simp only [c]; exact_mod_cast hc1
    have hcN : c ≤ (n : ℝ) := by simp only [c]; exact_mod_cast hcn
    have hcθ : 0 < c ^ theta := Real.rpow_pos_of_pos hc0 _
    have hle : c ^ theta ≤ (n : ℝ) ^ theta := Real.rpow_le_rpow hc0.le hcN theta_nonneg
    have hD := D_nonneg d π x j
    have : D d π x j ≤ (n : ℝ) ^ theta * (D d π x j / c ^ theta) := by
      rw [mul_div_assoc', le_div_iff₀ hcθ]
      have := mul_le_mul_of_nonneg_left hle hD
      linarith
    linarith
  · simp

end terminal

end MMD_L32

open MMD_L32 in
theorem solution (n : ℕ) [NeZero n] (rk : Ranking n) (rule : SelectionRule n)
    (hrule : IsSelectionRule rk rule) :
    (∀ c ∈ (randRepPartition rk rule).support, IsBalanced c) ∧
      ∀ d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ, IsConsistentPseudometric rk d →
        ∀ πstar : Equiv.Perm (Fin n),
          ∑ c, (randRepPartition rk rule c).toReal * partitionCost c d ≤
            2 * (n : ℝ) ^ theta * matchingCost πstar d := by
  have hrr : randRepPartition rk rule = (iter rk rule n).map (finalLabel rk) := rfl
  constructor
  · intro c hc
    rw [hrr, PMF.mem_support_map_iff] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨hinv, hT⟩ := terminal_of_iter rk rule hrule x hx
    exact balanced_final rk x hinv hT
  · intro d hd πstar
    have hE := E_map (iter rk rule n) (finalLabel rk) (fun c => partitionCost c d)
    change E (randRepPartition rk rule) (fun c => partitionCost c d) ≤ _
    rw [hrr, hE]
    calc E (iter rk rule n) ((fun c => partitionCost c d) ∘ finalLabel rk)
        ≤ E (iter rk rule n) (fun x => 2 * (n : ℝ) ^ theta * Phi d πstar x) := by
          apply E_mono
          intro x hx
          obtain ⟨hinv, hT⟩ := terminal_of_iter rk rule hrule x hx
          exact partitionCost_le d πstar rk x hd hinv hT
      _ = 2 * (n : ℝ) ^ theta * E (iter rk rule n) (Phi d πstar) := E_const_mul _ _ _
      _ ≤ 2 * (n : ℝ) ^ theta * Phi d πstar id :=
          mul_le_mul_of_nonneg_left (E_iter d πstar rk hd rule n) (by positivity)
      _ = 2 * (n : ℝ) ^ theta * matchingCost πstar d := by rw [Phi_id d πstar hd.1]
