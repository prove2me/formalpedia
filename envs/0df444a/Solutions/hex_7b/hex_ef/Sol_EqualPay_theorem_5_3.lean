-- Prove2me | solution 1 for EqualPay.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:24:00.185008+00:00
-- url     : https://prove2.me/submissions/8c029247-bc24-49d2-a1a3-007bf37c4acf

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false
open EqualPay

namespace EP53

variable {n m : ℕ}

lemma f_nonneg (I : Instance n m) (hI : I.IsStandard) (S : Finset (Fin m)) : 0 ≤ I.f S := by
  have := hI.2.1 (Finset.empty_subset S)
  rw [hI.2.2] at this; exact this

lemma cost_nonneg (I : Instance n m) (hI : I.IsStandard) (S : Finset (Fin m)) : 0 ≤ I.cost S :=
  Finset.sum_nonneg fun j _ => hI.1 j

/-- An XOS function has, for every set `S`, a non-negative additive clause supporting it at `S`. -/
lemma xos_clause {f : Finset (Fin m) → ℝ} (hx : IsXOS f) (S : Finset (Fin m)) :
    ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ f S = ∑ j ∈ S, w j ∧ ∀ X, ∑ j ∈ X, w j ≤ f X := by
  obtain ⟨K, hK, w, hw, hf⟩ := hx
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    (fun k => ∑ j ∈ S, w k j)
  refine ⟨w k, hw k, by rw [hf S, hk], fun X => ?_⟩
  rw [hf X]
  exact Finset.le_sup' (fun k => ∑ j ∈ X, w k j) (Finset.mem_univ k)

lemma xos_subadditive {f : Finset (Fin m) → ℝ} (hx : IsXOS f) : IsSubadditive f := by
  intro S T
  obtain ⟨w, hw, hS, hX⟩ := xos_clause hx (S ∪ T)
  rw [hS]
  calc ∑ j ∈ S ∪ T, w j ≤ ∑ j ∈ S, w j + ∑ j ∈ T, w j :=
        by
          have := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
          have h0 : 0 ≤ ∑ j ∈ S ∩ T, w j := Finset.sum_nonneg fun j _ => hw j
          linarith
    _ ≤ f S + f T := add_le_add (hX S) (hX T)


/-- Actions that may be taken at the scaled prices: owner paid, or zero cost. -/
noncomputable def allowed (I : Instance n m) (α : Fin n → ℝ) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun j => 0 < α (I.owner j) ∨ I.c j = 0

/-- The prices `c_j/α_{owner j}` (and `0` for zero-cost actions of unpaid agents). -/
noncomputable def price (I : Instance n m) (α : Fin n → ℝ) (j : Fin m) : ℝ :=
  if 0 < α (I.owner j) then I.c j / α (I.owner j) else 0

lemma part_union_rest (I : Instance n m) (S : Finset (Fin m)) (i : Fin n) :
    I.part S i ∪ I.rest S i = S := by
  ext j; simp [Instance.part, Instance.rest]; tauto

lemma disj_part_rest (I : Instance n m) (S : Finset (Fin m)) (i : Fin n) :
    Disjoint (I.part S i) (I.rest S i) := by
  rw [Finset.disjoint_left]; intro j h1 h2
  simp [Instance.part, Instance.rest] at h1 h2; exact h2.2 h1.2

lemma sum_part_rest (I : Instance n m) (S : Finset (Fin m)) (i : Fin n) (g : Fin m → ℝ) :
    ∑ j ∈ S, g j = ∑ j ∈ I.part S i, g j + ∑ j ∈ I.rest S i, g j := by
  rw [← Finset.sum_union (disj_part_rest I S i), part_union_rest]

/-- **Potential lemma.** Maximizing `f − price` over the allowed actions gives an equilibrium. -/
lemma exists_NE_potential (I : Instance n m) (hc : ∀ j, 0 ≤ I.c j) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) :
    ∃ S', S' ⊆ allowed I α ∧ I.IsNE α S' ∧
      ∀ X, X ⊆ allowed I α → I.f X - ∑ j ∈ X, price I α j ≤ I.f S' - ∑ j ∈ S', price I α j := by
  classical
  obtain ⟨S', hS'mem, hmax⟩ := Finset.exists_max_image (allowed I α).powerset
    (fun X => I.f X - ∑ j ∈ X, price I α j) ⟨∅, Finset.empty_mem_powerset _⟩
  rw [Finset.mem_powerset] at hS'mem
  refine ⟨S', hS'mem, ?_, fun X hX => hmax X (Finset.mem_powerset.mpr hX)⟩
  intro i D hD
  rcases (hα i).lt_or_eq with hpos | hzero
  · -- paid agent
    have hDall : D ⊆ allowed I α := by
      intro j hj
      have := hD hj
      simp [Instance.actions] at this
      simp [allowed, this, hpos]
    have hX : I.rest S' i ∪ D ⊆ allowed I α := by
      apply Finset.union_subset _ hDall
      exact (Finset.filter_subset _ _).trans hS'mem
    have h := hmax _ (Finset.mem_powerset.mpr hX)
    have hdisj : Disjoint (I.rest S' i) D := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := hD h2; simp [Instance.actions] at this
      simp [Instance.rest] at h1; exact h1.2 this
    rw [Finset.sum_union hdisj] at h
    rw [sum_part_rest I S' i] at h
    have hpD : ∑ j ∈ D, price I α j = I.cost D / α i := by
      rw [Instance.cost, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := hD hj; simp [Instance.actions] at this
      simp [price, this, hpos]
    have hpP : ∑ j ∈ I.part S' i, price I α j = I.cost (I.part S' i) / α i := by
      rw [Instance.cost, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Instance.part] at hj
      simp [price, hj.2, hpos]
    rw [hpD, hpP] at h
    have key : I.f (I.rest S' i ∪ D) - I.cost D / α i ≤ I.f S' - I.cost (I.part S' i) / α i := by
      linarith
    have := mul_le_mul_of_nonneg_left key hpos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne'] at this
    exact this
  · -- unpaid agent
    rw [← hzero]
    simp only [zero_mul, zero_sub, neg_le_neg_iff]
    have : I.cost (I.part S' i) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [Instance.part] at hj
      have := hS'mem hj.1
      simp [allowed, hj.2, ← hzero] at this
      exact this
    rw [this]
    exact Finset.sum_nonneg fun j _ => hc j


lemma sum_restrict_fiber (I : Instance n m) (S : Finset (Fin m)) (B : Finset (Fin n)) (g : Fin m → ℝ) :
    ∑ j ∈ I.restrictAgents S B, g j = ∑ i ∈ B, ∑ j ∈ I.part S i, g j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := I.restrictAgents S B) (t := B) (g := I.owner)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    ext j; simp [Instance.restrictAgents, Instance.part]
    intro h _; rw [h]; exact hi
  · intro j hj; simp [Instance.restrictAgents] at hj; exact hj.2

lemma dropout_of_NE (I : Instance n m) (α : Fin n → ℝ) (S : Finset (Fin m)) (h : I.IsNE α S) :
    I.IsDropoutStable α S := by
  intro i
  have := h i ∅ (Finset.empty_subset _)
  simpa [Instance.cost] using this

/-- **Scaling-for-existence** (Lemma 2.6, XOS case). -/
lemma scaling (I : Instance n m) (hI : I.IsStandard) (hxos : IsXOS I.f) (αs : Fin n → ℝ)
    (Ss : Finset (Fin m)) (hdrop : I.IsDropoutStable αs Ss) (B : Finset (Fin n)) (q γ : ℝ)
    (hq0 : 0 ≤ q) (hq : ∀ i ∈ B, αs i ≤ q) (hpos : ∀ i ∈ B, 0 ≤ αs i) (hγ : 1 < γ) :
    ∃ S', I.IsNE (alphaEq (γ * q) B) S' ∧ (1 - 1 / γ) * I.f (I.restrictAgents Ss B) ≤ I.f S' := by
  classical
  set α := alphaEq (γ * q) B with hαdef
  have hα : ∀ i, 0 ≤ α i := by
    intro i; simp only [hαdef, alphaEq]; split_ifs <;> positivity
  obtain ⟨S', hsub, hNE, hmax⟩ := exists_NE_potential I hI.1 α hα
  refine ⟨S', hNE, ?_⟩
  set X := I.restrictAgents Ss B
  have hfX : 0 ≤ I.f X := f_nonneg I hI X
  have hpriceS' : 0 ≤ ∑ j ∈ S', price I α j := by
    apply Finset.sum_nonneg; intro j _; unfold price; split_ifs with h
    · exact div_nonneg (hI.1 j) h.le
    · exact le_rfl
  have hγ0 : 0 < γ := by linarith
  -- marginal cost bound from dropout stability
  have hcostpart : ∀ i, I.cost (I.part Ss i) ≤ αs i * (I.f Ss - I.f (I.rest Ss i)) := by
    intro i; have := hdrop i; rw [mul_sub]; linarith
  rcases hq0.lt_or_eq with hqpos | hqz
  · have hXall : X ⊆ allowed I α := by
      intro j hj
      simp [X, Instance.restrictAgents] at hj
      simp [allowed, hαdef, alphaEq, hj.2, mul_pos hγ0 hqpos]
    have h := hmax X hXall
    have hpX : ∑ j ∈ X, price I α j = I.cost X / (γ * q) := by
      rw [Instance.cost, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [X, Instance.restrictAgents] at hj
      simp [price, hαdef, alphaEq, hj.2, mul_pos hγ0 hqpos]
    obtain ⟨w, hw, hwS, hwX⟩ := xos_clause hxos Ss
    have hcostX : I.cost X ≤ q * I.f X := by
      rw [Instance.cost, sum_restrict_fiber]
      calc ∑ i ∈ B, ∑ j ∈ I.part Ss i, I.c j
          ≤ ∑ i ∈ B, q * ∑ j ∈ I.part Ss i, w j := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := hcostpart i
            have hmarg : I.f Ss - I.f (I.rest Ss i) ≤ ∑ j ∈ I.part Ss i, w j := by
              have := hwX (I.rest Ss i)
              rw [hwS, sum_part_rest I Ss i w]; linarith
            have hmarg0 : 0 ≤ I.f Ss - I.f (I.rest Ss i) := by
              have := hI.2.1 (Finset.filter_subset (fun j => I.owner j ≠ i) Ss)
              simp only [Instance.rest]; linarith
            calc ∑ j ∈ I.part Ss i, I.c j = I.cost (I.part Ss i) := rfl
              _ ≤ αs i * (I.f Ss - I.f (I.rest Ss i)) := h1
              _ ≤ q * (I.f Ss - I.f (I.rest Ss i)) :=
                  mul_le_mul_of_nonneg_right (hq i hi) hmarg0
              _ ≤ q * ∑ j ∈ I.part Ss i, w j := mul_le_mul_of_nonneg_left hmarg hq0
        _ = q * ∑ j ∈ X, w j := by rw [← Finset.mul_sum, sum_restrict_fiber]
        _ ≤ q * I.f X := mul_le_mul_of_nonneg_left (hwX X) hq0
    have : ∑ j ∈ X, price I α j ≤ I.f X / γ := by
      rw [hpX, div_le_div_iff₀ (mul_pos hγ0 hqpos) hγ0]
      nlinarith
    have e : (1 - 1 / γ) * I.f X = I.f X - I.f X / γ := by ring
    rw [e]; linarith
  · -- q = 0: all of `Ss|B` is free
    have hXall : X ⊆ allowed I α := by
      intro j hj
      simp [X, Instance.restrictAgents] at hj
      have hz : αs (I.owner j) = 0 := le_antisymm (hqz ▸ hq _ hj.2) (hpos _ hj.2)
      have h1 := hcostpart (I.owner j)
      rw [hz, zero_mul] at h1
      have hcj : I.c j ≤ I.cost (I.part Ss (I.owner j)) :=
        Finset.single_le_sum (f := I.c) (fun k _ => hI.1 k)
          (by simp [Instance.part, hj.1])
      have : I.c j = 0 := le_antisymm (by linarith) (hI.1 j)
      simp [allowed, this]
    have h := hmax X hXall
    have hpX : ∑ j ∈ X, price I α j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      simp [X, Instance.restrictAgents] at hj
      simp [price, hαdef, alphaEq, hj.2, ← hqz]
    rw [hpX] at h
    have : (1 - 1 / γ) * I.f X ≤ I.f X := by
      have : 0 ≤ 1 / γ := by positivity
      nlinarith
    linarith


lemma part_union_rest_le (I : Instance n m) (hI : I.IsStandard) (hsub : IsSubadditive I.f)
    (S : Finset (Fin m)) (i : Fin n) : I.f S ≤ I.f (I.part S i) + I.f (I.rest S i) := by
  have := hsub (I.part S i) (I.rest S i); rwa [part_union_rest] at this

/-- **Large-agent case** (Lemma 5.4 of [DEFK25b] and Lemma 5.5). -/
lemma large_agent (I : Instance n m) (hI : I.IsStandard) (hsub : IsSubadditive I.f)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m))
    (hSs : I.IsNE αs Ss) (z : Fin n) (hz : 1 / 2 < αs z)
    (hcond : 4 * I.f (I.rest Ss z) ≤ (1 - αs z) * I.f (I.part Ss z)) :
    ∃ (α : Fin n → ℝ) (S : Finset (Fin m)), IsContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧
      (2 / 9) * I.principalUtil αs Ss ≤ I.principalUtil α S := by
  classical
  set a := αs z with ha
  set b := (a + 1) / 2 with hb
  have ha1 : a ≤ 1 := (hαs z).2
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (I.actions z).powerset
    (fun X => b * I.f X - I.cost X) ⟨∅, Finset.empty_mem_powerset _⟩
  rw [Finset.mem_powerset] at hSmem
  set α : Fin n → ℝ := fun i => if i = z then b else 0 with hαdef
  have hrestS : I.rest S z = ∅ := by
    ext j; simp only [Instance.rest, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
      not_not]
    intro hj; have := hSmem hj; simp [Instance.actions] at this; exact this
  have hpartS : I.part S z = S := by
    ext j; simp only [Instance.part, Finset.mem_filter, and_iff_left_iff_imp]
    intro hj; have := hSmem hj; simp [Instance.actions] at this; exact this
  have hpartS' : ∀ i, i ≠ z → I.part S i = ∅ := by
    intro i hi; ext j; simp only [Instance.part, Finset.mem_filter, Finset.notMem_empty, iff_false,
      not_and]
    intro hj h; have := hSmem hj; simp [Instance.actions] at this; exact hi (h ▸ this)
  have hNE : I.IsNE α S := by
    intro i D hD
    by_cases hi : i = z
    · subst hi
      simp only [hαdef, if_true]
      rw [hrestS, Finset.empty_union, hpartS]
      exact hSmax D (Finset.mem_powerset.mpr hD)
    · simp only [hαdef, if_neg hi, zero_mul, zero_sub, neg_le_neg_iff]
      rw [hpartS' i hi]
      simpa [Instance.cost] using cost_nonneg I hI D
  refine ⟨α, S, ?_, ?_, hNE, ?_⟩
  · intro i; simp only [hαdef]; split_ifs
    · constructor <;> linarith
    · exact ⟨le_rfl, zero_le_one⟩
  · intro i j hi hj; simp only [hαdef] at hi hj ⊢
    split_ifs at hi hj ⊢ <;> simp_all
  -- the value analysis
  set F := I.f (I.part Ss z)
  set δ := I.f (I.rest Ss z)
  have hF0 : 0 ≤ F := f_nonneg I hI _
  have hδ0 : 0 ≤ δ := f_nonneg I hI _
  have hfS0 : 0 ≤ I.f S := f_nonneg I hI _
  -- equilibrium of `Ss` against deviating to `S`
  have h1 := hSs z S hSmem
  have hmono : I.f S ≤ I.f (I.rest Ss z ∪ S) := hI.2.1 Finset.subset_union_right
  have hsplit := part_union_rest_le I hI hsub Ss z
  -- best response of `z` alone
  have h2 := hSmax (I.part Ss z) (Finset.mem_powerset.mpr (by
    intro j hj; simp [Instance.part] at hj; simp [Instance.actions, hj.2]))
  have hfS : F / 2 ≤ I.f S := by
    -- (b - a) f S ≥ (b - a) F - a δ
    have hba : b - a = (1 - a) / 2 := by rw [hb]; ring
    have key : (b - a) * I.f S ≥ (b - a) * F - a * δ := by
      nlinarith [mul_le_mul_of_nonneg_left hmono (show 0 ≤ a by linarith),
        mul_le_mul_of_nonneg_left hsplit (show 0 ≤ a by linarith)]
    rw [hba] at key
    have h1a : 0 < 1 - a := by
      have : a ≤ ∑ i, αs i := Finset.single_le_sum (f := αs) (fun i _ => (hαs i).1)
        (Finset.mem_univ z)
      linarith
    nlinarith
  have hsumα : ∑ i, α i = b := by simp [hαdef]
  have hsumge : a ≤ ∑ i, αs i := Finset.single_le_sum (f := αs) (fun i _ => (hαs i).1)
    (Finset.mem_univ z)
  have hfSs0 : 0 ≤ I.f Ss := f_nonneg I hI _
  unfold Instance.principalUtil
  rw [hsumα]
  have hFge : 8 / 9 * I.f Ss ≤ F := by nlinarith
  have e1 : (1 - ∑ i, αs i) * I.f Ss ≤ (1 - a) * I.f Ss := by nlinarith
  nlinarith


lemma top_set {ι : Type} [DecidableEq ι] (a : ι → ℝ) (S : Finset ι) :
    ∀ k ≤ S.card, ∃ B ⊆ S, B.card = k ∧ ∀ b ∈ B, ∀ y ∈ S \ B, a y ≤ a b := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, hBS, hBc, hBtop⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (S \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hBS]; omega
    obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image (S \ B) a hne
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    refine ⟨insert y B, Finset.insert_subset (Finset.mem_sdiff.mp hy).1 hBS, by
      rw [Finset.card_insert_of_notMem hyB, hBc], ?_⟩
    intro b hb y' hy'
    have hy'1 : y' ∈ S \ B := by
      rw [Finset.mem_sdiff] at hy' ⊢
      exact ⟨hy'.1, fun h => hy'.2 (Finset.mem_insert_of_mem h)⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hymax y' hy'1
    · exact hBtop b hb y' hy'1

lemma bucket_cover {ι : Type} [DecidableEq ι] (a : ι → ℝ) : ∀ (N : ℕ) (S : Finset ι), S.card ≤ N →
    S.Nonempty → (∀ i ∈ S, 0 < a i ∧ a i ≤ 1 / 2) →
    ∃ (bs : List (Finset ι)) (rs : List ℝ), bs.length ≤ 2 * rs.length + 2 ∧
      (∀ x ∈ S, ∃ B ∈ bs, x ∈ B) ∧
      (∀ B ∈ bs, B ⊆ S ∧ ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 2 ∧ (∀ i ∈ B, a i ≤ q) ∧ (B.card : ℝ) * q ≤ 1 / 2) ∧
      (∀ r ∈ rs, 0 < r ∧ r ≤ 1) ∧ rs.sum ≤ 2 * ∑ i ∈ S, a i ∧
      ∀ M, (∀ i ∈ S, a i ≤ M) → ∃ j ∈ S, a j ≤ rs.prod * M := by
  intro N
  induction N with
  | zero => intro S hS hne; exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ N ih =>
    intro S hS hne ha
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image S a hne
    set T := a x with hT
    have hT0 : 0 < T := (ha x hx).1
    have hT1 : T ≤ 1 / 2 := (ha x hx).2
    set s := ⌊1 / (2 * T)⌋₊ with hs
    have hs1 : 1 ≤ s := by
      rw [hs, Nat.one_le_floor_iff, le_div_iff₀ (by positivity)]; linarith
    have hsT : (s : ℝ) * T ≤ 1 / 2 := by
      have := Nat.floor_le (show 0 ≤ 1 / (2 * T) by positivity)
      rw [← hs] at this
      calc (s : ℝ) * T ≤ 1 / (2 * T) * T := mul_le_mul_of_nonneg_right this hT0.le
        _ = 1 / 2 := by field_simp
    have hsT' : 1 < 2 * ((s : ℝ) + 1) * T := by
      have := Nat.lt_floor_add_one (1 / (2 * T))
      rw [← hs] at this
      have h2 : 1 / (2 * T) * (2 * T) = 1 := by field_simp
      nlinarith
    obtain ⟨B, hBS, hBc, hBtop⟩ := top_set a S (min s S.card) (min_le_right _ _)
    have hBle : ∀ i ∈ B, a i ≤ T := fun i hi => hxmax i (hBS hi)
    have hBbucket : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 2 ∧ (∀ i ∈ B, a i ≤ q) ∧ (B.card : ℝ) * q ≤ 1 / 2 := by
      refine ⟨T, hT0.le, hT1, hBle, ?_⟩
      calc (B.card : ℝ) * T ≤ s * T := by
            apply mul_le_mul_of_nonneg_right _ hT0.le
            rw [hBc]; exact_mod_cast min_le_left _ _
        _ ≤ 1 / 2 := hsT
    have hsumpos : ∀ U ⊆ S, 0 ≤ ∑ i ∈ U, a i :=
      fun U hU => Finset.sum_nonneg fun i hi => (ha i (hU hi)).1.le
    by_cases hrest : (S \ B) = ∅
    · refine ⟨[B], [], by simp, ?_, ?_, by simp, ?_, ?_⟩
      · intro y hy
        refine ⟨B, by simp, ?_⟩
        by_contra hyB
        have : y ∈ S \ B := Finset.mem_sdiff.mpr ⟨hy, hyB⟩
        rw [hrest] at this; simp at this
      · intro B' hB'; simp at hB'; subst hB'; exact ⟨hBS, hBbucket⟩
      · simpa using hsumpos S le_rfl
      · intro M hM; exact ⟨x, hx, by simpa using hM x hx⟩
    · have hne2 : (S \ B).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrest
      have hBcs : B.card = s := by
        rw [hBc]
        rcases le_total s S.card with h | h
        · exact min_eq_left h
        · exfalso
          have : B.card = S.card := by rw [hBc]; exact min_eq_right h
          have := Finset.eq_of_subset_of_card_le hBS this.ge
          rw [this, Finset.sdiff_self] at hrest; exact hrest rfl
      obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image (S \ B) a hne2
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
      have hybucket : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 2 ∧ (∀ i ∈ ({y} : Finset ι), a i ≤ q) ∧
          (({y} : Finset ι).card : ℝ) * q ≤ 1 / 2 :=
        ⟨a y, (ha y hyS).1.le, (ha y hyS).2, by simp, by simpa using (ha y hyS).2⟩
      set R := (S \ B).erase y with hR
      have hRS : R ⊆ S := (Finset.erase_subset _ _).trans Finset.sdiff_subset
      by_cases hRe : R = ∅
      · refine ⟨[B, {y}], [], by simp, ?_, ?_, by simp, ?_, ?_⟩
        · intro z hz
          by_cases hzB : z ∈ B
          · exact ⟨B, by simp, hzB⟩
          · refine ⟨{y}, by simp, ?_⟩
            by_contra hzy
            have : z ∈ R := Finset.mem_erase.mpr ⟨by simpa using hzy, Finset.mem_sdiff.mpr ⟨hz, hzB⟩⟩
            rw [hRe] at this; simp at this
        · intro B' hB'; simp at hB'
          rcases hB' with rfl | rfl
          · exact ⟨hBS, hBbucket⟩
          · exact ⟨by simpa using hyS, hybucket⟩
        · simpa using hsumpos S le_rfl
        · intro M hM; exact ⟨x, hx, by simpa using hM x hx⟩
      · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRe
        have hRcard : R.card ≤ N := by
          have h1 : R.card < (S \ B).card := Finset.card_erase_lt_of_mem hy
          have h2 : (S \ B).card ≤ S.card - B.card := by
            rw [Finset.card_sdiff_of_subset hBS]
          omega
        obtain ⟨bs', rs', hlen, hcov, hbk, hrs, hsum, hprod⟩ :=
          ih R hRcard hRne (fun i hi => ha i (hRS hi))
        obtain ⟨y₂, hy₂, hy₂max⟩ := Finset.exists_max_image R a hRne
        set t₂ := a y₂
        have hy₂S : y₂ ∈ S := hRS hy₂
        have ht₂0 : 0 < t₂ := (ha y₂ hy₂S).1
        have ht₂T : t₂ ≤ T := hxmax y₂ hy₂S
        have hy₂SB : y₂ ∈ S \ B := (Finset.mem_erase.mp hy₂).2
        refine ⟨B :: {y} :: bs', (t₂ / T) :: rs', by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          by_cases hzB : z ∈ B
          · exact ⟨B, by simp, hzB⟩
          by_cases hzy : z = y
          · exact ⟨{y}, by simp, by simp [hzy]⟩
          have : z ∈ R := Finset.mem_erase.mpr ⟨hzy, Finset.mem_sdiff.mpr ⟨hz, hzB⟩⟩
          obtain ⟨B', hB', hzB'⟩ := hcov z this
          exact ⟨B', by simp [hB'], hzB'⟩
        · intro B' hB'
          simp only [List.mem_cons] at hB'
          rcases hB' with rfl | rfl | hB'
          · exact ⟨hBS, hBbucket⟩
          · exact ⟨by simpa using hyS, hybucket⟩
          · exact ⟨(hbk B' hB').1.trans hRS, (hbk B' hB').2⟩
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨div_pos ht₂0 hT0, (div_le_one hT0).mpr ht₂T⟩
          · exact hrs r hr
        · -- the sum
          have hdecomp : ∑ i ∈ S, a i = ∑ i ∈ B, a i + (a y + ∑ i ∈ R, a i) := by
            rw [← Finset.sum_sdiff hBS, Finset.add_sum_erase _ _ hy, add_comm]
          have hBsum : (s : ℝ) * t₂ ≤ ∑ i ∈ B, a i := by
            have : ∑ i ∈ B, t₂ ≤ ∑ i ∈ B, a i :=
              Finset.sum_le_sum fun b hb => hBtop b hb y₂ hy₂SB
            simpa [hBcs] using this
          have hyt : t₂ ≤ a y := hymax y₂ hy₂SB
          have hrat : t₂ / T ≤ 2 * ((s + 1) * t₂) := by
            rw [div_le_iff₀ hT0]; nlinarith
          simp only [List.sum_cons]
          linarith
        · intro M hM
          obtain ⟨j, hj, hjle⟩ := hprod t₂ (fun i hi => hy₂max i hi)
          refine ⟨j, hRS hj, ?_⟩
          have hp0 : 0 ≤ rs'.prod := List.prod_nonneg fun r hr => (hrs r hr).1.le
          have hTM : T ≤ M := hM x hx
          simp only [List.prod_cons]
          calc a j ≤ rs'.prod * t₂ := hjle
            _ = t₂ / T * rs'.prod * T := by field_simp
            _ ≤ t₂ / T * rs'.prod * M :=
                mul_le_mul_of_nonneg_left hTM (mul_nonneg (div_pos ht₂0 hT0).le hp0)


lemma split_count (c : ℝ) (hc0 : 0 ≤ c) : ∀ rs : List ℝ, (∀ r ∈ rs, 0 < r ∧ r ≤ 1) →
    ∃ s b : ℕ, s + b = rs.length ∧ rs.prod ≤ c ^ s ∧ (b : ℝ) * c ≤ rs.sum := by
  intro rs
  induction rs with
  | nil => intro _; exact ⟨0, 0, rfl, by simp, by simp⟩
  | cons r rs ih =>
    intro h
    have hr := h r (by simp)
    obtain ⟨s, b, hsb, hp, hsu⟩ := ih (fun x hx => h x (by simp [hx]))
    have hp0 : 0 ≤ rs.prod := List.prod_nonneg fun x hx => (h x (by simp [hx])).1.le
    simp only [List.prod_cons, List.sum_cons, List.length_cons]
    by_cases hrc : r ≤ c
    · refine ⟨s + 1, b, by omega, ?_, ?_⟩
      · rw [pow_succ]
        calc r * rs.prod ≤ c * c ^ s := mul_le_mul hrc hp hp0 hc0
          _ = c ^ s * c := mul_comm _ _
      · linarith [hr.1]
    · refine ⟨s, b + 1, by omega, ?_, ?_⟩
      · calc r * rs.prod ≤ 1 * rs.prod := mul_le_mul_of_nonneg_right hr.2 hp0
          _ ≤ c ^ s := by simpa using hp
      · push_cast; push Not at hrc; linarith

lemma log_le_div_e {L : ℝ} (hL : 0 < L) : Real.log L ≤ L / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < L / Real.exp 1 by positivity)
  rw [Real.log_div hL.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

/-- The bucket-count bound behind Lemma 5.7. -/
lemma seq_bound (n : ℕ) (hn : 3 ≤ n) (rs : List ℝ) (hr : ∀ r ∈ rs, 0 < r ∧ r ≤ 1)
    (hsum : rs.sum ≤ 2) (hprod : 1 / (n : ℝ) ≤ rs.prod) :
    (2 * (rs.length : ℝ) + 3) * Real.log (Real.log n) ≤ 33 * Real.log n := by
  set N := rs.length with hN
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log n with hL
  have hL1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlogL := log_le_div_e hL0
  by_cases hN43 : N ≤ 43
  · have hN' : (N : ℝ) ≤ 43 := by exact_mod_cast hN43
    have hll0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    calc (2 * (N : ℝ) + 3) * Real.log L ≤ 89 * Real.log L := by nlinarith
      _ ≤ 89 * (L / Real.exp 1) := by nlinarith
      _ ≤ 33 * L := by
          rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos 1)]; nlinarith
  · push Not at hN43
    have hN44 : (44 : ℝ) ≤ N := by exact_mod_cast hN43
    set c : ℝ := 4 / N with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
    obtain ⟨s, b, hsb, hp, hbs⟩ := split_count c hc0.le rs hr
    have hb : (b : ℝ) * c ≤ 2 := hbs.trans hsum
    have h2s : N ≤ 2 * s := by
      have : (b : ℝ) * 4 ≤ 2 * N := by
        rw [hc] at hb; rw [mul_div_assoc', div_le_iff₀ (by linarith)] at hb; linarith
      have : (b : ℝ) ≤ N / 2 := by linarith
      have hsb' : (s : ℝ) + b = N := by exact_mod_cast hsb
      have : (N : ℝ) ≤ 2 * s := by linarith
      exact_mod_cast this
    -- 1/n^2 ≤ c^N
    have hsq : (1 / (n : ℝ)) ^ 2 ≤ c ^ N := by
      have h1 : 0 ≤ 1 / (n : ℝ) := by positivity
      calc (1 / (n : ℝ)) ^ 2 ≤ (c ^ s) ^ 2 := pow_le_pow_left₀ h1 (hprod.trans hp) 2
        _ = c ^ (2 * s) := by rw [← pow_mul, mul_comm]
        _ ≤ c ^ N := pow_le_pow_of_le_one hc0.le hc1 h2s
    have hlog : (N : ℝ) * Real.log (N / 4) ≤ 2 * L := by
      have := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow, Real.log_pow, one_div, Real.log_inv, hc,
        Real.log_div (by norm_num) (by positivity)] at this
      rw [Real.log_div (by positivity) (by norm_num)]
      push_cast at this
      linarith
    set y := (N : ℝ) / 2 * Real.log (N / 4) with hy
    have hlog4 : 2 ≤ Real.log (N / 4) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : Real.exp 2 < 7.39 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]; nlinarith [Real.exp_pos 1]
      linarith
    have hyL : y ≤ L := by rw [hy]; linarith
    have hye : Real.exp 1 ≤ y := by
      have : (44 : ℝ) ≤ y := by rw [hy]; nlinarith
      linarith [Real.exp_one_lt_d9]
    have hanti := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hye)
      (Set.mem_Ici.mpr (hye.trans hyL)) hyL
    simp only at hanti
    have hy0 : 0 < y := by linarith [Real.exp_pos 1]
    -- log y ≤ 2 log(N/4)
    have hlogy : Real.log y ≤ 2 * Real.log (N / 4) := by
      rw [hy, Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log ((N : ℝ) / 2) = Real.log (N / 4) + Real.log 2 := by
        rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
      have h2 : Real.log (Real.log (N / 4)) ≤ Real.log (N / 4) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have h3 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have key : (2 * (N : ℝ) + 3) * Real.log y ≤ 33 * y := by
      rw [hy]; nlinarith
    -- combine: log L / L ≤ log y / y
    have hLy : Real.log L ≤ L * (Real.log y / y) := by
      rw [div_le_div_iff₀ hL0 hy0] at hanti
      rw [mul_div_assoc', le_div_iff₀ hy0]; linarith
    have hpos : 0 ≤ 2 * (N : ℝ) + 3 := by positivity
    calc (2 * (N : ℝ) + 3) * Real.log L ≤ (2 * N + 3) * (L * (Real.log y / y)) :=
          mul_le_mul_of_nonneg_left hLy hpos
      _ = L * ((2 * N + 3) * Real.log y / y) := by ring
      _ ≤ L * (33 * y / y) := by
          apply mul_le_mul_of_nonneg_left _ hL0.le
          exact div_le_div_of_nonneg_right key hy0.le
      _ = 33 * L := by field_simp


lemma cover_sum {n m : ℕ} (I : Instance n m) (hI : I.IsStandard) (hsub : IsSubadditive I.f)
    (Ss : Finset (Fin m)) : ∀ (bs : List (Finset (Fin n))) (Y : Finset (Fin n)),
    (∀ i ∈ Y, ∃ B ∈ bs, i ∈ B) →
    I.f (I.restrictAgents Ss Y) ≤ (bs.map fun B => I.f (I.restrictAgents Ss B)).sum := by
  classical
  intro bs
  induction bs with
  | nil =>
    intro Y hY
    have : I.restrictAgents Ss Y = ∅ := by
      ext j; simp only [Instance.restrictAgents, Finset.mem_filter, Finset.notMem_empty, iff_false,
        not_and]
      intro _ h; obtain ⟨B, hB, _⟩ := hY _ h; simp at hB
    rw [this, hI.2.2]; simp
  | cons B bs ih =>
    intro Y hY
    have h1 := ih (Y \ B) (by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      obtain ⟨B', hB', hiB'⟩ := hY i hi.1
      simp only [List.mem_cons] at hB'
      rcases hB' with rfl | hB'
      · exact absurd hiB' hi.2
      · exact ⟨B', hB', hiB'⟩)
    have hsubset : I.restrictAgents Ss Y ⊆ I.restrictAgents Ss B ∪ I.restrictAgents Ss (Y \ B) := by
      intro j hj
      simp only [Instance.restrictAgents, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hj ⊢
      by_cases h : I.owner j ∈ B
      · exact Or.inl ⟨hj.1, h⟩
      · exact Or.inr ⟨hj.1, hj.2, h⟩
    have := hI.2.1 hsubset
    have := hsub (I.restrictAgents Ss B) (I.restrictAgents Ss (Y \ B))
    simp only [List.map_cons, List.sum_cons]
    linarith

end EP53

open EP53 in
theorem solution {n m : ℕ} (hn : 3 ≤ n) (I : Instance n m) (hI : I.IsValid) (hxos : IsXOS I.f)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss) :
    ∃ (α : Fin n → ℝ) (S : Finset (Fin m)), IsContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧
      Real.log (Real.log n) / (1980 * Real.log n) * I.principalUtil αs Ss ≤ I.principalUtil α S := by
  classical
  have hst := hI.1
  have hsub := xos_subadditive hxos
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log n with hL
  have hL1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  set coef := Real.log L / (1980 * L) with hcoef
  have hcoef0 : 0 ≤ coef := div_nonneg (Real.log_nonneg hL1.le) (by positivity)
  have hcoef1 : coef ≤ 2 / 9 := by
    rw [hcoef, div_le_iff₀ (by positivity)]
    have := Real.log_le_sub_one_of_pos hL0
    nlinarith
  have hfSs0 : 0 ≤ I.f Ss := f_nonneg I hst Ss
  set P := I.principalUtil αs Ss with hP
  have hpos : ∀ i, 0 ≤ αs i := fun i => (hαs i).1
  -- Case 1: the input pays at least everything
  by_cases hsum : 1 ≤ ∑ i, αs i
  · refine ⟨fun _ => 0, ∅, fun _ => ⟨le_rfl, zero_le_one⟩, fun i j h _ => absurd rfl h, ?_, ?_⟩
    · intro i D _
      simp only [zero_mul, zero_sub, neg_le_neg_iff]
      have : I.part ∅ i = ∅ := by simp [Instance.part]
      rw [this]; simpa [Instance.cost] using cost_nonneg I hst D
    · have hP0 : P ≤ 0 := by
        rw [hP, Instance.principalUtil]; nlinarith
      have : I.principalUtil (fun _ => 0) ∅ = 0 := by
        simp [Instance.principalUtil, hst.2.2]
      rw [this]; nlinarith
  push Not at hsum
  have hP0 : 0 ≤ P := by rw [hP, Instance.principalUtil]; nlinarith
  -- Case 2: a large agent
  by_cases hlarge : ∃ z, 1 / 2 < αs z ∧ 4 * I.f (I.rest Ss z) ≤ (1 - αs z) * I.f (I.part Ss z)
  · obtain ⟨z, hz, hcond⟩ := hlarge
    obtain ⟨α, S, h1, h2, h3, h4⟩ := large_agent I hst hsub αs hαs hsum Ss hSs z hz hcond
    exact ⟨α, S, h1, h2, h3, by nlinarith⟩
  push Not at hlarge
  -- Case 3: no large agent; the small agents `N'`
  set N' : Finset (Fin n) := Finset.univ.filter fun i => αs i ≤ 1 / 2 with hN'
  have hPN : P ≤ 5 * I.f (I.restrictAgents Ss N') := by
    by_cases hz : ∃ z, 1 / 2 < αs z
    · obtain ⟨z, hz⟩ := hz
      have hrest : I.restrictAgents Ss N' = I.rest Ss z := by
        ext j
        simp only [Instance.restrictAgents, Instance.rest, hN', Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, h⟩; refine ⟨hj, fun he => ?_⟩; rw [he] at h; linarith
        · rintro ⟨hj, h⟩
          refine ⟨hj, ?_⟩
          have : αs (I.owner j) + αs z ≤ ∑ i, αs i := by
            rw [← Finset.sum_pair h]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => hpos i)
          linarith
      rw [hrest]
      have hc := hlarge z hz
      have hsplit := part_union_rest_le I hst hsub Ss z
      have hge : αs z ≤ ∑ i, αs i := Finset.single_le_sum (f := αs) (fun i _ => hpos i)
        (Finset.mem_univ z)
      have hpart0 := f_nonneg I hst (I.part Ss z)
      have hrest0 := f_nonneg I hst (I.rest Ss z)
      rw [hP, Instance.principalUtil]
      nlinarith
    · push Not at hz
      have : I.restrictAgents Ss N' = Ss := by
        ext j; simp only [Instance.restrictAgents, hN', Finset.mem_filter, Finset.mem_univ,
          true_and, and_iff_left_iff_imp]
        intro _; exact hz _
      rw [this, hP, Instance.principalUtil]
      have : 0 ≤ ∑ i, αs i := Finset.sum_nonneg fun i _ => hpos i
      nlinarith
  -- the buckets
  have hbuckets : ∃ bs : List (Finset (Fin n)),
      (∀ i ∈ N', ∃ B ∈ bs, i ∈ B) ∧
      (∀ B ∈ bs, ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 2 ∧ (∀ i ∈ B, αs i ≤ q) ∧ (B.card : ℝ) * q ≤ 1 / 2) ∧
      bs ≠ [] ∧ (bs.length : ℝ) * Real.log L ≤ 33 * L := by
    set X := N'.filter fun i => αs i < 1 / (2 * (n : ℝ)) with hX
    set Mid := N'.filter fun i => ¬ αs i < 1 / (2 * (n : ℝ)) with hMid
    have hXb : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 2 ∧ (∀ i ∈ X, αs i ≤ q) ∧ (X.card : ℝ) * q ≤ 1 / 2 := by
      refine ⟨1 / (2 * n), by positivity, ?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      · intro i hi; simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.2.le
      · have : (X.card : ℝ) ≤ n := by
          have := Finset.card_le_univ X; simp at this; exact_mod_cast this
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    by_cases hMne : Mid.Nonempty
    · have hw : ∀ i ∈ Mid, 0 < αs i ∧ αs i ≤ 1 / 2 := by
        intro i hi; simp only [hMid, hN', Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact ⟨lt_of_lt_of_le (by positivity) hi.2, hi.1⟩
      obtain ⟨bs, rs, hlen, hcov, hbk, hrs, hrsum, hprod⟩ :=
        bucket_cover αs Mid.card Mid le_rfl hMne hw
      refine ⟨X :: bs, ?_, ?_, by simp, ?_⟩
      · intro i hi
        by_cases hx : αs i < 1 / (2 * (n : ℝ))
        · exact ⟨X, by simp, by simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hi, hx⟩⟩
        · obtain ⟨B, hB, hiB⟩ := hcov i (by simp only [hMid, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hi, hx⟩)
          exact ⟨B, by simp [hB], hiB⟩
      · intro B hB; simp only [List.mem_cons] at hB
        rcases hB with rfl | hB
        · exact hXb
        · exact (hbk B hB).2
      · have hsum2 : rs.sum ≤ 2 := by
          have : ∑ i ∈ Mid, αs i ≤ ∑ i, αs i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hpos i)
          linarith
        obtain ⟨j, hj, hjle⟩ := hprod (1 / 2) (fun i hi => (hw i hi).2)
        have hj2 : 1 / (2 * (n : ℝ)) ≤ αs j := by simp only [hMid, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj.2
        have hprod' : 1 / (n : ℝ) ≤ rs.prod := by
          have : 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) * (1 / 2) := by field_simp
          nlinarith
        have := seq_bound n hn rs hrs hsum2 hprod'
        have hlen' : ((X :: bs).length : ℝ) ≤ 2 * rs.length + 3 := by
          simp only [List.length_cons]; push_cast
          have : (bs.length : ℝ) ≤ 2 * rs.length + 2 := by exact_mod_cast hlen
          linarith
        calc ((X :: bs).length : ℝ) * Real.log L ≤ (2 * rs.length + 3) * Real.log L :=
              mul_le_mul_of_nonneg_right hlen' hlogL0
          _ ≤ 33 * L := this
    · refine ⟨[X], ?_, ?_, by simp, ?_⟩
      · intro i hi
        refine ⟨X, by simp, ?_⟩
        by_contra hx
        exact hMne ⟨i, by simp only [hMid, hX, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx ⊢; exact ⟨hi, hx hi⟩⟩
      · intro B hB; simp at hB; subst hB; exact hXb
      · simp only [List.length_singleton, Nat.cast_one, one_mul]
        have := Real.log_le_sub_one_of_pos hL0
        linarith
  obtain ⟨bs, hcov, hbk, hbsne, hK⟩ := hbuckets
  -- the best bucket
  obtain ⟨Bs, hBsmem, hBsmax⟩ := Finset.exists_max_image bs.toFinset
    (fun B => I.f (I.restrictAgents Ss B)) (List.toFinset_nonempty_iff bs |>.mpr hbsne)
  rw [List.mem_toFinset] at hBsmem
  have hcovsum := cover_sum I hst hsub Ss bs N' hcov
  have hsumK : (bs.map fun B => I.f (I.restrictAgents Ss B)).sum ≤
      bs.length * I.f (I.restrictAgents Ss Bs) := by
    have := List.sum_le_card_nsmul (bs.map fun B => I.f (I.restrictAgents Ss B))
      (I.f (I.restrictAgents Ss Bs)) (by
        intro x hx; simp only [List.mem_map] at hx
        obtain ⟨B, hB, rfl⟩ := hx
        exact hBsmax B (List.mem_toFinset.mpr hB))
    simpa using this
  obtain ⟨q, hq0, hq1, hqB, hqcard⟩ := hbk Bs hBsmem
  obtain ⟨S', hS'NE, hS'val⟩ := scaling I hst hxos αs Ss (dropout_of_NE I αs Ss hSs) Bs q (3 / 2)
    hq0 hqB (fun i _ => hpos i) (by norm_num)
  refine ⟨alphaEq (3 / 2 * q) Bs, S', ?_, ?_, hS'NE, ?_⟩
  · intro i; simp only [alphaEq]; split_ifs
    · constructor <;> linarith
    · exact ⟨le_rfl, zero_le_one⟩
  · intro i j hi hj; simp only [alphaEq] at hi hj ⊢; split_ifs at hi hj ⊢ <;> simp_all
  · have hSum : ∑ i, alphaEq (3 / 2 * q) Bs i = Bs.card * (3 / 2 * q) := by
      simp [alphaEq, Finset.sum_ite_mem]
    have hfS' : 0 ≤ I.f S' := f_nonneg I hst S'
    have hu : (1 / 4) * I.f S' ≤ I.principalUtil (alphaEq (3 / 2 * q) Bs) S' := by
      rw [Instance.principalUtil, hSum]; nlinarith
    have hKpos : (0 : ℝ) < bs.length := by
      have : 0 < bs.length := List.length_pos_of_ne_nil hbsne
      exact_mod_cast this
    have hcoefK : coef * (bs.length : ℝ) ≤ 1 / 60 := by
      rw [hcoef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have hfB0 := f_nonneg I hst (I.restrictAgents Ss Bs)
    have h1 : P ≤ 5 * (bs.length * I.f (I.restrictAgents Ss Bs)) := by linarith
    have h2 : I.f (I.restrictAgents Ss Bs) ≤ 3 * I.f S' := by linarith
    calc coef * P ≤ coef * (5 * (bs.length * I.f (I.restrictAgents Ss Bs))) :=
          mul_le_mul_of_nonneg_left h1 hcoef0
      _ = 5 * (coef * bs.length) * I.f (I.restrictAgents Ss Bs) := by ring
      _ ≤ 5 * (1 / 60) * I.f (I.restrictAgents Ss Bs) := by gcongr
      _ ≤ 5 * (1 / 60) * (3 * I.f S') := by gcongr
      _ = (1 / 4) * I.f S' := by ring
      _ ≤ _ := hu
