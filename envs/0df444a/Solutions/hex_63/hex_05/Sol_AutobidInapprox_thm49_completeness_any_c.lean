-- Prove2me | solution 1 for AutobidInapprox.thm49_completeness_any_c
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:19:56.107126+00:00
-- url     : https://prove2.me/submissions/6ee05d9e-bbba-43af-bebe-aa82a2d17366

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_4b.hex_80.Thm_AutobidInapprox_msafe_zero_of_matching
import Theorems.hex_b4.hex_ca.Thm_AutobidInapprox_thm49_clause_msafe

noncomputable section
open Classical
open AutobidInapprox

namespace T49D

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε δ : ℝ) (z : Fin d → L)

abbrev NN := (Fin d × L) ⊕ (ι × Fin 2)
abbrev SS := (Fin d × Option L) ⊕ (ι × Fin 2)

/-- Clause `c` is satisfied by the labeling `z`. -/
def sat (c : ι) : Prop := ∃ p ∈ cl c, z p.1 = p.2

def mC : NN d L ι → ℝ :=
  Sum.elim (fun p => if p.2 = z p.1 then M else 1)
    (fun ca => if ca.2 = 0 then (if sat d L ι cl z ca.1 then M / (1 + ε) else M) else 1)

def xl (p : Fin d × L) (q : Fin d × Option L) : ℝ :=
  if q.1 = p.1 ∧ (q.2 = some p.2 ∨ (q.2 = none ∧ p.2 = z p.1)) then 1 else 0

def xC : NN d L ι → SS d L ι → ℝ :=
  Sum.elim (fun p => Sum.elim (xl d L z p) (fun _ => 0))
    (fun ca => Sum.elim (fun _ => 0) (fun ck => if ck.1 = ca.1 then
      (if ck.2 = 0 then (if ca.2 = 0 then 1 else 0)
       else (if sat d L ι cl z ca.1 then (if ca.2 = 0 then δ else 1 - δ)
             else (if ca.2 = 0 then 1 else 0))) else 0))

abbrev I0 := wcspInstance d L ι cl η M K ε

theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

theorem v_ll (p : Fin d × L) (q : Fin d × Option L) :
    (I0 d L ι cl η M K ε).val (Sum.inl p) (Sum.inl q) = (labelGadgets d L η M K).val p q := rfl
theorem v_rl (b : ι × Fin 2) (q : Fin d × Option L) :
    (I0 d L ι cl η M K ε).val (Sum.inr b) (Sum.inl q) = 0 := rfl
theorem v_lr (p : Fin d × L) (c : ι) (k : Fin 2) :
    (I0 d L ι cl η M K ε).val (Sum.inl p) (Sum.inr (c, k)) =
      if k = 0 ∧ p ∈ cl c then 1 / M else 0 := rfl
theorem v_rr (c c' : ι) (a k : Fin 2) :
    (I0 d L ι cl η M K ε).val (Sum.inr (c, a)) (Sum.inr (c', k)) = if c = c' then
      (if a = 0 then (if k = 0 then 1 + ε else (1 + ε) / M) else (if k = 0 then 0 else 1))
      else 0 := rfl

variable {d L ι cl η M K ε δ z}

theorem m_bounds (hε : 0 < ε) (hεM : 1 + ε < M) (i : NN d L ι) :
    1 ≤ mC d L ι cl M ε z i ∧ mC d L ι cl M ε z i ≤ M := by
  rcases i with p | ⟨c, a⟩
  · simp only [mC, Sum.elim_inl]; split_ifs <;> constructor <;> linarith
  · simp only [mC, Sum.elim_inr]
    split_ifs
    · constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    · constructor <;> linarith
    · constructor <;> linarith

theorem x_range (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : NN d L ι) (j : SS d L ι) :
    0 ≤ xC d L ι cl δ z i j ∧ xC d L ι cl δ z i j ≤ 1 := by
  rcases i with p | ⟨c, a⟩ <;> rcases j with q | ⟨c', k⟩
  · simp only [xC, Sum.elim_inl, xl]; split_ifs <;> norm_num
  · simp [xC]
  · simp [xC]
  · simp only [xC, Sum.elim_inr]
    split_ifs <;> constructor <;> linarith

theorem val_nonneg (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M)
    (i : NN d L ι) (j : SS d L ι) : 0 ≤ (I0 d L ι cl η M K ε).val i j := by
  have hM : 1 ≤ M := by linarith
  rcases i with ⟨a, σ⟩ | ⟨c, a⟩ <;> rcases j with ⟨a', j⟩ | ⟨c', k⟩
  · rw [v_ll]; simp only [labelGadgets, labelGadget]
    split_ifs
    · cases j with
      | none => simp; positivity
      | some τ => simp only [Option.elim]; split_ifs <;> nlinarith
    · exact le_rfl
  · rw [v_lr]; split_ifs
    · exact div_nonneg zero_le_one (by linarith)
    · exact le_rfl
  · rw [v_rl]
  · rw [v_rr]; split_ifs <;> first | linarith | positivity

theorem col_sum (hε : 0 < ε) (j : SS d L ι) : ∑ i, xC d L ι cl δ z i j = 1 := by
  rw [Fintype.sum_sum_type]
  rcases j with ⟨a, j⟩ | ⟨c, k⟩
  · simp only [xC, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · cases j with
      | none => simp only [xl]; simp
      | some σ => simp only [xl]; simp [eq_comm]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro τ _
      simp only [xl]
      rw [if_neg]
      rintro ⟨h, _⟩
      exact hb h.symm
    · simp
  · simp only [xC, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · rw [Fin.sum_univ_two]
      rcases fin2_cases k with rfl | rfl
      · simp
      · simp only [if_true, show ¬ ((1 : Fin 2) = 0) by decide, if_false]
        split_ifs <;> simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg (Ne.symm hb)]
    · simp

theorem mC_clause (c : ι) : mC d L ι cl M ε z (Sum.inr (c, 0)) =
    if sat d L ι cl z c then M / (1 + ε) else M := by simp [mC]
theorem mC_inc (c : ι) : mC d L ι cl M ε z (Sum.inr (c, 1)) = 1 := by
  simp [mC, show ¬ ((1 : Fin 2) = 0) by decide]

theorem clause_bid_ge (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) :
    M ≤ (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) (Sum.inr (c, 0)) (Sum.inr (c, 0)) := by
  simp only [Instance.bid, v_rr, if_true, mC_clause]
  split_ifs
  · rw [div_mul_cancel₀ _ (by linarith)]
  · nlinarith

/-- Bids on the clause item of `c` by bidders other than its clause autobidder are at most `1`. -/
theorem other_bid_clause (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) (i' : NN d L ι)
    (hi' : i' ≠ Sum.inr (c, 0)) :
    (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) i' (Sum.inr (c, 0)) ≤ 1 := by
  have hM0 : 0 < M := by linarith
  have hb := m_bounds (cl := cl) (z := z) hε hεM i'
  rcases i' with p | ⟨c', a⟩
  · simp only [Instance.bid, v_lr]
    split_ifs
    · rw [mul_one_div, div_le_one hM0]; exact hb.2
    · simp
  · simp only [Instance.bid, v_rr]
    by_cases hc : c' = c
    · subst hc
      rcases fin2_cases a with rfl | rfl
      · exact absurd rfl hi'
      · simp
    · simp [hc]

/-- Bids on the incumbent item of `c`. -/
theorem bid_inc_item (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) (i' : NN d L ι) :
    (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) i' (Sum.inr (c, 1)) =
      if i' = Sum.inr (c, 0) then (if sat d L ι cl z c then 1 else 1 + ε)
      else if i' = Sum.inr (c, 1) then 1 else 0 := by
  have hM0 : 0 < M := by linarith
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  rcases i' with p | ⟨c', a⟩
  · simp [Instance.bid, v_lr, h10]
  · simp only [Instance.bid, v_rr]
    by_cases hc : c' = c
    · subst hc
      rcases fin2_cases a with rfl | rfl
      · simp only [mC_clause, if_true, h10, if_false]
        split_ifs <;> field_simp
      · simp [mC_inc, h10]
    · have h1 : (Sum.inr (c', a) : NN d L ι) ≠ Sum.inr (c, 0) := by
        intro h; exact hc (Prod.mk.inj (Sum.inr_injective h)).1
      have h2 : (Sum.inr (c', a) : NN d L ι) ≠ Sum.inr (c, 1) := by
        intro h; exact hc (Prod.mk.inj (Sum.inr_injective h)).1
      simp [hc, h1, h2]

theorem top_bid (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hε1 : ε < 1) (hεM : 1 + ε < M)
    (i : NN d L ι) (j : SS d L ι) (hx : 0 < xC d L ι cl δ z i j) :
    (I0 d L ι cl η M K ε).IsTopBid (mC d L ι cl M ε z) i j := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  intro i'
  by_cases hii : i' = i
  · rw [hii]
  rcases i with ⟨a, σ⟩ | ⟨c, a⟩ <;> rcases j with ⟨a', j⟩ | ⟨c', k⟩
  · -- label on a gadget item
    simp only [xC, Sum.elim_inl, xl] at hx
    split_ifs at hx with hc
    swap; · exact absurd hx (lt_irrefl 0)
    obtain ⟨rfl, hj⟩ := hc
    rcases i' with ⟨b, τ⟩ | c''
    · by_cases hb : b = a'
      · subst hb
        have hτ : τ ≠ σ := fun h => hii (by rw [h])
        rcases hj with hj | ⟨hj, hσ⟩
        · subst hj
          simp only [Instance.bid, v_ll, mC, Sum.elim_inl, labelGadgets, labelGadget,
            if_true, Option.elim, if_neg hτ]
          have hm1 : (1 : ℝ) ≤ (if σ = z b then M else 1) := by split_ifs <;> linarith
          have hm2 : (if τ = z b then M else 1) ≤ M := by split_ifs <;> linarith
          have e1 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ η * M)
          have e2 := mul_le_mul_of_nonneg_right hm2 hη.le
          nlinarith
        · subst hj
          have hτz : ¬ τ = z b := fun h => hτ (h.trans hσ.symm)
          simp only [Instance.bid, v_ll, mC, Sum.elim_inl, labelGadgets, labelGadget,
            if_true, Option.elim, if_neg hτz, if_pos hσ]
          have e1 := mul_le_mul_of_nonneg_right hM1 (by positivity : (0 : ℝ) ≤ η * K)
          linarith
      · have h0 : (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) (Sum.inl (b, τ))
            (Sum.inl (a', j)) = 0 := by
          simp [Instance.bid, v_ll, labelGadgets, hb]
        rw [h0]
        exact mul_nonneg (by linarith [(m_bounds (cl := cl) (z := z) hε hεM (Sum.inl (a', σ))).1])
          (val_nonneg hη hK hε hεM _ _)
    · have h0 : (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) (Sum.inr c'')
          (Sum.inl (a', j)) = 0 := by
        simp [Instance.bid, v_rl]
      rw [h0]
      exact mul_nonneg (by linarith [(m_bounds (cl := cl) (z := z) hε hεM (Sum.inl (a', σ))).1])
        (val_nonneg hη hK hε hεM _ _)
  · simp [xC] at hx
  · simp [xC] at hx
  · -- clause-block bidder on a clause-block item
    simp only [xC, Sum.elim_inr] at hx
    split_ifs at hx with h1 h2 h3 h4 h5 h6 <;> try exact absurd hx (lt_irrefl 0)
    all_goals subst h1
    · -- clause item, clause autobidder
      subst h2; subst h3
      exact (other_bid_clause hε hεM c' i' hii).trans
        (le_trans hM1 (clause_bid_ge hε hεM c'))
    all_goals
      have hk : k = 1 := by
        rcases fin2_cases k with h | h
        · contradiction
        · exact h
      subst hk
      rw [bid_inc_item hε hεM c' i', bid_inc_item hε hεM c' _]
    · subst h5; simp only [if_true, if_pos h4]; split_ifs <;> norm_num
    · have ha : a = 1 := (fin2_cases a).resolve_left h5
      subst ha
      simp only [if_pos h4, show (Sum.inr (c', (1 : Fin 2)) : NN d L ι) ≠ Sum.inr (c', 0) by
        intro h; exact absurd (Prod.mk.inj (Sum.inr_injective h)).2 (by decide), if_false, if_true]
      split_ifs <;> norm_num
    · subst h6; simp only [if_true, if_neg h4]; split_ifs <;> linarith

theorem row_cb (c : ι) (a : Fin 2) (g : SS d L ι → ℝ) :
    ∑ j, xC d L ι cl δ z (Sum.inr (c, a)) j * g j =
      xC d L ι cl δ z (Sum.inr (c, a)) (Sum.inr (c, 0)) * g (Sum.inr (c, 0)) +
        xC d L ι cl δ z (Sum.inr (c, a)) (Sum.inr (c, 1)) * g (Sum.inr (c, 1)) := by
  rw [Fintype.sum_sum_type]
  have h0 : ∑ q, xC d L ι cl δ z (Sum.inr (c, a)) (Sum.inl q) * g (Sum.inl q) = 0 := by
    simp [xC]
  rw [h0, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single c, Fin.sum_univ_two]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro k _
    simp [xC, hb]
  · simp

theorem x_cc (c : ι) : xC d L ι cl δ z (Sum.inr (c, 0)) (Sum.inr (c, 0)) = 1 := by simp [xC]
theorem x_ci (c : ι) : xC d L ι cl δ z (Sum.inr (c, 0)) (Sum.inr (c, 1)) =
    if sat d L ι cl z c then δ else 1 := by
  simp [xC, show ¬ ((1 : Fin 2) = 0) by decide]
theorem x_ic (c : ι) : xC d L ι cl δ z (Sum.inr (c, 1)) (Sum.inr (c, 0)) = 0 := by
  simp [xC, show ¬ ((1 : Fin 2) = 0) by decide]
theorem x_ii (c : ι) : xC d L ι cl δ z (Sum.inr (c, 1)) (Sum.inr (c, 1)) =
    if sat d L ι cl z c then 1 - δ else 0 := by
  simp [xC, show ¬ ((1 : Fin 2) = 0) by decide]

theorem ho_clause_le (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) :
    (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inr (c, 0)) (Sum.inr (c, 0)) ≤ 1 :=
  ho_le _ _ _ _ zero_le_one (fun i' hi' => other_bid_clause hε hεM c i' hi')

theorem ho_clause_sat (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) (hs : sat d L ι cl z c) :
    (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inr (c, 0)) (Sum.inr (c, 0)) = 1 := by
  apply le_antisymm (ho_clause_le hε hεM c)
  obtain ⟨p, hp, hz⟩ := hs
  have h := bid_le_ho (I0 d L ι cl η M K ε) (mC d L ι cl M ε z)
    (show (Sum.inl p : NN d L ι) ≠ Sum.inr (c, 0) from Sum.inl_ne_inr) (Sum.inr (c, 0))
  have hb : (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) (Sum.inl p) (Sum.inr (c, 0)) = 1 := by
    simp only [Instance.bid, v_lr, mC, Sum.elim_inl, if_pos hz.symm, true_and, if_pos hp]
    have : M ≠ 0 := by linarith
    field_simp
  linarith

theorem ho_clause_unsat (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) (hs : ¬ sat d L ι cl z c) :
    (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inr (c, 0)) (Sum.inr (c, 0)) ≤
      1 / M := by
  have hM0 : 0 < M := by linarith
  apply ho_le _ _ _ _ (by positivity)
  intro i' hi'
  rcases i' with p | ⟨c', a⟩
  · by_cases hp : p ∈ cl c
    · have hz : ¬ p.2 = z p.1 := fun h => hs ⟨p, hp, h.symm⟩
      simp only [Instance.bid, v_lr, mC, Sum.elim_inl, if_neg hz, true_and, if_pos hp, one_mul,
        le_refl]
    · simp only [Instance.bid, v_lr, true_and, if_neg hp, mul_zero]; positivity
  · have := other_bid_clause (η := η) (K := K) (cl := cl) (z := z) hε hεM c (Sum.inr (c', a)) hi'
    simp only [Instance.bid, v_rr] at this ⊢
    by_cases hc : c' = c
    · subst hc
      rcases fin2_cases a with rfl | rfl
      · exact absurd rfl hi'
      · simp; positivity
    · simp [hc]; positivity

theorem ho_inc_clause (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) :
    (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inr (c, 0)) (Sum.inr (c, 1)) = 1 := by
  have hne : (Sum.inr (c, 1) : NN d L ι) ≠ Sum.inr (c, 0) := by
    intro h; exact absurd (Prod.mk.inj (Sum.inr_injective h)).2 (by decide)
  apply le_antisymm
  · apply ho_le _ _ _ _ zero_le_one
    intro i' hi'
    rw [bid_inc_item hε hεM c i', if_neg hi']
    split_ifs <;> norm_num
  · have h := bid_le_ho (I0 d L ι cl η M K ε) (mC d L ι cl M ε z) hne (Sum.inr (c, 1))
    rw [bid_inc_item hε hεM c, if_neg hne, if_pos rfl] at h
    exact h

theorem ho_inc_inc (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) (hs : sat d L ι cl z c) :
    (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1 := by
  have hne : (Sum.inr (c, 0) : NN d L ι) ≠ Sum.inr (c, 1) := by
    intro h; exact absurd (Prod.mk.inj (Sum.inr_injective h)).2 (by decide)
  apply le_antisymm
  · apply ho_le _ _ _ _ zero_le_one
    intro i' hi'
    rw [bid_inc_item hε hεM c i', if_neg hi']
    split_ifs <;> simp_all
  · have h := bid_le_ho (I0 d L ι cl η M K ε) (mC d L ι cl M ε z) hne (Sum.inr (c, 1))
    rw [bid_inc_item hε hεM c, if_pos rfl, if_pos hs] at h
    exact h

theorem label_ho_le_val (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M)
    (p : Fin d × L) (q : Fin d × Option L) (hx : xC d L ι cl δ z (Sum.inl p) (Sum.inl q) ≠ 0) :
    (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inl p) (Sum.inl q) ≤
      (I0 d L ι cl η M K ε).val (Sum.inl p) (Sum.inl q) := by
  have hM1 : 1 ≤ M := by linarith
  apply ho_le _ _ _ _ (val_nonneg hη hK hε hεM _ _)
  intro i' hi'
  obtain ⟨a, σ⟩ := p
  obtain ⟨a', j⟩ := q
  simp only [xC, Sum.elim_inl, xl] at hx
  split_ifs at hx with hc
  swap; · exact absurd rfl hx
  obtain ⟨rfl, hj⟩ := hc
  rcases i' with ⟨b, τ⟩ | c''
  · by_cases hb : b = a'
    · subst hb
      have hτ : τ ≠ σ := fun h => hi' (by rw [h])
      rcases hj with hj | ⟨hj, hσ⟩
      · subst hj
        simp only [Instance.bid, v_ll, mC, Sum.elim_inl, labelGadgets, labelGadget,
          if_true, Option.elim, if_neg hτ]
        have hm2 : (if τ = z b then M else 1) ≤ M := by split_ifs <;> linarith
        have := mul_le_mul_of_nonneg_right hm2 hη.le
        nlinarith
      · subst hj
        have hτz : ¬ τ = z b := fun h => hτ (h.trans hσ.symm)
        simp only [Instance.bid, v_ll, mC, Sum.elim_inl, labelGadgets, labelGadget,
          if_true, Option.elim, if_neg hτz]
        linarith
    · have h0 : (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) (Sum.inl (b, τ))
          (Sum.inl (a', j)) = 0 := by
        simp [Instance.bid, v_ll, labelGadgets, hb]
      rw [h0]; exact val_nonneg hη hK hε hεM _ _
  · have h0 : (I0 d L ι cl η M K ε).bid (mC d L ι cl M ε z) (Sum.inr c'')
        (Sum.inl (a', j)) = 0 := by
      simp [Instance.bid, v_rl]
    rw [h0]; exact val_nonneg hη hK hε hεM _ _

theorem row_label (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (p : Fin d × L) :
    ∑ j, xC d L ι cl δ z (Sum.inl p) j *
        (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inl p) j ≤
      ∑ j, xC d L ι cl δ z (Sum.inl p) j * (I0 d L ι cl η M K ε).val (Sum.inl p) j := by
  apply Finset.sum_le_sum
  intro j _
  rcases j with q | b
  · by_cases hx : xC d L ι cl δ z (Sum.inl p) (Sum.inl q) = 0
    · rw [hx, zero_mul, zero_mul]
    · have h01 : xC d L ι cl δ z (Sum.inl p) (Sum.inl q) = 1 := by
        simp only [xC, Sum.elim_inl, xl] at hx ⊢; split_ifs at hx ⊢ <;> simp_all
      rw [h01, one_mul, one_mul]
      exact label_ho_le_val hη hK hε hεM p q hx
  · simp [xC]

theorem msafe_label (hη : 0 < η) (hε : 0 < ε) (hεM : 1 + ε < M) (hL : 2 ≤ Fintype.card L)
    (μ : ℝ) (p : Fin d × L) : (I0 d L ι cl η M K ε).msafe μ (Sum.inl p) = 0 := by
  have hM0 : 0 < M := by linarith
  obtain ⟨i, σ⟩ := p
  obtain ⟨σ', hσ'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) σ
  refine ((msafe_zero_of_matching.1 (I0 d L ι cl η M K ε) (Sum.inl (i, σ)) (Sum.inl (i, σ'))
    (Sum.inl (i, some σ)) ?_ ?_ ?_ ?_ ?_).2 μ)
  · intro h; exact hσ' (Prod.mk.inj (Sum.inl_injective h)).2
  · show 1 ≤ M; linarith
  · simp [v_ll, labelGadgets, labelGadget]; positivity
  · show M * (labelGadgets d L η M K).val (i, σ') (i, some σ) =
      (labelGadgets d L η M K).val (i, σ) (i, some σ)
    simp [labelGadgets, labelGadget, hσ']; ring
  · rintro (⟨b, τ⟩ | ⟨c, k⟩) h1 h2
    · show (labelGadgets d L η M K).val (b, τ) (i, some σ) ≤
        (labelGadgets d L η M K).val (i, σ) (i, some σ)
      simp only [labelGadgets, labelGadget, Option.elim, if_true]
      split_ifs <;> nlinarith
    · rw [v_rl]; simp [v_ll, labelGadgets, labelGadget]; positivity

theorem msafe_inc (hε : 0 < ε) (hεM : 1 + ε < M) (μ : ℝ) (c : ι) :
    (I0 d L ι cl η M K ε).msafe μ (Sum.inr (c, 1)) = 0 := by
  have hM0 : 0 < M := by linarith
  have hempty : {mi | 1 ≤ mi ∧ (I0 d L ι cl η M K ε).PacingDominated (Sum.inr (c, 1)) mi} = ∅ := by
    ext mi
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hmi ⟨m', hm', hm'M, hdom⟩
    have hne : (Sum.inr (c, 0) : NN d L ι) ≠ Sum.inr (c, 1) := by
      intro h; exact absurd (Prod.mk.inj (Sum.inr_injective h)).2 (by decide)
    -- use the multipliers in which the clause autobidder sits at `M/(1+ε)`
    let mo : NN d L ι → ℝ := fun i' => if i' = Sum.inr (c, 0) then M / (1 + ε) else 1
    have hmo' : ∀ i', i' ≠ (Sum.inr (c, 1) : NN d L ι) →
        1 ≤ mo i' ∧ mo i' ≤ (I0 d L ι cl η M K ε).M := by
      intro i' _
      simp only [mo]
      split_ifs
      · constructor
        · rw [le_div_iff₀ (by linarith)]; linarith
        · show M / (1 + ε) ≤ M
          rw [div_le_iff₀ (by linarith)]; nlinarith
      · constructor
        · exact le_rfl
        · show (1 : ℝ) ≤ M; linarith
    have hval : ∀ i', mo i' * (I0 d L ι cl η M K ε).val i' (Sum.inr (c, 1)) =
        if i' = Sum.inr (c, 0) then 1 else
          (if i' = Sum.inr (c, 1) then 1 else 0) := by
      intro i'
      rcases i' with p | ⟨c', a⟩
      · simp [mo, v_lr, show ¬ ((1 : Fin 2) = 0) by decide]
      · by_cases hc : c' = c
        · subst hc
          rcases fin2_cases a with rfl | rfl
          · simp only [mo, if_true, v_rr, show ¬ ((1 : Fin 2) = 0) by decide, if_false]
            field_simp
          · simp [mo, v_rr, show ¬ ((1 : Fin 2) = 0) by decide, hne.symm]
        · have h1 : (Sum.inr (c', a) : NN d L ι) ≠ Sum.inr (c, 0) := by
            intro h; exact hc (Prod.mk.inj (Sum.inr_injective h)).1
          have h2 : (Sum.inr (c', a) : NN d L ι) ≠ Sum.inr (c, 1) := by
            intro h; exact hc (Prod.mk.inj (Sum.inr_injective h)).1
          simp [mo, v_rr, hc, h1, h2]
    have hvi : (I0 d L ι cl η M K ε).val (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1 := by
      simp [v_rr, show ¬ ((1 : Fin 2) = 0) by decide]
    have key := hdom mo hmo' (Sum.inr (c, 1)) (by
      intro i' hi'
      rw [hval i', hvi, mul_one]
      split_ifs <;> linarith) (Sum.inr (c, 0)) hne
    rw [hval, if_pos rfl, hvi] at key
    exact lt_irrefl _ key
  unfold Instance.msafe
  rw [hempty, Real.sSup_empty, mul_zero]

theorem v_cc (c : ι) : (I0 d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 0)) = 1 + ε := by
  simp [v_rr]
theorem v_ci (c : ι) :
    (I0 d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 1)) = (1 + ε) / M := by
  simp [v_rr, show ¬ ((1 : Fin 2) = 0) by decide]
theorem v_ic (c : ι) : (I0 d L ι cl η M K ε).val (Sum.inr (c, 1)) (Sum.inr (c, 0)) = 0 := by
  simp [v_rr, show ¬ ((1 : Fin 2) = 0) by decide]
theorem v_ii (c : ι) : (I0 d L ι cl η M K ε).val (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1 := by
  simp [v_rr, show ¬ ((1 : Fin 2) = 0) by decide]

theorem rowV_clause (c : ι) :
    ∑ j, xC d L ι cl δ z (Sum.inr (c, 0)) j * (I0 d L ι cl η M K ε).val (Sum.inr (c, 0)) j =
      (1 + ε) + (if sat d L ι cl z c then δ else 1) * ((1 + ε) / M) := by
  rw [row_cb, x_cc, x_ci, v_cc, v_ci, one_mul]

theorem rowP_clause_sat (hε : 0 < ε) (hεM : 1 + ε < M) (c : ι) (hs : sat d L ι cl z c) :
    ∑ j, xC d L ι cl δ z (Sum.inr (c, 0)) j *
        (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) (Sum.inr (c, 0)) j = 1 + δ := by
  rw [row_cb, x_cc, x_ci, if_pos hs, ho_clause_sat hε hεM c hs, ho_inc_clause hε hεM c]
  ring

theorem row_ros (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M)
    (hδ : δ * (1 - (1 + ε) / M) ≤ ε) (i : NN d L ι) :
    ∑ j, xC d L ι cl δ z i j * (I0 d L ι cl η M K ε).highestOther (mC d L ι cl M ε z) i j ≤
      ∑ j, xC d L ι cl δ z i j * (I0 d L ι cl η M K ε).val i j := by
  have hM0 : 0 < M := by linarith
  rcases i with p | ⟨c, a⟩
  · exact row_label hη hK hε hεM p
  · rcases fin2_cases a with rfl | rfl
    · rw [rowV_clause]
      by_cases hs : sat d L ι cl z c
      · rw [rowP_clause_sat hε hεM c hs, if_pos hs]
        have : δ * (1 - (1 + ε) / M) = δ - δ * ((1 + ε) / M) := by ring
        linarith
      · rw [row_cb, x_cc, x_ci, if_neg hs, ho_inc_clause hε hεM c]
        have h1 := ho_clause_unsat (η := η) (K := K) hε hεM c hs
        have h2 : 1 / M ≤ (1 + ε) / M := by
          apply div_le_div_of_nonneg_right _ hM0.le; linarith
        linarith
    · rw [row_cb, row_cb, x_ic, x_ii, v_ic, v_ii]
      by_cases hs : sat d L ι cl z c
      · rw [if_pos hs, ho_inc_inc hε hεM c hs]; simp
      · rw [if_neg hs]; simp

theorem ratio_sat (hε : 0 < ε) (hεM : 1 + ε < M) (hδ0 : 0 ≤ δ)
    (hδ : δ * (1 - (1 + ε) / M) = ε) (c : ι) (hs : sat d L ι cl z c) (τ : ℕ)
    (hτ : 1 ≤ τ) :
    (I0 d L ι cl η M K ε).ratio (fun _ => mC d L ι cl M ε z) (fun _ => xC d L ι cl δ z)
      (Sum.inr (c, 0)) τ = ENNReal.ofReal 1 := by
  have hM0 : 0 < M := by linarith
  have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  unfold Instance.ratio Instance.cumValue Instance.cumPayment
  simp only [rowV_clause, rowP_clause_sat hε hεM c hs, if_pos hs, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [div_eq_one_iff_eq (by positivity)]
  have : δ * (1 - (1 + ε) / M) = δ - δ * ((1 + ε) / M) := by ring
  have h2 : (τ : ℝ) * ((1 + ε) + δ * ((1 + ε) / M)) = τ * (1 + δ) := by
    congr 1; linarith
  linarith

/-- The largest value of a gadget item. -/
def capQ (η M K : ℝ) (q : Fin d × Option L) : ℝ := Option.elim q.2 (η * K) (fun _ => η * M)

theorem welfare_round (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    η * (d * (Fintype.card L * M + K)) +
        ∑ c, ((1 + ε) + (if sat d L ι cl z c then 1 - δ else 0)) ≤
      ∑ i, ∑ j, xC d L ι cl δ z i j * (I0 d L ι cl η M K ε).val i j := by
  have hnn : ∀ i j, 0 ≤ xC d L ι cl δ z i j * (I0 d L ι cl η M K ε).val i j := fun i j =>
    mul_nonneg (x_range hδ0 hδ1 i j).1 (val_nonneg hη hK hε hεM i j)
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  have hcap : ∑ q : Fin d × Option L, capQ (d := d) (L := L) η M K q = η * (d * (Fintype.card L * M + K)) := by
    rw [Fintype.sum_prod_type]
    simp only [capQ, Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hg : ∀ q : Fin d × Option L, capQ (d := d) (L := L) η M K q ≤
      ∑ i, xC d L ι cl δ z i (Sum.inl q) * (I0 d L ι cl η M K ε).val i (Sum.inl q) := by
    rintro ⟨a, j⟩
    have hw := Finset.single_le_sum (fun i _ => hnn i (Sum.inl (a, j)))
      (Finset.mem_univ (Sum.inl (a, Option.elim j (z a) id) : NN d L ι))
    refine le_trans (le_of_eq ?_) hw
    cases j with
    | none => simp [capQ, xC, xl, v_ll, labelGadgets, labelGadget]
    | some σ => simp [capQ, xC, xl, v_ll, labelGadgets, labelGadget]
  have hc : ∀ c : ι, (1 + ε) + (if sat d L ι cl z c then 1 - δ else 0) ≤
      ∑ k : Fin 2, ∑ i, xC d L ι cl δ z i (Sum.inr (c, k)) *
        (I0 d L ι cl η M K ε).val i (Sum.inr (c, k)) := by
    intro c
    rw [Fin.sum_univ_two]
    have h0 := Finset.single_le_sum (fun i _ => hnn i (Sum.inr (c, 0)))
      (Finset.mem_univ (Sum.inr (c, 0) : NN d L ι))
    have h1 := Finset.single_le_sum (fun i _ => hnn i (Sum.inr (c, 1)))
      (Finset.mem_univ (Sum.inr (c, 1) : NN d L ι))
    rw [x_cc, v_cc, one_mul] at h0
    rw [x_ii, v_ii, mul_one] at h1
    split_ifs at h1 ⊢ <;> linarith
  have h2 := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hc c)
  rw [← Fintype.sum_prod_type'] at h2
  have h3 := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hg q)
  rw [hcap] at h3
  linarith

theorem avg_const (t₁ t₂ : ℕ) (h : t₁ < t₂) (a : ℝ) :
    (1 / ((t₂ : ℝ) - t₁)) * ∑ _τ ∈ Finset.Icc (t₁ + 1) t₂, a = a := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((t₂ + 1 - (t₁ + 1) : ℕ) : ℝ) = (t₂ : ℝ) - t₁ := by
    rw [show t₂ + 1 - (t₁ + 1) = t₂ - t₁ by omega, Nat.cast_sub h.le]
  rw [this]
  have : (0 : ℝ) < (t₂ : ℝ) - t₁ := by
    have : (t₁ : ℝ) < t₂ := by exact_mod_cast h
    linarith
  field_simp

end T49D


theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι]
    (hL : 2 ≤ Fintype.card L) (cl : ι → Finset (Fin d × L)) (η M K ε α β μ : ℝ) (hη : 0 < η)
    (hK : 0 < K) (hε : 0 < ε) (hε1 : ε < 1) (hMε : 1 + ε ≤ M * (1 - ε)) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : Fin d → L) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
      (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
      (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x ∧
      (∀ c : ℝ, 0 < c → ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
        α * (T : ℝ) < (t₂ : ℝ) - t₁ →
        (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
          ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
        min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
          (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) ∧
      η * (d * (Fintype.card L * M + K)) + (1 + ε) * Fintype.card ι +
          (1 - ε * M / (M - 1 - ε)) *
            ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
        (wcspInstance d L ι cl η M K ε).seqWelfare T x := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hε1' : (0:ℝ) < 1 - ε := by linarith
  have hM0 : 0 < M := by
    by_contra h; push_neg at h
    have : M * (1 - ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hε1'.le
    linarith
  have hD : 0 < M - 1 - ε := by nlinarith
  have hεM : 1 + ε < M := by linarith
  set δ := ε * M / (M - 1 - ε) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one hD]; nlinarith
  have hδ : δ * (1 - (1 + ε) / M) = ε := by
    rw [hδdef]; field_simp; ring
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have h3 : ∀ c : ℝ, 0 < c → ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T,
      ∀ t₂ ∈ Finset.Icc 1 T, α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1), ENNReal.ofReal (1 + s') ≤
        (wcspInstance d L ι cl η M K ε).ratio (fun _ => T49D.mC d L ι cl M ε z)
          (fun _ => T49D.xC d L ι cl δ z) i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂,
          (fun _ => T49D.mC d L ι cl M ε z) τ i := by
    intro c hc s' hs' i t₁ ht₁ t₂ ht₂ hαt hr
    have hlt : t₁ < t₂ := by
      have : (0 : ℝ) ≤ α * T := by positivity
      have : (t₁ : ℝ) < t₂ := by linarith
      exact_mod_cast this
    rw [T49D.avg_const t₁ t₂ hlt]
    have hmb := T49D.m_bounds (cl := cl) (z := z) hε hεM i
    rcases i with p | ⟨c', a⟩
    · rw [T49D.msafe_label hη hε hεM hL μ p, mul_zero, min_eq_right hM0.le]; linarith
    · rcases T49D.fin2_cases a with rfl | rfl
      · by_cases hs : T49D.sat d L ι cl z c'
        · exfalso
          have ht1 : 1 ≤ t₁ := (Finset.mem_Icc.1 ht₁).1
          have hr1 := hr t₁ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
          rw [T49D.ratio_sat hε hεM hδ0 hδ c' hs t₁ ht1,
            ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hr1
          linarith
        · apply min_le_of_left_le
          rw [T49D.mC_clause, if_neg hs]
      · rw [T49D.msafe_inc hε hεM μ c', mul_zero, min_eq_right hM0.le]; linarith
  refine ⟨fun _ => T49D.mC d L ι cl M ε z, fun _ => T49D.xC d L ι cl δ z,
    ⟨⟨hT, fun t _ => ⟨T49D.m_bounds hε hεM, T49D.x_range hδ0 hδ1,
      T49D.top_bid hη hK hε hε1 hεM, T49D.col_sum hε⟩, ?_⟩, ?_, ⟨1, one_pos, h3 1 one_pos⟩⟩,
    h3, ?_⟩
  · -- RoS
    intro i
    have h := T49D.row_ros (cl := cl) (z := z) hη hK hε hεM hδ.le i
    have : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∑ j, T49D.xC d L ι cl δ z i j *
          (wcspInstance d L ι cl η M K ε).highestOther (T49D.mC d L ι cl M ε z) i j ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∑ j, T49D.xC d L ι cl δ z i j * (wcspInstance d L ι cl η M K ε).val i j := by
      gcongr with t _
    show _ ≥ _
    linarith
  · -- Item 2
    intro i t _
    have hmb := T49D.m_bounds (cl := cl) (z := z) hε hεM i
    rcases i with p | ⟨c', a⟩
    · rw [T49D.msafe_label hη hε hεM hL μ p]; linarith
    · rcases T49D.fin2_cases a with rfl | rfl
      · rw [(thm49_clause_msafe d L ι cl η M K ε μ hη hK hε hεM c').1]
        show (1 - μ) * (M / (1 + ε)) ≤ T49D.mC d L ι cl M ε z (Sum.inr (c', 0))
        rw [T49D.mC_clause]
        have hq : 0 < M / (1 + ε) := by positivity
        have h1 : (1 - μ) * (M / (1 + ε)) ≤ M / (1 + ε) := by
          have := mul_nonneg hμ0 hq.le
          rw [sub_mul, one_mul]; linarith
        have h2 : M / (1 + ε) ≤ M := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        split_ifs <;> linarith
      · rw [T49D.msafe_inc hε hεM μ c']; linarith
  · -- welfare
    have hw := T49D.welfare_round (cl := cl) (z := z) hη hK hε hεM hδ0 hδ1 (ι := ι) (d := d)
      (L := L)
    have hsum : ∑ c, ((1 + ε) + (if T49D.sat d L ι cl z c then 1 - δ else 0)) =
        (1 + ε) * Fintype.card ι +
          (1 - δ) * ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (T49D.sat d L ι cl z)).card =
          (Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card := by
        congr 1; ext c; simp [T49D.sat]
      rw [hcard]; ring
    unfold Instance.seqWelfare
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
      show ∀ y : ℝ, 1 / (T : ℝ) * (T * y) = y from fun y => by field_simp]
    linarith
