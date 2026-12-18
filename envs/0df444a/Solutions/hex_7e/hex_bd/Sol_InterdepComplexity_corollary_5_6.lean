-- Prove2me | solution 1 for InterdepComplexity.corollary_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:20:48.834973+00:00
-- url     : https://prove2.me/submissions/b7436fae-e133-434e-b46f-c065b34e6f66

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_ae.hex_f5.Def_InterdepComplexity_QueryTrees
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses

-- ===== Solutions/T5/Adv.lean =====
section
namespace InterdepComplexity

/-- The list of queries made by `T` against the oracle `O`. -/
def QueryTree.pathQ {Q R : Type} (O : Q → ℚ) : QueryTree Q R → List Q
  | .leaf _ => []
  | .query q next => q :: (next (O q)).pathQ O

theorem QueryTree.pathQ_length {Q R : Type} (O : Q → ℚ) :
    ∀ T : QueryTree Q R, (T.pathQ O).length = T.numQueries O
  | .leaf _ => rfl
  | .query q next => by
      simp [QueryTree.pathQ, QueryTree.numQueries, QueryTree.pathQ_length O (next (O q))]

theorem QueryTree.eval_eq_of_agree {Q R : Type} (O O' : Q → ℚ) :
    ∀ T : QueryTree Q R, (∀ q ∈ T.pathQ O, O q = O' q) → T.eval O = T.eval O'
  | .leaf _, _ => rfl
  | .query q next, h => by
      have hq : O q = O' q := h q (by simp [QueryTree.pathQ])
      have := QueryTree.eval_eq_of_agree O O' (next (O q))
        (fun q' hq' => h q' (by simp [QueryTree.pathQ, hq']))
      simp only [QueryTree.eval]
      rw [← hq]; exact this

theorem needsQueries_of_sensitive {n k : ℕ} {R : Type}
    (Fam : Set (Fin n → Profile n k → ℚ))
    (Correct : (Fin n → Profile n k → ℚ) → R → Prop) (B : ℝ)
    (vbar : Fin n → Profile n k → ℚ) (hbar : vbar ∈ Fam)
    (E1 E2 : Finset (Fin n × Profile n k)) (h1 : B ≤ E1.card) (h2 : B ≤ E2.card)
    (w1 w2 : Fin n × Profile n k → (Fin n → Profile n k → ℚ))
    (hw1 : ∀ e ∈ E1, w1 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w1 e) q = oracleOf vbar q)
    (hw2 : ∀ e ∈ E2, w2 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w2 e) q = oracleOf vbar q)
    (hcorr : ∀ e1 ∈ E1, ∀ e2 ∈ E2, ∀ r, Correct (w1 e1) r → Correct (w2 e2) r → False) :
    NeedsQueries Fam Correct B := by
  intro T hT
  by_contra hcon
  push_neg at hcon
  have hq := hcon vbar hbar
  set L := T.pathQ (oracleOf vbar) with hL
  have hlen : (L.toFinset.card : ℝ) < B := by
    have : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    rw [hL, QueryTree.pathQ_length] at this
    exact lt_of_le_of_lt (by exact_mod_cast this) hq
  obtain ⟨e1, he1, he1L⟩ : ∃ e ∈ E1, e ∉ L.toFinset :=
    Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast lt_of_lt_of_le hlen h1)
  obtain ⟨e2, he2, he2L⟩ : ∃ e ∈ E2, e ∉ L.toFinset :=
    Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast lt_of_lt_of_le hlen h2)
  have ev1 : T.eval (oracleOf (w1 e1)) = T.eval (oracleOf vbar) := by
    symm
    apply QueryTree.eval_eq_of_agree
    intro q hqL
    have hne : q ≠ e1 := by rintro rfl; exact he1L (List.mem_toFinset.mpr hqL)
    exact ((hw1 e1 he1).2 q hne).symm
  have ev2 : T.eval (oracleOf (w2 e2)) = T.eval (oracleOf vbar) := by
    symm
    apply QueryTree.eval_eq_of_agree
    intro q hqL
    have hne : q ≠ e2 := by rintro rfl; exact he2L (List.mem_toFinset.mpr hqL)
    exact ((hw2 e2 he2).2 q hne).symm
  have c1 := hT _ (hw1 e1 he1).1
  have c2 := hT _ (hw2 e2 he2).1
  rw [ev1] at c1; rw [ev2] at c2
  exact hcorr e1 he1 e2 he2 _ c1 c2

end InterdepComplexity
end

-- ===== Solutions/T5/Hard.lean =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace InterdepComplexity
namespace T5

variable {m l : ℕ}

/-- sum of the signals -/
def psum {n k : ℕ} (s : Profile n k) : ℕ := ∑ j, (s j).val

theorem psum_update {n k : ℕ} (s : Profile n k) (i : Fin n) (t : Fin k) :
    psum (Function.update s i t) + (s i).val = psum s + t.val := by
  unfold psum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ x ∈ Finset.univ.erase i, ((Function.update s i t) x).val = ∑ x ∈ Finset.univ.erase i, (s x).val := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]; ring

theorem update_eq_join {n k : ℕ} (s : Profile n k) (i : Fin n) (t : Fin k) :
    Function.update s i t = join i t (others s i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [join]
  · simp [join, others, h, Function.update_of_ne h]

theorem join_eq_update {n k : ℕ} (i : Fin n) (t t' : Fin k) (r : Others n k i) :
    join i t r = Function.update (join i t' r) i t := by
  funext j
  by_cases h : j = i
  · subst h; simp [join]
  · simp [join, h, Function.update_of_ne h]

/-- the middle signal -/
def cK (l : ℕ) : Fin (l + 2) := ⟨(l + 2) / 2, by omega⟩

/-- the base profile -/
def sbar (m l : ℕ) : Profile (m + 2) (l + 2) := fun _ => cK l

/-- distance from the middle -/
def pd (l t : ℕ) : ℕ := (t - (l + 2) / 2) + ((l + 2) / 2 - t)

/-- the partner of agent `0` at first signal `t` -/
def pa (m l : ℕ) (t : Fin (l + 2)) : Fin (m + 2) := ⟨min (pd l t.val + 1) (m + 1), by omega⟩

theorem pa_ne_zero (t : Fin (l + 2)) : pa m l t ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [pa] at this

/-- base ratio-1 agents -/
def base (m l : ℕ) (i : Fin (m + 2)) (s : Profile (m + 2) (l + 2)) : Prop :=
  i = 0 ∨ i = pa m l (s 0)

/-- ratio-1 agents of the instance modified at the entry `o` -/
def good (m l : ℕ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) (i : Fin (m + 2))
    (s : Profile (m + 2) (l + 2)) : Prop :=
  base m l i s ∧ o ≠ some (i, s)

instance (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) (i : Fin (m + 2))
    (s : Profile (m + 2) (l + 2)) : Decidable (good m l o i s) := by
  unfold good base; infer_instance

theorem exists_good (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2)))
    (s : Profile (m + 2) (l + 2)) : ∃ i, good m l o i s := by
  by_cases h : o = some (0, s)
  · refine ⟨pa m l (s 0), Or.inr rfl, ?_⟩
    rw [h]; intro h'
    have := congrArg Prod.fst (Option.some_injective _ h')
    exact pa_ne_zero (s 0) this.symm
  · exact ⟨0, Or.inl rfl, h⟩

/-- the ratio pattern -/
def rr (m l : ℕ) (ε : ℚ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) (i : Fin (m + 2))
    (s : Profile (m + 2) (l + 2)) : ℚ :=
  if good m l o i s then 1 else ε

/-- the value table -/
def tab (m l : ℕ) (ε M : ℚ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    Fin (m + 2) → Profile (m + 2) (l + 2) → ℚ :=
  fun i s => rr m l ε o i s * M ^ psum s

theorem iSup_eq_of {ι : Type} [Finite ι] (f : ι → ℝ) (b : ℝ) (h1 : ∀ j, f j ≤ b)
    (h2 : ∃ j, f j = b) : ⨆ j, f j = b := by
  obtain ⟨j, hj⟩ := h2
  have : Nonempty ι := ⟨j⟩
  exact le_antisymm (ciSup_le h1) (hj ▸ le_ciSup (Set.finite_range f).bddAbove j)

theorem iInf_eq_of {ι : Type} [Finite ι] (f : ι → ℝ) (b : ℝ) (h1 : ∀ j, b ≤ f j)
    (h2 : ∃ j, f j = b) : ⨅ j, f j = b := by
  obtain ⟨j, hj⟩ := h2
  have : Nonempty ι := ⟨j⟩
  exact le_antisymm (hj ▸ ciInf_le (Set.finite_range f).bddBelow j) (le_ciInf h1)

section facts
variable (ε M : ℚ) (hε : 0 < ε) (hε1 : ε < 1) (hM : 2 ≤ ε * M)
include hε hε1 hM

theorem M_ge_one : 1 ≤ M := by
  by_contra h; push_neg at h
  nlinarith

theorem rr_pos (o) (i) (s) : 0 < rr m l ε o i s := by
  unfold rr; split_ifs <;> linarith

theorem rr_le_one (o) (i) (s) : rr m l ε o i s ≤ 1 := by
  unfold rr; split_ifs <;> linarith

theorem rr_ge (o) (i) (s) : ε ≤ rr m l ε o i s := by
  unfold rr; split_ifs <;> linarith

theorem tab_pos (o) (i) (s) : 0 < tab m l ε M o i s := by
  unfold tab
  have := M_ge_one ε M hε hε1 hM
  exact mul_pos (rr_pos ε M hε hε1 hM o i s) (pow_pos (by linarith) _)

/-- strict growth with the signal sum -/
theorem tab_lt_of_psum (o) (i j) (s s' : Profile (m + 2) (l + 2)) (h : psum s < psum s') :
    tab m l ε M o i s < tab m l ε M o j s' := by
  have hM1 := M_ge_one ε M hε hε1 hM
  unfold tab
  obtain ⟨d, hd⟩ : ∃ d, psum s' = psum s + 1 + d := ⟨psum s' - psum s - 1, by omega⟩
  rw [hd, pow_add, pow_succ]
  have h1 : rr m l ε o i s * M ^ psum s ≤ M ^ psum s := by
    have := rr_le_one ε M hε hε1 hM o i s
    have : 0 < M ^ psum s := pow_pos (by linarith) _
    nlinarith
  have h2 : 1 ≤ M ^ d := one_le_pow₀ hM1
  have h3 := rr_ge ε M hε hε1 hM o j s'
  have hp : 0 < M ^ psum s := pow_pos (by linarith) _
  -- ε * M ^ psum s * M ≥ 2 M^psum s
  have h4 : 2 * M ^ psum s ≤ rr m l ε o j s' * (M ^ psum s * M * M ^ d) := by
    have : ε * M ≤ rr m l ε o j s' * M := by nlinarith
    calc 2 * M ^ psum s ≤ (ε * M) * M ^ psum s := by nlinarith
      _ ≤ (rr m l ε o j s' * M) * M ^ psum s := by nlinarith
      _ = rr m l ε o j s' * (M ^ psum s * M * 1) := by ring
      _ ≤ rr m l ε o j s' * (M ^ psum s * M * M ^ d) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply mul_le_mul_of_nonneg_left h2 (by nlinarith)
  linarith

theorem toReal_tab (o) (i) (s) :
    toReal (tab m l ε M o) i s = (rr m l ε o i s : ℝ) * (M : ℝ) ^ psum s := by
  simp [toReal, tab]

theorem valueRatios_tab (o) (i) (s) :
    valueRatios (toReal (tab m l ε M o)) i s = (rr m l ε o i s : ℝ) := by
  have hM1 := M_ge_one ε M hε hε1 hM
  have hW : (0 : ℝ) < (M : ℝ) ^ psum s := pow_pos (by exact_mod_cast (by linarith : (0:ℚ) < M)) _
  have hsup : (⨆ j, toReal (tab m l ε M o) j s) = (M : ℝ) ^ psum s := by
    apply iSup_eq_of
    · intro j
      rw [toReal_tab ε M hε hε1 hM]
      have : (rr m l ε o j s : ℝ) ≤ 1 := by exact_mod_cast rr_le_one ε M hε hε1 hM o j s
      nlinarith
    · obtain ⟨j, hj⟩ := exists_good o s
      exact ⟨j, by rw [toReal_tab ε M hε hε1 hM]; simp [rr, hj]⟩
  unfold valueRatios
  rw [hsup, toReal_tab ε M hε hε1 hM]
  field_simp

theorem valueOrders_tab_iff (o) (i : Fin (m + 2)) (r : Others (m + 2) (l + 2) i) (t t' : Fin (l + 2)) :
    valueOrders (toReal (tab m l ε M o)) i r t t' ↔ t < t' := by
  unfold valueOrders
  have key : ∀ a b : Fin (l + 2), a < b → psum (join i a r) < psum (join i b r) := by
    intro a b hab
    have h := psum_update (join i b r) i a
    rw [← join_eq_update] at h
    have : (join i b r i) = b := by simp [join]
    rw [this] at h
    have : a.val < b.val := hab
    omega
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    rcases lt_or_eq_of_le hc with hlt | heq
    · have := tab_lt_of_psum ε M hε hε1 hM o i i _ _ (key t' t hlt)
      have : (tab m l ε M o i (join i t' r) : ℝ) < tab m l ε M o i (join i t r) := by exact_mod_cast this
      simp only [toReal] at h
      linarith
    · subst heq; simp only [toReal] at h; exact lt_irrefl _ h
  · intro h
    have := tab_lt_of_psum ε M hε hε1 hM o i i _ _ (key t t' h)
    simp only [toReal]; exact_mod_cast this

theorem nondecreasing_tab (o) : IsNondecreasing (toReal (tab m l ε M o)) := by
  intro i j s t t' htt
  rcases lt_or_eq_of_le htt with hlt | heq
  · have h1 := psum_update s j t
    have h2 := psum_update s j t'
    have : t.val < t'.val := hlt
    have := tab_lt_of_psum ε M hε hε1 hM o i i (Function.update s j t) (Function.update s j t')
      (by omega)
    simp only [toReal]; exact_mod_cast this.le
  · subst heq; exact le_rfl

/-- cost table -/
def ctab (m l : ℕ) (ε M : ℚ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    Fin (m + 2) → Profile (m + 2) (l + 2) → ℚ :=
  fun i s => 1 / tab m l ε M o i s

theorem ctab_pos (o) (i) (s) : 0 < ctab m l ε M o i s := by
  unfold ctab; exact one_div_pos.mpr (tab_pos ε M hε hε1 hM o i s)

theorem costRatios_ctab (o) (i) (s) :
    costRatios (toReal (ctab m l ε M o)) i s = (rr m l ε o i s : ℝ) := by
  have hM1 := M_ge_one ε M hε hε1 hM
  have hW : (0 : ℝ) < (M : ℝ) ^ psum s := pow_pos (by exact_mod_cast (by linarith : (0:ℚ) < M)) _
  have hc : ∀ j, toReal (ctab m l ε M o) j s = 1 / ((rr m l ε o j s : ℝ) * (M : ℝ) ^ psum s) := by
    intro j; simp [toReal, ctab, tab]
  have hinf : (⨅ j, toReal (ctab m l ε M o) j s) = 1 / (M : ℝ) ^ psum s := by
    apply iInf_eq_of
    · intro j
      rw [hc]
      have h1 : (rr m l ε o j s : ℝ) ≤ 1 := by exact_mod_cast rr_le_one ε M hε hε1 hM o j s
      have h2 : (0 : ℝ) < rr m l ε o j s := by exact_mod_cast rr_pos ε M hε hε1 hM o j s
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    · obtain ⟨j, hj⟩ := exists_good o s
      exact ⟨j, by rw [hc]; simp [rr, hj]⟩
  unfold costRatios
  rw [hinf, hc]
  have h2 : (0 : ℝ) < rr m l ε o i s := by exact_mod_cast rr_pos ε M hε hε1 hM o i s
  field_simp

theorem costOrders_ctab_iff (o) (i : Fin (m + 2)) (r : Others (m + 2) (l + 2) i) (t t' : Fin (l + 2)) :
    costOrders (toReal (ctab m l ε M o)) i r t t' ↔ t < t' := by
  rw [← valueOrders_tab_iff ε M hε hε1 hM o i r t t']
  unfold costOrders valueOrders
  simp only [toReal, ctab]
  have h1 := tab_pos ε M hε hε1 hM o i (join i t r)
  have h2 := tab_pos ε M hε hε1 hM o i (join i t' r)
  push_cast
  rw [one_div_lt_one_div (by exact_mod_cast h2) (by exact_mod_cast h1)]

theorem nonincreasing_ctab (o) : IsNonincreasing (toReal (ctab m l ε M o)) := by
  intro i j s t t' htt
  have := nondecreasing_tab ε M hε hε1 hM o i j s t t' htt
  simp only [toReal, ctab] at this ⊢
  have h1 := tab_pos ε M hε hε1 hM o i (Function.update s j t)
  push_cast
  exact one_div_le_one_div_of_le (by exact_mod_cast h1) this

end facts

/-! ### Deterministic rules from a predicate -/

/-- `x_0 = [W]`, `x_{pa(s_0)} = [¬ W]`. -/
noncomputable def ruleOf (m l : ℕ) (W : Profile (m + 2) (l + 2) → Prop) : AllocRule (m + 2) (l + 2) :=
  fun i s => by
    classical
    exact if i = 0 then (if W s then 1 else 0) else if i = pa m l (s 0) then (if W s then 0 else 1) else 0

theorem ruleOf_sum (W : Profile (m + 2) (l + 2) → Prop) (s) : ∑ i, ruleOf m l W i s = 1 := by
  classical
  rw [Fintype.sum_eq_add 0 (pa m l (s 0)) (pa_ne_zero (s 0)).symm]
  · have := pa_ne_zero (m := m) (s 0)
    simp only [ruleOf, if_true, if_neg this]
    split_ifs <;> norm_num
  · rintro x ⟨h1, h2⟩
    simp [ruleOf, h1, h2]

theorem ruleOf_mem (σ : SignalOrders (m + 2) (l + 2)) (hσ : ∀ i r t t', σ i r t t' → t < t')
    (W : Profile (m + 2) (l + 2) → Prop)
    (hW0 : ∀ p (t t' : Fin (l + 2)), t ≤ t' → W (Function.update p 0 t) → W (Function.update p 0 t'))
    (hWj : ∀ p (j : Fin (m + 2)), j ≠ 0 → ∀ t t' : Fin (l + 2), t ≤ t' →
      W (Function.update p j t') → W (Function.update p j t)) :
    ruleOf m l W ∈ detTruthful σ := by
  classical
  refine ⟨⟨?_, fun s => ruleOf_sum W s, ?_⟩, ?_⟩
  · intro i s; unfold ruleOf; split_ifs <;> norm_num
  · intro i r t t' hst
    have htt := (hσ i r t t' hst).le
    rw [join_eq_update i t t' r]
    conv_rhs => rw [show join i t' r = Function.update (join i t' r) i t' from
      (Function.update_eq_self_iff.mpr (by simp [join])).symm]
    set P := join i t' r
    by_cases hi : i = 0
    · subst hi
      unfold ruleOf
      simp only [if_true]
      by_cases hw : W (Function.update P 0 t)
      · simp [hw, hW0 P t t' htt hw]
      · simp only [hw, if_false]; split_ifs <;> norm_num
    · have e1 : (Function.update P i t) 0 = P 0 := Function.update_of_ne (Ne.symm hi) _ _
      have e2 : (Function.update P i t') 0 = P 0 := Function.update_of_ne (Ne.symm hi) _ _
      unfold ruleOf
      simp only [hi, if_false, e1, e2]
      by_cases hp : i = pa m l (P 0)
      · rw [if_pos hp, if_pos hp]
        by_cases hw : W (Function.update P i t')
        · simp [hw, hWj P i hi t t' htt hw]
        · simp only [hw, if_false]; split_ifs <;> norm_num
      · simp [hp]
  · intro i s; unfold ruleOf; split_ifs <;> simp

/-! ### Supports and ratios -/

section supp
variable (ε : ℚ) (hε : 0 < ε) (hε1 : ε < 1)
  (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2)))
include hε hε1

/-- the ratio pattern as reals -/
noncomputable def rho (m l : ℕ) (ε : ℚ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    Fin (m + 2) → Profile (m + 2) (l + 2) → ℝ :=
  fun i s => (rr m l ε o i s : ℝ)

theorem rho_pos (i s) : 0 < rho m l ε o i s := by
  unfold rho rr; split_ifs
  · norm_num
  · exact_mod_cast hε

theorem rho_le_one (i s) : rho m l ε o i s ≤ 1 := by
  unfold rho rr; split_ifs
  · norm_num
  · exact_mod_cast hε1.le

theorem rho_ge (i s) : (ε : ℝ) ≤ rho m l ε o i s := by
  unfold rho rr; split_ifs
  · exact_mod_cast hε1.le
  · exact le_rfl

theorem rho_bad {i s} (h : ¬ good m l o i s) : rho m l ε o i s = ε := by
  simp [rho, rr, h]

theorem rho_good {i s} (h : good m l o i s) : rho m l ε o i s = 1 := by
  simp [rho, rr, h]

variable {x : AllocRule (m + 2) (l + 2)}

theorem S_le (hx0 : ∀ i s, 0 ≤ x i s) (hx1 : ∀ s, ∑ i, x i s = 1) {i s} (hbad : ¬ good m l o i s) :
    ∑ j, x j s * rho m l ε o j s ≤ 1 - x i s * (1 - ε) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), rho_bad ε hε hε1 o hbad]
  have h1 : ∑ j ∈ Finset.univ.erase i, x j s * rho m l ε o j s ≤ ∑ j ∈ Finset.univ.erase i, x j s := by
    apply Finset.sum_le_sum; intro j _
    have := rho_le_one ε hε hε1 o j s; have := hx0 j s; nlinarith
  have h2 := hx1 s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
  nlinarith

theorem S_ge (hx0 : ∀ i s, 0 ≤ x i s) (hx1 : ∀ s, ∑ i, x i s = 1) (s) :
    (ε : ℝ) ≤ ∑ j, x j s * rho m l ε o j s := by
  calc (ε : ℝ) = ∑ j, x j s * ε := by rw [← Finset.sum_mul, hx1 s, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro j _
      have := rho_ge ε hε hε1 o j s; have := hx0 j s; nlinarith

theorem SC_ge (hx0 : ∀ i s, 0 ≤ x i s) (hx1 : ∀ s, ∑ i, x i s = 1) {i s} (hbad : ¬ good m l o i s) :
    1 + x i s * (1 / ε - 1) ≤ ∑ j, x j s / rho m l ε o j s := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), rho_bad ε hε hε1 o hbad]
  have h1 : ∑ j ∈ Finset.univ.erase i, x j s ≤ ∑ j ∈ Finset.univ.erase i, x j s / rho m l ε o j s := by
    apply Finset.sum_le_sum; intro j _
    have h := rho_le_one ε hε hε1 o j s; have h' := rho_pos ε hε hε1 o j s; have := hx0 j s
    rw [le_div_iff₀ h']; nlinarith
  have h2 := hx1 s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
  have : x i s / (ε : ℝ) = x i s * (1 / ε) := by ring
  rw [this]
  nlinarith

theorem supp_val (σ : SignalOrders (m + 2) (l + 2)) (hx : x ∈ truthfulPolytope σ)
    (hr : ratioV (rho m l ε o) x ≤ 1) : ∀ i s, ¬ good m l o i s → x i s = 0 := by
  intro i s hbad
  have hx0 := hx.1; have hx1 := hx.2.1
  have hle : 1 / ∑ j, x j s * rho m l ε o j s ≤ 1 := by
    unfold ratioV at hr
    exact le_trans (le_ciSup (f := fun s => 1 / ∑ j, x j s * rho m l ε o j s)
      (Set.finite_range _).bddAbove s) hr
  have hpos : (0 : ℝ) < ∑ j, x j s * rho m l ε o j s :=
    lt_of_lt_of_le (by exact_mod_cast hε) (S_ge ε hε hε1 o hx0 hx1 s)
  have h1 : 1 ≤ ∑ j, x j s * rho m l ε o j s := by
    rw [div_le_iff₀ hpos] at hle; linarith
  have h2 := S_le ε hε hε1 o hx0 hx1 hbad
  have h3 := hx0 i s
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have : ((1 : ℝ) - ε) > 0 := by linarith
  nlinarith

theorem supp_cst (σ : SignalOrders (m + 2) (l + 2)) (hx : x ∈ truthfulPolytope σ)
    (hr : ratioC (rho m l ε o) x ≤ 1) : ∀ i s, ¬ good m l o i s → x i s = 0 := by
  intro i s hbad
  have hx0 := hx.1; have hx1 := hx.2.1
  have hle : ∑ j, x j s / rho m l ε o j s ≤ 1 := by
    unfold ratioC at hr
    exact le_trans (le_ciSup (f := fun s => ∑ j, x j s / rho m l ε o j s)
      (Set.finite_range _).bddAbove s) hr
  have h2 := SC_ge ε hε hε1 o hx0 hx1 hbad
  have h3 := hx0 i s
  have : (1 : ℝ) / ε - 1 > 0 := by
    have : (ε : ℝ) < 1 := by exact_mod_cast hε1
    have : (0:ℝ) < ε := by exact_mod_cast hε
    rw [gt_iff_lt, sub_pos, lt_div_iff₀ this]; linarith
  nlinarith

theorem supp_det (σ : SignalOrders (m + 2) (l + 2)) (γ : ℝ) (hγ : 1 ≤ γ) (hεγ : (ε : ℝ) * γ < 1)
    (hx : x ∈ detTruthful σ) (hr : ratioD (rho m l ε o) x ≤ γ) :
    ∀ i s, ¬ good m l o i s → x i s = 0 := by
  intro i s hbad
  have hx0 := hx.1.1; have hx1 := hx.1.2.1
  have hle : 1 / ∑ j, x j s * rho m l ε o j s ≤ γ := by
    unfold ratioD ratioV at hr
    exact le_trans (le_ciSup (f := fun s => 1 / ∑ j, x j s * rho m l ε o j s)
      (Set.finite_range _).bddAbove s) hr
  have hpos : (0 : ℝ) < ∑ j, x j s * rho m l ε o j s :=
    lt_of_lt_of_le (by exact_mod_cast hε) (S_ge ε hε hε1 o hx0 hx1 s)
  have h1 : 1 ≤ γ * ∑ j, x j s * rho m l ε o j s := by
    rw [div_le_iff₀ hpos] at hle; linarith
  have h2 := S_le ε hε hε1 o hx0 hx1 hbad
  rcases hx.2 i s with h | h
  · exact h
  · exfalso
    rw [h] at h2
    have : γ * ∑ j, x j s * rho m l ε o j s ≤ γ * ε := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    nlinarith

theorem ratioV_le_one_of_supp (σ : SignalOrders (m + 2) (l + 2)) (hx : x ∈ truthfulPolytope σ)
    (hs : ∀ i s, ¬ good m l o i s → x i s = 0) : ratioV (rho m l ε o) x ≤ 1 := by
  apply Real.iSup_le _ zero_le_one
  intro s
  have : ∑ j, x j s * rho m l ε o j s = ∑ j, x j s := by
    apply Finset.sum_congr rfl; intro j _
    by_cases hg : good m l o j s
    · rw [rho_good ε hε hε1 o hg, mul_one]
    · rw [hs j s hg, zero_mul]
  rw [this, hx.2.1 s]; norm_num

theorem optD_le_one_of_rule (σ : SignalOrders (m + 2) (l + 2)) (hx : x ∈ detTruthful σ)
    (hs : ∀ i s, ¬ good m l o i s → x i s = 0) : optD (rho m l ε o) σ ≤ 1 := by
  unfold optD
  have hbdd : BddBelow (ratioD (rho m l ε o) '' detTruthful σ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    apply Real.iSup_nonneg
    intro s
    apply one_div_nonneg.mpr
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (hy.1.1 j s) (rho_pos ε hε hε1 o j s).le
  exact le_trans (csInf_le hbdd ⟨x, hx, rfl⟩) (ratioV_le_one_of_supp ε hε hε1 o σ hx.1 hs)

end supp

/-! ### The implication chains -/

/-- region of profiles forced (agent `0`) from `s̄` -/
def R1 (m l : ℕ) (p : Profile (m + 2) (l + 2)) : Prop :=
  (l + 2) / 2 ≤ (p 0).val ∧ ∀ j : Fin (m + 2), j ≠ 0 →
    (p j).val ≤ (l + 2) / 2 ∧ ((p j).val ≠ (l + 2) / 2 → j.val ≤ (p 0).val - (l + 2) / 2 + 1)

/-- region of profiles forced (agent `pa`) from `s̄` -/
def R2 (m l : ℕ) (p : Profile (m + 2) (l + 2)) : Prop :=
  (p 0).val ≤ (l + 2) / 2 ∧ ∀ j : Fin (m + 2), j ≠ 0 →
    (l + 2) / 2 ≤ (p j).val ∧ ((p j).val ≠ (l + 2) / 2 → j.val ≤ (l + 2) / 2 - (p 0).val + 1)

instance (p : Profile (m + 2) (l + 2)) : Decidable (R1 m l p) := by unfold R1; infer_instance
instance (p : Profile (m + 2) (l + 2)) : Decidable (R2 m l p) := by unfold R2; infer_instance

section chain
variable {x : AllocRule (m + 2) (l + 2)}
  (hmono : ∀ (i : Fin (m + 2)) (p : Profile (m + 2) (l + 2)) (t t' : Fin (l + 2)), t ≤ t' →
    x i (Function.update p i t) ≤ x i (Function.update p i t'))
  (hpair : ∀ s, x 0 s + x (pa m l (s 0)) s = 1)
include hmono hpair

theorem stepDown (p : Profile (m + 2) (l + 2)) (j : Fin (m + 2)) (hj : j = pa m l (p 0))
    (t : Fin (l + 2)) (ht : t ≤ p j) : x 0 p ≤ x 0 (Function.update p j t) := by
  have hj0 : j ≠ 0 := hj ▸ pa_ne_zero (p 0)
  have h1 := hpair p
  have h2 := hpair (Function.update p j t)
  rw [Function.update_of_ne (Ne.symm hj0)] at h2
  have h3 := hmono j p t (p j) ht
  rw [Function.update_eq_self] at h3
  rw [← hj] at h1 h2
  linarith

theorem stepUp0 (p : Profile (m + 2) (l + 2)) (t t' : Fin (l + 2)) (h : t ≤ t') :
    x 0 (Function.update p 0 t) ≤ x 0 (Function.update p 0 t') := hmono 0 p t t' h

omit hmono hpair in
theorem pa_val (t : Fin (l + 2)) : (pa m l t).val = min (pd l t.val + 1) (m + 1) := rfl

theorem chain1 : ∀ d (p : Profile (m + 2) (l + 2)), (p 0).val = (l + 2) / 2 + d → R1 m l p →
    x 0 (sbar m l) ≤ x 0 p := by
  intro d
  induction d with
  | zero =>
    intro p hp0 hR
    have hp : p = Function.update (sbar m l) 1 (p 1) := by
      funext j
      by_cases h1 : j = 1
      · subst h1; simp
      · rw [Function.update_of_ne h1]
        by_cases h0 : j = 0
        · subst h0; exact Fin.ext (by simp [sbar, cK, hp0])
        · have := hR.2 j h0
          apply Fin.ext
          simp only [sbar, cK]
          by_contra hne
          have h2 := this.2 hne
          have : j.val ≠ 1 := fun h => h1 (Fin.ext (by simp [h]))
          have : j.val ≠ 0 := fun h => h0 (Fin.ext (by simp [h]))
          omega
    rw [hp]
    apply stepDown hmono hpair
    · apply Fin.ext; simp [pa_val, sbar, cK, pd]
    · have := (hR.2 1 (by simp)).1
      show (p 1).val ≤ (sbar m l 1).val
      simp [sbar, cK]; omega
  | succ d ih =>
    intro p hp0 hR
    have hpa : (pa m l (p 0)).val = min (d + 2) (m + 1) := by
      rw [pa_val, hp0]; simp [pd]; omega
    set js : Fin (m + 2) := pa m l (p 0) with hjs
    have hjs0 : js ≠ 0 := pa_ne_zero _
    set p'' := Function.update p js (cK l) with hp''
    have hcd : (l + 2) / 2 + d < l + 2 := by have := (p 0).isLt; omega
    set p' := Function.update p'' 0 ⟨(l + 2) / 2 + d, hcd⟩ with hp'
    have hp''0 : p'' 0 = p 0 := Function.update_of_ne (Ne.symm hjs0) _ _
    have h1 : x 0 (sbar m l) ≤ x 0 p' := by
      apply ih p' (by simp [hp'])
      refine ⟨by simp [hp'], ?_⟩
      intro j hj0
      have e : p' j = p'' j := Function.update_of_ne hj0 _ _
      rw [e]
      by_cases hjj : j = js
      · rw [hjj, hp'', Function.update_self]; simp [cK]
      · rw [hp'', Function.update_of_ne hjj]
        have := hR.2 j hj0
        refine ⟨this.1, fun hne => ?_⟩
        have h2 := this.2 hne
        simp only [hp', Function.update_self]
        rw [hp0] at h2
        have : j.val ≠ js.val := fun h => hjj (Fin.ext h)
        have : j.val ≤ m + 1 := by have := j.isLt; omega
        omega
    have h2 : x 0 p' ≤ x 0 p'' := by
      have := stepUp0 hmono hpair p'' ⟨(l + 2) / 2 + d, hcd⟩ (p'' 0)
        (by rw [hp''0]; show (l + 2) / 2 + d ≤ (p 0).val; omega)
      rwa [Function.update_eq_self] at this
    have h3 : x 0 p'' ≤ x 0 p := by
      have := stepDown hmono hpair p'' js (by rw [hp''0]) (p js)
        (by rw [hp'', Function.update_self]; show (p js).val ≤ (l + 2) / 2
            exact (hR.2 js hjs0).1)
      rwa [hp'', Function.update_idem, Function.update_eq_self] at this
    linarith

theorem chain2 : ∀ d (p : Profile (m + 2) (l + 2)), (p 0).val + d = (l + 2) / 2 → R2 m l p →
    x 0 p ≤ x 0 (sbar m l) := by
  intro d
  induction d with
  | zero =>
    intro p hp0 hR
    have hp0' : (p 0).val = (l + 2) / 2 := by omega
    have hp : sbar m l = Function.update p 1 (cK l) := by
      funext j
      by_cases h1 : j = 1
      · subst h1; simp [sbar]
      · rw [Function.update_of_ne h1]
        by_cases h0 : j = 0
        · subst h0; exact Fin.ext (by simp [sbar, cK, hp0'])
        · have := hR.2 j h0
          apply Fin.ext
          simp only [sbar, cK]
          by_contra hne
          have h2 := this.2 (Ne.symm hne)
          have : j.val ≠ 1 := fun h => h1 (Fin.ext (by simp [h]))
          have : j.val ≠ 0 := fun h => h0 (Fin.ext (by simp [h]))
          omega
    rw [hp]
    apply stepDown hmono hpair
    · apply Fin.ext; simp [pa_val, pd, hp0']
    · have := (hR.2 1 (by simp)).1
      show (l + 2) / 2 ≤ (p 1).val
      exact this
  | succ d ih =>
    intro p hp0 hR
    have hpa : (pa m l (p 0)).val = min (d + 2) (m + 1) := by
      rw [pa_val]; simp [pd]; omega
    set js : Fin (m + 2) := pa m l (p 0) with hjs
    have hjs0 : js ≠ 0 := pa_ne_zero _
    set p'' := Function.update p js (cK l) with hp''
    have hcd : (p 0).val + 1 < l + 2 := by omega
    set p' := Function.update p'' 0 ⟨(p 0).val + 1, hcd⟩ with hp'
    have hp''0 : p'' 0 = p 0 := Function.update_of_ne (Ne.symm hjs0) _ _
    have h3 : x 0 p ≤ x 0 p'' := by
      apply stepDown hmono hpair p js rfl
      show (l + 2) / 2 ≤ (p js).val
      exact (hR.2 js hjs0).1
    have h2 : x 0 p'' ≤ x 0 p' := by
      have := stepUp0 hmono hpair p'' (p'' 0) ⟨(p 0).val + 1, hcd⟩
        (by rw [hp''0]; show (p 0).val ≤ (p 0).val + 1; omega)
      rwa [Function.update_eq_self] at this
    have h1 : x 0 p' ≤ x 0 (sbar m l) := by
      apply ih p' (by simp [hp']; omega)
      refine ⟨by simp [hp']; omega, ?_⟩
      intro j hj0
      have e : p' j = p'' j := Function.update_of_ne hj0 _ _
      rw [e]
      by_cases hjj : j = js
      · rw [hjj, hp'', Function.update_self]; simp [cK]
      · rw [hp'', Function.update_of_ne hjj]
        have := hR.2 j hj0
        refine ⟨this.1, fun hne => ?_⟩
        have h2 := this.2 hne
        simp only [hp', Function.update_self]
        have : j.val ≠ js.val := fun h => hjj (Fin.ext h)
        have : j.val ≤ m + 1 := by have := j.isLt; omega
        omega
    linarith

end chain

/-! ### Forcing -/

section forcing
variable (ε : ℚ) (hε : 0 < ε) (hε1 : ε < 1)
include hε hε1

theorem mono_of_mem (σ : SignalOrders (m + 2) (l + 2)) (hσ : ∀ i r t t', σ i r t t' ↔ t < t')
    {x : AllocRule (m + 2) (l + 2)} (hx : x ∈ truthfulPolytope σ) :
    ∀ (i : Fin (m + 2)) (p : Profile (m + 2) (l + 2)) (t t' : Fin (l + 2)), t ≤ t' →
      x i (Function.update p i t) ≤ x i (Function.update p i t') := by
  intro i p t t' h
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [update_eq_join, update_eq_join]
    exact hx.2.2 i (others p i) t t' ((hσ _ _ _ _).mpr hlt)
  · rw [heq]

omit hε hε1 in
theorem pair_of_supp (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2)))
    {x : AllocRule (m + 2) (l + 2)} (hx1 : ∀ s, ∑ i, x i s = 1)
    (hs : ∀ i s, ¬ good m l o i s → x i s = 0) (s : Profile (m + 2) (l + 2)) :
    x 0 s + x (pa m l (s 0)) s = 1 := by
  rw [← hx1 s, Fintype.sum_eq_add 0 (pa m l (s 0)) (pa_ne_zero (s 0)).symm]
  rintro j ⟨h1, h2⟩
  apply hs
  rintro ⟨hb, _⟩
  rcases hb with hb | hb
  · exact h1 hb
  · exact h2 hb

theorem force1 (σ : SignalOrders (m + 2) (l + 2)) (hσ : ∀ i r t t', σ i r t t' ↔ t < t')
    (p : Profile (m + 2) (l + 2)) (hp : R1 m l p)
    {x : AllocRule (m + 2) (l + 2)} (hx : x ∈ truthfulPolytope σ)
    (hs : ∀ i s, ¬ good m l (some (0, p)) i s → x i s = 0) : x 0 (sbar m l) = 0 := by
  have hm := mono_of_mem ε hε hε1 σ hσ hx
  have hpr := pair_of_supp (some (0, p)) hx.2.1 hs
  have h := chain1 hm hpr ((p 0).val - (l + 2) / 2) p (by have := hp.1; omega) hp
  have h0 : x 0 p = 0 := hs 0 p (by simp [good])
  have := hx.1 0 (sbar m l)
  linarith

theorem force2 (σ : SignalOrders (m + 2) (l + 2)) (hσ : ∀ i r t t', σ i r t t' ↔ t < t')
    (p : Profile (m + 2) (l + 2)) (hp : R2 m l p)
    {x : AllocRule (m + 2) (l + 2)} (hx : x ∈ truthfulPolytope σ)
    (hs : ∀ i s, ¬ good m l (some (pa m l (p 0), p)) i s → x i s = 0) : x 0 (sbar m l) = 1 := by
  have hm := mono_of_mem ε hε hε1 σ hσ hx
  have hpr := pair_of_supp (some (pa m l (p 0), p)) hx.2.1 hs
  have h := chain2 hm hpr ((l + 2) / 2 - (p 0).val) p (by have := hp.1; omega) hp
  have h0 : x (pa m l (p 0)) p = 0 := hs _ p (by simp [good])
  have h1 := hpr p
  have hle : x 0 (sbar m l) ≤ 1 := by
    rw [← hx.2.1 (sbar m l)]
    exact Finset.single_le_sum (fun j _ => hx.1 j (sbar m l)) (Finset.mem_univ 0)
  linarith

end forcing

/-! ### Family membership -/

/-- the predicate `W` of a deterministic ratio-1 rule for the instance modified at `o` -/
def Wof (m l : ℕ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2)))
    (s : Profile (m + 2) (l + 2)) : Prop :=
  match o with
  | none => True
  | some (i, p) =>
    if i = 0 then ¬ (s 0 ≤ p 0 ∧ ∀ j, j ≠ 0 → p j ≤ s j)
    else (p 0 ≤ s 0 ∧ ∀ j, j ≠ 0 → s j ≤ p j)

theorem Wof_up0 (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    ∀ p (t t' : Fin (l + 2)), t ≤ t' → Wof m l o (Function.update p 0 t) →
      Wof m l o (Function.update p 0 t') := by
  intro q t t' htt h
  rcases o with _ | ⟨i, p⟩
  · trivial
  · simp only [Wof] at h ⊢
    split_ifs at h ⊢ with hi
    · intro ⟨h1, h2⟩
      apply h
      refine ⟨by simp at h1 ⊢; exact le_trans htt h1, fun j hj => ?_⟩
      have := h2 j hj
      rwa [Function.update_of_ne hj] at this ⊢
    · obtain ⟨h1, h2⟩ := h
      refine ⟨by simp at h1 ⊢; exact le_trans h1 htt, fun j hj => ?_⟩
      have := h2 j hj
      rwa [Function.update_of_ne hj] at this ⊢

theorem Wof_downj (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    ∀ p (j : Fin (m + 2)), j ≠ 0 → ∀ t t' : Fin (l + 2), t ≤ t' →
      Wof m l o (Function.update p j t') → Wof m l o (Function.update p j t) := by
  intro q j hj t t' htt h
  rcases o with _ | ⟨i, p⟩
  · trivial
  · simp only [Wof] at h ⊢
    have e0 : ∀ u : Fin (l + 2), Function.update q j u 0 = q 0 :=
      fun u => Function.update_of_ne (Ne.symm hj) _ _
    split_ifs at h ⊢ with hi
    · intro ⟨h1, h2⟩
      apply h
      refine ⟨by rw [e0] at h1 ⊢; exact h1, fun j' hj' => ?_⟩
      have := h2 j' hj'
      by_cases hjj : j' = j
      · subst hjj; simp at this ⊢; exact le_trans this htt
      · rwa [Function.update_of_ne hjj] at this ⊢
    · obtain ⟨h1, h2⟩ := h
      refine ⟨by rw [e0] at h1 ⊢; exact h1, fun j' hj' => ?_⟩
      have := h2 j' hj'
      by_cases hjj : j' = j
      · subst hjj; simp at this ⊢; exact le_trans htt this
      · rwa [Function.update_of_ne hjj] at this ⊢

theorem ruleOf_supp (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    ∀ i s, ¬ good m l o i s → ruleOf m l (Wof m l o) i s = 0 := by
  classical
  intro i s hbad
  unfold ruleOf
  by_cases hi0 : i = 0
  · subst hi0
    simp only [if_true]
    split_ifs with hw
    · exfalso; apply hbad
      refine ⟨Or.inl rfl, ?_⟩
      rintro rfl
      simp [Wof] at hw
    · rfl
  · simp only [hi0, if_false]
    split_ifs with hp hw
    · rfl
    · exfalso; apply hbad
      refine ⟨Or.inr hp, ?_⟩
      rcases o with _ | ⟨i', p⟩
      · simp
      · intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Wof, hi0, if_false] at hw
        exact hw ⟨le_rfl, fun j _ => le_rfl⟩
    · rfl

section fam
variable (ε M : ℚ) (hε : 0 < ε) (hε1 : ε < 1) (hM : 2 ≤ ε * M)
include hε hε1 hM

theorem valueRatios_eq (o) : valueRatios (toReal (tab m l ε M o)) = rho m l ε o := by
  funext i s; exact valueRatios_tab ε M hε hε1 hM o i s

theorem costRatios_eq (o) : costRatios (toReal (ctab m l ε M o)) = rho m l ε o := by
  funext i s; exact costRatios_ctab ε M hε hε1 hM o i s

theorem tab_mem (o) : tab m l ε M o ∈ valueFamily IsNondecreasing := by
  refine ⟨tab_pos ε M hε hε1 hM o, nondecreasing_tab ε M hε hε1 hM o, ?_⟩
  rw [valueRatios_eq ε M hε hε1 hM]
  have hσ : ∀ i r t t', valueOrders (toReal (tab m l ε M o)) i r t t' → t < t' :=
    fun i r t t' h => (valueOrders_tab_iff ε M hε hε1 hM o i r t t').mp h
  exact optD_le_one_of_rule ε hε hε1 o _ (ruleOf_mem _ hσ _ (Wof_up0 o) (Wof_downj o))
    (ruleOf_supp o)

theorem ctab_mem (o) : ctab m l ε M o ∈ costFamily IsNonincreasing := by
  refine ⟨ctab_pos ε M hε hε1 hM o, nonincreasing_ctab ε M hε hε1 hM o, ?_⟩
  rw [costRatios_eq ε M hε hε1 hM]
  have hσ : ∀ i r t t', costOrders (toReal (ctab m l ε M o)) i r t t' → t < t' :=
    fun i r t t' h => (costOrders_ctab_iff ε M hε hε1 hM o i r t t').mp h
  exact optD_le_one_of_rule ε hε hε1 o _ (ruleOf_mem _ hσ _ (Wof_up0 o) (Wof_downj o))
    (ruleOf_supp o)

end fam

theorem rr_some_eq (ε : ℚ) (e : Fin (m + 2) × Profile (m + 2) (l + 2)) (q : Fin (m + 2) × Profile (m + 2) (l + 2))
    (hq : q ≠ e) : rr m l ε (some e) q.1 q.2 = rr m l ε none q.1 q.2 := by
  unfold rr
  have : (some e ≠ some (q.1, q.2)) := by
    intro h; apply hq; rw [Option.some_injective _ h]
  have hiff : good m l (some e) q.1 q.2 ↔ good m l none q.1 q.2 := by
    unfold good; simp [this]
  exact if_congr hiff rfl rfl

theorem tab_agree (ε M : ℚ) (e q : Fin (m + 2) × Profile (m + 2) (l + 2)) (hq : q ≠ e) :
    oracleOf (tab m l ε M (some e)) q = oracleOf (tab m l ε M none) q := by
  simp only [oracleOf, tab, rr_some_eq ε e q hq]

theorem ctab_agree (ε M : ℚ) (e q : Fin (m + 2) × Profile (m + 2) (l + 2)) (hq : q ≠ e) :
    oracleOf (ctab m l ε M (some e)) q = oracleOf (ctab m l ε M none) q := by
  simp only [oracleOf, ctab, tab, rr_some_eq ε e q hq]

/-! ### Counting -/

theorem cardFinFilter (K : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun t : Fin K => P t.val)).card = ((Finset.range K).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t.isLt, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩

theorem card_box (S0 S1 : Finset (Fin (l + 2))) :
    (Fintype.piFinset (fun j : Fin (m + 2) => if j = 0 then S0 else S1)).card =
      S0.card * S1.card ^ (m + 1) := by
  rw [Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero]

theorem card_bound {α : Type} (X : Finset α) (h1 : 1 ≤ X.card) (A C K : ℕ)
    (hB : 4 * (m + 2) ≤ K → A * C ^ (m + 1) ≤ X.card ∧ K ≤ 4 * A ∧ K ≤ 2 * C) :
    (1 / ((4 * (m + 2) : ℕ) : ℝ) ^ (m + 2)) * (K : ℝ) ^ (m + 2) ≤ X.card := by
  have hD : (0 : ℝ) < ((4 * (m + 2) : ℕ) : ℝ) := by positivity
  have hrw : (1 / ((4 * (m + 2) : ℕ) : ℝ) ^ (m + 2)) * (K : ℝ) ^ (m + 2) =
      ((K : ℝ) / ((4 * (m + 2) : ℕ) : ℝ)) ^ (m + 2) := by
    rw [div_pow]; ring
  rw [hrw]
  by_cases hK : 4 * (m + 2) ≤ K
  · obtain ⟨hc, hA, hC⟩ := hB hK
    have hA' : (K : ℝ) / 4 ≤ A := by
      have : (K : ℝ) ≤ 4 * A := by exact_mod_cast hA
      linarith
    have hC' : (K : ℝ) / 4 ≤ C := by
      have : (K : ℝ) ≤ 2 * C := by exact_mod_cast hC
      have : (0:ℝ) ≤ C := by positivity
      linarith
    have h0 : (0 : ℝ) ≤ (K : ℝ) / 4 := by positivity
    calc ((K : ℝ) / ((4 * (m + 2) : ℕ) : ℝ)) ^ (m + 2) ≤ ((K : ℝ) / 4) ^ (m + 2) := by
          apply pow_le_pow_left₀ (by positivity)
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
          push_cast; nlinarith
      _ = ((K : ℝ) / 4) * ((K : ℝ) / 4) ^ (m + 1) := by ring
      _ ≤ (A : ℝ) * (C : ℝ) ^ (m + 1) := by
          apply mul_le_mul hA' (pow_le_pow_left₀ h0 hC' _) (by positivity) (by positivity)
      _ ≤ X.card := by exact_mod_cast hc
  · push_neg at hK
    calc ((K : ℝ) / ((4 * (m + 2) : ℕ) : ℝ)) ^ (m + 2) ≤ 1 := by
          apply pow_le_one₀ (by positivity)
          rw [div_le_one hD]; exact_mod_cast hK.le
      _ ≤ X.card := by exact_mod_cast h1

theorem sbar_R1 : R1 m l (sbar m l) := by
  refine ⟨by simp [sbar, cK], fun j _ => ⟨by simp [sbar, cK], fun h => absurd rfl h⟩⟩

theorem sbar_R2 : R2 m l (sbar m l) := by
  refine ⟨by simp [sbar, cK], fun j _ => ⟨by simp [sbar, cK], fun h => absurd rfl h⟩⟩

/-- the sensitive entries forcing agent `pa` at `s̄` -/
def E1 (m l : ℕ) : Finset (Fin (m + 2) × Profile (m + 2) (l + 2)) :=
  (Finset.univ.filter (R1 m l)).image (fun p => ((0 : Fin (m + 2)), p))

/-- the sensitive entries forcing agent `0` at `s̄` -/
def E2 (m l : ℕ) : Finset (Fin (m + 2) × Profile (m + 2) (l + 2)) :=
  (Finset.univ.filter (R2 m l)).image (fun p => (pa m l (p 0), p))

theorem card_E1 : (E1 m l).card = (Finset.univ.filter (R1 m l)).card := by
  apply Finset.card_image_of_injective
  intro p q h; simpa using h

theorem card_E2 : (E2 m l).card = (Finset.univ.filter (R2 m l)).card := by
  apply Finset.card_image_of_injective
  intro p q h; exact (Prod.mk.inj h).2

theorem E1_bound :
    (1 / ((4 * (m + 2) : ℕ) : ℝ) ^ (m + 2)) * ((l + 2 : ℕ) : ℝ) ^ (m + 2) ≤ (E1 m l).card := by
  rw [card_E1]
  apply card_bound _ (Finset.card_pos.mpr ⟨sbar m l, by simp [sbar_R1]⟩)
    ((l + 2) - ((l + 2) / 2 + m)) ((l + 2) / 2 + 1)
  intro hK
  refine ⟨?_, by omega, by omega⟩
  set S0 := Finset.univ.filter (fun t : Fin (l + 2) => (l + 2) / 2 + m ≤ t.val)
  set S1 := Finset.univ.filter (fun t : Fin (l + 2) => t.val ≤ (l + 2) / 2)
  have h0 : S0.card = (l + 2) - ((l + 2) / 2 + m) := by
    rw [cardFinFilter (l + 2) (fun t => (l + 2) / 2 + m ≤ t)]
    have : (Finset.range (l + 2)).filter (fun t => (l + 2) / 2 + m ≤ t) =
        Finset.Ico ((l + 2) / 2 + m) (l + 2) := by
      ext x; simp [Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]
  have h1 : S1.card = (l + 2) / 2 + 1 := by
    rw [cardFinFilter (l + 2) (fun t => t ≤ (l + 2) / 2)]
    have : (Finset.range (l + 2)).filter (fun t => t ≤ (l + 2) / 2) =
        Finset.range ((l + 2) / 2 + 1) := by
      ext x; simp; omega
    rw [this, Finset.card_range]
  rw [← h0, ← h1, ← card_box (m := m)]
  apply Finset.card_le_card
  intro p hp
  rw [Fintype.mem_piFinset] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hp0 := hp 0
  simp only [if_true, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hp0
  refine ⟨by omega, fun j hj => ?_⟩
  have hpj := hp j
  simp only [hj, if_false, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hpj
  refine ⟨hpj, fun _ => ?_⟩
  have := j.isLt
  omega

theorem E2_bound :
    (1 / ((4 * (m + 2) : ℕ) : ℝ) ^ (m + 2)) * ((l + 2 : ℕ) : ℝ) ^ (m + 2) ≤ (E2 m l).card := by
  rw [card_E2]
  apply card_bound _ (Finset.card_pos.mpr ⟨sbar m l, by simp [sbar_R2]⟩)
    ((l + 2) / 2 + 1 - m) ((l + 2) - (l + 2) / 2)
  intro hK
  refine ⟨?_, by omega, by omega⟩
  set S0 := Finset.univ.filter (fun t : Fin (l + 2) => t.val + m ≤ (l + 2) / 2)
  set S1 := Finset.univ.filter (fun t : Fin (l + 2) => (l + 2) / 2 ≤ t.val)
  have h0 : S0.card = (l + 2) / 2 + 1 - m := by
    rw [cardFinFilter (l + 2) (fun t => t + m ≤ (l + 2) / 2)]
    have : (Finset.range (l + 2)).filter (fun t => t + m ≤ (l + 2) / 2) =
        Finset.range ((l + 2) / 2 + 1 - m) := by
      ext x; simp; omega
    rw [this, Finset.card_range]
  have h1 : S1.card = (l + 2) - (l + 2) / 2 := by
    rw [cardFinFilter (l + 2) (fun t => (l + 2) / 2 ≤ t)]
    have : (Finset.range (l + 2)).filter (fun t => (l + 2) / 2 ≤ t) =
        Finset.Ico ((l + 2) / 2) (l + 2) := by
      ext x; simp [Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]
  rw [← h0, ← h1, ← card_box (m := m)]
  apply Finset.card_le_card
  intro p hp
  rw [Fintype.mem_piFinset] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hp0 := hp 0
  simp only [if_true, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hp0
  refine ⟨by omega, fun j hj => ?_⟩
  have hpj := hp j
  simp only [hj, if_false, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hpj
  refine ⟨hpj, fun _ => ?_⟩
  have := j.isLt
  omega

theorem mem_E1 {e} : e ∈ E1 m l ↔ ∃ p, R1 m l p ∧ e = (0, p) := by
  simp [E1, eq_comm]

theorem mem_E2 {e} : e ∈ E2 m l ↔ ∃ p, R2 m l p ∧ e = (pa m l (p 0), p) := by
  simp [E2, eq_comm]

end T5
end InterdepComplexity
end

-- ===== Solutions/T5/Main.lean =====
section
namespace InterdepComplexity
namespace T5
variable {m l : ℕ}


section contra
variable (ε : ℚ) (hε : 0 < ε) (hε1 : ε < 1)
include hε hε1

theorem det_contra (γ : ℝ) (hγ : 1 ≤ γ) (hεγ : (ε : ℝ) * γ < 1)
    (p1 p2 : Profile (m + 2) (l + 2)) (hp1 : R1 m l p1) (hp2 : R2 m l p2)
    (σ1 σ2 : SignalOrders (m + 2) (l + 2)) (hσ1 : ∀ i r t t', σ1 i r t t' ↔ t < t')
    (hσ2 : ∀ i r t t', σ2 i r t t' ↔ t < t') (i : Fin (m + 2))
    (c1 : DetAnswerOK (rho m l ε (some (0, p1))) σ1 γ (sbar m l) i)
    (c2 : DetAnswerOK (rho m l ε (some (pa m l (p2 0), p2))) σ2 γ (sbar m l) i) : False := by
  obtain ⟨x, hx, hxr, hxi⟩ := c1
  obtain ⟨y, hy, hyr, hyi⟩ := c2
  have sx := supp_det ε hε hε1 _ _ γ hγ hεγ hx hxr
  have sy := supp_det ε hε hε1 _ _ γ hγ hεγ hy hyr
  have fx := force1 ε hε hε1 _ hσ1 p1 hp1 hx.1 sx
  have fy := force2 ε hε hε1 _ hσ2 p2 hp2 hy.1 sy
  have hi : i ≠ 0 := by rintro rfl; rw [fx] at hxi; norm_num at hxi
  have h2 : y 0 (sbar m l) + y i (sbar m l) ≤ ∑ j, y j (sbar m l) := by
    rw [← Finset.sum_pair (f := fun j => y j (sbar m l)) (Ne.symm hi)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hy.1.1 j (sbar m l))
  rw [hy.1.2.1, fy, hyi] at h2
  norm_num at h2

theorem val_contra (p1 p2 : Profile (m + 2) (l + 2)) (hp1 : R1 m l p1) (hp2 : R2 m l p2)
    (σ1 σ2 : SignalOrders (m + 2) (l + 2)) (hσ1 : ∀ i r t t', σ1 i r t t' ↔ t < t')
    (hσ2 : ∀ i r t t', σ2 i r t t' ↔ t < t') (q : Fin (m + 2) → ℚ)
    (c1 : ValAnswerOK (rho m l ε (some (0, p1))) σ1 1 (sbar m l) q)
    (c2 : ValAnswerOK (rho m l ε (some (pa m l (p2 0), p2))) σ2 1 (sbar m l) q) : False := by
  obtain ⟨x, hx, hxr, hxi⟩ := c1
  obtain ⟨y, hy, hyr, hyi⟩ := c2
  have sx := supp_val ε hε hε1 _ _ hx hxr
  have sy := supp_val ε hε hε1 _ _ hy hyr
  have fx := force1 ε hε hε1 _ hσ1 p1 hp1 hx sx
  have fy := force2 ε hε hε1 _ hσ2 p2 hp2 hy sy
  have a := hxi 0; have b := hyi 0
  rw [fx] at a; rw [fy] at b
  rw [← a] at b; norm_num at b

theorem cst_contra (p1 p2 : Profile (m + 2) (l + 2)) (hp1 : R1 m l p1) (hp2 : R2 m l p2)
    (σ1 σ2 : SignalOrders (m + 2) (l + 2)) (hσ1 : ∀ i r t t', σ1 i r t t' ↔ t < t')
    (hσ2 : ∀ i r t t', σ2 i r t t' ↔ t < t') (q : Fin (m + 2) → ℚ)
    (c1 : CstAnswerOK (rho m l ε (some (0, p1))) σ1 1 (sbar m l) q)
    (c2 : CstAnswerOK (rho m l ε (some (pa m l (p2 0), p2))) σ2 1 (sbar m l) q) : False := by
  obtain ⟨x, hx, hxr, hxi⟩ := c1
  obtain ⟨y, hy, hyr, hyi⟩ := c2
  have sx := supp_cst ε hε hε1 _ _ hx hxr
  have sy := supp_cst ε hε hε1 _ _ hy hyr
  have fx := force1 ε hε hε1 _ hσ1 p1 hp1 hx sx
  have fy := force2 ε hε hε1 _ hσ2 p2 hp2 hy sy
  have a := hxi 0; have b := hyi 0
  rw [fx] at a; rw [fy] at b
  rw [← a] at b; norm_num at b

end contra

open Classical in
theorem main5 :
    ∀ n : ℕ, 2 ≤ n → ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, 2 ≤ k → ∃ sbar : Profile n k,
      (∀ γ : ℝ, 1 ≤ γ → NeedsQueries (valueFamily IsNondecreasing)
        (fun v i => DetAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) γ sbar i)
        (κ * (k : ℝ) ^ n)) ∧
      (∀ γ : ℝ, 1 ≤ γ → NeedsQueries (costFamily IsNonincreasing)
        (fun c i => DetAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) γ sbar i)
        (κ * (k : ℝ) ^ n)) ∧
      NeedsQueries (valueFamily IsNondecreasing)
        (fun v p => ValAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar p)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily IsNonincreasing)
        (fun c p => CstAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar p)
        (κ * (k : ℝ) ^ n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨1 / ((4 * (m + 2) : ℕ) : ℝ) ^ (m + 2), by positivity, ?_⟩
  intro k hk
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  refine ⟨sbar m l, ?_, ?_, ?_, ?_⟩
  · -- Det, values
    intro γ hγ
    obtain ⟨ε, hε0, hεγ⟩ : ∃ ε : ℚ, (0 : ℝ) < ε ∧ (ε : ℝ) < 1 / γ :=
      exists_rat_btwn (by positivity)
    have hε : (0 : ℚ) < ε := by exact_mod_cast hε0
    have hεγ' : (ε : ℝ) * γ < 1 := by rwa [lt_div_iff₀ (by linarith)] at hεγ
    have hε1 : ε < 1 := by
      have : (ε : ℝ) < 1 := by nlinarith
      exact_mod_cast this
    have hM : (2 : ℚ) ≤ ε * (2 / ε) := by field_simp; norm_num
    apply needsQueries_of_sensitive _ _ _ (tab m l ε (2 / ε) none)
      (tab_mem ε (2 / ε) hε hε1 hM none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => tab m l ε (2 / ε) (some e)) (fun e => tab m l ε (2 / ε) (some e))
    · intro e _; exact ⟨tab_mem ε (2 / ε) hε hε1 hM _, fun q hq => tab_agree ε _ e q hq⟩
    · intro e _; exact ⟨tab_mem ε (2 / ε) hε hε1 hM _, fun q hq => tab_agree ε _ e q hq⟩
    · intro e1 he1 e2 he2 i c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [valueRatios_eq ε (2 / ε) hε hε1 hM] at c1 c2
      exact det_contra ε hε hε1 γ hγ hεγ' p1 p2 hp1 hp2 _ _
        (valueOrders_tab_iff ε (2 / ε) hε hε1 hM _) (valueOrders_tab_iff ε (2 / ε) hε hε1 hM _) i c1 c2
  · -- Det, costs
    intro γ hγ
    obtain ⟨ε, hε0, hεγ⟩ : ∃ ε : ℚ, (0 : ℝ) < ε ∧ (ε : ℝ) < 1 / γ :=
      exists_rat_btwn (by positivity)
    have hε : (0 : ℚ) < ε := by exact_mod_cast hε0
    have hεγ' : (ε : ℝ) * γ < 1 := by rwa [lt_div_iff₀ (by linarith)] at hεγ
    have hε1 : ε < 1 := by
      have : (ε : ℝ) < 1 := by nlinarith
      exact_mod_cast this
    have hM : (2 : ℚ) ≤ ε * (2 / ε) := by field_simp; norm_num
    apply needsQueries_of_sensitive _ _ _ (ctab m l ε (2 / ε) none)
      (ctab_mem ε (2 / ε) hε hε1 hM none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => ctab m l ε (2 / ε) (some e)) (fun e => ctab m l ε (2 / ε) (some e))
    · intro e _; exact ⟨ctab_mem ε (2 / ε) hε hε1 hM _, fun q hq => ctab_agree ε _ e q hq⟩
    · intro e _; exact ⟨ctab_mem ε (2 / ε) hε hε1 hM _, fun q hq => ctab_agree ε _ e q hq⟩
    · intro e1 he1 e2 he2 i c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [costRatios_eq ε (2 / ε) hε hε1 hM] at c1 c2
      exact det_contra ε hε hε1 γ hγ hεγ' p1 p2 hp1 hp2 _ _
        (costOrders_ctab_iff ε (2 / ε) hε hε1 hM _) (costOrders_ctab_iff ε (2 / ε) hε hε1 hM _) i c1 c2
  · -- Val_1
    have hε : (0 : ℚ) < 1 / 2 := by norm_num
    have hε1 : (1 / 2 : ℚ) < 1 := by norm_num
    have hM : (2 : ℚ) ≤ 1 / 2 * 4 := by norm_num
    apply needsQueries_of_sensitive _ _ _ (tab m l (1 / 2) 4 none)
      (tab_mem _ _ hε hε1 hM none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => tab m l (1 / 2) 4 (some e)) (fun e => tab m l (1 / 2) 4 (some e))
    · intro e _; exact ⟨tab_mem _ _ hε hε1 hM _, fun q hq => tab_agree _ _ e q hq⟩
    · intro e _; exact ⟨tab_mem _ _ hε hε1 hM _, fun q hq => tab_agree _ _ e q hq⟩
    · intro e1 he1 e2 he2 q c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [valueRatios_eq _ _ hε hε1 hM] at c1 c2
      exact val_contra _ hε hε1 p1 p2 hp1 hp2 _ _
        (valueOrders_tab_iff _ _ hε hε1 hM _) (valueOrders_tab_iff _ _ hε hε1 hM _) q c1 c2
  · -- Cst_1
    have hε : (0 : ℚ) < 1 / 2 := by norm_num
    have hε1 : (1 / 2 : ℚ) < 1 := by norm_num
    have hM : (2 : ℚ) ≤ 1 / 2 * 4 := by norm_num
    apply needsQueries_of_sensitive _ _ _ (ctab m l (1 / 2) 4 none)
      (ctab_mem _ _ hε hε1 hM none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => ctab m l (1 / 2) 4 (some e)) (fun e => ctab m l (1 / 2) 4 (some e))
    · intro e _; exact ⟨ctab_mem _ _ hε hε1 hM _, fun q hq => ctab_agree _ _ e q hq⟩
    · intro e _; exact ⟨ctab_mem _ _ hε hε1 hM _, fun q hq => ctab_agree _ _ e q hq⟩
    · intro e1 he1 e2 he2 q c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [costRatios_eq _ _ hε hε1 hM] at c1 c2
      exact cst_contra _ hε hε1 p1 p2 hp1 hp2 _ _
        (costOrders_ctab_iff _ _ hε hε1 hM _) (costOrders_ctab_iff _ _ hε hε1 hM _) q c1 c2

end T5
end InterdepComplexity
end

-- ===== Solutions/M/L51Core.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.L51
open Finset

variable {n k : ℕ}

/-- the level `ℓ = ‖s‖₁` of a profile (0-based signals) -/
def lev (s : Profile n k) : ℕ := ∑ j, (s j).val

/-- `b_ℓ = a_ℓ + 1` with `a_ℓ = ℓ (2nk − ℓ)` -/
def bL (n k : ℕ) (ℓ : ℝ) : ℝ := ℓ * (2 * ((n * k : ℕ) : ℝ) - ℓ) + 1

/-- the value table of Lemma 5.1 -/
def vT (ρ : Fin n → Profile n k → ℝ) : Fin n → Profile n k → ℝ :=
  fun i s => ρ i s * bL n k (lev s)

theorem lev_update (s : Profile n k) (j : Fin n) (t : Fin k) :
    lev (Function.update s j t) = (∑ l ∈ univ.erase j, (s l).val) + t.val := by
  unfold lev
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem lev_le (s : Profile n k) : lev s + n ≤ n * k := by
  unfold lev
  have : ∑ j : Fin n, ((s j).val + 1) ≤ ∑ _j : Fin n, k :=
    Finset.sum_le_sum fun j _ => (s j).isLt
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at this
  linarith [Nat.mul_comm n k]

theorem bL_le (ℓ : ℝ) : bL n k ℓ ≤ ((n * k : ℕ) : ℝ) ^ 2 + 1 := by
  unfold bL; nlinarith [sq_nonneg (((n * k : ℕ) : ℝ) - ℓ)]

theorem bL_pos (ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ ((n * k : ℕ) : ℝ)) : 0 < bL n k ℓ := by
  unfold bL; nlinarith

theorem bL_sub (A B : ℝ) : bL n k B - bL n k A = (B - A) * (2 * ((n * k : ℕ) : ℝ) - A - B) := by
  unfold bL; ring

theorem lev_real_le (s : Profile n k) : (lev s : ℝ) + n ≤ ((n * k : ℕ) : ℝ) := by
  exact_mod_cast lev_le s

theorem rest_eq {s s' : Profile n k} {j : Fin n} (hss : ∀ l, l ≠ j → s l ≤ s' l)
    (h : ∑ l ∈ univ.erase j, (s' l).val ≤ ∑ l ∈ univ.erase j, (s l).val) (u : Fin k) :
    Function.update s j u = Function.update s' j u := by
  have hle : ∀ l ∈ univ.erase j, (s l).val ≤ (s' l).val :=
    fun l hl => hss l (Finset.ne_of_mem_erase hl)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) h)
  funext l
  by_cases hl : l = j
  · subst hl; simp
  · rw [Function.update_of_ne hl, Function.update_of_ne hl]
    exact Fin.ext (heq l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩))

theorem join_upd (i : Fin n) (t t' : Fin k) (r : Others n k i) :
    join i t r = Function.update (join i t' r) i t := by
  funext j; unfold join; by_cases h : j = i
  · subst h; simp
  · simp [h]

section
variable (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ)
  (hr : ∀ i s, 1 - 1 / (((n * k : ℕ) : ℝ) ^ 2 + 1) ≤ ρ i s)
include hρ hr

theorem vT_pos (i : Fin n) (s : Profile n k) : 0 < vT ρ i s := by
  have := lev_real_le s
  exact mul_pos (hρ.1 i s).1 (bL_pos _ (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))

/-- the key comparison: a strictly higher level gives a strictly larger value -/
theorem vT_lt (i j : Fin n) (s s' : Profile n k) (h : lev s < lev s') : vT ρ i s < vT ρ j s' := by
  set L : ℝ := ((n * k : ℕ) : ℝ)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hA := lev_real_le s
  have hB := lev_real_le s'
  have hAB : (lev s : ℝ) + 1 ≤ lev s' := by exact_mod_cast h
  have hL : 0 < L ^ 2 + 1 := by positivity
  have hbA := bL_pos (n := n) (k := k) (lev s) (by positivity) (by linarith)
  have hbB := bL_pos (n := n) (k := k) (lev s') (by positivity) (by linarith)
  have hbBle := bL_le (n := n) (k := k) (lev s')
  have hdiff := bL_sub (n := n) (k := k) (lev s) (lev s')
  have hd : 3 ≤ bL n k (lev s') - bL n k (lev s) := by
    rw [hdiff]; nlinarith
  have hρi := (hρ.1 i s).2
  have hρj := hr j s'
  have e1 : 1 / (L ^ 2 + 1) * bL n k (lev s') ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hL]; exact hbBle
  unfold vT
  calc ρ i s * bL n k (lev s) ≤ bL n k (lev s) := by nlinarith
    _ < (1 - 1 / (L ^ 2 + 1)) * bL n k (lev s') := by nlinarith
    _ ≤ ρ j s' * bL n k (lev s') := by nlinarith

theorem iSup_vT (s : Profile n k) : (⨆ j, vT ρ j s) = bL n k (lev s) := by
  obtain ⟨i0, hi0⟩ := hρ.2 s
  have hb := (vT_pos ρ hρ hr i0 s)
  have hbpos : 0 < bL n k (lev s) := by
    unfold vT at hb; rw [hi0, one_mul] at hb; exact hb
  have : Nonempty (Fin n) := ⟨i0⟩
  apply le_antisymm
  · apply ciSup_le; intro j
    unfold vT; have := (hρ.1 j s).2; nlinarith
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove i0 (by unfold vT; rw [hi0, one_mul])

theorem iInf_inv_vT (s : Profile n k) : (⨅ j, 1 / vT ρ j s) = 1 / bL n k (lev s) := by
  obtain ⟨i0, hi0⟩ := hρ.2 s
  have hb := (vT_pos ρ hρ hr i0 s)
  have hbpos : 0 < bL n k (lev s) := by
    unfold vT at hb; rw [hi0, one_mul] at hb; exact hb
  have : Nonempty (Fin n) := ⟨i0⟩
  apply le_antisymm
  · exact ciInf_le_of_le (Set.finite_range _).bddBelow i0 (by unfold vT; rw [hi0, one_mul])
  · apply le_ciInf; intro j
    have hv := vT_pos ρ hρ hr j s
    apply one_div_le_one_div_of_le hv
    unfold vT; have := (hρ.1 j s).2; nlinarith

theorem vT_bounds (i : Fin n) (s : Profile n k) :
    vT ρ i s ≤ bL n k (lev s) ∧ (1 - 1 / (((n * k : ℕ) : ℝ) ^ 2 + 1)) * bL n k (lev s) ≤ vT ρ i s ∧
      1 / (((n * k : ℕ) : ℝ) ^ 2 + 1) * bL n k (lev s) ≤ 1 := by
  have hA := lev_real_le s
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb := bL_pos (n := n) (k := k) (lev s) (by positivity) (by linarith)
  have hL : 0 < ((n * k : ℕ) : ℝ) ^ 2 + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold vT; have := (hρ.1 i s).2; nlinarith
  · unfold vT; have := hr i s; nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_one hL]; exact bL_le _

theorem vT_mono_other (i : Fin n) {s s' : Profile n k} {j : Fin n} (hss : ∀ l, l ≠ j → s l ≤ s' l)
    (u : Fin k) : vT ρ i (Function.update s j u) ≤ vT ρ i (Function.update s' j u) := by
  by_cases h : ∑ l ∈ univ.erase j, (s' l).val ≤ ∑ l ∈ univ.erase j, (s l).val
  · rw [rest_eq hss h u]
  · apply le_of_lt; apply vT_lt ρ hρ hr
    rw [lev_update, lev_update]; omega

theorem vT_strict (i j : Fin n) (s : Profile n k) (t t' : Fin k) (h : t < t') :
    vT ρ i (Function.update s j t) < vT ρ i (Function.update s j t') := by
  apply vT_lt ρ hρ hr
  rw [lev_update, lev_update]; exact Nat.add_lt_add_left h _

theorem vT_sos : IsSOSValues (vT ρ) := by
  intro i j t t' htt s s' hss
  rcases eq_or_lt_of_le htt with h | h
  · subst h; simp
  by_cases hP : ∑ l ∈ univ.erase j, (s' l).val ≤ ∑ l ∈ univ.erase j, (s l).val
  · rw [rest_eq hss hP t, rest_eq hss hP t']
  push Not at hP
  have e1 := lev_update s j t
  have e2 := lev_update s j t'
  have e3 := lev_update s' j t
  have e4 := lev_update s' j t'
  generalize ∑ l ∈ univ.erase j, (s l).val = P at e1 e2 hP
  generalize ∑ l ∈ univ.erase j, (s' l).val = P' at e3 e4 hP
  obtain ⟨u1, -, w1⟩ := vT_bounds ρ hρ hr i (Function.update s j t)
  obtain ⟨-, l2, w2⟩ := vT_bounds ρ hρ hr i (Function.update s j t')
  obtain ⟨-, l3, w3⟩ := vT_bounds ρ hρ hr i (Function.update s' j t)
  obtain ⟨u4, -, -⟩ := vT_bounds ρ hρ hr i (Function.update s' j t')
  have hd1 := bL_sub (n := n) (k := k) (lev (Function.update s j t)) (lev (Function.update s j t'))
  have hd2 := bL_sub (n := n) (k := k) (lev (Function.update s' j t)) (lev (Function.update s' j t'))
  rw [e1, e2] at hd1
  rw [e3, e4] at hd2
  rw [e1] at u1 w1
  rw [e2] at l2 w2
  rw [e3] at l3 w3
  rw [e4] at u4
  push_cast at hd1 hd2 u1 w1 l2 w2 l3 w3 u4
  have hPP : (P : ℝ) + 1 ≤ P' := by exact_mod_cast hP
  have htt' : (t.val : ℝ) + 1 ≤ t'.val := by exact_mod_cast h
  have key : 2 ≤ (bL n k (P + t'.val) - bL n k (P + t.val)) -
      (bL n k (P' + t'.val) - bL n k (P' + t.val)) := by
    rw [hd1, hd2]; nlinarith
  nlinarith

theorem sos_cost : IsSOSCosts (fun i s => 1 / vT ρ i s) := by
  intro i j t t' htt s s' hss
  have hx := vT_pos ρ hρ hr i (Function.update s j t)
  have hy := vT_pos ρ hρ hr i (Function.update s j t')
  have hx' := vT_pos ρ hρ hr i (Function.update s' j t)
  have hy' := vT_pos ρ hρ hr i (Function.update s' j t')
  have hxx' := vT_mono_other ρ hρ hr i hss t
  have hyy' := vT_mono_other ρ hρ hr i hss t'
  have hxy : vT ρ i (Function.update s j t) ≤ vT ρ i (Function.update s j t') := by
    rcases eq_or_lt_of_le htt with h | h
    · rw [h]
    · exact (vT_strict ρ hρ hr i j s t t' h).le
  have hxy2 : vT ρ i (Function.update s' j t) ≤ vT ρ i (Function.update s' j t') := by
    rcases eq_or_lt_of_le htt with h | h
    · rw [h]
    · exact (vT_strict ρ hρ hr i j s' t t' h).le
  have hsos := vT_sos ρ hρ hr i j t t' htt s s' hss
  set x := vT ρ i (Function.update s j t)
  set y := vT ρ i (Function.update s j t')
  set x' := vT ρ i (Function.update s' j t)
  set y' := vT ρ i (Function.update s' j t')
  rw [div_sub_div _ _ hx'.ne' hy'.ne', div_sub_div _ _ hx.ne' hy.ne']
  simp only [one_mul, mul_one]
  have h1 : 0 ≤ y' - x' := by nlinarith
  calc (y' - x') / (x' * y') ≤ (y - x) / (x' * y') :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (y - x) / (x * y) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (mul_le_mul hxx' hyy' hy.le hx'.le)

theorem valueRatios_vT : valueRatios (vT ρ) = ρ := by
  funext i s
  unfold valueRatios
  rw [iSup_vT ρ hρ hr]
  have hb : 0 < bL n k (lev s) := by
    obtain ⟨i0, hi0⟩ := hρ.2 s
    have := vT_pos ρ hρ hr i0 s; unfold vT at this; rwa [hi0, one_mul] at this
  unfold vT; field_simp

theorem costRatios_inv : costRatios (fun i s => 1 / vT ρ i s) = ρ := by
  funext i s
  unfold costRatios
  rw [iInf_inv_vT ρ hρ hr]
  have hb : 0 < bL n k (lev s) := by
    obtain ⟨i0, hi0⟩ := hρ.2 s
    have := vT_pos ρ hρ hr i0 s; unfold vT at this; rwa [hi0, one_mul] at this
  have hρ0 := (hρ.1 i s).1
  unfold vT; field_simp

theorem valueOrders_vT_iff (i : Fin n) (r : Others n k i) (t t' : Fin k) :
    valueOrders (vT ρ) i r t t' ↔ t < t' := by
  unfold valueOrders
  have key : ∀ s0 : Profile n k,
      vT ρ i (Function.update s0 i t) < vT ρ i (Function.update s0 i t') ↔ t < t' := by
    intro s0
    constructor
    · intro h
      by_contra hc
      push Not at hc
      rcases eq_or_lt_of_le hc with he | hlt
      · rw [he] at h; exact lt_irrefl _ h
      · exact lt_asymm h (vT_strict ρ hρ hr i i _ t' t hlt)
    · intro h; exact vT_strict ρ hρ hr i i _ t t' h
  have e1 : join i t r = Function.update (join i t' r) i t := join_upd i t t' r
  have e2 : join i t' r = Function.update (join i t' r) i t' := join_upd i t' t' r
  have := key (join i t' r)
  rw [← e1, ← e2] at this
  exact this

theorem costOrders_inv_iff (i : Fin n) (r : Others n k i) (t t' : Fin k) :
    costOrders (fun i s => 1 / vT ρ i s) i r t t' ↔ t < t' := by
  rw [← valueOrders_vT_iff ρ hρ hr i r t t']
  unfold costOrders valueOrders
  rw [one_div_lt_one_div (vT_pos ρ hρ hr _ _) (vT_pos ρ hρ hr _ _)]

theorem nondec_vT : IsNondecreasing (vT ρ) := by
  intro i j s t t' h
  rcases eq_or_lt_of_le h with he | hlt
  · rw [he]
  · exact (vT_strict ρ hρ hr i j s t t' hlt).le

theorem noninc_inv : IsNonincreasing (fun i s => 1 / vT ρ i s) := by
  intro i j s t t' h
  exact one_div_le_one_div_of_le (vT_pos ρ hρ hr _ _) (nondec_vT ρ hρ hr i j s t t' h)

end

end InterdepComplexity.L51
end

-- ===== Solutions/C56/Main.lean =====
section
namespace InterdepComplexity
namespace C56
open T5

variable {m l : ℕ}

/-- `b_ℓ = ℓ(2nk − ℓ) + 1` over `ℚ` -/
def bQ (m l : ℕ) (ℓ : ℕ) : ℚ := (ℓ : ℚ) * (2 * (((m + 2) * (l + 2) : ℕ) : ℚ) - ℓ) + 1

/-- the SOS value table -/
def tabS (m l : ℕ) (ε : ℚ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    Fin (m + 2) → Profile (m + 2) (l + 2) → ℚ :=
  fun i s => rr m l ε o i s * bQ m l (psum s)

/-- the SOS cost table -/
def ctabS (m l : ℕ) (ε : ℚ) (o : Option (Fin (m + 2) × Profile (m + 2) (l + 2))) :
    Fin (m + 2) → Profile (m + 2) (l + 2) → ℚ :=
  fun i s => 1 / tabS m l ε o i s

theorem toReal_tabS (ε : ℚ) (o) : toReal (tabS m l ε o) = L51.vT (rho m l ε o) := by
  funext i s
  simp only [toReal, tabS, bQ, L51.vT, rho, L51.bL, L51.lev, psum]
  push_cast; ring

theorem toReal_ctabS (ε : ℚ) (o) :
    toReal (ctabS m l ε o) = fun i s => 1 / L51.vT (rho m l ε o) i s := by
  funext i s
  have := congrFun (congrFun (toReal_tabS (m := m) (l := l) ε o) i) s
  simp only [toReal] at this ⊢
  simp only [ctabS]; push_cast; rw [this]

section fam
variable (ε : ℚ) (hε : 0 < ε) (hε1 : ε < 1)
  (hεr : 1 - 1 / ((((m + 2) * (l + 2) : ℕ) : ℝ) ^ 2 + 1) ≤ (ε : ℝ))
include hε hε1 hεr

theorem rho_coll (o) : IsRatioCollection (rho m l ε o) := by
  refine ⟨fun i s => ⟨rho_pos ε hε hε1 o i s, rho_le_one ε hε hε1 o i s⟩, fun s => ?_⟩
  obtain ⟨i, hi⟩ := exists_good o s
  exact ⟨i, rho_good ε hε hε1 o hi⟩

theorem rho_hr (o) : ∀ i s, 1 - 1 / ((((m + 2) * (l + 2) : ℕ) : ℝ) ^ 2 + 1) ≤ rho m l ε o i s :=
  fun i s => le_trans hεr (rho_ge ε hε hε1 o i s)

theorem valueRatios_S (o) : valueRatios (toReal (tabS m l ε o)) = rho m l ε o := by
  rw [toReal_tabS]; exact L51.valueRatios_vT _ (rho_coll ε hε hε1 hεr o) (rho_hr ε hε hε1 hεr o)

theorem costRatios_S (o) : costRatios (toReal (ctabS m l ε o)) = rho m l ε o := by
  rw [toReal_ctabS]; exact L51.costRatios_inv _ (rho_coll ε hε hε1 hεr o) (rho_hr ε hε hε1 hεr o)

theorem valueOrders_S (o) (i r t t') : valueOrders (toReal (tabS m l ε o)) i r t t' ↔ t < t' := by
  rw [toReal_tabS]
  exact L51.valueOrders_vT_iff _ (rho_coll ε hε hε1 hεr o) (rho_hr ε hε hε1 hεr o) i r t t'

theorem costOrders_S (o) (i r t t') : costOrders (toReal (ctabS m l ε o)) i r t t' ↔ t < t' := by
  rw [toReal_ctabS]
  exact L51.costOrders_inv_iff _ (rho_coll ε hε hε1 hεr o) (rho_hr ε hε hε1 hεr o) i r t t'

theorem tabS_mem (o) :
    tabS m l ε o ∈ valueFamily fun v => IsNondecreasing v ∧ IsSOSValues v := by
  have hc := rho_coll ε hε hε1 hεr o
  have hh := rho_hr ε hε hε1 hεr o
  refine ⟨fun i s => ?_, ⟨?_, ?_⟩, ?_⟩
  · have := L51.vT_pos _ hc hh i s
    rw [← toReal_tabS] at this
    simp only [toReal] at this
    exact_mod_cast this
  · rw [toReal_tabS]; exact L51.nondec_vT _ hc hh
  · rw [toReal_tabS]; exact L51.vT_sos _ hc hh
  · rw [valueRatios_S ε hε hε1 hεr]
    have hσ : ∀ i r t t', valueOrders (toReal (tabS m l ε o)) i r t t' → t < t' :=
      fun i r t t' h => (valueOrders_S ε hε hε1 hεr o i r t t').mp h
    exact optD_le_one_of_rule ε hε hε1 o _ (ruleOf_mem _ hσ _ (Wof_up0 o) (Wof_downj o))
      (ruleOf_supp o)

theorem ctabS_mem (o) :
    ctabS m l ε o ∈ costFamily fun c => IsNonincreasing c ∧ IsSOSCosts c := by
  have hc := rho_coll ε hε hε1 hεr o
  have hh := rho_hr ε hε hε1 hεr o
  refine ⟨fun i s => ?_, ⟨?_, ?_⟩, ?_⟩
  · have := L51.vT_pos _ hc hh i s
    have h2 : (0 : ℝ) < 1 / L51.vT (rho m l ε o) i s := by positivity
    have h3 := congrFun (congrFun (toReal_ctabS (m := m) (l := l) ε o) i) s
    rw [← h3] at h2
    simp only [toReal] at h2
    exact_mod_cast h2
  · rw [toReal_ctabS]; exact L51.noninc_inv _ hc hh
  · rw [toReal_ctabS]; exact L51.sos_cost _ hc hh
  · rw [costRatios_S ε hε hε1 hεr]
    have hσ : ∀ i r t t', costOrders (toReal (ctabS m l ε o)) i r t t' → t < t' :=
      fun i r t t' h => (costOrders_S ε hε hε1 hεr o i r t t').mp h
    exact optD_le_one_of_rule ε hε hε1 o _ (ruleOf_mem _ hσ _ (Wof_up0 o) (Wof_downj o))
      (ruleOf_supp o)

end fam

theorem tabS_agree (ε : ℚ) (e q : Fin (m + 2) × Profile (m + 2) (l + 2)) (hq : q ≠ e) :
    oracleOf (tabS m l ε (some e)) q = oracleOf (tabS m l ε none) q := by
  simp only [oracleOf, tabS, rr_some_eq ε e q hq]

theorem ctabS_agree (ε : ℚ) (e q : Fin (m + 2) × Profile (m + 2) (l + 2)) (hq : q ≠ e) :
    oracleOf (ctabS m l ε (some e)) q = oracleOf (ctabS m l ε none) q := by
  simp only [oracleOf, ctabS, tabS, rr_some_eq ε e q hq]

/-- the ratio floor `ε = 1 − 1/((nk)² + 1)` -/
def epsS (m l : ℕ) : ℚ := 1 - 1 / ((((m + 2) * (l + 2) : ℕ) : ℚ) ^ 2 + 1)

theorem epsS_pos : 0 < epsS m l := by
  unfold epsS
  have h : (1 : ℚ) ≤ (((m + 2) * (l + 2) : ℕ) : ℚ) ^ 2 := by
    have : (1 : ℕ) ≤ ((m + 2) * (l + 2)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
    exact_mod_cast this
  have : 1 / ((((m + 2) * (l + 2) : ℕ) : ℚ) ^ 2 + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  linarith

theorem epsS_lt : epsS m l < 1 := by
  unfold epsS
  have : 0 < 1 / ((((m + 2) * (l + 2) : ℕ) : ℚ) ^ 2 + 1) := by positivity
  linarith

theorem epsS_r : 1 - 1 / ((((m + 2) * (l + 2) : ℕ) : ℝ) ^ 2 + 1) ≤ ((epsS m l : ℚ) : ℝ) := by
  unfold epsS; push_cast; exact le_rfl

open Classical in
theorem main56 :
    ∀ n : ℕ, 2 ≤ n → ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, 2 ≤ k → ∃ sbar : Profile n k,
      NeedsQueries (valueFamily fun v => IsNondecreasing v ∧ IsSOSValues v)
        (fun v i => DetAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar i)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily fun c => IsNonincreasing c ∧ IsSOSCosts c)
        (fun c i => DetAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar i)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (valueFamily fun v => IsNondecreasing v ∧ IsSOSValues v)
        (fun v p => ValAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar p)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily fun c => IsNonincreasing c ∧ IsSOSCosts c)
        (fun c p => CstAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar p)
        (κ * (k : ℝ) ^ n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨1 / ((4 * (m + 2) : ℕ) : ℝ) ^ (m + 2), by positivity, ?_⟩
  intro k hk
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have hε : 0 < epsS m l := epsS_pos
  have hε1 : epsS m l < 1 := epsS_lt
  have hεr := epsS_r (m := m) (l := l)
  have hεγ : ((epsS m l : ℚ) : ℝ) * 1 < 1 := by
    rw [mul_one]; exact_mod_cast hε1
  refine ⟨sbar m l, ?_, ?_, ?_, ?_⟩
  · apply needsQueries_of_sensitive _ _ _ (tabS m l (epsS m l) none)
      (tabS_mem _ hε hε1 hεr none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => tabS m l (epsS m l) (some e)) (fun e => tabS m l (epsS m l) (some e))
    · intro e _; exact ⟨tabS_mem _ hε hε1 hεr _, fun q hq => tabS_agree _ e q hq⟩
    · intro e _; exact ⟨tabS_mem _ hε hε1 hεr _, fun q hq => tabS_agree _ e q hq⟩
    · intro e1 he1 e2 he2 i c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [valueRatios_S _ hε hε1 hεr] at c1 c2
      exact det_contra _ hε hε1 1 le_rfl hεγ p1 p2 hp1 hp2 _ _
        (valueOrders_S _ hε hε1 hεr _) (valueOrders_S _ hε hε1 hεr _) i c1 c2
  · apply needsQueries_of_sensitive _ _ _ (ctabS m l (epsS m l) none)
      (ctabS_mem _ hε hε1 hεr none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => ctabS m l (epsS m l) (some e)) (fun e => ctabS m l (epsS m l) (some e))
    · intro e _; exact ⟨ctabS_mem _ hε hε1 hεr _, fun q hq => ctabS_agree _ e q hq⟩
    · intro e _; exact ⟨ctabS_mem _ hε hε1 hεr _, fun q hq => ctabS_agree _ e q hq⟩
    · intro e1 he1 e2 he2 i c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [costRatios_S _ hε hε1 hεr] at c1 c2
      exact det_contra _ hε hε1 1 le_rfl hεγ p1 p2 hp1 hp2 _ _
        (costOrders_S _ hε hε1 hεr _) (costOrders_S _ hε hε1 hεr _) i c1 c2
  · apply needsQueries_of_sensitive _ _ _ (tabS m l (epsS m l) none)
      (tabS_mem _ hε hε1 hεr none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => tabS m l (epsS m l) (some e)) (fun e => tabS m l (epsS m l) (some e))
    · intro e _; exact ⟨tabS_mem _ hε hε1 hεr _, fun q hq => tabS_agree _ e q hq⟩
    · intro e _; exact ⟨tabS_mem _ hε hε1 hεr _, fun q hq => tabS_agree _ e q hq⟩
    · intro e1 he1 e2 he2 q c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [valueRatios_S _ hε hε1 hεr] at c1 c2
      exact val_contra _ hε hε1 p1 p2 hp1 hp2 _ _
        (valueOrders_S _ hε hε1 hεr _) (valueOrders_S _ hε hε1 hεr _) q c1 c2
  · apply needsQueries_of_sensitive _ _ _ (ctabS m l (epsS m l) none)
      (ctabS_mem _ hε hε1 hεr none) (E1 m l) (E2 m l) E1_bound E2_bound
      (fun e => ctabS m l (epsS m l) (some e)) (fun e => ctabS m l (epsS m l) (some e))
    · intro e _; exact ⟨ctabS_mem _ hε hε1 hεr _, fun q hq => ctabS_agree _ e q hq⟩
    · intro e _; exact ⟨ctabS_mem _ hε hε1 hεr _, fun q hq => ctabS_agree _ e q hq⟩
    · intro e1 he1 e2 he2 q c1 c2
      obtain ⟨p1, hp1, rfl⟩ := mem_E1.mp he1
      obtain ⟨p2, hp2, rfl⟩ := mem_E2.mp he2
      simp only [costRatios_S _ hε hε1 hεr] at c1 c2
      exact cst_contra _ hε hε1 p1 p2 hp1 hp2 _ _
        (costOrders_S _ hε hε1 hεr _) (costOrders_S _ hε hε1 hεr _) q c1 c2

end C56
end InterdepComplexity
end

-- ===== Solutions/C56/Final.lean =====
section
open InterdepComplexity in
theorem solution :
    ∀ n : ℕ, 2 ≤ n → ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, 2 ≤ k → ∃ sbar : Profile n k,
      NeedsQueries (valueFamily fun v => IsNondecreasing v ∧ IsSOSValues v)
        (fun v i => DetAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar i)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily fun c => IsNonincreasing c ∧ IsSOSCosts c)
        (fun c i => DetAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar i)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (valueFamily fun v => IsNondecreasing v ∧ IsSOSValues v)
        (fun v p => ValAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar p)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily fun c => IsNonincreasing c ∧ IsSOSCosts c)
        (fun c p => CstAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar p)
        (κ * (k : ℝ) ^ n) :=
  InterdepComplexity.C56.main56
end
