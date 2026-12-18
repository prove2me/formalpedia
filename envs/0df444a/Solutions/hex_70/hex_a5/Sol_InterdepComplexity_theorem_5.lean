-- Prove2me | solution 1 for InterdepComplexity.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:25.955771+00:00
-- url     : https://prove2.me/submissions/b56c0f30-7be3-47fd-853b-4209f209b366

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses
import Definitions.hex_ae.hex_f5.Def_InterdepComplexity_QueryTrees
import Theorems.hex_aa.hex_8a.Thm_InterdepComplexity_needsQueries_of_sensitive_entries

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

namespace InterdepComplexity
namespace T5


section contra
variable {m l : ℕ}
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
    apply needsQueries_of_sensitive_entries _ _ _ (tab m l ε (2 / ε) none)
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
    apply needsQueries_of_sensitive_entries _ _ _ (ctab m l ε (2 / ε) none)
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
    apply needsQueries_of_sensitive_entries _ _ _ (tab m l (1 / 2) 4 none)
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
    apply needsQueries_of_sensitive_entries _ _ _ (ctab m l (1 / 2) 4 none)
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

open InterdepComplexity in
theorem solution :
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
        (κ * (k : ℝ) ^ n) :=
  InterdepComplexity.T5.main5
