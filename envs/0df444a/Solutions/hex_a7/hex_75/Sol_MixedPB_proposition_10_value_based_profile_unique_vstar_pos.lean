-- Prove2me | solution 1 for MixedPB.proposition_10_value_based_profile_unique_vstar_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:27:11.089922+00:00
-- url     : https://prove2.me/submissions/c157ed8a-44be-4e93-8e14-2bc4ee1b95f2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_82.hex_48.Def_MixedPB_Prop10Data

set_option autoImplicit false

noncomputable section

open scoped BigOperators

universe u

namespace MixedPB
namespace MSProp10Fix

/-! ## Water-filling property of the rebalanced profile -/

section WF
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem minEnd_unique {π b : Fin n → ℝ} {L L' : ℝ} (h : IsMinimumEndowment π b L)
    (h' : IsMinimumEndowment π b L') : L = L' := by
  obtain ⟨i, hi⟩ := h.2
  obtain ⟨j, hj⟩ := h'.2
  have := h.1 j
  have := h'.1 i
  linarith

theorem wf_eq (I : Instance n P) (α : ℝ) (π b : Fin n → ℝ) (L : ℝ)
    (hb : BudgetProfile I α b) (hmin : IsMinimumEndowment π b L)
    (hmax : ∀ b' L', BudgetProfile I α b' → IsMinimumEndowment π b' L' → L' ≤ L)
    (i : Fin n) (hi : 0 < b i) : π i + b i = L := by
  by_contra hne
  have hgt : L < π i + b i := lt_of_le_of_ne (hmin.1 i) (Ne.symm hne)
  set M := Finset.univ.filter (fun j => π j + b j = L) with hM
  have hMne : M.Nonempty := by
    obtain ⟨j, hj⟩ := hmin.2
    exact ⟨j, by simp [hM, hj]⟩
  have hiM : i ∉ M := by simp [hM, hne]
  have hMc : (0 : ℝ) < M.card := by exact_mod_cast hMne.card_pos
  set δ := min (b i) (π i + b i - L) / 2 with hδ
  have hm1 : min (b i) (π i + b i - L) ≤ b i := min_le_left _ _
  have hm2 : min (b i) (π i + b i - L) ≤ π i + b i - L := min_le_right _ _
  have hm0 : 0 < min (b i) (π i + b i - L) := lt_min hi (by linarith)
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ b i / 2 := by rw [hδ]; linarith
  have hδ2 : δ ≤ (π i + b i - L) / 2 := by rw [hδ]; linarith
  set b' : Fin n → ℝ := fun j =>
    b j - (if j = i then δ else 0) + (if j ∈ M then δ / M.card else 0) with hb'def
  have hsumM : ∑ j, (if j ∈ M then δ / (M.card : ℝ) else 0) = δ := by
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun j => j ∈ M) = M := by ext j; simp
    rw [this, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hb' : BudgetProfile I α b' := by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [hb'def, if_neg hiM, ↓reduceIte]
        linarith
      · have := hb.1 j
        simp only [hb'def, if_neg hj]
        split_ifs <;> positivity
    · simp only [hb'def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hsumM]
      rw [hb.2]
      ring
  have hgtall : ∀ j, L < π j + b' j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [hb'def, if_neg hiM, ↓reduceIte]
      linarith
    · simp only [hb'def, if_neg hj]
      by_cases hjM : j ∈ M
      · rw [if_pos hjM]
        have : π j + b j = L := by simpa [hM] using hjM
        have : 0 < δ / (M.card : ℝ) := by positivity
        linarith
      · rw [if_neg hjM]
        have h1 : π j + b j ≠ L := by simpa [hM] using hjM
        have h2 := hmin.1 j
        have := lt_of_le_of_ne h2 (Ne.symm h1)
        linarith
  have hne' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set L' := Finset.univ.inf' hne' (fun j => π j + b' j) with hL'
  have hmin' : IsMinimumEndowment π b' L' := by
    refine ⟨fun j => Finset.inf'_le _ (Finset.mem_univ j), ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' hne' (fun j => π j + b' j)
    exact ⟨j, hj.symm⟩
  have hlt : L < L' := (Finset.lt_inf'_iff hne').2 fun j _ => hgtall j
  have := hmax b' L' hb' hmin'
  linarith

end WF

/-! ## Three-project instances -/

inductive P3 : Type u
  | p | s | h
  deriving DecidableEq

instance : Fintype P3.{u} :=
  ⟨{.p, .s, .h}, by intro x; cases x <;> simp⟩

structure Data (n : ℕ) where
  B : ℝ
  Np : Finset (Fin n)
  As : Finset (Fin n)
  Ah : Finset (Fin n)
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  hn : 0 < n
  hB : 0 < B
  h0 : Np.Nonempty
  h1 : As.Nonempty
  h2 : Ah.Nonempty
  hc0 : 0 < c0
  hc1 : 0 < c1
  hc2 : 0 < c2

namespace Data
variable {n : ℕ} (D : Data n)

def sel : P3.{u} → Finset (Fin n)
  | .p => D.Np
  | .s => D.As
  | .h => D.Ah

def cst : P3.{u} → ℝ
  | .p => D.c0
  | .s => D.c1
  | .h => D.c2

def I : Instance n P3.{u} where
  budget := D.B
  approvals j := Finset.univ.filter fun x => j ∈ D.sel x
  cost := D.cst
  n_pos := D.hn
  budget_pos := D.hB
  cost_pos := by
    intro x
    cases x
    · exact D.hc0
    · exact D.hc1
    · exact D.hc2
  support_nonempty := by
    intro x
    cases x
    · obtain ⟨j, hj⟩ := D.h0
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩⟩
    · obtain ⟨j, hj⟩ := D.h1
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩⟩
    · obtain ⟨j, hj⟩ := D.h2
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩⟩

def J : FixedDataMember.{u} n := ⟨P3.{u}, inferInstance, inferInstance, D.I, .p⟩

theorem mem_app (j : Fin n) (x : P3.{u}) : x ∈ D.I.approvals j ↔ j ∈ D.sel x := by
  simp [I]

theorem supp (x : P3.{u}) : supporters D.I x = D.sel x := by
  ext j; simp [supporters, I]

theorem cost_eq (x : P3.{u}) : D.I.cost x = D.cst x := rfl

theorem value_eq (x : P3.{u}) : projectValue D.I D.I.cost x = (D.sel x).card := by
  unfold projectValue
  rw [supp]
  have := (D.I.cost_pos x).ne'
  field_simp

theorem threshold (B_MES : ℝ) (m : ℕ) (hAs : D.As.card ≤ m) (hAh : D.Ah.card = m)
    (helig : (if m ≤ D.Np.card then D.c0 else 0) + D.c2 ≤ B_MES) :
    IsThresholdValue D.I D.I.cost B_MES {.p} (m : ℝ) := by
  have hup : costSet D.I (upperContour D.I D.I.cost {.p} .h) =
      if m ≤ D.Np.card then D.c0 else 0 := by
    unfold upperContour
    rw [Finset.filter_singleton, value_eq, value_eq]
    simp only [sel, hAh]
    by_cases hm : m ≤ D.Np.card
    · have : ((m : ℕ) : ℝ) ≤ (D.Np.card : ℝ) := by exact_mod_cast hm
      rw [if_pos this, if_pos hm]
      simp [costSet, cost_eq, cst]
    · have : ¬ ((m : ℕ) : ℝ) ≤ (D.Np.card : ℝ) := by exact_mod_cast hm
      rw [if_neg this, if_neg hm]
      simp [costSet]
  right
  refine ⟨⟨.h, ⟨by simp, ?_⟩, ?_⟩, ?_⟩
  · rw [hup, cost_eq]; exact helig
  · rw [value_eq]; simp [sel, hAh]
  · rintro q ⟨hq, -⟩
    cases q
    · simp at hq
    · rw [value_eq]; simp only [sel]; exact_mod_cast hAs
    · rw [value_eq]; simp [sel, hAh]

theorem member (B_MES : ℝ) (m : ℕ) (hAs : D.As.card ≤ m) (hAh : D.Ah.card = m)
    (helig : (if m ≤ D.Np.card then D.c0 else 0) + D.c2 ≤ B_MES) :
    IsFixedDataMember D.Np D.B D.c0 B_MES (m : ℝ) D.J := by
  refine ⟨rfl, rfl, D.supp .p, ⟨.s, fun h => P3.noConfusion h⟩, ?_⟩
  exact D.threshold B_MES m hAs hAh helig

end Data

/-- Strong-EJR+ term under cost satisfaction. -/
theorem term_eq {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I (costGeneral I) N' p q =
      I.cost q * min (1 / ((N' ∩ supporters I q).card : ℝ))
        (1 / ((N' ∩ supporters I p).card : ℝ)) := by
  unfold strongEJRTerm costGeneral
  dsimp only
  have hq := (I.cost_pos q).ne'
  have hp := (I.cost_pos p).ne'
  rw [mul_comm _ (I.cost q), ← div_div, div_self hq, mul_comm _ (I.cost p), ← div_div,
    div_self hp]


theorem term_le_left {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I (costGeneral I) N' p q ≤
      I.cost q * (1 / ((N' ∩ supporters I q).card : ℝ)) := by
  rw [term_eq]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (I.cost_pos q).le

theorem term_le_right {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I (costGeneral I) N' p q ≤
      I.cost q * (1 / ((N' ∩ supporters I p).card : ℝ)) := by
  rw [term_eq]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (I.cost_pos q).le

theorem value_card {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) (x : P) :
    projectValue I I.cost x = (supporters I x).card := by
  unfold projectValue
  have := (I.cost_pos x).ne'
  field_simp

/-- A rate at which `m` supporters can split cost `c` is at least `1/m`. -/
theorem rate_ge {n : ℕ} (S : Finset (Fin n)) (r : Fin n → ℝ) (c σ : ℝ) (m : ℕ)
    (hS : S.card = m) (hm : 0 < m) (hc : 0 < c)
    (h : ∑ i ∈ S, min (r i) (σ * c) = c) : 1 / (m : ℝ) ≤ σ := by
  by_contra hlt
  push_neg at hlt
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : ∑ i ∈ S, min (r i) (σ * c) ≤ ∑ i ∈ S, σ * c :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [Finset.sum_const, hS, nsmul_eq_mul] at hle
  have h1 : σ * m < 1 := by rwa [lt_div_iff₀ hm'] at hlt
  have : (m : ℝ) * (σ * c) < c := by nlinarith
  linarith

namespace Data
variable {n : ℕ} (D : Data n)

theorem funds (b : Fin n → ℝ) (C : Finset P3.{u}) (x : P3.{u}) :
    SupporterFunds D.I ⟨C, b⟩ x = ∑ i ∈ D.sel x, b i := by
  unfold SupporterFunds
  rw [D.supp]

theorem sum_app (T : Finset P3.{u}) (f : P3.{u} → ℝ) (i : Fin n) :
    ∑ x ∈ T ∩ D.I.approvals i, f x = ∑ x ∈ T, if i ∈ D.sel x then f x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter, D.mem_app]

theorem mes_triv (b : Fin n → ℝ) (hs : ∑ i ∈ D.As, b i < D.c1)
    (hh : ∑ i ∈ D.Ah, b i < D.c2) : IsCostMESOutcome D.I.{u} {.p} b {.p} := by
  refine ⟨⟨{.p}, b⟩, MESRun.refl _, ?_, rfl⟩
  intro x hx
  rw [funds]
  cases x
  · simp at hx
  · exact hs
  · exact hh

theorem mes_step (b : Fin n → ℝ) (m : ℕ) (hm : 0 < m) (hAh : D.Ah.card = m)
    (hAs : D.As.card = m) (hbig : ∀ i ∈ D.Ah, D.c2 / m ≤ b i)
    (hafter : ∑ i ∈ D.As, (if i ∈ D.Ah then b i - D.c2 / m else b i) < D.c1) :
    IsCostMESOutcome D.I.{u} {.p} b (insert .h {.p}) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / m with hρ
  have hρc : ρ * D.I.cost .h = D.c2 / m := by
    rw [hρ, cost_eq]; simp only [cst]; ring
  have hmin : ∀ i ∈ D.Ah, min (b i) (ρ * D.I.cost .h) = D.c2 / m := by
    intro i hi
    rw [hρc]
    exact min_eq_right (hbig i hi)
  have hrate : MESRate D.I D.I.cost ⟨{.p}, b⟩ .h ρ := by
    refine ⟨by positivity, ?_⟩
    rw [D.supp]
    show ∑ i ∈ D.Ah, min (b i) (ρ * D.I.cost .h) = D.I.cost .h
    rw [Finset.sum_congr rfl hmin, Finset.sum_const, hAh, nsmul_eq_mul, cost_eq]
    simp only [cst]
    field_simp
  have hge : ∀ (q : P3.{u}) (σ : ℝ), MESRate D.I D.I.cost ⟨{.p}, b⟩ q σ → q ≠ .p → ρ ≤ σ := by
    intro q σ hqσ hq
    obtain ⟨-, hσ⟩ := hqσ
    rw [D.supp] at hσ
    cases q
    · exact absurd rfl hq
    · exact rate_ge D.As b D.c1 σ m hAs hm D.hc1 hσ
    · exact rate_ge D.Ah b D.c2 σ m hAh hm D.hc2 hσ
  have hsel : MESSelects D.I D.I.cost ⟨{.p}, b⟩ .h ρ := by
    refine ⟨⟨by simp, ?_⟩, ⟨hrate, fun q hq => hge .h q hq (by simp)⟩, ?_⟩
    · rw [funds]
      show D.c2 ≤ ∑ i ∈ D.Ah, b i
      have : ∑ i ∈ D.Ah, D.c2 / m ≤ ∑ i ∈ D.Ah, b i := Finset.sum_le_sum hbig
      rw [Finset.sum_const, hAh, nsmul_eq_mul] at this
      have e : (m : ℝ) * (D.c2 / m) = D.c2 := by field_simp
      linarith
    · intro q σ hq hqσ
      refine hge q σ hqσ.1 ?_
      rintro rfl
      exact hq.1 (by simp)
  refine ⟨mesNext D.I D.I.cost ⟨{.p}, b⟩ .h ρ,
    MESRun.step _ _ _ .h ρ hsel rfl (MESRun.refl _), ?_, rfl⟩
  intro x hx
  have hxs : x = .s := by
    cases x
    · simp [mesNext] at hx
    · rfl
    · simp [mesNext] at hx
  subst hxs
  unfold SupporterFunds
  rw [D.supp]
  show ∑ i ∈ D.As, (if i ∈ supporters D.I .h then b i - min (b i) (ρ * D.I.cost .h) else b i)
    < D.c1
  rw [D.supp]
  have : ∀ i ∈ D.As, (if i ∈ D.sel .h then b i - min (b i) (ρ * D.I.cost .h) else b i) =
      (if i ∈ D.Ah then b i - D.c2 / m else b i) := by
    intro i _
    show (if i ∈ D.Ah then b i - min (b i) (ρ * D.I.cost .h) else b i) = _
    split_ifs with h
    · rw [hmin i h]
    · rfl
  exact lt_of_eq_of_lt (Finset.sum_congr rfl this) hafter

end Data

/-- Threshold value from a member: `v* ≥ 1` forces `v*` to be a supporter count `m`, and when
`m ≤ |N_p|` the MES budget strictly exceeds `c(p)`. -/
theorem vstar_nat {n : ℕ} (N_p : Finset (Fin n)) (B pCost B_MES vstar : ℝ)
    (J : FixedDataMember.{u} n) (hJ : IsFixedDataMember N_p B pCost B_MES vstar J)
    (hv1 : 1 ≤ vstar) : ∃ m : ℕ, vstar = m ∧ (m ≤ N_p.card → pCost < B_MES) := by
  let _ := J.fintypeP
  let _ := J.decEqP
  obtain ⟨-, hcp, hsupp, -, hthr⟩ := hJ
  rcases hthr with ⟨-, h0⟩ | ⟨⟨q, ⟨hqP, helig⟩, hqv⟩, -⟩
  · linarith
  · refine ⟨(supporters J.I q).card, ?_, ?_⟩
    · rw [← hqv, value_card]
    · intro hle
      have hpin : J.p ∈ upperContour J.I J.I.cost {J.p} q := by
        unfold upperContour
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_singleton_self _, ?_⟩
        rw [value_card, value_card, hsupp]
        exact_mod_cast hle
      have h1 : pCost ≤ costSet J.I (upperContour J.I J.I.cost {J.p} q) := by
        rw [← hcp]
        exact Finset.single_le_sum (f := J.I.cost) (fun x _ => (J.I.cost_pos x).le) hpin
      have := J.I.cost_pos q
      linarith

section Cases

variable {n : ℕ} (N_p : Finset (Fin n)) (hNp : N_p.Nonempty) (B pCost B_MES : ℝ)
  (hB : 0 < B) (hc : 0 < pCost) (hcB : pCost ≤ B_MES) (m : ℕ) (hm1 : 1 ≤ m)
  (hmn : m + N_p.card ≤ n) (bM : Fin n → ℝ) (hbM0 : ∀ i, 0 ≤ bM i) (αv : ℝ)
  (hG : ∀ D : Data n, D.Np = N_p → D.B = B → D.c0 = pCost → D.As.card ≤ m →
    D.Ah.card = m → (if m ≤ N_p.card then pCost else 0) + D.c2 ≤ B_MES →
    ∀ Pstar, IsCostMESOutcome D.I.{u} {P3.p} bM Pstar →
      StrongEJRPlus D.I.{u} (costGeneral D.I.{u}) αv Pstar)

include hNp hB hc hcB hm1 hmn hbM0 hG in
theorem constrAB (hmk : m ≤ N_p.card → pCost < B_MES) (hsumM : ∑ i, bM i = B_MES - pCost)
    (i' : Fin n) (c1 : ℝ) (hc1 : bM i' < c1) :
    ∃ D : Data n, D.Np = N_p ∧ D.B = B ∧ D.c0 = pCost ∧ D.As = {i'} ∧ D.c1 = c1 ∧
      StrongEJRPlus D.I.{u} (costGeneral D.I.{u}) αv {P3.p} := by
  have hk := Finset.card_pos.2 hNp
  have hn : 0 < n := by omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ bM hne
  have hcard : m ≤ (Finset.univ.erase j0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨Nh, hNhsub, hNhcard⟩ := Finset.exists_subset_card_eq hcard
  have hNhne : Nh.Nonempty := Finset.card_pos.1 (by omega)
  set c2 : ℝ := if m ≤ N_p.card then B_MES - pCost else B_MES with hc2def
  have hc2 : 0 < c2 := by
    rw [hc2def]
    split_ifs with h
    · linarith [hmk h]
    · linarith
  have hc1pos : 0 < c1 := lt_of_le_of_lt (hbM0 i') hc1
  let D : Data n := ⟨B, N_p, {i'}, Nh, pCost, c1, c2, hn, hB, hNp,
    Finset.singleton_nonempty _, hNhne, hc, hc1pos, hc2⟩
  refine ⟨D, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have helig : (if m ≤ N_p.card then pCost else 0) + D.c2 ≤ B_MES := by
    show _ + c2 ≤ B_MES
    rw [hc2def]
    split_ifs <;> linarith
  refine hG D rfl rfl rfl (by simp [D]; omega) hNhcard helig _ (D.mes_triv bM ?_ ?_)
  · simpa [D] using hc1
  · show ∑ i ∈ Nh, bM i < c2
    have h1 : ∑ i ∈ Nh, bM i ≤ ∑ i ∈ Finset.univ.erase j0, bM i :=
      Finset.sum_le_sum_of_subset_of_nonneg hNhsub (fun i _ _ => hbM0 i)
    have h2 := Finset.add_sum_erase Finset.univ bM (Finset.mem_univ j0)
    rw [hc2def]
    by_cases hmk' : m ≤ N_p.card
    · rw [if_pos hmk']
      have hlt := hmk hmk'
      have hpos : 0 < bM j0 := by
        by_contra hle
        push_neg at hle
        have h3 : ∑ i, bM i ≤ (Finset.univ : Finset (Fin n)).card • bM j0 :=
          Finset.sum_le_card_nsmul _ _ _ fun x _ => hj0 x (Finset.mem_univ _)
        rw [nsmul_eq_mul] at h3
        have : (Finset.univ : Finset (Fin n)).card * bM j0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
        linarith
      linarith
    · rw [if_neg hmk']
      linarith [hbM0 j0]

include hNp hB hc hcB hm1 hmn hbM0 hG in
theorem caseA (hmk : m ≤ N_p.card → pCost < B_MES) (hsumM : ∑ i, bM i = B_MES - pCost)
    (L : ℝ) (hαv : αv * B / n = L) (i' : Fin n) (hi' : i' ∉ N_p) (hlt : bM i' < L) : False := by
  obtain ⟨D, hNpD, hBD, -, hAs, hc1, hS⟩ :=
    constrAB N_p hNp B pCost B_MES hB hc hcB m hm1 hmn bM hbM0 αv hG hmk hsumM i' L hlt
  have hne : ({i'} ∩ supporters D.I .s).Nonempty := ⟨i', by rw [D.supp]; simp [Data.sel, hAs]⟩
  obtain ⟨i, hi, hlt2⟩ := hS .s (by simp) {i'} hne
  rw [Finset.mem_singleton] at hi
  subst hi
  rw [D.sum_app, Finset.sum_insert (by simp), Finset.sum_singleton] at hlt2
  have h1 : i ∈ D.sel .s := by simp [Data.sel, hAs]
  have h2 : i ∉ D.sel .p := by simp only [Data.sel, hNpD]; exact hi'
  rw [if_pos h1, if_neg h2, add_zero] at hlt2
  have h3 := term_le_left D.I {i} .s .s
  rw [D.supp, D.cost_eq] at h3
  simp only [Data.sel, Data.cst, hAs, hc1, Finset.inter_self, Finset.card_singleton] at h3
  have hb : αv * D.I.budget / n = L := by rw [← hαv, ← hBD]; rfl
  rw [hb] at hlt2
  norm_num at h3
  linarith

include hNp hB hc hcB hm1 hmn hbM0 hG in
theorem caseB1 (hmk : m ≤ N_p.card → pCost < B_MES) (hsumM : ∑ i, bM i = B_MES - pCost)
    (L : ℝ) (hαv : αv * B / n = L) (i' : Fin n) (hi' : i' ∈ N_p) (bVi : ℝ)
    (hlt : bM i' < bVi) (hL : pCost / N_p.card + bVi = L) : False := by
  obtain ⟨D, hNpD, hBD, hc0, hAs, hc1, hS⟩ :=
    constrAB N_p hNp B pCost B_MES hB hc hcB m hm1 hmn bM hbM0 αv hG hmk hsumM i' bVi hlt
  have hbVi : 0 ≤ bVi := le_trans (hbM0 i') hlt.le
  have hne : (N_p ∩ supporters D.I .s).Nonempty := ⟨i', by rw [D.supp]; simp [Data.sel, hAs, hi']⟩
  obtain ⟨i, hi, hlt2⟩ := hS .s (by simp) N_p hne
  rw [D.sum_app, Finset.sum_insert (by simp), Finset.sum_singleton] at hlt2
  have h2 : i ∈ D.sel .p := by simp only [Data.sel, hNpD]; exact hi
  rw [if_pos h2] at hlt2
  have h3 := term_le_left D.I N_p .s .s
  rw [D.supp, D.cost_eq] at h3
  have hinter : N_p ∩ {i'} = {i'} := Finset.inter_singleton_of_mem hi'
  simp only [Data.sel, Data.cst, hAs, hc1, hinter, Finset.card_singleton] at h3
  have h4 := term_le_left D.I N_p .s .p
  rw [D.supp, D.cost_eq] at h4
  simp only [Data.sel, Data.cst, hNpD, hc0, Finset.inter_self] at h4
  have h5 : (if i ∈ D.sel .s then strongEJRTerm D.I (costGeneral D.I) N_p .s .s else 0) ≤ bVi := by
    split_ifs
    · norm_num at h3; exact h3
    · exact hbVi
  have hb : αv * D.I.budget / n = L := by rw [← hαv, ← hBD]; rfl
  rw [hb] at hlt2
  have : pCost * (1 / (N_p.card : ℝ)) = pCost / N_p.card := by ring
  linarith

include hNp hB hc hcB hm1 hmn hbM0 hG in
theorem caseB2 (hkm : N_p.card < m) (bV : Fin n → ℝ) (hsum : ∑ i, bM i = ∑ i, bV i)
    (L : ℝ) (hαv : αv * B / n = L) (i' : Fin n) (hi' : i' ∈ N_p) (hlt : bM i' < bV i')
    (hLpos : pCost / m < L) (hVout : ∀ o ∉ N_p, bV o = L) (hAout : ∀ o ∉ N_p, bV o ≤ bM o)
    (hVin : ∀ i ∈ N_p, bM i < bV i → bV i = L - pCost / m) : False := by
  classical
  have hk := Finset.card_pos.2 hNp
  have hn : 0 < n := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set S := N_p.filter (fun i => bM i < bV i) with hSdef
  have hi'S : i' ∈ S := Finset.mem_filter.2 ⟨hi', hlt⟩
  have hSsub : S ⊆ N_p := Finset.filter_subset _ _
  have hSpos : 1 ≤ S.card := Finset.card_pos.2 ⟨i', hi'S⟩
  have hSk : S.card ≤ N_p.card := Finset.card_le_card hSsub
  have hOutcard : N_pᶜ.card = n - N_p.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hOutne : N_pᶜ.Nonempty := Finset.card_pos.1 (by omega)
  set e : Fin n → ℝ := fun i => bM i - bV i with hedef
  obtain ⟨o, ho, hoMax⟩ := Finset.exists_max_image N_pᶜ e hOutne
  have hcardO : m - S.card ≤ (N_pᶜ.erase o).card := by
    rw [Finset.card_erase_of_mem ho, hOutcard]; omega
  obtain ⟨O, hOsub, hOcard⟩ := Finset.exists_subset_card_eq hcardO
  have hOout : O ⊆ N_pᶜ := hOsub.trans (Finset.erase_subset _ _)
  obtain ⟨Nh, hONh, hNhOut, hNhcard⟩ :=
    Finset.exists_subsuperset_card_eq hOout (by omega : O.card ≤ m) (by rw [hOutcard]; omega)
  have hNhne : Nh.Nonempty := Finset.card_pos.1 (by omega)
  have hNhNp : ∀ i ∈ Nh, i ∉ N_p := fun i hi => Finset.mem_compl.1 (hNhOut hi)
  have hdisj : Disjoint S O := by
    rw [Finset.disjoint_left]
    intro i hiS hiO
    exact Finset.mem_compl.1 (hOout hiO) (hSsub hiS)
  set As := S ∪ O with hAsdef
  have hAscard : As.card = m := by
    rw [Finset.card_union_of_disjoint hdisj, hOcard]; omega
  have hSO : (S.card : ℝ) + O.card = m := by
    rw [hOcard]; push_cast [show S.card ≤ m by omega]; ring
  set c1 : ℝ := m * L - pCost with hc1def
  have hc1 : 0 < c1 := by
    rw [hc1def]
    have : pCost < m * L := by rwa [div_lt_iff₀ hm', mul_comm] at hLpos
    linarith
  let D : Data n := ⟨B, N_p, As, Nh, pCost, c1, pCost, hn, hB, hNp,
    ⟨i', Finset.mem_union_left _ hi'S⟩, hNhne, hc, hc1, hc⟩
  -- the key budget inequality
  have hkey : ∑ i ∈ S, bM i + ∑ i ∈ O, bM i < ∑ i ∈ S, bV i + ∑ i ∈ O, bV i := by
    have htot : ∑ i ∈ N_p, e i + ∑ i ∈ N_pᶜ, e i = 0 := by
      rw [Finset.sum_add_sum_compl]
      simp only [hedef, Finset.sum_sub_distrib, hsum, sub_self]
    have hSN : ∑ i ∈ S, e i ≤ ∑ i ∈ N_p, e i := by
      rw [← Finset.sum_filter_add_sum_filter_not N_p (fun i => bM i < bV i)]
      have : 0 ≤ ∑ i ∈ N_p.filter (fun i => ¬ bM i < bV i), e i :=
        Finset.sum_nonneg fun i hi => by
          have := (Finset.mem_filter.1 hi).2
          simp only [hedef]; push_neg at this; linarith
      linarith
    have hSneg : ∑ i ∈ S, e i < 0 := by
      have : 0 < ∑ i ∈ S, (bV i - bM i) :=
        Finset.sum_pos (fun i hi => by have := (Finset.mem_filter.1 hi).2; linarith) ⟨i', hi'S⟩
      have h2 : ∑ i ∈ S, e i = -∑ i ∈ S, (bV i - bM i) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; simp [hedef]
      linarith
    have heO : ∀ i ∈ N_pᶜ, 0 ≤ e i := fun i hi => by
      simp only [hedef]; linarith [hAout i (Finset.mem_compl.1 hi)]
    have hOe : ∑ i ∈ O, e i ≤ ∑ i ∈ N_pᶜ.erase o, e i :=
      Finset.sum_le_sum_of_subset_of_nonneg hOsub
        (fun i hi _ => heO i (Finset.mem_of_mem_erase hi))
    have hOuteq := Finset.add_sum_erase N_pᶜ e ho
    have hfin : ∑ i ∈ S, e i + ∑ i ∈ O, e i < 0 := by
      by_cases heo : 0 < e o
      · linarith
      · push_neg at heo
        have : ∑ i ∈ O, e i ≤ 0 :=
          Finset.sum_nonpos fun i hi => le_trans (hoMax i (hOout hi)) heo
        linarith
    have : ∑ i ∈ S, e i + ∑ i ∈ O, e i =
        (∑ i ∈ S, bM i + ∑ i ∈ O, bM i) - (∑ i ∈ S, bV i + ∑ i ∈ O, bV i) := by
      simp only [hedef, Finset.sum_sub_distrib]; ring
    linarith
  have hSV : ∑ i ∈ S, bV i = S.card * (L - pCost / m) := by
    rw [Finset.sum_congr rfl (fun i hi => hVin i (hSsub hi) (Finset.mem_filter.1 hi).2),
      Finset.sum_const, nsmul_eq_mul]
  have hOV : ∑ i ∈ O, bV i = O.card * L := by
    rw [Finset.sum_congr rfl (fun i hi => hVout i (Finset.mem_compl.1 (hOout hi))),
      Finset.sum_const, nsmul_eq_mul]
  have hout : IsCostMESOutcome D.I.{u} {P3.p} bM (insert .h {.p}) := by
    refine D.mes_step bM m (by omega) hNhcard hAscard ?_ ?_
    · intro i hi
      show pCost / m ≤ bM i
      have := hVout i (hNhNp i hi)
      have := hAout i (hNhNp i hi)
      linarith
    · show ∑ i ∈ As, (if i ∈ Nh then bM i - pCost / m else bM i) < c1
      rw [Finset.sum_union hdisj]
      have hS' : ∑ i ∈ S, (if i ∈ Nh then bM i - pCost / m else bM i) = ∑ i ∈ S, bM i :=
        Finset.sum_congr rfl fun i hi => if_neg fun h => hNhNp i h (hSsub hi)
      have hO' : ∑ i ∈ O, (if i ∈ Nh then bM i - pCost / m else bM i) =
          ∑ i ∈ O, bM i - O.card * (pCost / m) := by
        rw [Finset.sum_congr rfl fun i hi => if_pos (hONh hi), Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
      rw [hS', hO', hc1def]
      have : (S.card : ℝ) * (L - pCost / m) + O.card * L - O.card * (pCost / m) =
          m * L - pCost := by
        have e1 : (S.card : ℝ) * (L - pCost / m) + O.card * L - O.card * (pCost / m) =
            ((S.card : ℝ) + O.card) * L - ((S.card : ℝ) + O.card) * pCost / m := by ring
        rw [e1, hSO]; field_simp
      linarith
  have helig : (if m ≤ N_p.card then pCost else 0) + D.c2 ≤ B_MES := by
    rw [if_neg (by omega)]
    show 0 + pCost ≤ B_MES
    linarith
  have hS := hG D rfl rfl rfl hAscard.le hNhcard helig _ hout
  have hAsAs : As ∩ supporters D.I .s = As := by rw [D.supp]; exact Finset.inter_self _
  have hne : (As ∩ supporters D.I .s).Nonempty := by
    rw [hAsAs]; exact ⟨i', Finset.mem_union_left _ hi'S⟩
  obtain ⟨i, hi, hlt2⟩ := hS .s (by simp) As hne
  rw [D.sum_app, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton] at hlt2
  have hb : αv * D.I.budget / n = L := hαv
  rw [hb] at hlt2
  have t1 := term_le_left D.I As .s .s
  rw [hAsAs, D.cost_eq] at t1
  simp only [Data.cst, hAscard] at t1
  have t2 := term_le_right D.I As .s .h
  rw [hAsAs, D.cost_eq, hAscard] at t2
  have t3 := term_le_right D.I As .s .p
  rw [hAsAs, D.cost_eq, hAscard] at t3
  have hpm : 0 ≤ pCost * (1 / (m : ℝ)) := by positivity
  have hs1 : (if i ∈ D.sel .s then strongEJRTerm D.I (costGeneral D.I) As .s .s else 0) =
      strongEJRTerm D.I (costGeneral D.I) As .s .s := if_pos hi
  rw [hs1] at hlt2
  have hrest : (if i ∈ D.sel .h then strongEJRTerm D.I (costGeneral D.I) As .s .h else 0) +
      (if i ∈ D.sel .p then strongEJRTerm D.I (costGeneral D.I) As .s .p else 0) ≤
      pCost * (1 / (m : ℝ)) := by
    show (if i ∈ Nh then _ else 0) + (if i ∈ N_p then _ else 0) ≤ _
    by_cases hp : i ∈ N_p
    · rw [if_neg (fun h => hNhNp i h hp), if_pos hp, zero_add]
      simpa [Data.cst] using t3
    · rw [if_neg hp, add_zero]
      split_ifs
      · simpa [Data.cst] using t2
      · exact hpm
  have : c1 * (1 / (m : ℝ)) + pCost * (1 / (m : ℝ)) = L := by
    rw [hc1def]; field_simp; ring
  have t1' : strongEJRTerm D.I (costGeneral D.I) As .s .s ≤ c1 * (1 / (m : ℝ)) := t1
  linarith

end Cases

end MSProp10Fix


end MixedPB

open MixedPB

/-- Proposition 10, PDFs 33–35, under the fixed-data/constant-profile reading, with the
extra hypothesis `1 ≤ v*` (the statement fails at `v* = 0`).  Every project carrier in the
class is allowed, every MES tie-breaking is quantified, and the conclusion is equality with
the Value-Based voter-budget profile. -/
theorem solution
    (n : ℕ) (hn : 0 < n) (N_p : Finset (Fin n)) (hNp : N_p.Nonempty)
    (B pCost B_MES vstar : ℝ)
    (hB : 0 < B) (hc : 0 < pCost) (hmes : pCost ≤ B_MES)
    (hv0 : 0 ≤ vstar) (hv : vstar ≤ n - N_p.card) (hv1 : 1 ≤ vstar)
    (C : Set (FixedDataMember n))
    (hclass : ∀ J, J ∈ C ↔ IsFixedDataMember N_p B pCost B_MES vstar J)
    (hCne : C.Nonempty)
    (bV bM πM : Fin n → ℝ) (αv : ℝ)
    (hV : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      IsPreallocationProfile J.I {J.p} ((B_MES - pCost) / B)
        (fixedValuePayment N_p pCost vstar) bV ∧
      IsMinimumVoterBudgetShare J.I (fixedValuePayment N_p pCost vstar) bV αv)
    (hmethod : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      IsPreallocationProfile J.I {J.p} ((B_MES - pCost) / B) πM bM)
    (hguarantee : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      ∀ Pstar, IsCostMESOutcome J.I {J.p} bM Pstar →
        StrongEJRPlus J.I (costGeneral J.I) αv Pstar) :
    bM = bV := by
  classical
  obtain ⟨J0, hJ0⟩ := hCne
  have hmem0 := (hclass J0).1 hJ0
  obtain ⟨m, hvm, hmk⟩ := MSProp10Fix.vstar_nat N_p B pCost B_MES vstar J0 hmem0 hv1
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := hvm ▸ hv1
    exact_mod_cast this
  have hkn : N_p.card ≤ n := by simpa using Finset.card_le_univ N_p
  have hmn : m + N_p.card ≤ n := by
    have h1 : (m : ℝ) ≤ n - N_p.card := hvm ▸ hv
    have : ((m + N_p.card : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  letI := J0.fintypeP
  letI := J0.decEqP
  have hV0 := hV J0 hJ0
  have hM0 := hmethod J0 hJ0
  obtain ⟨hBJ, -, -, -, -⟩ := hmem0
  obtain ⟨⟨-, -, ⟨hbV0, hsumV⟩, L, hLmin, hLmax⟩, L', hL'min, hαv⟩ := hV0
  obtain ⟨-, -, ⟨hbM0, hsumM⟩, -⟩ := hM0
  have hwf := MSProp10Fix.wf_eq J0.I _ _ bV L ⟨hbV0, hsumV⟩ hLmin hLmax
  have hsumV' : ∑ i, bV i = B_MES - pCost := by
    rw [hsumV, hBJ]; field_simp
  have hsumM' : ∑ i, bM i = B_MES - pCost := by
    rw [hsumM, hBJ]; field_simp
  have hLL : L = L' := MSProp10Fix.minEnd_unique hLmin hL'min
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hαvL : αv * B / n = L := by
    rw [hαv, hBJ, ← hLL]; field_simp
  have hπ : ∀ i, fixedValuePayment N_p pCost vstar i =
      if i ∈ N_p then pCost / max (N_p.card : ℝ) m else 0 := by
    intro i; rw [fixedValuePayment, hvm]
  have hG : ∀ D : MSProp10Fix.Data n, D.Np = N_p → D.B = B → D.c0 = pCost →
      D.As.card ≤ m → D.Ah.card = m → (if m ≤ N_p.card then pCost else 0) + D.c2 ≤ B_MES →
      ∀ Pstar, IsCostMESOutcome D.I {MSProp10Fix.P3.p} bM Pstar →
        StrongEJRPlus D.I (costGeneral D.I) αv Pstar := by
    intro D h1 h2 h3 h4 h5 h6
    have hmem : IsFixedDataMember N_p B pCost B_MES vstar D.J := by
      rw [hvm, ← h1, ← h2, ← h3]
      exact D.member B_MES m h4 h5 (by rw [h1, h3]; exact h6)
    exact hguarantee D.J ((hclass D.J).2 hmem)
  have hA : ∀ i ∉ N_p, bV i ≤ bM i := by
    intro i hi
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < bV i := lt_of_le_of_lt (hbM0 i) hlt
    have h := hwf i hpos
    rw [hπ, if_neg hi, zero_add] at h
    exact MSProp10Fix.caseA N_p hNp B pCost B_MES hB hc hmes m hm1 hmn bM hbM0 αv hG hmk
      hsumM' L hαvL i hi (h ▸ hlt)
  have hBc : ∀ i ∈ N_p, bV i ≤ bM i := by
    intro i hi
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < bV i := lt_of_le_of_lt (hbM0 i) hlt
    have h := hwf i hpos
    rw [hπ, if_pos hi] at h
    by_cases hmk' : m ≤ N_p.card
    · have : max (N_p.card : ℝ) m = N_p.card := max_eq_left (by exact_mod_cast hmk')
      rw [this] at h
      exact MSProp10Fix.caseB1 N_p hNp B pCost B_MES hB hc hmes m hm1 hmn bM hbM0 αv hG hmk
        hsumM' L hαvL i hi (bV i) hlt h
    · push_neg at hmk'
      have hmax : max (N_p.card : ℝ) m = m := max_eq_right (by exact_mod_cast hmk'.le)
      rw [hmax] at h
      have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hLpos : pCost / m < L := by linarith
      have hLp : 0 < L := lt_trans (by positivity) hLpos
      refine MSProp10Fix.caseB2 N_p hNp B pCost B_MES hB hc hmes m hm1 hmn bM hbM0 αv hG hmk'
        bV (by rw [hsumM', hsumV']) L hαvL i hi hlt hLpos ?_ hA ?_
      · intro o ho
        have h1 := hLmin.1 o
        rw [hπ, if_neg ho, zero_add] at h1
        have h2 := hwf o (by linarith)
        rwa [hπ, if_neg ho, zero_add] at h2
      · intro j hj hjlt
        have h2 := hwf j (lt_of_le_of_lt (hbM0 j) hjlt)
        rw [hπ, if_pos hj, hmax] at h2
        linarith
  funext i
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), bV j ≤ bM j := by
    intro j _
    by_cases hj : j ∈ N_p
    · exact hBc j hj
    · exact hA j hj
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 (hsumV'.trans hsumM'.symm) i
    (Finset.mem_univ i)).symm
