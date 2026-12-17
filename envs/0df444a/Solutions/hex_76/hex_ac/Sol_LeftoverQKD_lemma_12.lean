-- Prove2me | solution 1 for LeftoverQKD.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:41:55.936987+00:00
-- url     : https://prove2.me/submissions/b68d4a4d-22fe-4653-81d6-e7612ca7a075

import Mathlib
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling

open scoped ENNReal

set_option autoImplicit false

open LeftoverQKD

namespace L12

variable {k n : ℕ}

/-- The error positions of a pattern. -/
def errSet (z : Fin (k + n) → Bool) : Finset (Fin (k + n)) :=
  Finset.univ.filter fun i => z i = true

lemma errCount_eq (z : Fin (k + n) → Bool) (T : Finset (Fin (k + n))) :
    errCount z T = (T ∩ errSet z).card := by
  unfold errCount errSet
  congr 1
  ext i
  simp

lemma errCount_add_compl (z : Fin (k + n) → Bool) (T : Finset (Fin (k + n))) :
    errCount z T + errCount z Tᶜ = (errSet z).card := by
  rw [errCount_eq, errCount_eq, ← Finset.card_union_eq_card_add_card.mpr]
  · congr 1
    ext i
    by_cases h : i ∈ T <;> simp [h]
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1

/-- The failure event in terms of the error counts: `X ≤ a` and `b + X ≤ w`. -/
lemma fail_iff (hk : 1 ≤ k) (hn : 1 ≤ n) (Qtol ν : ℝ) (hQ : 0 < Qtol) (hQν : 0 < Qtol + ν)
    (z : Fin (k + n) → Bool) (T : Finset (Fin (k + n))) :
    failEvent k n Qtol ν z T ↔
      errCount z T ≤ (Int.ceil ((k : ℝ) * Qtol) - 1).toNat ∧
      (Int.ceil ((n : ℝ) * (Qtol + ν))).toNat + errCount z T ≤ (errSet z).card := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := errCount_add_compl z T
  have ha0 : 0 ≤ Int.ceil ((k : ℝ) * Qtol) - 1 := by
    have : 0 < Int.ceil ((k : ℝ) * Qtol) := Int.ceil_pos.mpr (by positivity)
    omega
  have hb0 : 0 ≤ Int.ceil ((n : ℝ) * (Qtol + ν)) := (Int.ceil_pos.mpr (by positivity)).le
  have e1 := Int.toNat_of_nonneg ha0
  have e2 := Int.toNat_of_nonneg hb0
  unfold failEvent
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ hkpos] at h1
    rw [le_div_iff₀ hnpos] at h2
    have h1' : ((errCount z T : ℤ)) < Int.ceil ((k : ℝ) * Qtol) :=
      Int.lt_ceil.mpr (by push_cast; linarith)
    have h2' : Int.ceil ((n : ℝ) * (Qtol + ν)) ≤ (errCount z Tᶜ : ℤ) :=
      Int.ceil_le.mpr (by push_cast; linarith)
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_lt_iff₀ hkpos]
      have h3 : ((errCount z T : ℤ)) < Int.ceil ((k : ℝ) * Qtol) := by omega
      have h4 := Int.lt_ceil.mp h3
      push_cast at h4
      linarith
    · rw [le_div_iff₀ hnpos]
      have h3 : Int.ceil ((n : ℝ) * (Qtol + ν)) ≤ (errCount z Tᶜ : ℤ) := by omega
      have h4 := Int.ceil_le.mp h3
      push_cast at h4
      linarith


/-- The law of `|Π ∩ E|` depends only on `|E|`. -/
lemma prob_symm (E E' : Finset (Fin (k + n))) (hcard : E.card = E'.card) (P : ℕ → Prop) :
    (uniformSubset k n).toOuterMeasure {T | P (T.1 ∩ E).card} =
      (uniformSubset k n).toOuterMeasure {T | P (T.1 ∩ E').card} := by
  classical
  have hc1 : Fintype.card {x // x ∈ E'} = Fintype.card {x // x ∈ E} := by
    simp [hcard]
  have hc2 : Fintype.card {x // x ∉ E'} = Fintype.card {x // x ∉ E} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc1]
  set σ : Equiv.Perm (Fin (k + n)) :=
    Equiv.subtypeCongr (Fintype.equivOfCardEq hc1) (Fintype.equivOfCardEq hc2) with hσdef
  have hσ : ∀ x, σ x ∈ E ↔ x ∈ E' := by
    intro x
    by_cases h : x ∈ E'
    · simp only [hσdef, Equiv.subtypeCongr, Equiv.trans_apply]
      simp only [h, iff_true]
      simp [h]
      first | done | exact ((Fintype.equivOfCardEq hc1) ⟨x, h⟩).2
    · simp only [hσdef, Equiv.subtypeCongr, Equiv.trans_apply]
      simp only [h, iff_false]
      simp [h]
      first | done | exact ((Fintype.equivOfCardEq hc2) ⟨x, h⟩).2
  -- the induced bijection of `k`-subsets
  let Φ : KSub k n ≃ KSub k n :=
    { toFun := fun T => ⟨T.1.map σ.toEmbedding, by simp [T.2]⟩
      invFun := fun T => ⟨T.1.map σ.symm.toEmbedding, by simp [T.2]⟩
      left_inv := fun T => by
        apply Subtype.ext
        simp [Finset.map_map]
      right_inv := fun T => by
        apply Subtype.ext
        simp [Finset.map_map] }
  have hΦ : ∀ T : KSub k n, ((Φ T).1 ∩ E).card = (T.1 ∩ E').card := by
    intro T
    have : (Φ T).1 ∩ E = (T.1 ∩ E').map σ.toEmbedding := by
      ext y
      simp only [Φ, Equiv.coe_fn_mk, Finset.mem_inter, Finset.mem_map_equiv]
      have := hσ (σ.symm y)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
    rw [this, Finset.card_map]
  simp only [uniformSubset, PMF.toOuterMeasure_uniformOfFintype_apply]
  congr 2
  exact Fintype.card_congr (Φ.symm.subtypeEquiv (fun T => by
    show P (T.1 ∩ E).card ↔ P ((Φ.symm T).1 ∩ E').card
    rw [← hΦ (Φ.symm T), Equiv.apply_symm_apply]))


lemma card_lt_filter (m s : ℕ) (hs : s ≤ m) :
    (Finset.univ.filter fun i : Fin m => i.val < s).card = s := by
  have : (Finset.univ.filter fun i : Fin m => i.val < s).map Fin.valEmbedding = Finset.range s := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

end L12

/-- **Lemma 12** (Exact test and sampling tails; arXiv:2609.38306v1, p. 24). Let `m = k + n` with
`k, n ≥ 1`, let `0 < Q_tol < Q_tol + ν < 1/2`, and put `a = ⌈k Q_tol⌉ − 1`, `b = ⌈n(Q_tol + ν)⌉`
(C1). For a uniform `k`-subset `Π` independent of a binary error pattern `z`:

(i) `ε_pe(ν) = Pr[Hyper(m, a + b, k) ≤ a]` (C2);

(ii) the maximum in (15) is attained by every pattern with exactly `a + b` errors. -/
theorem solution (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (Qtol ν : ℝ) (hQ : 0 < Qtol)
    (hν : Qtol < Qtol + ν) (hhalf : Qtol + ν < 1 / 2) :
    epsPe k n Qtol ν =
        hyperCDF k n ((Int.ceil ((k : ℝ) * Qtol) - 1).toNat +
          (Int.ceil ((n : ℝ) * (Qtol + ν))).toNat) (Int.ceil ((k : ℝ) * Qtol) - 1).toNat ∧
    ∀ z : Fin (k + n) → Bool,
      (Finset.univ.filter fun i => z i = true).card =
          (Int.ceil ((k : ℝ) * Qtol) - 1).toNat + (Int.ceil ((n : ℝ) * (Qtol + ν))).toNat →
        failProb k n Qtol ν z = epsPe k n Qtol ν := by
  classical
  set a := (Int.ceil ((k : ℝ) * Qtol) - 1).toNat with ha
  set b := (Int.ceil ((n : ℝ) * (Qtol + ν))).toNat with hb
  have hQν : 0 < Qtol + ν := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- `a < k` and `b ≤ n`
  have hak : a < k := by
    have h0 : 0 ≤ Int.ceil ((k : ℝ) * Qtol) - 1 := by
      have : 0 < Int.ceil ((k : ℝ) * Qtol) := Int.ceil_pos.mpr (by positivity)
      omega
    have h1 := Int.toNat_of_nonneg h0
    have h2 := Int.ceil_lt_add_one ((k : ℝ) * Qtol)
    have h3 : ((Int.ceil ((k : ℝ) * Qtol) - 1 : ℤ) : ℝ) < k := by
      push_cast
      nlinarith
    have h4 : (Int.ceil ((k : ℝ) * Qtol) - 1 : ℤ) < k := by exact_mod_cast h3
    omega
  have hbn : b ≤ n := by
    have h0 : Int.ceil ((n : ℝ) * (Qtol + ν)) ≤ (n : ℤ) := by
      apply Int.ceil_le.mpr
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h1 := Int.toNat_of_nonneg (Int.ceil_pos.mpr (by positivity : (0 : ℝ) < n * (Qtol + ν))).le
    omega
  have habm : a + b ≤ k + n := by omega
  -- the canonical marked set
  set E₀ : Finset (Fin (k + n)) := Finset.univ.filter fun i => i.val < a + b with hE₀
  have hE₀card : E₀.card = a + b := L12.card_lt_filter (k + n) (a + b) habm
  have hhyp : hyperCDF k n (a + b) a =
      (uniformSubset k n).toOuterMeasure {T | (T.1 ∩ E₀).card ≤ a} := by
    unfold hyperCDF
    congr 2
    ext T
    have : T.1.filter (fun i : Fin (k + n) => i.val < a + b) = T.1 ∩ E₀ := by
      ext i; simp [hE₀]
    rw [this]
  -- failure probability in terms of the error set
  have hfail : ∀ z : Fin (k + n) → Bool, failProb k n Qtol ν z =
      (uniformSubset k n).toOuterMeasure
        {T | (T.1 ∩ L12.errSet z).card ≤ a ∧ b + (T.1 ∩ L12.errSet z).card ≤ (L12.errSet z).card} := by
    intro z
    unfold failProb
    congr 2
    ext T
    rw [L12.fail_iff hk hn Qtol ν hQ hQν z T.1, L12.errCount_eq]
  -- every pattern fails at most as often as one with `a + b` errors
  have hle : ∀ z, failProb k n Qtol ν z ≤ hyperCDF k n (a + b) a := by
    intro z
    rw [hfail, hhyp]
    set E := L12.errSet z with hE
    rcases le_or_gt (a + b) E.card with hw | hw
    · obtain ⟨E', hE'E, hE'card⟩ := Finset.exists_subset_card_eq hw
      rw [← L12.prob_symm E' E₀ (by rw [hE'card, hE₀card]) (fun j => j ≤ a)]
      apply MeasureTheory.measure_mono
      intro T hT
      simp only [Set.mem_setOf_eq] at hT ⊢
      exact (Finset.card_le_card (Finset.inter_subset_inter_left hE'E)).trans hT.1
    · obtain ⟨E', hEE', hE'card⟩ := Finset.exists_superset_card_eq hw.le
        (by simpa using habm)
      rw [← L12.prob_symm E' E₀ (by rw [hE'card, hE₀card]) (fun j => j ≤ a)]
      apply MeasureTheory.measure_mono
      intro T hT
      simp only [Set.mem_setOf_eq] at hT ⊢
      have h1 : T.1 ∩ E' ⊆ (T.1 ∩ E) ∪ (E' \ E) := by
        intro i hi
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢
        by_cases h : i ∈ E
        · exact Or.inl ⟨hi.1, h⟩
        · exact Or.inr ⟨hi.2, h⟩
      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rw [Finset.card_sdiff_of_subset hEE', hE'card] at h2
      omega
  -- the canonical pattern attains it
  set z₀ : Fin (k + n) → Bool := fun i => decide (i.val < a + b) with hz₀
  have hz₀E : L12.errSet z₀ = E₀ := by
    ext i; simp [L12.errSet, hz₀, hE₀]
  have hz₀ : failProb k n Qtol ν z₀ = hyperCDF k n (a + b) a := by
    rw [hfail, hhyp, hz₀E, hE₀card]
    congr 2
    ext T
    show _ ∧ _ ↔ _
    omega
  have hmain : epsPe k n Qtol ν = hyperCDF k n (a + b) a :=
    le_antisymm (iSup_le hle) (le_iSup_of_le z₀ hz₀.ge)
  refine ⟨hmain, fun z hz => ?_⟩
  rw [hmain, hfail]
  have hzE : (L12.errSet z).card = a + b := hz
  rw [hzE, hhyp, ← L12.prob_symm (L12.errSet z) E₀ (by rw [hzE, hE₀card]) (fun j => j ≤ a)]
  congr 2
  ext T
  show _ ∧ _ ↔ _
  omega
