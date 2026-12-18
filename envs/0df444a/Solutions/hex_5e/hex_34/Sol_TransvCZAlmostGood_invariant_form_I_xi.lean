-- Prove2me | solution 1 for TransvCZAlmostGood.invariant_form_I_xi
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:12:01.1825+00:00
-- url     : https://prove2.me/submissions/a51471e7-f5d8-4bad-bd05-0fe1d9ecd67e

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision
import Definitions.hex_1f.hex_b6.Def_TransvCZAlmostGood_Sparse
import Theorems.hex_2f.hex_9f.Thm_TransvCZAlmostGood_leibniz_cell_complex

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open TransvCZAlmostGood
open Classical

namespace IFT

/-- `B(w, d) = Σ_{i ≤ d} w^i` -/
def Bd (w d : ℕ) : ℕ := ∑ i ∈ Finset.range (d + 1), w ^ i

lemma Bd_succ (w d : ℕ) : Bd w (d + 1) = 1 + w * Bd w d := by
  unfold Bd
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma Bd_mono (w : ℕ) {d e : ℕ} (h : d ≤ e) : Bd w d ≤ Bd w e := by
  unfold Bd
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro _ _ _; exact Nat.zero_le _

lemma one_le_Bd (w d : ℕ) : 1 ≤ Bd w d := by
  unfold Bd
  rw [Finset.sum_range_succ']
  simp

variable {Y : Type} [PartialOrder Y] [Fintype Y] [CellPoset Y]

lemma joined_iff (σ τ : Y) : TransvCZAlmostGood.Joined σ τ ↔ σ < τ ∧ dim τ = dim σ + 1 := Iff.rfl

variable (hY : IsRegularCellPoset Y)
include hY

lemma dim_le_of_le {σ τ : Y} (h : σ ≤ τ) : dim σ ≤ dim τ := hY.dim_strictMono.monotone h

lemma eq_of_le_dim {σ τ : Y} (h : σ ≤ τ) (hd : dim σ = dim τ) : σ = τ := by
  rcases h.lt_or_eq with h | h
  · have := hY.dim_strictMono h; omega
  · exact h

lemma exists_facet_between {σ c : Y} (h : σ < c) : ∃ τ, TransvCZAlmostGood.Joined τ c ∧ σ ≤ τ := by
  have hne : (Finset.univ.filter (fun τ => σ ≤ τ ∧ τ < c)).Nonempty := ⟨σ, by simp [h]⟩
  obtain ⟨τ, hτmem, hmax⟩ := (Finset.univ.filter (fun τ => σ ≤ τ ∧ τ < c)).exists_maximal hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτmem
  have hcov : τ ⋖ c := by
    refine ⟨hτmem.2, fun u hτu huc => ?_⟩
    have humem : u ∈ Finset.univ.filter (fun τ => σ ≤ τ ∧ τ < c) := by
      simp [le_trans hτmem.1 hτu.le, huc]
    exact absurd (hmax humem hτu.le) (not_le_of_gt hτu)
  exact ⟨τ, ⟨hτmem.2, hY.dim_covBy τ c hcov⟩, hτmem.1⟩

lemma exists_cofacet_between {a c : Y} (h : a < c) : ∃ τ, TransvCZAlmostGood.Joined a τ ∧ τ ≤ c := by
  have hne : (Finset.univ.filter (fun τ => a < τ ∧ τ ≤ c)).Nonempty := ⟨c, by simp [h]⟩
  obtain ⟨τ, hτmem, hmin⟩ := (Finset.univ.filter (fun τ => a < τ ∧ τ ≤ c)).exists_minimal hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτmem
  have hcov : a ⋖ τ := by
    refine ⟨hτmem.1, fun u hau huτ => ?_⟩
    have humem : u ∈ Finset.univ.filter (fun τ => a < τ ∧ τ ≤ c) := by
      simp [hau, le_trans huτ.le hτmem.2]
    exact absurd (hmin humem huτ.le) (not_le_of_gt huτ)
  exact ⟨τ, ⟨hτmem.1, hY.dim_covBy a τ hcov⟩, hτmem.2⟩

lemma card_below (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ σ)).card ≤ w) :
    ∀ c : Y, (Finset.univ.filter (· ≤ c)).card ≤ Bd w (dim c) := by
  intro c
  induction hd : dim c using Nat.strong_induction_on generalizing c with
  | _ d ih =>
  have hsub : Finset.univ.filter (· ≤ c) ⊆
      {c} ∪ (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c)).biUnion
        (fun τ => Finset.univ.filter (· ≤ τ)) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ.lt_or_eq with h | h
    · obtain ⟨τ, hτ, hστ⟩ := exists_facet_between hY h
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨τ, by simpa using hτ, by simpa using hστ⟩
    · subst h; simp
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  rw [Finset.card_singleton]
  refine le_trans (Nat.add_le_add_left Finset.card_biUnion_le 1) ?_
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hempty : Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c) = ∅ := by
      apply Finset.filter_false_of_mem
      intro τ _ hτ
      have := hτ.2; omega
    rw [hempty, Finset.sum_empty, hd0]
    unfold Bd; simp
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Bd_succ]
    apply Nat.add_le_add_left
    calc ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c),
          (Finset.univ.filter (· ≤ τ)).card
        ≤ ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c), Bd w d' := by
          apply Finset.sum_le_sum
          intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          have hdτ : dim τ = d' := by have := hτ.2; omega
          exact ih d' (by omega) τ hdτ
      _ = (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c)).card * Bd w d' := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w * Bd w d' := Nat.mul_le_mul_right _ (hw c)

lemma card_above_eq (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w) :
    ∀ (j : ℕ) (a : Y), (Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + j)).card ≤ w ^ j := by
  intro j
  induction j with
  | zero =>
    intro a
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx hy
    exact (eq_of_le_dim hY hx.1 hx.2.symm).symm.trans (eq_of_le_dim hY hy.1 hy.2.symm)
  | succ j ih =>
    intro a
    have hsub : Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + (j + 1)) ⊆
        (Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j)).biUnion
          (fun τ => Finset.univ.filter (fun c => TransvCZAlmostGood.Joined τ c)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hlt : a < c := lt_of_le_of_ne hc.1 (fun h => by rw [h] at hc; omega)
      obtain ⟨τ, hτ, haτ⟩ := exists_facet_between hY hlt
      apply Finset.mem_biUnion.mpr
      refine ⟨τ, ?_, by simpa using hτ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨haτ, by have := hτ.2; omega⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    calc ∑ τ ∈ Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j),
          (Finset.univ.filter (fun c => TransvCZAlmostGood.Joined τ c)).card
        ≤ ∑ τ ∈ Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j), w :=
          Finset.sum_le_sum fun τ _ => hw τ
      _ = (Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j)).card * w := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w ^ j * w := Nat.mul_le_mul_right _ (ih a)
      _ = w ^ (j + 1) := by rw [pow_succ]


lemma card_above_N (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w)
    (a : Y) (N : ℕ) : (Finset.univ.filter (fun c => a ≤ c ∧ dim c = N)).card ≤ (w + 1) ^ N := by
  by_cases h : dim a ≤ N
  · obtain ⟨j, hj⟩ : ∃ j, N = dim a + j := ⟨N - dim a, by omega⟩
    have := card_above_eq hY w hw j a
    rw [hj]
    calc (Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + j)).card ≤ w ^ j := this
      _ ≤ (w + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ w) j
      _ ≤ (w + 1) ^ (dim a + j) := Nat.pow_le_pow_right (Nat.succ_pos w) (by omega)
  · have : Finset.univ.filter (fun c => a ≤ c ∧ dim c = N) = ∅ := by
      apply Finset.filter_false_of_mem
      intro c _ hc
      have := dim_le_of_le hY hc.1
      omega
    rw [this, Finset.card_empty]; exact Nat.zero_le _

lemma card_above_bdd (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w)
    (D : ℕ) (hD : ∀ σ : Y, dim σ ≤ D) (a : Y) :
    (Finset.univ.filter (fun c => a ≤ c)).card ≤ Bd w D := by
  have hsub : Finset.univ.filter (fun c => a ≤ c) ⊆
      (Finset.range (D + 1)).biUnion (fun j => Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + j)) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have h1 := dim_le_of_le hY hc
    have h2 := hD c
    apply Finset.mem_biUnion.mpr
    refine ⟨dim c - dim a, by simp only [Finset.mem_range]; omega, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc, by omega⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  unfold Bd
  exact Finset.sum_le_sum fun j _ => card_above_eq hY w hw j a

omit hY in
lemma card_carrier_eq (c : Y) :
    (Finset.univ.filter (fun ρ : SD Y => carrier ρ = c)).card ≤ 2 ^ (Finset.univ.filter (· ≤ c)).card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun ρ : SD Y => ρ.1)
  · intro ρ hρ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hρ
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hρ]; exact le_carrier ρ hx
  · intro ρ1 _ ρ2 _ h
    exact Subtype.ext h


omit hY in
lemma dim_sd (ρ : SD Y) : dim ρ = ρ.1.card - 1 := rfl

omit hY in
lemma card_pos_sd (ρ : SD Y) : 0 < ρ.1.card := Finset.card_pos.mpr ρ.2.1

omit hY in
lemma joined_sd {ρ ρ' : SD Y} :
    TransvCZAlmostGood.Joined ρ' ρ ↔ ρ'.1 ⊂ ρ.1 ∧ ρ.1.card = ρ'.1.card + 1 := by
  unfold TransvCZAlmostGood.Joined
  rw [dim_sd, dim_sd]
  have h1 := card_pos_sd ρ
  have h2 := card_pos_sd ρ'
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩

omit hY in
lemma sd_cofaces (ρ : SD Y) :
    (Finset.univ.filter (fun τ : SD Y => TransvCZAlmostGood.Joined ρ τ)).card ≤
      (Finset.univ.filter (· ≤ carrier ρ)).card + (Finset.univ.filter (fun x => carrier ρ ≤ x)).card := by
  refine le_trans ?_ (Finset.card_union_le _ _)
  apply Finset.card_le_card_of_injOn
    (fun τ : SD Y => if h : (τ.1 \ ρ.1).Nonempty then h.choose else carrier ρ)
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ
    rw [joined_sd] at hτ
    have hne : (τ.1 \ ρ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hτ.1.not_subset h)
    simp only [dif_pos hne, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_setOf_eq]
    have hx := hne.choose_spec
    have hxτ : hne.choose ∈ τ.1 := (Finset.mem_sdiff.mp hx).1
    have hcτ : carrier ρ ∈ τ.1 := hτ.1.subset (carrier_mem ρ)
    by_cases he : hne.choose = carrier ρ
    · left; rw [he]
    · rcases τ.2.2 hxτ hcτ he with h | h
      · left; exact h
      · right; exact h
  · intro τ1 h1 τ2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    rw [joined_sd] at h1 h2
    have hne1 : (τ1.1 \ ρ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h1.1.not_subset h)
    have hne2 : (τ2.1 \ ρ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h2.1.not_subset h)
    simp only [dif_pos hne1, dif_pos hne2] at heq
    have key : ∀ (τ : SD Y) (hτ : ρ.1 ⊂ τ.1 ∧ τ.1.card = ρ.1.card + 1) (hne : (τ.1 \ ρ.1).Nonempty),
        τ.1 = insert hne.choose ρ.1 := by
      intro τ hτ hne
      have hx := Finset.mem_sdiff.mp hne.choose_spec
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hx.1 hτ.1.subset
      · rw [Finset.card_insert_of_notMem hx.2]; omega
    apply Subtype.ext
    rw [key τ1 h1 hne1, key τ2 h2 hne2, heq]

omit hY in
lemma sd_faces (ρ : SD Y) :
    (Finset.univ.filter (fun τ : SD Y => TransvCZAlmostGood.Joined τ ρ)).card ≤ ρ.1.card := by
  apply Finset.card_le_card_of_injOn
    (fun τ : SD Y => if h : (ρ.1 \ τ.1).Nonempty then h.choose else carrier ρ)
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ
    rw [joined_sd] at hτ
    have hne : (ρ.1 \ τ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hτ.1.not_subset h)
    simp only [dif_pos hne, Finset.mem_coe]
    exact (Finset.mem_sdiff.mp hne.choose_spec).1
  · intro τ1 h1 τ2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    rw [joined_sd] at h1 h2
    have hne1 : (ρ.1 \ τ1.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h1.1.not_subset h)
    have hne2 : (ρ.1 \ τ2.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h2.1.not_subset h)
    simp only [dif_pos hne1, dif_pos hne2] at heq
    have key : ∀ (τ : SD Y) (hτ : τ.1 ⊂ ρ.1 ∧ ρ.1.card = τ.1.card + 1) (hne : (ρ.1 \ τ.1).Nonempty),
        τ.1 = ρ.1.erase hne.choose := by
      intro τ hτ hne
      have hx := Finset.mem_sdiff.mp hne.choose_spec
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hy), hτ.1.subset hy⟩
      · rw [Finset.card_erase_of_mem hx.1]; omega
    apply Subtype.ext
    rw [key τ1 h1 hne1, key τ2 h2 hne2, heq]

lemma chain_card_le (D : ℕ) (hD : ∀ σ : Y, dim σ ≤ D) (ρ : SD Y) : ρ.1.card ≤ D + 1 := by
  have : ρ.1.card ≤ (Finset.range (D + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => dim x)
    · intro x _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := hD x; omega
    · intro x hx y hy hxy
      by_contra hne
      rcases ρ.2.2 hx hy hne with h | h
      · have := hY.dim_strictMono (lt_of_le_of_ne h hne); simp at hxy; omega
      · have := hY.dim_strictMono (lt_of_le_of_ne h (Ne.symm hne)); simp at hxy; omega
  simpa using this


/-! ### Sparsity of cup and cap products -/

section products

omit hY

variable {K : Type} [Field K] (A : (SD Y → K) →ₗ[K] (Y → K))

lemma approxCo_congr (F : PSheaf K Y) (α α' : Cochain F) (ρ : SD Y)
    (h : ∀ σ ≤ carrier ρ, α σ = α' σ) : sheafApproxCo A F α ρ = sheafApproxCo A F α' ρ := by
  simp only [sheafApproxCo, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ ≤ carrier ρ
  · simp only [hσ, ↓reduceDIte]
    show Acoef A ρ σ • F.map hσ (α σ) = Acoef A ρ σ • F.map hσ (α' σ)
    rw [h σ hσ]
  · simp only [hσ, ↓reduceDIte]
    rfl

lemma simpCup_congr (p q : ℕ) (F G : PSheaf K (SD Y)) (α α' : Cochain F) (β β' : Cochain G)
    (ρ : SD Y) (hα : ∀ ρ' ≤ ρ, α ρ' = α' ρ') (hβ : ∀ ρ' ≤ ρ, β ρ' = β' ρ') :
    simpCup (sdOSC Y) p q F G α β ρ = simpCup (sdOSC Y) p q F G α' β' ρ := by
  unfold simpCup
  by_cases h0 : ρ.1.card = p + q + 1
  · simp only [h0, ↓reduceIte]
    by_cases h1 : frontFace ρ.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : backFace ρ.1 p ∈ (sdOSC Y).faces
      · simp only [h2, ↓reduceDIte]
        have e1 := hα (⟨frontFace ρ.1 p, h1⟩ : (sdOSC Y).Simp) (Finset.filter_subset _ _)
        have e2 := hβ (⟨backFace ρ.1 p, h2⟩ : (sdOSC Y).Simp) (Finset.filter_subset _ _)
        rw [e1, e2]
      · simp only [h2, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte]
  · simp only [h0, ↓reduceIte]

lemma subdivCo_congr (F : PSheaf K Y) (γ γ' : Cochain (sdSheaf F)) (c : Y)
    (h : ∀ ρ : SD Y, carrier ρ = c → dim ρ = dim c → γ ρ = γ' ρ) :
    sheafSubdivCo F γ c = sheafSubdivCo F γ' c := by
  simp only [sheafSubdivCo, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hρ : carrier ρ = c ∧ dim ρ = dim c
  · simp only [hρ, and_self, ↓reduceDIte]
    show F.map _ (γ ρ) = F.map _ (γ' ρ)
    rw [h ρ hρ.1 hρ.2]
  · simp only [hρ, ↓reduceDIte]
    rfl

lemma cup_congr (p q : ℕ) (F G : PSheaf K Y) (α α' : Cochain F) (β β' : Cochain G) (c : Y)
    (hα : ∀ σ ≤ c, α σ = α' σ) (hβ : ∀ σ ≤ c, β σ = β' σ) :
    cellCup A p q F G α β c = cellCup A p q F G α' β' c := by
  unfold cellCup
  apply subdivCo_congr
  intro ρ hρ _
  apply simpCup_congr
  · intro ρ' hρ'
    apply approxCo_congr
    intro σ hσ
    exact hα σ (le_trans hσ (hρ ▸ carrier_monotone hρ'))
  · intro ρ' hρ'
    apply approxCo_congr
    intro σ hσ
    exact hβ σ (le_trans hσ (hρ ▸ carrier_monotone hρ'))

lemma cup_zero (p q : ℕ) (F G : PSheaf K Y) (α : Cochain F) (β : Cochain G) (c : Y)
    (hc : dim c ≠ p + q) : cellCup A p q F G α β c = 0 := by
  unfold cellCup
  have key : ∀ γ : Cochain (sdSheaf (F.tensor G)),
      (∀ ρ : SD Y, carrier ρ = c → dim ρ = dim c → γ ρ = 0) → sheafSubdivCo (F.tensor G) γ c = 0 := by
    intro γ hγ
    rw [subdivCo_congr (F.tensor G) γ 0 c hγ, map_zero]
    rfl
  apply key
  intro ρ _ hdim
  have hne : ¬ (ρ.1.card = p + q + 1) := by
    intro h
    apply hc
    rw [← hdim, dim_sd]
    omega
  unfold simpCup
  rw [if_neg hne]
  rfl


lemma approx_congr (G : PSheaf K Y) (y y' : Chain (sdSheaf G)) (σ : Y)
    (h : ∀ ρ : SD Y, σ ≤ carrier ρ → y ρ = y' ρ) : sheafApprox A G y σ = sheafApprox A G y' σ := by
  simp only [sheafApprox, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hσ : σ ≤ carrier ρ
  · simp only [hσ, ↓reduceDIte]
    show Acoef A ρ σ • (G.map hσ).dualMap (y ρ) = Acoef A ρ σ • (G.map hσ).dualMap (y' ρ)
    rw [h ρ hσ]
  · simp only [hσ, ↓reduceDIte]
    rfl

lemma simpCap_congr (p q : ℕ) (F G : PSheaf K (SD Y)) (α α' : Cochain F) (x x' : Chain (F.tensor G))
    (τ : SD Y)
    (hx : ∀ ρ' : SD Y, ρ'.1.card = p + q + 1 → backFace ρ'.1 p = τ.1 → x ρ' = x' ρ')
    (hα : ∀ ρ' : SD Y, ρ'.1.card = p + q + 1 → backFace ρ'.1 p = τ.1 → x ρ' ≠ 0 →
      ∀ ρ'' ≤ ρ', α ρ'' = α' ρ'') :
    simpCap (sdOSC Y) p q F G α x τ = simpCap (sdOSC Y) p q F G α' x' τ := by
  unfold simpCap
  apply Finset.sum_congr rfl
  intro ρ' _
  by_cases h0 : ρ'.1.card = p + q + 1 ∧ backFace ρ'.1 p = τ.1
  · simp only [h0, and_self, ↓reduceDIte]
    by_cases h1 : frontFace ρ'.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      have ex := hx ρ' h0.1 h0.2
      by_cases hz : x ρ' = 0
      · have hz' : x' ρ' = 0 := by rw [← ex]; exact hz
        rw [hz, hz']
        rfl
      · have e1 := hα ρ' h0.1 h0.2 hz (⟨frontFace ρ'.1 p, h1⟩ : (sdOSC Y).Simp) (Finset.filter_subset _ _)
        rw [ex, e1]
    · simp only [h1, ↓reduceDIte]
  · simp only [h0, ↓reduceDIte]

lemma subdiv_apply (F : PSheaf K Y) (x : Chain F) (ρ : SD Y) (h : dim ρ = dim (carrier ρ)) :
    sheafSubdiv F x ρ = x (carrier ρ) := by
  simp only [sheafSubdiv, LinearMap.pi_apply]
  simp only [h, ↓reduceIte]
  rfl

lemma subdiv_apply_zero (F : PSheaf K Y) (x : Chain F) (ρ : SD Y) (h : ¬ dim ρ = dim (carrier ρ)) :
    sheafSubdiv F x ρ = 0 := by
  simp only [sheafSubdiv, LinearMap.pi_apply]
  simp only [h, ↓reduceIte]
  rfl

lemma cap_congr (p q : ℕ) (F G : PSheaf K Y) (α α' : Cochain F) (x x' : Chain (F.tensor G)) (σ : Y)
    (hx : ∀ c : Y, σ ≤ c → dim c = p + q → x c = x' c)
    (hα : ∀ a c : Y, σ ≤ c → dim c = p + q → a ≤ c → α a = α' a) :
    cellCap A p q F G α x σ = cellCap A p q F G α' x' σ := by
  unfold cellCap
  apply approx_congr
  intro ρ hρ
  apply simpCap_congr
  · intro ρ' hcard hback
    have hsub : ρ ≤ ρ' := by
      show ρ.1 ⊆ ρ'.1
      rw [← hback]; exact Finset.filter_subset _ _
    have hσc : σ ≤ carrier ρ' := le_trans hρ (carrier_monotone hsub)
    by_cases hd : dim ρ' = dim (carrier ρ')
    · rw [subdiv_apply _ _ _ hd, subdiv_apply _ _ _ hd]
      apply hx _ hσc
      rw [← hd, dim_sd, hcard]; omega
    · rw [subdiv_apply_zero _ _ _ hd, subdiv_apply_zero _ _ _ hd]
  · intro ρ' hcard hback hne ρ'' hρ''
    have hsub : ρ ≤ ρ' := by
      show ρ.1 ⊆ ρ'.1
      rw [← hback]; exact Finset.filter_subset _ _
    have hσc : σ ≤ carrier ρ' := le_trans hρ (carrier_monotone hsub)
    have hd : dim ρ' = dim (carrier ρ') := by
      by_contra hd
      exact hne (subdiv_apply_zero _ _ _ hd)
    apply approxCo_congr
    intro a ha
    apply hα a (carrier ρ') hσc
    · rw [← hd, dim_sd, hcard]; omega
    · exact le_trans ha (carrier_monotone hρ'')

end products

/-! ### Cohomological facts -/

section cohom

omit hY

variable {K : Type} [Field K]

lemma sum_sub_eq {M : Type} [AddCommMonoid M] (P : Y → Prop) [DecidablePred P] (f : Y → M) :
    ∑ x : {x // P x}, f x.1 = ∑ x ∈ Finset.univ.filter P, f x := by
  rw [Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun x => by simp) f]

variable [CharP K 2]

include hY in
lemma cob_cob (F : PSheaf K Y) (α : Cochain F) : coboundary F (coboundary F α) = 0 := by
  funext π
  set g : Y → F.obj π := fun σ => if h : σ ≤ π then F.map h (α σ) else 0 with hg
  have step : coboundary F (coboundary F α) π =
      ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ π),
        ∑ σ ∈ Finset.univ.filter (fun σ => TransvCZAlmostGood.Joined σ τ), g σ := by
    simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sum_sub_eq (fun τ => TransvCZAlmostGood.Joined τ π)]
    apply Finset.sum_congr rfl
    intro τ _
    rw [map_sum, ← sum_sub_eq (fun σ => TransvCZAlmostGood.Joined σ τ.1)]
    apply Finset.sum_congr rfl
    intro σ _
    have hle : σ.1 ≤ π := le_trans σ.2.1.le τ.2.1.le
    simp only [hg, hle, ↓reduceDIte]
    rw [← LinearMap.comp_apply, ← F.map_comp]
  rw [step]
  calc ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ π),
        ∑ σ ∈ Finset.univ.filter (fun σ => TransvCZAlmostGood.Joined σ τ), g σ
      = ∑ τ : Y, ∑ σ : Y, (if TransvCZAlmostGood.Joined σ τ ∧ TransvCZAlmostGood.Joined τ π
          then g σ else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro τ _
        split_ifs with h1
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro σ _
          by_cases h2 : TransvCZAlmostGood.Joined σ τ <;> simp [h1, h2]
        · symm; apply Finset.sum_eq_zero; intro σ _; simp [h1]
    _ = ∑ σ : Y, ∑ τ : Y, (if TransvCZAlmostGood.Joined σ τ ∧ TransvCZAlmostGood.Joined τ π
          then g σ else 0) := Finset.sum_comm
    _ = ∑ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ ∧
          TransvCZAlmostGood.Joined τ π)).card • g σ := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [← Finset.sum_filter, Finset.sum_const]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro σ _
        have hev : Even (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ ∧
            TransvCZAlmostGood.Joined τ π)).card := by
          by_cases hex : ∃ τ, TransvCZAlmostGood.Joined σ τ ∧ TransvCZAlmostGood.Joined τ π
          · obtain ⟨τ, h1, h2⟩ := hex
            exact hY.diamond_even σ π (lt_trans h1.1 h2.1) (by have := h1.2; have := h2.2; omega)
          · push Not at hex
            have : Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ ∧
                TransvCZAlmostGood.Joined τ π) = ∅ := by
              apply Finset.filter_false_of_mem
              intro τ _ ⟨h1, h2⟩; exact hex τ h1 h2
            rw [this, Finset.card_empty]; exact ⟨0, rfl⟩
        obtain ⟨m, hm⟩ := hev
        rw [hm, ← two_mul, mul_nsmul]
        have h2 : ∀ v : F.obj π, 2 • v = 0 := by
          intro v
          rw [two_nsmul, ← two_smul K v]
          have : (2 : K) = 0 := by
            have := CharP.cast_eq_zero K 2
            simpa using this
          rw [this, zero_smul]
        rw [h2, smul_zero]

/-- the degree-`d` part of a cochain -/
def degPart {F : PSheaf K Y} (d : ℕ) (α : Cochain F) : Cochain F := fun σ => if dim σ = d then α σ else 0

lemma cob_degPart (F : PSheaf K Y) (d : ℕ) (α : Cochain F) :
    coboundary F (degPart d α) = degPart (d + 1) (coboundary F α) := by
  funext τ
  simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, degPart]
  by_cases hτ : dim τ = d + 1
  · rw [if_pos hτ]
    apply Finset.sum_congr rfl
    intro σ _
    have : dim σ.1 = d := by have := σ.2.2; omega
    rw [if_pos this]
  · rw [if_neg hτ]
    apply Finset.sum_eq_zero
    intro σ _
    have : ¬ dim σ.1 = d := by have := σ.2.2; omega
    rw [if_neg this, map_zero]

lemma coboundary_eq (F : PSheaf K Y) (p : ℕ) (y : Cochain F) (hy : IsCoboundary p y) :
    ∃ w : Cochain F, y = coboundary F w ∧ IsDeg (p - 1) w := by
  obtain ⟨hdeg, w, hw⟩ := hy
  rcases Nat.eq_zero_or_pos p with hp | hp
  · refine ⟨0, ?_, fun σ _ => rfl⟩
    rw [map_zero]
    funext σ
    by_cases hσ : dim σ = p
    · rw [hw]
      simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro τ _
      have := τ.2.2; omega
    · exact hdeg σ hσ
  · refine ⟨degPart (p - 1) w, ?_, fun σ hσ => by simp [degPart, hσ]⟩
    rw [cob_degPart, show p - 1 + 1 = p by omega, ← hw]
    funext σ
    simp only [degPart]
    split_ifs with h
    · rfl
    · exact hdeg σ h

lemma pairing_cob (F : PSheaf K Y) (γ : Cochain F) (x : Chain F) :
    pairing F (coboundary F γ) x = pairing F γ (boundary F x) := by
  set h : Y → Y → K := fun σ τ => if hst : σ ≤ τ then x τ (F.map hst (γ σ)) else 0 with hh
  have e1 : pairing F (coboundary F γ) x = ∑ τ : Y, ∑ σ ∈ Finset.univ.filter
      (fun σ => TransvCZAlmostGood.Joined σ τ), h σ τ := by
    simp only [pairing, coboundary, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [← sum_sub_eq (fun σ => TransvCZAlmostGood.Joined σ τ)]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [hh, σ.2.1.le, ↓reduceDIte]
  have e2 : pairing F γ (boundary F x) = ∑ σ : Y, ∑ τ ∈ Finset.univ.filter
      (fun τ => TransvCZAlmostGood.Joined σ τ), h σ τ := by
    simp only [pairing, boundary, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro σ _
    rw [LinearMap.coe_sum, Finset.sum_apply]
    rw [← sum_sub_eq (fun τ => TransvCZAlmostGood.Joined σ τ)]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [hh, τ.2.1.le, ↓reduceDIte, LinearMap.dualMap_apply]
  rw [e1, e2]
  simp only [Finset.sum_filter]
  exact Finset.sum_comm


/-! ### Bilinearity of the cup product -/

variable (A : (SD Y → K) →ₗ[K] (Y → K))

lemma tmul_add_l (F G : PSheaf K (sdOSC Y).Simp) (v w ρ : (sdOSC Y).Simp) (hv : v ≤ ρ) (hw : w ≤ ρ)
    (α α' : Cochain F) (β : Cochain G) :
    F.map hv ((α + α') v) ⊗ₜ[K] G.map hw (β w) =
      F.map hv (α v) ⊗ₜ[K] G.map hw (β w) + F.map hv (α' v) ⊗ₜ[K] G.map hw (β w) := by
  rw [show (α + α') v = α v + α' v from rfl, map_add, TensorProduct.add_tmul]

lemma tmul_add_r (F G : PSheaf K (sdOSC Y).Simp) (v w ρ : (sdOSC Y).Simp) (hv : v ≤ ρ) (hw : w ≤ ρ)
    (α : Cochain F) (β β' : Cochain G) :
    F.map hv (α v) ⊗ₜ[K] G.map hw ((β + β') w) =
      F.map hv (α v) ⊗ₜ[K] G.map hw (β w) + F.map hv (α v) ⊗ₜ[K] G.map hw (β' w) := by
  rw [show (β + β') w = β w + β' w from rfl, map_add, TensorProduct.tmul_add]

lemma tmul_smul_l (F G : PSheaf K (sdOSC Y).Simp) (v w ρ : (sdOSC Y).Simp) (hv : v ≤ ρ) (hw : w ≤ ρ)
    (c : K) (α : Cochain F) (β : Cochain G) :
    F.map hv ((c • α) v) ⊗ₜ[K] G.map hw (β w) = c • (F.map hv (α v) ⊗ₜ[K] G.map hw (β w)) := by
  rw [show (c • α) v = c • α v from rfl, map_smul, TensorProduct.smul_tmul']

lemma tmul_smul_r (F G : PSheaf K (sdOSC Y).Simp) (v w ρ : (sdOSC Y).Simp) (hv : v ≤ ρ) (hw : w ≤ ρ)
    (c : K) (α : Cochain F) (β : Cochain G) :
    F.map hv (α v) ⊗ₜ[K] G.map hw ((c • β) w) = c • (F.map hv (α v) ⊗ₜ[K] G.map hw (β w)) := by
  rw [show (c • β) w = c • β w from rfl, map_smul, TensorProduct.tmul_smul]

lemma simpCup_add_left (p q : ℕ) (F G : PSheaf K (sdOSC Y).Simp) (α α' : Cochain F) (β : Cochain G) (ρ : SD Y) :
    simpCup (sdOSC Y) p q F G (α + α') β ρ =
      simpCup (sdOSC Y) p q F G α β ρ + simpCup (sdOSC Y) p q F G α' β ρ := by
  unfold simpCup
  by_cases h0 : ρ.1.card = p + q + 1
  · simp only [h0, ↓reduceIte]
    by_cases h1 : frontFace ρ.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : backFace ρ.1 p ∈ (sdOSC Y).faces
      · simp only [h2, ↓reduceDIte]
        exact tmul_add_l F G _ _ ρ _ _ α α' β
      · simp only [h2, ↓reduceDIte, add_zero]
    · simp only [h1, ↓reduceDIte, add_zero]
  · simp only [h0, ↓reduceIte, add_zero]

lemma simpCup_add_right (p q : ℕ) (F G : PSheaf K (sdOSC Y).Simp) (α : Cochain F) (β β' : Cochain G) (ρ : SD Y) :
    simpCup (sdOSC Y) p q F G α (β + β') ρ =
      simpCup (sdOSC Y) p q F G α β ρ + simpCup (sdOSC Y) p q F G α β' ρ := by
  unfold simpCup
  by_cases h0 : ρ.1.card = p + q + 1
  · simp only [h0, ↓reduceIte]
    by_cases h1 : frontFace ρ.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : backFace ρ.1 p ∈ (sdOSC Y).faces
      · simp only [h2, ↓reduceDIte]
        exact tmul_add_r F G _ _ ρ _ _ α β β'
      · simp only [h2, ↓reduceDIte, add_zero]
    · simp only [h1, ↓reduceDIte, add_zero]
  · simp only [h0, ↓reduceIte, add_zero]

lemma simpCup_smul_left (p q : ℕ) (F G : PSheaf K (sdOSC Y).Simp) (c : K) (α : Cochain F) (β : Cochain G) (ρ : SD Y) :
    simpCup (sdOSC Y) p q F G (c • α) β ρ = c • simpCup (sdOSC Y) p q F G α β ρ := by
  unfold simpCup
  by_cases h0 : ρ.1.card = p + q + 1
  · simp only [h0, ↓reduceIte]
    by_cases h1 : frontFace ρ.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : backFace ρ.1 p ∈ (sdOSC Y).faces
      · simp only [h2, ↓reduceDIte]
        exact tmul_smul_l F G _ _ ρ _ _ c α β
      · simp only [h2, ↓reduceDIte, smul_zero]
    · simp only [h1, ↓reduceDIte, smul_zero]
  · simp only [h0, ↓reduceIte, smul_zero]

lemma simpCup_smul_right (p q : ℕ) (F G : PSheaf K (sdOSC Y).Simp) (c : K) (α : Cochain F) (β : Cochain G) (ρ : SD Y) :
    simpCup (sdOSC Y) p q F G α (c • β) ρ = c • simpCup (sdOSC Y) p q F G α β ρ := by
  unfold simpCup
  by_cases h0 : ρ.1.card = p + q + 1
  · simp only [h0, ↓reduceIte]
    by_cases h1 : frontFace ρ.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : backFace ρ.1 p ∈ (sdOSC Y).faces
      · simp only [h2, ↓reduceDIte]
        exact tmul_smul_r F G _ _ ρ _ _ c α β
      · simp only [h2, ↓reduceDIte, smul_zero]
    · simp only [h1, ↓reduceDIte, smul_zero]
  · simp only [h0, ↓reduceIte, smul_zero]

lemma cup_add_left (p q : ℕ) (F G : PSheaf K Y) (α α' : Cochain F) (β : Cochain G) :
    cellCup A p q F G (α + α') β = cellCup A p q F G α β + cellCup A p q F G α' β := by
  unfold cellCup
  have e := map_add (sheafSubdivCo (F.tensor G))
    (simpCup (sdOSC Y) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A G β))
    (simpCup (sdOSC Y) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α') (sheafApproxCo A G β))
  refine Eq.trans ?_ e
  congr 1
  funext ρ
  have h := simpCup_add_left p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A F α') (sheafApproxCo A G β) ρ
  rw [← map_add] at h
  exact h

lemma cup_add_right (p q : ℕ) (F G : PSheaf K Y) (α : Cochain F) (β β' : Cochain G) :
    cellCup A p q F G α (β + β') = cellCup A p q F G α β + cellCup A p q F G α β' := by
  unfold cellCup
  have e := map_add (sheafSubdivCo (F.tensor G))
    (simpCup (sdOSC Y) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A G β))
    (simpCup (sdOSC Y) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A G β'))
  refine Eq.trans ?_ e
  congr 1
  funext ρ
  have h := simpCup_add_right p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A G β) (sheafApproxCo A G β') ρ
  rw [← map_add] at h
  exact h

lemma cup_smul_left (p q : ℕ) (F G : PSheaf K Y) (c : K) (α : Cochain F) (β : Cochain G) :
    cellCup A p q F G (c • α) β = c • cellCup A p q F G α β := by
  unfold cellCup
  have e := map_smul (sheafSubdivCo (F.tensor G)) c
    (simpCup (sdOSC Y) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A G β))
  refine Eq.trans ?_ e
  congr 1
  funext ρ
  have h := simpCup_smul_left p q (sdSheaf F) (sdSheaf G) c (sheafApproxCo A F α) (sheafApproxCo A G β) ρ
  rw [← map_smul] at h
  exact h

lemma cup_smul_right (p q : ℕ) (F G : PSheaf K Y) (c : K) (α : Cochain F) (β : Cochain G) :
    cellCup A p q F G α (c • β) = c • cellCup A p q F G α β := by
  unfold cellCup
  have e := map_smul (sheafSubdivCo (F.tensor G)) c
    (simpCup (sdOSC Y) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A G β))
  refine Eq.trans ?_ e
  congr 1
  funext ρ
  have h := simpCup_smul_right p q (sdSheaf F) (sdSheaf G) c (sheafApproxCo A F α) (sheafApproxCo A G β) ρ
  rw [← map_smul] at h
  exact h

/-- the cup product as a bilinear map -/
noncomputable def cupL (p q : ℕ) (F G : PSheaf K Y) : Cochain F →ₗ[K] Cochain G →ₗ[K] Cochain (F.tensor G) :=
  LinearMap.mk₂ K (cellCup A p q F G) (cup_add_left A p q F G) (cup_smul_left A p q F G)
    (cup_add_right A p q F G) (cup_smul_right A p q F G)

lemma cupL_apply (p q : ℕ) (F G : PSheaf K Y) (α : Cochain F) (β : Cochain G) :
    cupL A p q F G α β = cellCup A p q F G α β := rfl


lemma cup_zero_right (p q : ℕ) (F G : PSheaf K Y) (α : Cochain F) :
    cellCup A p q F G α 0 = 0 := by
  rw [← cupL_apply, map_zero]

lemma cup_zero_left (p q : ℕ) (F G : PSheaf K Y) (β : Cochain G) :
    cellCup A p q F G 0 β = 0 := by
  rw [← cupL_apply, map_zero, LinearMap.zero_apply]

lemma cup_deg (p q : ℕ) (F G : PSheaf K Y) (α : Cochain F) (β : Cochain G) :
    IsDeg (p + q) (cellCup A p q F G α β) := fun c hc => cup_zero A p q F G α β c hc

lemma isDeg_add {F : PSheaf K Y} (p : ℕ) (α β : Cochain F) (hα : IsDeg p α) (hβ : IsDeg p β) :
    IsDeg p (α + β) := fun σ hσ => by
  show α σ + β σ = 0
  rw [hα σ hσ, hβ σ hσ, add_zero]

lemma cob_deg0 (F : PSheaf K Y) (y : Cochain F) (hy : IsCoboundary 0 y) : y = 0 := by
  obtain ⟨hdeg, w, hw⟩ := hy
  funext σ
  by_cases hσ : dim σ = 0
  · rw [hw]
    simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro τ _
    have := τ.2.2; omega
  · exact hdeg σ hσ

lemma pairing_add (F : PSheaf K Y) (a b : Cochain F) (x : Chain F) :
    pairing F (a + b) x = pairing F a x + pairing F b x := by
  simp only [pairing]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  exact map_add (x σ) (a σ) (b σ)

lemma pairing_zero (F : PSheaf K Y) (a : Cochain F) : pairing F a 0 = 0 := by
  simp only [pairing]
  apply Finset.sum_eq_zero
  intro σ _
  rfl

variable [Fintype K] (hA : IsApproxInverse A)

include hY hA in
lemma stepA (F G : PSheaf K Y) (p q : ℕ) (α y : Cochain F) (hy : IsCoboundary p y)
    (β : Cochain G) (hβ : IsCocycle q β) :
    ∃ z, cellCup A p q F G (α + y) β = cellCup A p q F G α β + coboundary (F.tensor G) z := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    refine ⟨0, ?_⟩
    rw [cob_deg0 F y hy, add_zero, map_zero, add_zero]
  · obtain ⟨w, hyw, hw⟩ := coboundary_eq F p y hy
    refine ⟨cellCup A (p - 1) q F G w β, ?_⟩
    have hL := (leibniz_cell_complex hY A hA F G (p - 1) q).1 w β hw hβ.1
    rw [hβ.2, cup_zero_right, add_zero, show p - 1 + 1 = p by omega] at hL
    rw [hL, ← hyw, cup_add_left]

include hY hA in
lemma stepB (F G : PSheaf K Y) (p q : ℕ) (α : Cochain F) (hαd : IsDeg p α) (hα : coboundary F α = 0)
    (β y : Cochain G) (hy : IsCoboundary q y) :
    ∃ z, cellCup A p q F G α (β + y) = cellCup A p q F G α β + coboundary (F.tensor G) z := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    refine ⟨0, ?_⟩
    rw [cob_deg0 G y hy, add_zero, map_zero, add_zero]
  · obtain ⟨w, hyw, hw⟩ := coboundary_eq G q y hy
    refine ⟨cellCup A p (q - 1) F G α w, ?_⟩
    have hL := (leibniz_cell_complex hY A hA F G p (q - 1)).1 α w hαd hw
    rw [hα, cup_zero_left, zero_add, show q - 1 + 1 = q by omega] at hL
    rw [hL, ← hyw, cup_add_right]

include hY hA in
lemma stepL (F G : PSheaf K Y) (p q : ℕ) (α y₁ : Cochain F) (hα : IsCocycle p α) (hy₁ : IsCoboundary p y₁)
    (β y₂ : Cochain G) (hβ : IsCocycle q β) (hy₂ : IsCoboundary q y₂) :
    ∃ z, cellCup A p q F G (α + y₁) (β + y₂) = cellCup A p q F G α β + coboundary (F.tensor G) z := by
  have hd : IsDeg p (α + y₁) := isDeg_add p α y₁ hα.1 hy₁.1
  have hc : coboundary F (α + y₁) = 0 := by
    obtain ⟨_, w, hw⟩ := hy₁
    rw [map_add, hα.2, hw, cob_cob hY, add_zero]
  obtain ⟨zB, hB⟩ := stepB (hY := hY) (A := A) (hA := hA) F G p q (α + y₁) hd hc β y₂ hy₂
  obtain ⟨zA, hA'⟩ := stepA (hY := hY) (A := A) (hA := hA) F G p q α y₁ hy₁ β hβ
  refine ⟨zA + zB, ?_⟩
  rw [hB, hA', map_add, add_assoc]

include hY hA in
lemma part1 (F : PSheaf K Y) (i j k : ℕ) (ξ : Chain ((F.tensor F).tensor F)) (hξ : IsCycle (i + j + k) ξ)
    (α y₁ β y₂ θ y₃ : Cochain F) (hα : IsCocycle i α) (hβ : IsCocycle j β) (hθ : IsCocycle k θ)
    (hy₁ : IsCoboundary i y₁) (hy₂ : IsCoboundary j y₂) (hy₃ : IsCoboundary k y₃) :
    pairing ((F.tensor F).tensor F)
        (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F (α + y₁) (β + y₂)) (θ + y₃)) ξ =
      pairing ((F.tensor F).tensor F)
        (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F α β) θ) ξ := by
  set γ := cellCup A i j F F α β with hγdef
  have hγ : IsCocycle (i + j) γ := by
    refine ⟨cup_deg A i j F F α β, ?_⟩
    have hL := (leibniz_cell_complex hY A hA F F i j).1 α β hα.1 hβ.1
    rw [hα.2, hβ.2, cup_zero_left, cup_zero_right, add_zero] at hL
    exact hL
  obtain ⟨z₁, h₁⟩ := stepL (hY := hY) (A := A) (hA := hA) F F i j α y₁ hα hy₁ β y₂ hβ hy₂
  have hcob : IsCoboundary (i + j) (coboundary (F.tensor F) z₁) := by
    refine ⟨fun σ hσ => ?_, z₁, rfl⟩
    have e := congrFun h₁ σ
    rw [Pi.add_apply, cup_zero A i j F F _ _ σ hσ, cup_zero A i j F F _ _ σ hσ, zero_add] at e
    exact e.symm
  obtain ⟨z₂, h₂⟩ := stepL (hY := hY) (A := A) (hA := hA) (F.tensor F) F (i + j) k γ (coboundary (F.tensor F) z₁) hγ hcob
    θ y₃ hθ hy₃
  rw [h₁, h₂, pairing_add, pairing_cob, hξ.2, pairing_zero, add_zero]


lemma loc_zero (F : PSheaf K Y) (i j k : ℕ) (α β θ : Cochain F) (c : Y)
    (h : (∀ σ ≤ c, α σ = 0) ∨ (∀ σ ≤ c, β σ = 0) ∨ (∀ σ ≤ c, θ σ = 0)) :
    cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F α β) θ c = 0 := by
  rcases h with h | h | h
  · have e1 : ∀ σ ≤ c, cellCup A i j F F α β σ = cellCup A i j F F 0 β σ := fun σ hσ =>
      cup_congr A i j F F α 0 β β σ (fun τ hτ => h τ (le_trans hτ hσ)) (fun _ _ => rfl)
    rw [cup_congr A (i + j) k (F.tensor F) F _ _ θ θ c e1 (fun _ _ => rfl), cup_zero_left, cup_zero_left]
    rfl
  · have e1 : ∀ σ ≤ c, cellCup A i j F F α β σ = cellCup A i j F F α 0 σ := fun σ hσ =>
      cup_congr A i j F F α α β 0 σ (fun _ _ => rfl) (fun τ hτ => h τ (le_trans hτ hσ))
    rw [cup_congr A (i + j) k (F.tensor F) F _ _ θ θ c e1 (fun _ _ => rfl), cup_zero_right, cup_zero_left]
    rfl
  · rw [cup_congr A (i + j) k (F.tensor F) F _ _ θ 0 c (fun _ _ => rfl) (fun τ hτ => h τ hτ),
      cup_zero_right]
    rfl

lemma pairing_smul (G : PSheaf K Y) (c : K) (a : Cochain G) (x : Chain G) :
    pairing G (c • a) x = c • pairing G a x := by
  simp only [pairing, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact map_smul (x σ) c (a σ)

/-- pairing against a fixed chain, as a linear form -/
noncomputable def pairingL (G : PSheaf K Y) (x : Chain G) : Cochain G →ₗ[K] K where
  toFun γ := pairing G γ x
  map_add' a b := pairing_add G a b x
  map_smul' c a := pairing_smul G c a x

/-- the trilinear form `I_ξ` -/
noncomputable def Tlin (F : PSheaf K Y) (ξ : Chain ((F.tensor F).tensor F)) (i j k : ℕ) :
    Cochain F →ₗ[K] Cochain F →ₗ[K] Cochain F →ₗ[K] K :=
  (cupL A i j F F).compr₂ ((cupL A (i + j) k (F.tensor F) F).compr₂ (pairingL ((F.tensor F).tensor F) ξ))

lemma Tlin_apply (F : PSheaf K Y) (ξ : Chain ((F.tensor F).tensor F)) (i j k : ℕ) (α β θ : Cochain F) :
    Tlin A F ξ i j k α β θ = pairing ((F.tensor F).tensor F)
      (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F α β) θ) ξ := rfl


include hY in
lemma part2 (w : ℕ)
    (hfac : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ σ)).card ≤ w)
    (hcof : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w)
    (F : PSheaf K Y) (ξ : Chain ((F.tensor F).tensor F)) (i j k : ℕ) :
    TriFormSparse (fun (α β θ : Cochain F) => pairing ((F.tensor F).tensor F)
      (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F α β) θ) ξ)
      ((w + 1) ^ (i + j + k) * (Bd w (i + j + k) * Bd w (i + j + k))) := by
  classical
  set N := i + j + k with hN
  let R : Finset (Y × Y × Y) := Finset.univ.filter
    (fun r => ∃ c, dim c = N ∧ r.1 ≤ c ∧ r.2.1 ≤ c ∧ r.2.2 ≤ c)
  have hbelow : ∀ c : Y, dim c = N → (Finset.univ.filter (· ≤ c)).card ≤ Bd w N := by
    intro c hc
    have := card_below hY w hfac c
    rw [hc] at this
    exact this
  have count : ∀ (x : Y) (S : Finset (Y × Y × Y)) (P : Y → Finset (Y × Y × Y)),
      S ⊆ (Finset.univ.filter (fun c => x ≤ c ∧ dim c = N)).biUnion P →
      (∀ c, dim c = N → (P c).card ≤ Bd w N * Bd w N) →
      S.card ≤ (w + 1) ^ N * (Bd w N * Bd w N) := by
    intro x S P hS hP
    refine le_trans (Finset.card_le_card hS) (le_trans Finset.card_biUnion_le ?_)
    calc ∑ c ∈ Finset.univ.filter (fun c => x ≤ c ∧ dim c = N), (P c).card
        ≤ ∑ c ∈ Finset.univ.filter (fun c => x ≤ c ∧ dim c = N), Bd w N * Bd w N := by
          apply Finset.sum_le_sum
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact hP c hc.2
      _ = (Finset.univ.filter (fun c => x ≤ c ∧ dim c = N)).card * (Bd w N * Bd w N) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (w + 1) ^ N * (Bd w N * Bd w N) :=
          Nat.mul_le_mul_right _ (card_above_N hY w hcof x N)
  refine ⟨R, fun a b c => ((Tlin A F ξ i j k).compl₁₂ (LinearMap.single K F.obj a)
    (LinearMap.single K F.obj b)).compr₂ (LinearMap.lcomp K K (LinearMap.single K F.obj c)),
    ?_, ?_, ?_, ?_⟩
  · intro α β θ
    have ht : ∀ r : Y × Y × Y, (((Tlin A F ξ i j k).compl₁₂ (LinearMap.single K F.obj r.1)
        (LinearMap.single K F.obj r.2.1)).compr₂ (LinearMap.lcomp K K (LinearMap.single K F.obj r.2.2)))
        (α r.1) (β r.2.1) (θ r.2.2) = Tlin A F ξ i j k (Pi.single r.1 (α r.1)) (Pi.single r.2.1 (β r.2.1))
          (Pi.single r.2.2 (θ r.2.2)) := fun r => rfl
    rw [Finset.sum_congr rfl (fun r _ => ht r)]
    rw [Finset.sum_subset (Finset.subset_univ R)]
    · show Tlin A F ξ i j k α β θ = _
      conv_lhs => rw [← Finset.univ_sum_single α, ← Finset.univ_sum_single β, ← Finset.univ_sum_single θ]
      simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
    · intro r _ hr
      rw [Tlin_apply]
      simp only [pairing]
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : dim c = N
      · rw [loc_zero A F i j k _ _ _ c, map_zero]
        have hr' : ¬ (r.1 ≤ c ∧ r.2.1 ≤ c ∧ r.2.2 ≤ c) := by
          intro h
          apply hr
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨c, hc, h⟩
        have hsingle : ∀ (x : Y) (u : F.obj x), ¬ x ≤ c → ∀ σ ≤ c, (Pi.single x u : Cochain F) σ = 0 := by
          intro x u hx σ hσ
          have : σ ≠ x := fun h => hx (h ▸ hσ)
          exact Pi.single_eq_of_ne this u
        by_cases h1 : r.1 ≤ c
        · by_cases h2 : r.2.1 ≤ c
          · have h3 : ¬ r.2.2 ≤ c := fun h3 => hr' ⟨h1, h2, h3⟩
            exact Or.inr (Or.inr (hsingle _ _ h3))
          · exact Or.inr (Or.inl (hsingle _ _ h2))
        · exact Or.inl (hsingle _ _ h1)
      · rw [cup_zero A (i + j) k (F.tensor F) F _ _ c hc, map_zero]
  · intro a
    apply count a _ (fun c => {a} ×ˢ ((Finset.univ.filter (· ≤ c)) ×ˢ (Finset.univ.filter (· ≤ c))))
    · intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨⟨c, hc, h1, h2, h3⟩, hra⟩ := hr
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      exact ⟨c, ⟨hra ▸ h1, hc⟩, hra, h2, h3⟩
    · intro c hc
      rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul]
      exact Nat.mul_le_mul (hbelow c hc) (hbelow c hc)
  · intro b
    apply count b _ (fun c => (Finset.univ.filter (· ≤ c)) ×ˢ ({b} ×ˢ (Finset.univ.filter (· ≤ c))))
    · intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨⟨c, hc, h1, h2, h3⟩, hrb⟩ := hr
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      exact ⟨c, ⟨hrb ▸ h2, hc⟩, h1, hrb, h3⟩
    · intro c hc
      rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul]
      exact Nat.mul_le_mul (hbelow c hc) (hbelow c hc)
  · intro c₀
    apply count c₀ _ (fun c => (Finset.univ.filter (· ≤ c)) ×ˢ ((Finset.univ.filter (· ≤ c)) ×ˢ {c₀}))
    · intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨⟨c, hc, h1, h2, h3⟩, hrc⟩ := hr
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      exact ⟨c, ⟨hrc ▸ h3, hc⟩, h1, h2, hrc⟩
    · intro c hc
      rw [Finset.card_product, Finset.card_product, Finset.card_singleton, mul_one]
      exact Nat.mul_le_mul (hbelow c hc) (hbelow c hc)

end cohom

end IFT

theorem solution {K : Type} [Field K] [Fintype K] [CharP K 2] (i j k : ℕ) :
    (∀ (X : Type) [PartialOrder X] [Fintype X] [CellPoset X], IsRegularCellPoset X →
      ∀ (A : (SD X → K) →ₗ[K] (X → K)), IsApproxInverse A →
      ∀ (F : PSheaf K X) (ξ : Chain ((F.tensor F).tensor F)), IsCycle (i + j + k) ξ →
      ∀ (α y₁ : Cochain F) (β y₂ : Cochain F) (θ y₃ : Cochain F),
        IsCocycle i α → IsCocycle j β → IsCocycle k θ →
        IsCoboundary i y₁ → IsCoboundary j y₂ → IsCoboundary k y₃ →
        pairing ((F.tensor F).tensor F)
            (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F (α + y₁) (β + y₂)) (θ + y₃)) ξ =
          pairing ((F.tensor F).tensor F)
            (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F α β) θ) ξ) ∧
    ∀ (X : ℕ → Type) [∀ n, PartialOrder (X n)] [∀ n, Fintype (X n)] [∀ n, CellPoset (X n)],
      (∀ n, IsRegularCellPoset (X n)) → ∀ w : ℕ, SparseFamily X w →
      ∃ w' : ℕ, ∀ (A : (n : ℕ) → (SD (X n) → K) →ₗ[K] (X n → K)), (∀ n, IsApproxInverse (A n)) →
        ∀ (F : (n : ℕ) → PSheaf K (X n)) (ξ : (n : ℕ) → Chain (((F n).tensor (F n)).tensor (F n)))
          (n : ℕ),
          TriFormSparse (fun (α β θ : Cochain (F n)) => pairing (((F n).tensor (F n)).tensor (F n))
            (cellCup (A n) (i + j) k ((F n).tensor (F n)) (F n)
              (cellCup (A n) i j (F n) (F n) α β) θ) (ξ n)) w' := by
  refine ⟨fun X _ _ _ hX A hA F ξ hξ α y₁ β y₂ θ y₃ hα hβ hθ hy₁ hy₂ hy₃ =>
    IFT.part1 hX A hA F i j k ξ hξ α y₁ β y₂ θ y₃ hα hβ hθ hy₁ hy₂ hy₃, ?_⟩
  intro X _ _ _ hreg w hsp
  refine ⟨(w + 1) ^ (i + j + k) * (IFT.Bd w (i + j + k) * IFT.Bd w (i + j + k)), ?_⟩
  intro A hA F ξ n
  exact IFT.part2 (hreg n) (A n) w (fun σ => (hsp n σ).2) (fun σ => (hsp n σ).1) (F n) (ξ n) i j k
