-- Prove2me | solution 1 for CondBasedProd.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T06:07:00.057378+00:00
-- url     : https://prove2.me/submissions/d3c53288-42da-4977-9b27-23235f1c6646

import Mathlib
import Definitions.hex_fa.hex_28.Def_CondBasedProd_IsOptRate
import Definitions.hex_dc.hex_2d.Def_CondBasedProd_Selection
import Theorems.hex_17.hex_c1.Thm_CondBasedProd_proposition_1
import Theorems.hex_65.hex_83.Thm_CondBasedProd_proposition_2
import Theorems.hex_44.hex_4e.Thm_CondBasedProd_lambda_delta_increasing
import Theorems.hex_5c.hex_17.Thm_CondBasedProd_optimal_selection_attains

open Set

namespace CondBasedProdThm1

open CondBasedProd

private lemma isGreatest_isLeast_bracketMax (M : Model) (y : ℝ) :
    IsGreatest {s | IsBracketMax M y s} (sSup {s | IsBracketMax M y s}) ∧
    IsLeast {s | IsBracketMax M y s} (sInf {s | IsBracketMax M y s}) := by
  have hne : (Icc 0 M.sbar).Nonempty := ⟨0, le_rfl, M.sbar_pos.le⟩
  have hcont : ContinuousOn (fun s => M.r s - M.f s * y) (Icc 0 M.sbar) :=
    M.r_cont.sub (M.f_cont.mul continuousOn_const)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  set m : ℝ := M.r s₀ - M.f s₀ * y
  have hEq : {s | IsBracketMax M y s} = Icc 0 M.sbar ∩ (fun s => M.r s - M.f s * y) ⁻¹' {m} := by
    ext s; simp only [IsBracketMax, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hs, hge⟩; exact ⟨hs, le_antisymm (hmax hs) (hge s₀ hs₀)⟩
    · rintro ⟨hs, hm⟩; exact ⟨hs, fun s' hs' => hm.symm ▸ hmax hs'⟩
  have hcomp : IsCompact {s | IsBracketMax M y s} := by
    rw [hEq]
    exact isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne_opt : {s | IsBracketMax M y s}.Nonempty := ⟨s₀, hs₀, fun s' hs' => hmax hs'⟩
  exact ⟨hcomp.isGreatest_sSup hne_opt, hcomp.isLeast_sInf hne_opt⟩

private lemma strongSetBelow_bracketMax (M : Model) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    StrongSetBelow {s | IsBracketMax M y₂ s} {s | IsBracketMax M y₁ s} := by
  intro s hs s' hs'
  rcases le_total s' s with hle | hle
  · rw [min_eq_right hle, max_eq_left hle]; exact ⟨hs', hs⟩
  · rw [min_eq_left hle, max_eq_right hle]
    have hf : M.f s ≤ M.f s' := M.f_mono hs.1 hs'.1 hle
    have h1 : M.r s' - M.f s' * y₁ ≤ M.r s - M.f s * y₁ := hs.2 s' hs'.1
    have h2 : M.r s - M.f s * y₂ ≤ M.r s' - M.f s' * y₂ := hs'.2 s hs.1
    have hmul : (M.f s' - M.f s) * y₁ ≤ (M.f s' - M.f s) * y₂ :=
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hf)
    have heq1 : M.r s' - M.f s' * y₁ = M.r s - M.f s * y₁ := by linarith
    have heq2 : M.r s - M.f s * y₂ = M.r s' - M.f s' * y₂ := by linarith
    refine ⟨⟨hs.1, fun u hu => by rw [heq2]; exact hs'.2 u hu⟩,
            ⟨hs'.1, fun u hu => by rw [heq1]; exact hs.2 u hu⟩⟩

private lemma strongSetBelow_singleton_zero (M : Model) (y : ℝ) :
    StrongSetBelow ({0} : Set ℝ) {s | IsBracketMax M y s} := by
  intro s hs s' hs'
  rw [mem_singleton_iff] at hs'; subst hs'
  rw [min_eq_right hs.1.1, max_eq_left hs.1.1]
  exact ⟨mem_singleton 0, hs⟩

private lemma strongSetBelow_refl (A : Set ℝ) : StrongSetBelow A A := by
  intro s hs s' hs'
  rcases le_total s s' with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; exact ⟨hs, hs'⟩
  · rw [min_eq_right hle, max_eq_left hle]; exact ⟨hs', hs⟩

private lemma extrema_le_of_strongSetBelow {A B : Set ℝ} {aMax aMin bMax bMin : ℝ}
    (hAmax : IsGreatest A aMax) (hAmin : IsLeast A aMin)
    (hBmax : IsGreatest B bMax) (hBmin : IsLeast B bMin)
    (hSB : StrongSetBelow B A) :
    bMax ≤ aMax ∧ bMin ≤ aMin := by
  have h1 := (hSB aMax hAmax.1 bMax hBmax.1).2
  have h2 := (hSB aMin hAmin.1 bMin hBmin.1).1
  exact ⟨(le_max_right aMax bMax).trans (hAmax.2 h1), (hBmin.2 h2).trans (min_le_left aMin bMin)⟩

private lemma delta_mono_x (M : Model) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t)
    {x x' : ℕ} (hxx' : x ≤ x') (hx' : x' < M.ξ) :
    delta M lam x t ≤ delta M lam x' t := by
  induction hxx' with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (ih (Nat.lt_of_succ_lt hx')).trans (proposition_1 M lam hlam m hx' t ht)

end CondBasedProdThm1

open CondBasedProd

theorem solution (M : Model) :
    (∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
      IsGreatest (optRateSet M lam x t) (optRateMax M lam x t) ∧
      IsLeast (optRateSet M lam x t) (optRateMin M lam x t)) ∧
    (∀ lam, 0 ≤ lam → ∀ x x', x ≤ x' → x' ≤ M.ξ → ∀ t, 0 ≤ t →
      StrongSetBelow (optRateSet M lam x' t) (optRateSet M lam x t)) ∧
    (∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ, ∀ t t', 0 ≤ t → t ≤ t' →
      StrongSetBelow (optRateSet M lam x t') (optRateSet M lam x t)) ∧
    (∀ lam lam', 0 ≤ lam → lam ≤ lam' → ∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
      StrongSetBelow (optRateSet M lam' x t) (optRateSet M lam x t)) ∧
    (∀ lam, 0 ≤ lam → ∀ x x', x ≤ x' → x' ≤ M.ξ → ∀ t, 0 ≤ t →
      optRateMax M lam x' t ≤ optRateMax M lam x t ∧ optRateMin M lam x' t ≤ optRateMin M lam x t) ∧
    (∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ, AntitoneOn (optRateMax M lam x) (Ici 0) ∧ AntitoneOn (optRateMin M lam x) (Ici 0)) ∧
    (∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
      AntitoneOn (fun lam => optRateMax M lam x t) (Ici 0) ∧
      AntitoneOn (fun lam => optRateMin M lam x t) (Ici 0)) ∧
    (∀ lam, 0 ≤ lam → ∀ σ : Selection M,
      (∀ x ≤ M.ξ, ∀ t, 0 ≤ t → IsOptRate M lam x t (σ.rate x t)) →
      ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → value M lam (σ.feedback x t) x t = optValue M lam x t) ∧
    (∀ lam, 0 ≤ lam →
      (∃ σ : Selection M, σ.rate = optRateMax M lam) ∧
      ∃ σ : Selection M, σ.rate = optRateMin M lam) := by
  have h1 : ∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
      IsGreatest (optRateSet M lam x t) (optRateMax M lam x t) ∧
      IsLeast (optRateSet M lam x t) (optRateMin M lam x t) := by
    intro lam _ x _ t _
    unfold optRateMax optRateMin
    unfold optRateSet IsOptRate
    by_cases hx : x < M.ξ
    · simp only [hx, ↓reduceIte]
      exact CondBasedProdThm1.isGreatest_isLeast_bracketMax M (lam * delta M lam x t)
    · simp only [hx, ↓reduceIte]
      have hset : {s : ℝ | s = 0} = {0} := rfl
      rw [hset, csSup_singleton, csInf_singleton]
      exact ⟨isGreatest_singleton, isLeast_singleton⟩
  have h2 : ∀ lam, 0 ≤ lam → ∀ x x', x ≤ x' → x' ≤ M.ξ → ∀ t, 0 ≤ t →
      StrongSetBelow (optRateSet M lam x' t) (optRateSet M lam x t) := by
    intro lam hlam x x' hxx' hx' t ht
    unfold optRateSet IsOptRate
    by_cases hx'lt : x' < M.ξ
    · have hxlt : x < M.ξ := lt_of_le_of_lt hxx' hx'lt
      simp only [hxlt, hx'lt, ↓reduceIte]
      exact CondBasedProdThm1.strongSetBelow_bracketMax M
        (mul_le_mul_of_nonneg_left (CondBasedProdThm1.delta_mono_x M hlam ht hxx' hx'lt) hlam)
    · by_cases hxlt : x < M.ξ
      · simp only [hxlt, hx'lt, ↓reduceIte]
        exact CondBasedProdThm1.strongSetBelow_singleton_zero M (lam * delta M lam x t)
      · simp only [hxlt, hx'lt, ↓reduceIte]
        exact CondBasedProdThm1.strongSetBelow_refl _
  have h3 : ∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ, ∀ t t', 0 ≤ t → t ≤ t' →
      StrongSetBelow (optRateSet M lam x t') (optRateSet M lam x t) := by
    intro lam hlam x _ t t' ht htt'
    unfold optRateSet IsOptRate
    by_cases hxlt : x < M.ξ
    · simp only [hxlt, ↓reduceIte]
      have hΔ := proposition_2 M lam hlam x hxlt (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans htt')) htt'
      exact CondBasedProdThm1.strongSetBelow_bracketMax M (mul_le_mul_of_nonneg_left hΔ hlam)
    · simp only [hxlt, ↓reduceIte]
      exact CondBasedProdThm1.strongSetBelow_refl _
  have h4 : ∀ lam lam', 0 ≤ lam → lam ≤ lam' → ∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
      StrongSetBelow (optRateSet M lam' x t) (optRateSet M lam x t) := by
    intro lam lam' hlam hle x _ t ht
    unfold optRateSet IsOptRate
    by_cases hxlt : x < M.ξ
    · simp only [hxlt, ↓reduceIte]
      exact CondBasedProdThm1.strongSetBelow_bracketMax M
        (lambda_delta_increasing M lam lam' hlam hle x hxlt t ht)
    · simp only [hxlt, ↓reduceIte]
      exact CondBasedProdThm1.strongSetBelow_refl _
  have h5 : ∀ lam, 0 ≤ lam → ∀ x x', x ≤ x' → x' ≤ M.ξ → ∀ t, 0 ≤ t →
      optRateMax M lam x' t ≤ optRateMax M lam x t ∧ optRateMin M lam x' t ≤ optRateMin M lam x t := by
    intro lam hlam x x' hxx' hx' t ht
    have hA := h1 lam hlam x (hxx'.trans hx') t ht
    have hB := h1 lam hlam x' hx' t ht
    exact CondBasedProdThm1.extrema_le_of_strongSetBelow hA.1 hA.2 hB.1 hB.2
      (h2 lam hlam x x' hxx' hx' t ht)
  have h6 : ∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ,
      AntitoneOn (optRateMax M lam x) (Ici 0) ∧ AntitoneOn (optRateMin M lam x) (Ici 0) := by
    intro lam hlam x hx
    constructor
    · intro t ht t' ht' htt'
      have hA := h1 lam hlam x hx t ht
      have hB := h1 lam hlam x hx t' ht'
      exact (CondBasedProdThm1.extrema_le_of_strongSetBelow hA.1 hA.2 hB.1 hB.2
        (h3 lam hlam x hx t t' ht htt')).1
    · intro t ht t' ht' htt'
      have hA := h1 lam hlam x hx t ht
      have hB := h1 lam hlam x hx t' ht'
      exact (CondBasedProdThm1.extrema_le_of_strongSetBelow hA.1 hA.2 hB.1 hB.2
        (h3 lam hlam x hx t t' ht htt')).2
  have h7 : ∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
      AntitoneOn (fun lam => optRateMax M lam x t) (Ici 0) ∧
      AntitoneOn (fun lam => optRateMin M lam x t) (Ici 0) := by
    intro x hx t ht
    constructor
    · intro lam hlam lam' hlam' hle
      have hA := h1 lam hlam x hx t ht
      have hB := h1 lam' hlam' x hx t ht
      exact (CondBasedProdThm1.extrema_le_of_strongSetBelow hA.1 hA.2 hB.1 hB.2
        (h4 lam lam' hlam hle x hx t ht)).1
    · intro lam hlam lam' hlam' hle
      have hA := h1 lam hlam x hx t ht
      have hB := h1 lam' hlam' x hx t ht
      exact (CondBasedProdThm1.extrema_le_of_strongSetBelow hA.1 hA.2 hB.1 hB.2
        (h4 lam lam' hlam hle x hx t ht)).2
  have h8 : ∀ lam, 0 ≤ lam → ∀ σ : Selection M,
      (∀ x ≤ M.ξ, ∀ t, 0 ≤ t → IsOptRate M lam x t (σ.rate x t)) →
      ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → value M lam (σ.feedback x t) x t = optValue M lam x t :=
    fun lam hlam σ hσ x hx t ht => optimal_selection_attains M lam hlam σ hσ x hx t ht
  have h9 : ∀ lam, 0 ≤ lam →
      (∃ σ : Selection M, σ.rate = optRateMax M lam) ∧
      ∃ σ : Selection M, σ.rate = optRateMin M lam := by
    intro lam hlam
    have hmem_opt : ∀ y ≤ M.ξ, ∀ t, 0 ≤ t → ∀ s ∈ optRateSet M lam y t, s ∈ Icc 0 M.sbar := by
      intro y _ t _ s hs
      unfold optRateSet IsOptRate at hs
      by_cases hy : y < M.ξ
      · simp only [hy, ↓reduceIte] at hs; exact hs.1
      · simp only [hy, ↓reduceIte, mem_ofPred_eq] at hs; subst hs; exact ⟨le_rfl, M.sbar_pos.le⟩
    refine ⟨⟨⟨optRateMax M lam, fun y hy t ht => hmem_opt y hy t ht _ (h1 lam hlam y hy t ht).1.1,
      fun y hy => ?_⟩, rfl⟩,
      ⟨⟨optRateMin M lam, fun y hy t ht => hmem_opt y hy t ht _ (h1 lam hlam y hy t ht).2.1,
      fun y hy => ?_⟩, rfl⟩⟩
    · have hanti : Antitone (fun t : ℝ => optRateMax M lam y (max t 0)) := fun a b hab =>
        (h6 lam hlam y hy).1 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
      exact hanti.measurable
    · have hanti : Antitone (fun t : ℝ => optRateMin M lam y (max t 0)) := fun a b hab =>
        (h6 lam hlam y hy).2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
      exact hanti.measurable
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
