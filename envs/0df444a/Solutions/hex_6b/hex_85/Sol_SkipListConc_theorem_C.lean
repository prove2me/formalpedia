-- Prove2me | solution 1 for SkipListConc.theorem_C
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:27:36.637085+00:00
-- url     : https://prove2.me/submissions/74b0d487-3027-498b-8704-0cb50a8141d3

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_5d.hex_8a.Def_SkipListConc_totalCost
import Definitions.hex_71.hex_b8.Def_SkipListConc_entropy
import Theorems.hex_4a.hex_af.Thm_SkipListConc_lemma_2_2
import Theorems.hex_ec.hex_4f.Thm_SkipListConc_lemma_4_7
import Theorems.hex_df.hex_fa.Thm_SkipListConc_lemma_4_12
import Theorems.hex_d7.hex_ad.Thm_SkipListConc_lemma_4_13
import Theorems.hex_b8.hex_68.Thm_SkipListConc_eq_10

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.TC

/-- The entropy tail `T = ∑ f_x logb (F / f_x)` is nonnegative. -/
lemma entropy_split {α : Type} [LinearOrder α] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (σ : List α) :
    ∃ T : ℝ, 0 ≤ T ∧ SkipListConc.entropy p σ = (σ.length : ℝ) + T := by
  refine ⟨∑ x ∈ σ.toFinset,
    (σ.count x : ℝ) * Real.logb (1 / p) ((σ.length : ℝ) / (σ.count x : ℝ)), ?_, rfl⟩
  apply Finset.sum_nonneg
  intro x hx
  have hc : 1 ≤ σ.count x := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
  have hcr : (1 : ℝ) ≤ σ.count x := by exact_mod_cast hc
  have hle : (σ.count x : ℝ) ≤ σ.length := by exact_mod_cast List.count_le_length
  apply mul_nonneg (by linarith)
  apply Real.logb_nonneg
  · rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  · rw [le_div_iff₀ (by linarith)]; linarith

/-- The benchmark `Φ(L)` bound. -/
lemma phi_bound {α : Type} [LinearOrder α] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ)
    (σ : List α) (hF : 1 ≤ σ.length) (a : ℝ) (ha : 0 ≤ a) (L : ℕ)
    (hL : (L : ℝ) < K + 1 + Real.logb (1 / p) σ.length + a + 1) (hK : 1 ≤ K) :
    SkipListConc.phiBench p σ L ≤ ((K : ℝ) + 3 + a) * σ.length +
      (SkipListConc.entropy p σ - σ.length) := by
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hFr : (1 : ℝ) ≤ σ.length := by exact_mod_cast hF
  unfold SkipListConc.phiBench SkipListConc.entropy
  have : ∀ x ∈ σ.toFinset, (σ.count x : ℝ) * (1 + max ((L : ℝ) - Real.logb (1 / p) (σ.count x : ℝ)) 0)
      ≤ ((K : ℝ) + 3 + a) * (σ.count x : ℝ) +
        (σ.count x : ℝ) * Real.logb (1 / p) ((σ.length : ℝ) / (σ.count x : ℝ)) := by
    intro x hx
    have hc : 1 ≤ σ.count x := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
    have hcr : (1 : ℝ) ≤ σ.count x := by exact_mod_cast hc
    have hle : (σ.count x : ℝ) ≤ σ.length := by exact_mod_cast List.count_le_length
    have hdiv : Real.logb (1 / p) ((σ.length : ℝ) / (σ.count x : ℝ)) =
        Real.logb (1 / p) σ.length - Real.logb (1 / p) (σ.count x : ℝ) :=
      Real.logb_div (by linarith) (by linarith)
    have hnn : 0 ≤ Real.logb (1 / p) ((σ.length : ℝ) / (σ.count x : ℝ)) := by
      apply Real.logb_nonneg hb
      rw [le_div_iff₀ (by linarith)]; linarith
    have hm : max ((L : ℝ) - Real.logb (1 / p) (σ.count x : ℝ)) 0 ≤
        (K : ℝ) + 2 + a + Real.logb (1 / p) ((σ.length : ℝ) / (σ.count x : ℝ)) := by
      apply max_le
      · rw [hdiv]; linarith
      · have : (0 : ℝ) ≤ K := by positivity
        linarith
    have : (0:ℝ) ≤ σ.count x := by linarith
    nlinarith
  calc _ ≤ ∑ x ∈ σ.toFinset, (((K : ℝ) + 3 + a) * (σ.count x : ℝ) +
        (σ.count x : ℝ) * Real.logb (1 / p) ((σ.length : ℝ) / (σ.count x : ℝ))) :=
        Finset.sum_le_sum this
    _ = ((K : ℝ) + 3 + a) * σ.length + ∑ x ∈ σ.toFinset,
        (σ.count x : ℝ) * Real.logb (1 / p) ((σ.length : ℝ) / (σ.count x : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        have := List.sum_toFinset_count_eq_length σ
        exact_mod_cast congrArg (fun n : ℕ => ((K : ℝ) + 3 + a) * (n : ℝ)) this
    _ = _ := by ring


lemma e1_bound {α : Type} [LinearOrder α] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ)
    (hK : 1 ≤ K) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : SkipListConc.IsPromotionNoise p K μJ P ξ)
    (σ : List α) (hF : 1 ≤ σ.length) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (L : ℕ)
    (hL : (K : ℝ) + 1 + Real.logb (1 / p) σ.length + Real.logb (1 / p) (3 / δ) ≤ L) :
    P {ω | ∃ x ∈ σ.toFinset, L < SkipListConc.height p ξ x (σ.count x) ω} ≤
      ENNReal.ofReal (δ / 3) := by
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hFr : (1 : ℝ) ≤ σ.length := by exact_mod_cast hF
  have hsub : {ω | ∃ x ∈ σ.toFinset, L < SkipListConc.height p ξ x (σ.count x) ω} ⊆
      ⋃ x ∈ σ.toFinset, {ω | L + 1 ≤ SkipListConc.height p ξ x (σ.count x) ω} := by
    intro ω hω
    obtain ⟨x, hx, h⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, h⟩
  have hq : (σ.length : ℝ) * p ^ (((L + 1 : ℕ) : ℤ) - K) ≤ δ / 3 := by
    have hexp : (2 : ℝ) + Real.logb (1 / p) σ.length + Real.logb (1 / p) (3 / δ) ≤
        (((L + 1 : ℕ) : ℤ) - (K : ℤ) : ℤ) := by
      push_cast; linarith
    have h1 : p ^ (((L + 1 : ℕ) : ℤ) - K) =
        p ^ ((((L + 1 : ℕ) : ℤ) - (K : ℤ) : ℤ) : ℝ) := (Real.rpow_intCast _ _).symm
    rw [h1]
    have h2 : p ^ ((((L + 1 : ℕ) : ℤ) - (K : ℤ) : ℤ) : ℝ) ≤
        p ^ ((2 : ℝ) + Real.logb (1 / p) σ.length + Real.logb (1 / p) (3 / δ)) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hexp
    have hinv : ∀ y : ℝ, p ^ y = ((1 / p) ^ y)⁻¹ := by
      intro y
      rw [one_div, Real.inv_rpow hp0.le, inv_inv]
    have h3 : p ^ ((2 : ℝ) + Real.logb (1 / p) σ.length + Real.logb (1 / p) (3 / δ)) =
        p ^ (2 : ℝ) * (σ.length : ℝ)⁻¹ * (δ / 3) := by
      rw [Real.rpow_add hp0, Real.rpow_add hp0, hinv (Real.logb _ _), hinv (Real.logb _ (3 / δ)),
        Real.rpow_logb (by linarith) hb.ne' (by linarith),
        Real.rpow_logb (by linarith) hb.ne' (by positivity)]
      congr 1
      simp
    have hp2 : p ^ (2 : ℝ) ≤ 1 := Real.rpow_le_one hp0.le hp1.le (by norm_num)
    calc (σ.length : ℝ) * p ^ ((((L + 1 : ℕ) : ℤ) - (K : ℤ) : ℤ) : ℝ)
        ≤ (σ.length : ℝ) * (p ^ (2 : ℝ) * (σ.length : ℝ)⁻¹ * (δ / 3)) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = p ^ (2 : ℝ) * (δ / 3) := by field_simp
      _ ≤ δ / 3 := by nlinarith
  calc P {ω | ∃ x ∈ σ.toFinset, L < SkipListConc.height p ξ x (σ.count x) ω}
      ≤ P (⋃ x ∈ σ.toFinset, {ω | L + 1 ≤ SkipListConc.height p ξ x (σ.count x) ω}) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ σ.toFinset, P {ω | L + 1 ≤ SkipListConc.height p ξ x (σ.count x) ω} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ σ.toFinset, ENNReal.ofReal ((σ.count x : ℝ) * p ^ (((L + 1 : ℕ) : ℤ) - K)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hc : 1 ≤ σ.count x := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
        have := (SkipListConc.lemma_2_2 p hp0 hp1 K hK P μJ ξ hξ x).1 (σ.count x) (L + 1) hc
          (by omega)
        exact this
    _ = ENNReal.ofReal (∑ x ∈ σ.toFinset, (σ.count x : ℝ) * p ^ (((L + 1 : ℕ) : ℤ) - K)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro x _; positivity
    _ ≤ ENNReal.ofReal (δ / 3) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.sum_mul]
        have := List.sum_toFinset_count_eq_length σ
        have h' : ∑ x ∈ σ.toFinset, (σ.count x : ℝ) = σ.length := by exact_mod_cast this
        rw [h']; exact hq

lemma real_fin (A M c1 F l T : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hc : 0 ≤ c1) (hF : 0 ≤ F)
    (hl : 0 ≤ l) (hT : 0 ≤ T) :
    A * F + M * (F * l) + c1 * T ≤ (A + M + c1 + 1) * ((F + T) + F * l) := by
  have hx : 0 ≤ F * l := mul_nonneg hF hl
  nlinarith [mul_nonneg hA hF, mul_nonneg hM hx, mul_nonneg hc hT, mul_nonneg hA hx,
    mul_nonneg hA hT, mul_nonneg hM hT, mul_nonneg hM hF, mul_nonneg hc hx,
    mul_nonneg hc hF]

lemma real_expand (g C' c b K l u F T lam lg3 : ℝ) (hl : l ≠ 0) (hc : c ≠ 0)
    (hu : u = lg3 + lam) :
    (1 + g) * (C' * ((K + 3 + u / l) * F + T) + F / c * u) + b * (F * u) =
      ((1 + g) * C' * (K + 3) + ((1 + g) * C' / l + (1 + g) / c + b) * lg3) * F +
      ((1 + g) * C' / l + (1 + g) / c + b) * (F * lam) + (1 + g) * C' * T := by
  subst hu
  field_simp
  ring

end SkipListConc.Dev.TC

namespace SkipListConc

theorem chk_theorem_C (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
        (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
        IsPromotionNoise p K μJ P ξ → ∀ δ : ℝ, 0 < δ → δ < 1 →
          P {ω | C * (entropy p σ + (σ.length : ℝ) * Real.log (1 / δ)) <
              (totalCost p ξ σ ω : ℝ)} ≤ ENNReal.ofReal δ := by
  obtain ⟨c, C', hc, hC', h47⟩ := lemma_4_7 p hp0 hp1
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  set ℓ : ℝ := Real.log (1 / p) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos hb
  set η : ℝ := (1 / 2) * Real.log (1 / (1 - p)) with hη
  have hlog1 : 0 < Real.log (1 / (1 - p)) := by
    apply Real.log_pos
    rw [one_div]; apply (one_lt_inv₀ (by linarith)).mpr; linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η < Real.log (1 / (1 - p)) := by rw [hη]; linarith
  set g : ℝ := |(Mp p η - 1) / η| with hg
  set b : ℝ := |(2 + 2 * Real.log 2 + Real.log (Mp p η) + η) / η| with hbdef
  have hg0 : 0 ≤ g := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := (1 + g) * C' / ℓ + (1 + g) / c + b with hM
  have hM0 : 0 ≤ M := by positivity
  set A : ℝ := (1 + g) * C' * (K + 3) + M * Real.log 3 with hA
  have hA0 : 0 ≤ A := by positivity
  set c1 : ℝ := (1 + g) * C' with hc1
  have hc10 : 0 ≤ c1 := by positivity
  refine ⟨A + M + c1 + 1, by positivity, ?_⟩
  intro α _ σ Ω _ P μJ ξ hξ δ hδ0 hδ1
  haveI := hξ.isProbabilityMeasure
  by_cases hF0 : σ.length = 0
  · have hσ : σ = [] := List.length_eq_zero_iff.mp hF0
    subst hσ
    have : {ω | (A + M + c1 + 1) * (entropy p ([] : List α) + (([] : List α).length : ℝ) *
        Real.log (1 / δ)) < (totalCost p ξ ([] : List α) ω : ℝ)} = ∅ := by
      ext ω; simp [totalCost, entropy]
    rw [this]; simp
  have hF : 1 ≤ σ.length := Nat.one_le_iff_ne_zero.mpr hF0
  have hFr : (1 : ℝ) ≤ σ.length := by exact_mod_cast hF
  set u : ℝ := Real.log (3 / δ) with hu
  have hlam : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hδ0).mpr hδ1.le)
  have hu_eq : u = Real.log 3 + Real.log (1 / δ) := by
    rw [hu, ← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have hu1 : 1 ≤ u := by rw [hu_eq]; linarith
  set a : ℝ := Real.logb (1 / p) (3 / δ) with ha
  have ha_eq : a = u / ℓ := by rw [ha, Real.logb]
  have ha0 : 0 ≤ a := by rw [ha_eq]; positivity
  have hlogF : 0 ≤ Real.logb (1 / p) σ.length := Real.logb_nonneg hb hFr
  set L : ℕ := ⌈(K : ℝ) + 1 + Real.logb (1 / p) σ.length + a⌉₊ with hLdef
  have hLge : (K : ℝ) + 1 + Real.logb (1 / p) σ.length + a ≤ L := Nat.le_ceil _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLlt : (L : ℝ) < K + 1 + Real.logb (1 / p) σ.length + a + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hexp : Real.exp (-u) = δ / 3 := by
    rw [hu, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  -- the three events
  have hE1 := Dev.TC.e1_bound p hp0 hp1 K hK P μJ ξ hξ σ hF δ hδ0 hδ1 L hLge
  have hE2 := h47 K hK σ P μJ ξ hξ L hL1 u (by linarith)
  have hE3 := lemma_4_12 p hp0 hp1 K hK P μJ ξ hξ σ L hL1 η hη0 hη1 u hu1
  rw [hexp] at hE2
  have hE3' : P {ω | (Mp p η - 1) / η * (Wlev p ξ σ L ω : ℝ) +
          (2 + 2 * Real.log 2 + Real.log (Mp p η) + η) / η * (σ.length : ℝ) * u <
        (Chor p ξ σ L ω : ℝ)} ≤ ENNReal.ofReal (δ / 3) := by
    rw [← hexp]; exact hE3
  obtain ⟨T, hT0, hT⟩ := Dev.TC.entropy_split p hp0 hp1 σ
  have hphi := Dev.TC.phi_bound p hp0 hp1 K σ hF a ha0 L hLlt hK
  have hsub : {ω | (A + M + c1 + 1) * (entropy p σ + (σ.length : ℝ) * Real.log (1 / δ)) <
              (totalCost p ξ σ ω : ℝ)} ⊆
      ({ω | ∃ x ∈ σ.toFinset, L < height p ξ x (σ.count x) ω} ∪
        {ω | C' * phiBench p σ L + (σ.length : ℝ) / c * u < (vertCost p ξ σ L ω : ℝ)}) ∪
      {ω | (Mp p η - 1) / η * (Wlev p ξ σ L ω : ℝ) +
          (2 + 2 * Real.log 2 + Real.log (Mp p η) + η) / η * (σ.length : ℝ) * u <
        (Chor p ξ σ L ω : ℝ)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_and, not_lt] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have hcost := eq_10 p hp0 hp1 ξ σ L hL1 ω (fun x hx => h1 x hx)
    have hW := lemma_4_13 p hp0 hp1 ξ σ L hL1 ω
    set D : ℝ := (vertCost p ξ σ L ω : ℝ) with hD
    have hD0 : 0 ≤ D := by positivity
    have hcostR : (totalCost p ξ σ ω : ℝ) ≤ D + (Chor p ξ σ L ω : ℝ) := by
      rw [hD, ← hW]; exact_mod_cast hcost
    have hWD : (Wlev p ξ σ L ω : ℝ) = D := by rw [hW]
    rw [hWD] at h3
    have hFu : 0 ≤ (σ.length : ℝ) * u := by positivity
    have hγ : (Mp p η - 1) / η * D ≤ g * D := mul_le_mul_of_nonneg_right (le_abs_self _) hD0
    have hB : (2 + 2 * Real.log 2 + Real.log (Mp p η) + η) / η * (σ.length : ℝ) * u ≤
        b * ((σ.length : ℝ) * u) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hFu
    have hTot : (totalCost p ξ σ ω : ℝ) ≤ (1 + g) * D + b * ((σ.length : ℝ) * u) := by
      linarith only [hcostR, h3, hγ, hB]
    have hDle : D ≤ C' * (((K : ℝ) + 3 + a) * σ.length + T) + (σ.length : ℝ) / c * u := by
      have : C' * phiBench p σ L ≤ C' * (((K : ℝ) + 3 + a) * σ.length + T) := by
        apply mul_le_mul_of_nonneg_left _ hC'.le
        rw [hT] at hphi; linarith only [hphi]
      linarith only [h2, this]
    have hTot2 : (totalCost p ξ σ ω : ℝ) ≤
        (1 + g) * (C' * (((K : ℝ) + 3 + a) * σ.length + T) + (σ.length : ℝ) / c * u)
          + b * ((σ.length : ℝ) * u) := by
      have := mul_le_mul_of_nonneg_left hDle (by linarith : (0 : ℝ) ≤ 1 + g)
      exact hTot.trans (add_le_add_left this _)
    -- expand
    have hFl : (σ.length : ℝ) * u = (σ.length : ℝ) * Real.log 3 +
        (σ.length : ℝ) * Real.log (1 / δ) := by rw [hu_eq]; ring
    have hau : a = u / ℓ := ha_eq
    have hexpand := Dev.TC.real_expand g C' c b K ℓ u σ.length T (Real.log (1 / δ)) (Real.log 3)
      hℓ0.ne' hc.ne' hu_eq
    rw [← hau] at hexpand
    have hfin := Dev.TC.real_fin A M c1 σ.length (Real.log (1 / δ)) T hA0 hM0 hc10 (by linarith)
      hlam hT0
    rw [← hT] at hfin
    rw [hexpand] at hTot2
    exact absurd hω (not_lt.mpr (hTot2.trans hfin))
  have hU := (measure_mono (μ := P) hsub).trans
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le (μ := P) _ _) _))
  refine hU.trans ?_
  have hsum : ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) =
      ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [← hsum]
  exact add_le_add (add_le_add hE1 hE2) hE3'

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_theorem_C := @SkipListConc.chk_theorem_C
