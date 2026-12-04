-- Prove2me | solution 2 for DynStrings.Supplement.theorem_6_1_persistent_dynamic_strings
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T21:04:55.347149+00:00
-- url     : https://prove2.me/submissions/67a287be-5fd3-4bd2-af2b-cb1b89f1b263
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f2.hex_6a.Thm_DynStrings_Supplement_persistent_wordram_dominated_costs
import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps
import Theorems.hex_ab.hex_ec.Thm_DynStrings_Supplement_lemma_11_2_collection_grammar_estimates
import Theorems.hex_a9.hex_63.Thm_DynStrings_theorem_5_1_relative_grammar_size

open DynStrings DynStrings.Supplement MeasureTheory ProbabilityTheory
open scoped ENNReal

local instance : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

private theorem lg_lower (x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem lg_mono : Monotone lg := by
  intro x y h
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity : 0 < max 2 x)
    (max_le_max_left 2 h)

private theorem maxRatio_nonneg (f : ℕ → ℕ) (N : ℕ) : 0 ≤ maxRatio f N := by
  exact (by positivity : 0 ≤ (f 1 : ℝ) / (1 : ℕ)).trans
    (Finset.le_sup' (s := Finset.Icc 1 (max 1 N)) (fun i => (f i : ℝ) / i)
      (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩))

private theorem enov_beyond (X : List ℕ) (W : Multiset (List ℕ)) {r : ℕ}
    (hr : X.length < r) : enov r X W = 0 := by
  have hz : X.length + 1 - r = 0 := by omega
  simp [enov, subs, hz]

private theorem novelty_ratio_le (X : List ℕ) (W : Multiset (List ℕ)) {r : ℕ}
    (hr : 1 ≤ r) : (enov r X W : ℝ) / r ≤ deltaRel X W := by
  by_cases h : r ≤ X.length
  · exact Finset.le_sup' (s := Finset.Icc 1 (max 1 X.length)) (fun j => (enov j X W : ℝ) / j)
      (b := r) (Finset.mem_Icc.mpr ⟨hr, h.trans (le_max_right _ _)⟩)
  · rw [enov_beyond X W (lt_of_not_ge h), Nat.cast_zero, zero_div]
    exact maxRatio_nonneg (fun r => enov r X W) X.length

private theorem lam_pos (X : List ℕ) (W : Multiset (List ℕ)) : 0 < Lam X W := by
  unfold Lam
  apply Finset.sum_pos'
  · intro j _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by positivity⟩

private theorem lam_le (X : List ℕ) (W : Multiset (List ℕ)) :
    Lam X W ≤ 3 * (1 + deltaRel X W) * lg X.length := by
  let b := lg (X.length : ℝ)
  let L := ⌈b⌉₊ + 1
  let γ := 1 + deltaRel X W
  have hb := lg_lower (X.length : ℝ)
  have hL : (L : ℝ) ≤ 3 * b := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ b by change 1 ≤ b at hb; linarith)
    dsimp [L]
    push_cast
    linarith only [hc, hb]
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith [show 0 ≤ deltaRel X W from maxRatio_nonneg (fun j => enov j X W) X.length]
  calc
    _ ≤ ∑ _p ∈ Finset.range L, γ := by
      unfold Lam
      apply Finset.sum_le_sum
      intro p _
      refine add_le_add le_rfl ?_
      exact_mod_cast novelty_ratio_le X W (r := 2 ^ p) (Nat.one_le_pow _ _ (by decide))
    _ = (L : ℝ) * γ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      change (L : ℝ) * γ ≤ 3 * γ * b
      calc
        _ ≤ (3 * b) * γ := mul_le_mul_of_nonneg_right hL hγ
        _ = _ := by ring

private theorem lg_factor_three (z : ℝ) : lg z ≤ 3 * lg (z / 3) := by
  let m := max 2 (z / 3)
  have hm : (2 : ℝ) ≤ m := le_max_left _ _
  have hz : z / 3 ≤ m := le_max_right _ _
  have hm' : 0 < m := by linarith
  have ha : max 2 z ≤ 3 * m := max_le (by linarith) (by linarith)
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (x := max 2 z)
    (by positivity) ha
  have hlog3 : Real.logb 2 (3 : ℝ) ≤ 2 := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by norm_num : 0 < (3 : ℝ)) (show (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) by norm_num)
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hle
  rw [Real.logb_mul (by norm_num) hm'.ne'] at h
  have hlg := lg_lower (z / 3)
  change Real.logb 2 (max 2 z) ≤ 3 * Real.logb 2 m
  change 1 ≤ Real.logb 2 m at hlg
  linarith only [h, hlog3, hlg]

private theorem tau_lower (m : ℝ) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    lg m ≤ tau m η := by
  have hs : 0 ≤ Real.logb 2 (1 / η) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  unfold tau
  exact le_add_of_nonneg_right (div_nonneg hs ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)))

private theorem tau_half_le (m : ℝ) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    tau m (η / 2) ≤ 2 * tau m η := by
  let b := lg m
  let s := Real.logb 2 (1 / η)
  have hb : 1 ≤ b := lg_lower m
  have hb₀ : 0 < b := by linarith
  have hs : 0 ≤ s := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  have hlog : Real.logb 2 (1 / (η / 2)) = s + 1 := by
    rw [show (1 : ℝ) / (η / 2) = (1 / η) * 2 by ring,
      Real.logb_mul (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have hden : lg (s / b) ≤ lg ((s + 1) / b) :=
    lg_mono (div_le_div_of_nonneg_right (by linarith) hb₀.le)
  have hu (z : ℝ) : 0 < lg z := (by norm_num : (0 : ℝ) < 1).trans_le (lg_lower z)
  have hfra : s / lg ((s + 1) / b) ≤ s / lg (s / b) :=
    div_le_div_of_nonneg_left hs (hu _) hden
  have hfra₁ : 1 / lg ((s + 1) / b) ≤ 1 := (div_le_iff₀ (hu _)).2 (by simpa using lg_lower ((s + 1) / b))
  have hlow : 1 ≤ tau m η := hb.trans (tau_lower m hη hη₁)
  unfold tau at *
  rw [hlog, add_div]
  change b + (s / lg ((s + 1) / b) + 1 / lg ((s + 1) / b)) ≤ 2 * (b + s / lg (s / b))
  linarith only [hfra, hfra₁, hlow]

private theorem confidence_threshold_le (X : List ℕ) (W : Multiset (List ℕ))
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    Lam X W + (1 + deltaRel X W) * Real.logb 2 (1 / η) /
        lg ((1 + deltaRel X W) * Real.logb 2 (1 / η) / Lam X W) ≤
      3 * ((1 + deltaRel X W) * tau X.length η) := by
  let Λ := Lam X W
  let γ := 1 + deltaRel X W
  let b := lg (X.length : ℝ)
  let s := Real.logb 2 (1 / η)
  have hΛ : 0 < Λ := lam_pos X W
  have hγ : 0 < γ := by dsimp [γ]; linarith [show 0 ≤ deltaRel X W from maxRatio_nonneg (fun i => enov i X W) X.length]
  have hb : 0 < b := (by norm_num : (0 : ℝ) < 1).trans_le (lg_lower _)
  have hs : 0 ≤ s := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  have hL : Λ ≤ 3 * γ * b := lam_le X W
  have hx : (s / b) / 3 ≤ γ * s / Λ := calc
    _ = γ * s / (3 * γ * b) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hγ.le hs) hΛ hL
  have hden : lg (s / b) ≤ 3 * lg (γ * s / Λ) := (lg_factor_three _).trans
    (mul_le_mul_of_nonneg_left (lg_mono hx) (by norm_num))
  have hp (x : ℝ) : 0 < lg x := (by norm_num : (0 : ℝ) < 1).trans_le (lg_lower x)
  have hf : γ * s / lg (γ * s / Λ) ≤ 3 * γ * (s / lg (s / b)) := calc
    _ = (3 * γ * s) / (3 * lg (γ * s / Λ)) := by ring
    _ ≤ (3 * γ * s) / lg (s / b) := div_le_div_of_nonneg_left (by positivity) (hp _) hden
    _ = _ := by ring
  change Λ + γ * s / lg (γ * s / Λ) ≤ 3 * (γ * (b + s / lg (s / b)))
  exact (add_le_add hL hf).trans (by ring_nf; rfl)

private theorem coarse_relative_bound :
    ∃ B : ℝ, 0 < B ∧
      ∀ (X : List ℕ) (W : Multiset (List ℕ)) (ord : ℕ → Coins → StrSym ℕ → StrSym ℕ → Prop),
        X ≠ [] → IsRandomOrders coinLaw ord → ∀ η : ℝ, 0 < η → η < 1 →
          coinLaw {ω | ENNReal.ofReal (B * ((1 + deltaRel X W) * tau X.length η)) <
            (Grel (fun k => ord k ω) X W : ENNReal)} ≤ ENNReal.ofReal η := by
  obtain ⟨_, _, C, _, _, hC, h⟩ := theorem_5_1_relative_grammar_size
  refine ⟨3 * C, by positivity, ?_⟩
  intro X W ord hX ho η hη hη₁
  have hth := mul_le_mul_of_nonneg_left (confidence_threshold_le X W hη hη₁) hC.le
  rw [← mul_assoc, show C * 3 = 3 * C by ring] at hth
  refine (measure_mono ?_).trans ((h ℕ X W Coins coinLaw ord hX ho).2 η hη hη₁)
  intro ω hw
  change ENNReal.ofReal _ < (Grel (fun k => ord k ω) X W : ENNReal) at hw
  have hbad := (ENNReal.ofReal_le_ofReal hth).trans_lt hw
  change _ < ((Grel (fun k => ord k ω) X W : ℕ) : ℝ)
  rw [← ENNReal.ofReal_natCast] at hbad
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp hbad).1

private theorem collnonempty (σ : List Op) (s : ℕ) : ∀ Z ∈ coll σ s, Z ≠ [] := by
  classical
  intro Z hZ
  change Z ∈ (liveRefs σ s).map (str σ) at hZ
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hZ
  unfold liveRefs at hr
  exact (of_decide_eq_true (List.mem_filter.mp hr).2).1

private theorem sigmaColl_le_length (W : Multiset (List ℕ)) :
    sigmaColl W ≤ LColl W := by
  have hloc (S : List ℕ) : (subs 1 S).card ≤ S.length := by
    have h := List.toFinset_card_le ((List.range (S.length + 1 - 1)).map
      fun i => frag S i (i + 1))
    simpa [subs] using h
  calc
    _ ≤ ∑ Z ∈ W.toFinset, (subs 1 Z).card := Finset.card_biUnion_le
    _ ≤ ∑ Z ∈ W.toFinset, (Z.length + 1) := by
      apply Finset.sum_le_sum
      intro Z _
      exact (hloc Z).trans (by omega)
    _ ≤ _ := by
      rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, LColl]
      have hm := Multiset.map_le_map (f := fun Z => Z.length + 1) (Multiset.dedup_le W)
      obtain ⟨extra, he⟩ := exists_add_of_le hm
      rw [he, Multiset.sum_add]
      omega

private theorem deltaColl_nonneg (W : Multiset (List ℕ)) : 0 ≤ deltaColl W :=
  maxRatio_nonneg _ _

private theorem DColl_nonneg (W : Multiset (List ℕ)) : 0 ≤ DColl W := by
  unfold DColl
  split
  · exact le_rfl
  · exact mul_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
      ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _))

private theorem DColl_tau (W : Multiset (List ℕ)) (hW : ∀ Z ∈ W, Z ≠ [])
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    DColl W ≤ (deltaColl W + (W.card : ℝ)) * tau (LColl W) η := by
  have hδ := deltaColl_nonneg W
  have hq : 0 ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ tau (LColl W) η :=
    (by norm_num : 0 ≤ (1 : ℝ)).trans ((lg_lower _).trans (tau_lower _ hη hη₁))
  by_cases he : W = 0
  · rw [DColl, if_pos he]
    positivity
  have hqpos : (1 : ℝ) ≤ W.card := by exact_mod_cast Multiset.card_pos.mpr he
  have hΔ₁ : 1 ≤ DeltaColl W := hqpos.trans (le_max_left _ _)
  have hΔ₀ : 0 < DeltaColl W := (by norm_num : (0 : ℝ) < 1).trans_le hΔ₁
  obtain ⟨Z, hZ⟩ := Multiset.exists_mem_of_ne_zero he
  have hZpos := List.length_pos_of_ne_nil (hW Z hZ)
  have hmem : Z.length + 1 ∈ W.map (fun T => T.length + 1) := Multiset.mem_map.mpr ⟨Z, hZ, rfl⟩
  have hlength : Z.length + 1 ≤ LColl W := Multiset.le_sum_of_mem hmem
  have hL : 2 ≤ LColl W := by omega
  have hL' : (2 : ℝ) ≤ LColl W := by exact_mod_cast hL
  have hlogL : 1 ≤ Real.logb 2 (LColl W) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL'
  have hslog : Real.logb 2 (sigmaColl W) ≤ Real.logb 2 (LColl W) := by
    by_cases hz : sigmaColl W = 0
    · rw [hz, Nat.cast_zero, Real.logb_zero]
      linarith
    · exact Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast sigmaColl_le_length W)
  have hlogprod : Real.logb 2 (LColl W) ≤ DeltaColl W * Real.logb 2 (LColl W) :=
    le_mul_of_one_le_left (by linarith) hΔ₁
  have hlogpos : 0 < Real.logb 2 (LColl W) := by linarith
  have hratio : (LColl W : ℝ) * Real.logb 2 (sigmaColl W) /
        (DeltaColl W * Real.logb 2 (LColl W)) ≤ LColl W := by
    apply (div_le_iff₀ (mul_pos hΔ₀ hlogpos)).2
    exact mul_le_mul_of_nonneg_left (hslog.trans hlogprod) (Nat.cast_nonneg _)
  have hmax : DeltaColl W ≤ deltaColl W + W.card :=
    max_le (le_add_of_nonneg_left hδ) (le_add_of_nonneg_right hq)
  rw [DColl, if_neg he]
  exact mul_le_mul hmax ((lg_mono hratio).trans (tau_lower _ hη hη₁))
    ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)) (add_nonneg hδ hq)

private theorem empty_Grel (lt : ℕ → StrSym ℕ → StrSym ℕ → Prop) (W : Multiset (List ℕ)) :
    Grel lt [] W = 0 := by
  have hl (k : ℕ) : level lt [] k = [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [level, ih, DynStrings.round]
      split
      · simp [runRound, List.splitBy]
      · simp [blockRound, blockIntervals, cuts, IsCut, List.range_succ]
  simp [Grel, excl, grammar, hl, StrSym.symsL]

private theorem timeBound_nonneg (σ : List Op) (s : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (o : Op) : 0 ≤ timeBound σ s η o := by
  have ht (m : ℝ) : 0 ≤ tau m η :=
    (by norm_num : (0 : ℝ) ≤ 1).trans ((lg_lower m).trans (tau_lower m hη hη₁))
  cases o <;> simp only [timeBound]
  · exact add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (ht _))
  · exact ht _
  · exact ht _
  · apply mul_nonneg _ (ht _)
    exact add_nonneg (by norm_num) (maxRatio_nonneg _ _)
  · positivity
  · norm_num
  · exact ht _
  · exact ht _

private theorem budget_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ENNReal) {η M L R U : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hbudget : M * L + M * R ≤ U)
    (h₁ : μ {ω | ENNReal.ofReal (M * L) + ENNReal.ofReal M * g ω < f ω} ≤ ENNReal.ofReal (η / 2))
    (h₂ : μ {ω | ENNReal.ofReal R < g ω} ≤ ENNReal.ofReal (η / 2)) :
    μ {ω | ENNReal.ofReal U < f ω} ≤ ENNReal.ofReal η := by
  let E₁ := {ω | ENNReal.ofReal (M * L) + ENNReal.ofReal M * g ω < f ω}
  let E₂ := {ω | ENNReal.ofReal R < g ω}
  have hsubset : {ω | ENNReal.ofReal U < f ω} ⊆ E₁ ∪ E₂ := by
    intro ω hw
    rcases lt_or_ge (ENNReal.ofReal R) (g ω) with h | h
    · exact Or.inr h
    · apply Or.inl
      have he : ENNReal.ofReal (M * L) + ENNReal.ofReal M * g ω ≤ ENNReal.ofReal U := calc
        _ ≤ ENNReal.ofReal (M * L) + ENNReal.ofReal M * ENNReal.ofReal R :=
          by gcongr
        _ = ENNReal.ofReal (M * L + M * R) := by
          rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_add (mul_nonneg hM hL) (mul_nonneg hM hR)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget
      exact he.trans_lt hw
  calc
    _ ≤ μ (E₁ ∪ E₂) := measure_mono hsubset
    _ ≤ μ E₁ + μ E₂ := measure_union_le E₁ E₂
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h₁ h₂
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem space_budget_cast {A D z : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hz : 0 ≤ z) :
    ENNReal.ofReal A * (1 + ENNReal.ofReal D + ENNReal.ofReal z) =
      ENNReal.ofReal (A * (1 + D + z)) := by
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_add (by positivity) hz, ENNReal.ofReal_add zero_le_one hD]
  simp

private theorem resident_expectation {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ENNReal)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hpoint : ∀ ω, f ω ≤ ENNReal.ofReal A * (1 + ENNReal.ofReal D + g ω))
    (hgram : (∫⁻ ω, g ω ∂μ) ≤ ENNReal.ofReal (B * D)) :
    (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal (A * (1 + B) * (1 + D)) := by
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal A * (1 + ENNReal.ofReal D + g ω) ∂μ := lintegral_mono hpoint
    _ = ENNReal.ofReal A * (1 + ENNReal.ofReal D + ∫⁻ ω, g ω ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
      simp
    _ ≤ ENNReal.ofReal A * (1 + ENNReal.ofReal D + ENNReal.ofReal (B * D)) :=
      by gcongr
    _ = ENNReal.ofReal (A * (1 + D + B * D)) := space_budget_cast hA hD (mul_nonneg hB hD)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg hA hB])

private theorem resident_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ENNReal)
    {A B D T K η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hDT : D ≤ T) (hK : A * (1 + B) ≤ K)
    (hpoint : ∀ ω, f ω ≤ ENNReal.ofReal A * (1 + ENNReal.ofReal D + g ω))
    (hgram : μ {ω | ENNReal.ofReal (B * T) < g ω} ≤ ENNReal.ofReal η) :
    μ {ω | ENNReal.ofReal (K * (1 + T)) < f ω} ≤ ENNReal.ofReal η := by
  refine (measure_mono ?_).trans hgram
  intro ω hw
  by_contra! hn
  have hb : g ω ≤ ENNReal.ofReal (B * T) := by simpa using hn
  have hupper : f ω ≤ ENNReal.ofReal (K * (1 + T)) := calc
    _ ≤ ENNReal.ofReal A * (1 + ENNReal.ofReal D + g ω) := hpoint ω
    _ ≤ ENNReal.ofReal A * (1 + ENNReal.ofReal D + ENNReal.ofReal (B * T)) :=
      by gcongr
    _ = ENNReal.ofReal (A * (1 + D + B * T)) := space_budget_cast hA hD (mul_nonneg hB hT)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
      _ ≤ A * (1 + T + B * T) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hDT) le_rfl) hA
      _ ≤ A * (1 + B) * (1 + T) := by nlinarith only [mul_nonneg hA hB]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity))
  exact (not_lt_of_ge hupper) hw

private def LawDominated {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ENNReal) : Prop :=
  AEMeasurable f μ ∧ AEMeasurable g μ ∧
    μ.map f ≤ (4 : ENNReal) • μ.map g

private theorem LawDominated.integral_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ENNReal} (h : LawDominated μ f g) :
    (∫⁻ ω, f ω ∂μ) ≤ 4 * (∫⁻ ω, g ω ∂μ) := by
  have hf := lintegral_map' (μ := μ) (f := id) (g := f) measurable_id.aemeasurable h.1
  have hg := lintegral_map' (μ := μ) (f := id) (g := g) measurable_id.aemeasurable h.2.1
  change (∫⁻ ω, f ω ∂μ) ≤ 4 * (∫⁻ ω, g ω ∂μ)
  rw [← show (∫⁻ a, id a ∂μ.map f) = (∫⁻ ω, f ω ∂μ) from hf,
    ← show (∫⁻ a, id a ∂μ.map g) = (∫⁻ ω, g ω ∂μ) from hg]
  change _ ≤ (4 : ENNReal) • (∫⁻ a, id a ∂μ.map g)
  rw [← lintegral_smul_measure]
  exact lintegral_mono' h.2.2 le_rfl

private theorem LawDominated.tail_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ENNReal} (h : LawDominated μ f g) (t : ENNReal) :
    μ {ω | t < f ω} ≤ 4 * μ {ω | t < g ω} := by
  have hh := Measure.le_iff'.mp h.2.2 (Set.Ioi t)
  rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable h.1 measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable h.2.1 measurableSet_Ioi] at hh
  exact hh

private theorem tau_fourth_le (m : ℝ) {η : ℝ} (hp : 0 < η) (hη : η < 1) :
    tau m (η / 4) ≤ 4 * tau m η := by
  have h₁ := tau_half_le m (η := η / 2) (by positivity) (by linarith)
  rw [show η / 2 / 2 = η / 4 by ring] at h₁
  linarith only [h₁, tau_half_le m hp hη]

private theorem tau_eighth_le (m : ℝ) {η : ℝ} (hp : 0 < η) (hη : η < 1) :
    tau m (η / 8) ≤ 8 * tau m η := by
  have h₁ := tau_half_le m (η := η / 4) (by positivity) (by linarith)
  rw [show η / 4 / 2 = η / 8 by ring] at h₁
  linarith only [h₁, tau_fourth_le m hp hη]

private theorem four_mul_ofReal {x : ℝ} (hx : 0 ≤ x) :
    4 * ENNReal.ofReal x = ENNReal.ofReal (4 * x) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- The conclusion of Theorem 6.1 follows if the two execution-specific grammar charges
have laws dominated by four times the ideal laws. -/
private theorem persistent_of_dominated_machine (hMachine :
    ∃ D : DataStructure,
      (∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ ω : Coins,
          (initState D junk ω).isSome ∧
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o) ∧
      IsRandomOrders coinLaw (fun k ω => D.orders ω k) ∧
      (∃ A : ℝ, 0 < A ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ s ≤ σ.length,
            AEMeasurable (fun ω => resident D junk σ ω s) coinLaw ∧
            ∃ g : Coins → ENNReal,
              LawDominated coinLaw g (fun ω => (unionSize D σ s ω : ENNReal)) ∧
              ∀ ω, resident D junk σ ω s ≤
                ENNReal.ofReal A * (1 + ENNReal.ofReal (DColl (coll σ s)) + g ω)) ∧
      ∀ C : ℝ, 1 ≤ C → ∃ M : ℝ, 0 < M ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
            ∀ (s : ℕ) (o : Op), σ[s]? = some o →
              ((∀ x, o = .delete x →
                ∃ g : Coins → ENNReal,
                  LawDominated coinLaw g (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal)) ∧
                  coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) + ENNReal.ofReal M * g ω <
                    max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤
                    ENNReal.ofReal (η / 2)) ∧
              ((∀ x, o ≠ .delete x) →
                coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) <
                  max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal η) ∧
              (∀ x, o = .get x → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal (M * (1 + (str σ x).length)) ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal (M * lg (str σ x).length)) ∧
              (∀ x y, o = .equal x y → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal M ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal M))) :
    ∃ D : DataStructure,
      (∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ ω : Coins,
          (initState D junk ω).isSome ∧
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o) ∧
      IsRandomOrders coinLaw (fun k ω => D.orders ω k) ∧
      (∃ K₀ : ℝ, 0 < K₀ ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ s ≤ σ.length,
            (AEMeasurable (fun ω => (unionSize D σ s ω : ENNReal)) coinLaw ∧
              ∫⁻ ω, (unionSize D σ s ω : ENNReal) ∂coinLaw ≤
                ENNReal.ofReal (K₀ * DColl (coll σ s))) ∧
            (AEMeasurable (fun ω => resident D junk σ ω s) coinLaw ∧
              ∫⁻ ω, resident D junk σ ω s ∂coinLaw ≤
                ENNReal.ofReal (K₀ * (1 + DColl (coll σ s))))) ∧
      ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
            (∀ (s : ℕ) (o : Op), σ[s]? = some o →
              coinLaw {ω | ENNReal.ofReal (K * timeBound σ s η o) < opTime D junk σ ω s} ≤
                ENNReal.ofReal η ∧
              coinLaw {ω | ENNReal.ofReal (K * timeBound σ s η o) < opTransient D junk σ ω s} ≤
                ENNReal.ofReal η ∧
              (∀ x, o = .get x → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal (K * (1 + (str σ x).length)) ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal (K * lg (str σ x).length)) ∧
              (∀ x y, o = .equal x y → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal K ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal K)) ∧
            ∀ s ≤ σ.length,
              coinLaw {ω | ENNReal.ofReal (K * (1 + (deltaColl (coll σ s) +
                  (Multiset.card (coll σ s) : ℝ)) * tau (LColl (coll σ s)) η)) <
                resident D junk σ ω s} ≤ ENNReal.ofReal η := by
  obtain ⟨D, hcorrect, horders, ⟨A, hA, hresident⟩, hwork⟩ := hMachine
  obtain ⟨B, hB, hcollection⟩ := lemma_11_2_collection_grammar_estimates
  obtain ⟨R, hR, hrelative⟩ := coarse_relative_bound
  let ord (k : ℕ) (ω : Coins) := D.orders ω k
  let K₀ := max B (A * (1 + 4 * B))
  have hgram (σ : List Op) (s : ℕ) :
      AEMeasurable (fun ω => (unionSize D σ s ω : ENNReal)) coinLaw ∧
        (∫⁻ ω, (unionSize D σ s ω : ENNReal) ∂coinLaw) ≤ ENNReal.ofReal (B * DColl (coll σ s)) ∧
        ∀ η : ℝ, 0 < η → η < 1 →
          coinLaw {ω | ENNReal.ofReal (B * ((deltaColl (coll σ s) + ((coll σ s).card : ℝ)) *
              tau (LColl (coll σ s)) η)) < (unionSize D σ s ω : ENNReal)} ≤ ENNReal.ofReal η :=
    hcollection Coins coinLaw ord horders (coll σ s) (collnonempty σ s)
  refine ⟨D, hcorrect, horders, ⟨K₀, hB.trans_le (le_max_left _ _), ?_⟩, ?_⟩
  · intro w hw junk σ hσ ha s hs
    obtain ⟨hm, g, hdist, hpoint⟩ := hresident w hw junk σ hσ ha s hs
    have h := hgram σ s
    have hd := DColl_nonneg (coll σ s)
    refine ⟨⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))⟩, hm, ?_⟩
    have hdExp : (∫⁻ ω, g ω ∂coinLaw) ≤ ENNReal.ofReal ((4 * B) * DColl (coll σ s)) :=
      calc
        _ ≤ 4 * (∫⁻ ω, (unionSize D σ s ω : ENNReal) ∂coinLaw) := hdist.integral_le
        _ ≤ 4 * ENNReal.ofReal (B * DColl (coll σ s)) := by gcongr; exact h.2.1
        _ = _ := by rw [four_mul_ofReal (mul_nonneg hB.le hd), mul_assoc]
    exact (resident_expectation coinLaw (fun ω => resident D junk σ ω s)
      g hA.le (by positivity : 0 ≤ 4 * B) hd hpoint hdExp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · intro C hC
    obtain ⟨M, hM, hMw⟩ := hwork C hC
    let K := max (A * (1 + 4 * B)) (M * (1 + 8 * R))
    have hMK : M ≤ K :=
      (le_mul_of_one_le_right hM.le (by linarith only [hR])).trans (le_max_right _ _)
    refine ⟨K, hM.trans_le hMK, ?_⟩
    intro w hw junk σ hσ ha η hη hη₁
    have hη₀ : 0 < η := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hη
    refine ⟨?_, ?_⟩
    · intro s o ho
      obtain ⟨hd, hn, hg, he⟩ := hMw w hw junk σ hσ ha η hη hη₁ s o ho
      have hT := timeBound_nonneg σ s hη₀ hη₁ o
      have htime : coinLaw {ω | ENNReal.ofReal (K * timeBound σ s η o) <
          max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal η := by
        by_cases hx : ∃ x, o = .delete x
        · obtain ⟨x, rfl⟩ := hx
          obtain ⟨g, hdist, hdel⟩ := hd x rfl
          let X := str σ x
          let W := coll σ (s + 1)
          have hRbound : coinLaw {ω | ENNReal.ofReal (8 * R * timeBound σ s η (.delete x)) <
              (Grel (D.orders ω) X W : ENNReal)} ≤ ENNReal.ofReal (η / 8) := by
            by_cases hX : X = []
            · have he' : {ω | ENNReal.ofReal (8 * R * timeBound σ s η (.delete x)) <
                  (Grel (D.orders ω) X W : ENNReal)} = ∅ := by
                ext ω
                simp [hX, empty_Grel]
              simp [he']
            · have hγ : 0 ≤ 1 + deltaRel X W :=
                add_nonneg zero_le_one (maxRatio_nonneg _ _)
              have hth : R * ((1 + deltaRel X W) * tau X.length (η / 8)) ≤
                  8 * R * timeBound σ s η (.delete x) := calc
                _ ≤ R * ((1 + deltaRel X W) * (8 * tau X.length η)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (tau_eighth_le X.length hη₀ hη₁) hγ) hR.le
                _ = _ := by change _ = 8 * R * ((1 + deltaRel X W) * tau X.length η); ring
              exact (measure_mono (fun ω hω => (ENNReal.ofReal_le_ofReal hth).trans_lt hω)).trans
                (hrelative X W ord hX horders (η / 8) (by positivity) (by linarith))
          have hh : M * timeBound σ s η (.delete x) + M * (8 * R * timeBound σ s η (.delete x)) ≤
              K * timeBound σ s η (.delete x) := calc
            _ = (M * (1 + 8 * R)) * timeBound σ s η (.delete x) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hT
          have hdist' : coinLaw {ω | ENNReal.ofReal (8 * R * timeBound σ s η (.delete x)) < g ω}
              ≤ ENNReal.ofReal (η / 2) := calc
            _ ≤ _ := hdist.tail_le _
            _ ≤ 4 * ENNReal.ofReal (η / 8) := by gcongr
            _ = _ := by rw [four_mul_ofReal (by positivity)]; congr 1; ring
          exact budget_union coinLaw _ g hη₀.le hM.le hT (by positivity) hh hdel hdist'
        · have hth := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMK hT)
          exact (measure_mono (fun ω hω => hth.trans_lt hω)).trans (hn (fun x he => hx ⟨x, he⟩))
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (measure_mono ?_).trans htime
        intro ω hω
        have hω' : ENNReal.ofReal (K * timeBound σ s η o) < opTime D junk σ ω s := hω
        exact hω'.trans_le (le_max_left _ _)
      · refine (measure_mono ?_).trans htime
        intro ω hω
        have hω' : ENNReal.ofReal (K * timeBound σ s η o) < opTransient D junk σ ω s := hω
        exact hω'.trans_le (le_max_right _ _)
      · intro x hx ω
        obtain ⟨ht, hs⟩ := hg x hx ω
        exact ⟨ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMK (by positivity))),
          hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMK
            ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _))))⟩
      · intro x y hxy ω
        obtain ⟨ht, hs⟩ := he x y hxy ω
        exact ⟨ht.trans (ENNReal.ofReal_le_ofReal hMK), hs.trans (ENNReal.ofReal_le_ofReal hMK)⟩
    · intro s hs
      let W := coll σ s
      have hD := DColl_nonneg W
      have hT : 0 ≤ (deltaColl W + (W.card : ℝ)) * tau (LColl W) η := by
        have hτ := (lg_lower (LColl W)).trans (tau_lower (LColl W) hη₀ hη₁)
        have hδ := deltaColl_nonneg W
        positivity
      obtain ⟨_, g, hdist, hpoint⟩ := hresident w hw junk σ hσ ha s hs
      let T := (deltaColl W + (W.card : ℝ)) * tau (LColl W) η
      have hδq : 0 ≤ deltaColl W + (W.card : ℝ) :=
        add_nonneg (deltaColl_nonneg W) (Nat.cast_nonneg _)
      have hth : B * ((deltaColl W + (W.card : ℝ)) * tau (LColl W) (η / 4)) ≤ (4 * B) * T := calc
        _ ≤ B * ((deltaColl W + (W.card : ℝ)) * (4 * tau (LColl W) η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tau_fourth_le _ hη₀ hη₁) hδq) hB.le
        _ = _ := by dsimp [T]; ring
      have hideal : coinLaw {ω | ENNReal.ofReal ((4 * B) * T) <
          (unionSize D σ s ω : ENNReal)} ≤ ENNReal.ofReal (η / 4) :=
        (measure_mono (fun ω hw => (ENNReal.ofReal_le_ofReal hth).trans_lt hw)).trans
          ((hgram σ s).2.2 (η / 4) (by positivity) (by linarith))
      have hactual : coinLaw {ω | ENNReal.ofReal ((4 * B) * T) < g ω} ≤ ENNReal.ofReal η := calc
        _ ≤ _ := hdist.tail_le _
        _ ≤ 4 * ENNReal.ofReal (η / 4) := by gcongr
        _ = _ := by rw [four_mul_ofReal (by positivity)]; congr 1; ring
      exact resident_tail coinLaw (fun ω => resident D junk σ ω s) g hA.le (by positivity : 0 ≤ 4 * B)
        hD hT (DColl_tau W (collnonempty σ s) hη₀ hη₁) (le_max_left _ _) hpoint hactual

theorem solution :
    ∃ D : DataStructure,
      (∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ ω : Coins,
          (initState D junk ω).isSome ∧
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o) ∧
      IsRandomOrders coinLaw (fun k ω => D.orders ω k) ∧
      (∃ K₀ : ℝ, 0 < K₀ ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ s ≤ σ.length,
            (AEMeasurable (fun ω => (unionSize D σ s ω : ENNReal)) coinLaw ∧
              ∫⁻ ω, (unionSize D σ s ω : ENNReal) ∂coinLaw ≤
                ENNReal.ofReal (K₀ * DColl (coll σ s))) ∧
            (AEMeasurable (fun ω => resident D junk σ ω s) coinLaw ∧
              ∫⁻ ω, resident D junk σ ω s ∂coinLaw ≤
                ENNReal.ofReal (K₀ * (1 + DColl (coll σ s))))) ∧
      ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
            (∀ (s : ℕ) (o : Op), σ[s]? = some o →
              coinLaw {ω | ENNReal.ofReal (K * timeBound σ s η o) < opTime D junk σ ω s} ≤
                ENNReal.ofReal η ∧
              coinLaw {ω | ENNReal.ofReal (K * timeBound σ s η o) < opTransient D junk σ ω s} ≤
                ENNReal.ofReal η ∧
              (∀ x, o = .get x → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal (K * (1 + (str σ x).length)) ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal (K * lg (str σ x).length)) ∧
              (∀ x y, o = .equal x y → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal K ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal K)) ∧
            ∀ s ≤ σ.length,
              coinLaw {ω | ENNReal.ofReal (K * (1 + (deltaColl (coll σ s) +
                  (Multiset.card (coll σ s) : ℝ)) * tau (LColl (coll σ s)) η)) <
                resident D junk σ ω s} ≤ ENNReal.ofReal η := by
  exact persistent_of_dominated_machine persistent_wordram_dominated_costs
