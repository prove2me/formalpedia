-- Prove2me | solution 1 for RecGaussColoring.Main.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:56:53.975132+00:00
-- url     : https://prove2.me/submissions/8b4bf0e2-8b37-40f9-9dcb-bcf90f137f94
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7d.hex_83.Thm_RecGaussColoring_Main_theorem_1_5
import Theorems.hex_59.hex_79.Thm_RecGaussColoring_Main_theorem_B_1
import Theorems.hex_4e.hex_71.Thm_RecGaussColoring_Main_theorem_B_2

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RGCMainSketch
open RecGaussColoring.Main

theorem randSolves_mono {α : Type*} {enc : α → List ℤ} {size : α → ℕ} {Dom Dom' : α → Prop}
    {nvars : α → ℕ} {Feas : α → Prop} {Good Good' : α → List ℤ → Prop}
    (h : CongruencyTU.RandSolves enc size Dom nvars Feas Good)
    (hD : ∀ a, Dom' a → Dom a) (hG : ∀ a out, Dom' a → Good a out → Good' a out) :
    CongruencyTU.RandSolves enc size Dom' nvars Feas Good' := by
  obtain ⟨P, p, q, hP⟩ := h
  refine ⟨P, p, q, fun a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP a (hD a ha)
  refine ⟨h1, h2, fun hf => (h3 hf).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun c hc => by
    simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, hG a _ ha hc.2⟩)

theorem detSolves_mono {α : Type*} {enc : α → List ℤ} {size : α → ℕ} {Dom Dom' : α → Prop}
    {Good Good' : α → List ℤ → Prop}
    (h : CongruencyTU.DetSolves enc size Dom Good)
    (hD : ∀ a, Dom' a → Dom a) (hG : ∀ a out, Dom' a → Good a out → Good' a out) :
    CongruencyTU.DetSolves enc size Dom' Good' := by
  obtain ⟨P, p, q, hP⟩ := h
  exact ⟨P, p, q, fun a ha => ⟨(hP a (hD a ha)).1, hG a _ ha (hP a (hD a ha)).2⟩⟩

theorem isProgress_mono {C f C' f' : ℝ} (I : Graph3) (out : List ℤ)
    (hle : C * f ≤ C' * f') (h : IsProgress C f I out) : IsProgress C' f' I out := by
  rcases h with ⟨pl, rfl, S, hS, hI, hn⟩ | ⟨pl, S, rfl, hS, hI, hne, hN⟩ | h3
  · left
    refine ⟨pl, rfl, S, hS, hI, hn.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · right; left
    refine ⟨pl, S, rfl, hS, hI, hne, hN.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · right; right; exact h3

lemma alpha_eq (c : ℝ) (hc : 0 ≤ c) : (1 - sparseExponent c) / 2 = 1 / (5 + 3 * c) := by
  unfold sparseExponent
  have : (0:ℝ) < 5 + 3 * c := by linarith
  field_simp
  ring

lemma colorExponent_eq : colorExponent = 1 / (5 + 3 * cDagger) := by
  unfold colorExponent cDagger
  have h97 : Real.sqrt 97 ^ 2 = 97 := Real.sq_sqrt (by norm_num)
  have hs : (0:ℝ) < Real.sqrt 97 := by positivity
  have h1 : (0:ℝ) < 13 + Real.sqrt 97 := by linarith
  rw [eq_div_iff (by nlinarith)]
  field_simp
  nlinarith

lemma cDagger_pos : 0 < cDagger := by
  unfold cDagger
  have : (7:ℝ) < Real.sqrt 97 := by
    rw [show (7:ℝ) = Real.sqrt 49 by rw [show (49:ℝ) = 7^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- choose `c ∈ (0, c†)` with `1/(5+3c) < colorExponent + ε`. -/
lemma exists_c (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < cDagger ∧ 1 / (5 + 3 * c) < colorExponent + ε := by
  have hcont : ContinuousAt (fun c : ℝ => 1 / (5 + 3 * c)) cDagger := by
    have : (5 + 3 * cDagger) ≠ 0 := by linarith [cDagger_pos]
    fun_prop (disch := exact this)
  have hev : ∀ᶠ c in 𝓝 cDagger, 1 / (5 + 3 * c) < colorExponent + ε := by
    apply hcont.eventually (gt_mem_nhds _)
    rw [colorExponent_eq]; linarith
  have hlt : ∀ᶠ c in 𝓝[<] cDagger, 0 < c ∧ 1 / (5 + 3 * c) < colorExponent + ε := by
    have h0 : ∀ᶠ c in 𝓝 cDagger, 0 < c := lt_mem_nhds cDagger_pos
    exact nhdsWithin_le_nhds (h0.and hev)
  obtain ⟨c, ⟨hc0, hc1⟩, hcl⟩ := (hlt.and self_mem_nhdsWithin).exists
  exact ⟨c, hc0, hcl, hc1⟩

/-- `log(n+2)^k ≤ K n^δ` for `n ≥ 1`. -/
lemma log_pow_le (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → (Real.log ((n:ℝ) + 2)) ^ k ≤ K * (n:ℝ) ^ δ := by
  have h1 : (fun x : ℝ => Real.log x ^ k) =o[atTop] (fun x => x ^ δ) :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ |>.congr_left (fun x => by
      simp [Real.rpow_natCast])
  have h2 : (fun x : ℝ => Real.log (x + 2) ^ k) =o[atTop] (fun x => (x+2) ^ δ) :=
    h1.comp_tendsto (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have h3 : (fun x : ℝ => (x + 2) ^ δ) =O[atTop] (fun x => x ^ δ) := by
    apply Asymptotics.IsBigO.of_bound (3 ^ δ)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (x + 2) ^ δ ≤ (3 * x) ^ δ := Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
      _ = 3 ^ δ * x ^ δ := Real.mul_rpow (by norm_num) (by linarith)
  have h4 := (h2.trans_isBigO h3).bound one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 h4
  -- finitely many small n
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n : ℕ, n ≤ ⌈N⌉₊ → (Real.log ((n:ℝ) + 2)) ^ k ≤ M :=
    ⟨∑ n ∈ Finset.range (⌈N⌉₊ + 1), |Real.log ((n:ℝ) + 2) ^ k|, fun n hn => by
      have : n ∈ Finset.range (⌈N⌉₊ + 1) := Finset.mem_range.2 (by omega)
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n : ℕ => |Real.log ((n:ℝ) + 2) ^ k|)
        (fun _ _ => abs_nonneg _) this)⟩
  refine ⟨max M 1 + 1, by positivity, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ (n:ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
  by_cases hnN : n ≤ ⌈N⌉₊
  · calc _ ≤ M := hM n hnN
      _ ≤ (max M 1 + 1) * 1 := by linarith [le_max_left M 1]
      _ ≤ _ := by gcongr
  · have hx : N ≤ (n:ℝ) := by
      have := Nat.lt_of_not_le hnN
      exact (Nat.le_ceil N).trans (by exact_mod_cast this.le)
    have := hN n hx
    have hl : 0 ≤ Real.log ((n:ℝ)+2) ^ k := pow_nonneg (Real.log_nonneg (by linarith)) _
    simp only [Real.norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] at this
    calc _ ≤ 1 * (n:ℝ) ^ δ := this
      _ ≤ _ := by gcongr; linarith [le_max_right M 1]

end RGCMainSketch

open RGCMainSketch RecGaussColoring.Main in
theorem solution (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 < C ∧
    CongruencyTU.RandSolves encGraph graphSize ThreeColorable graphSize (fun _ => True)
      (fun I out => GoodColoring I out (C*(I.n : ℝ)^(colorExponent+ε))) := by
  obtain ⟨c, hc0, hcD, hcε⟩ := exists_c ε hε
  set α := 1 / (5 + 3 * c) with hαdef
  set β := sparseExponent c with hβdef
  have h53 : (0:ℝ) < 5 + 3 * c := by linarith
  have hα0 : 0 < α := by positivity
  have hα5 : α ≤ 1/5 := by rw [hαdef, div_le_div_iff₀ h53 (by norm_num)]; linarith
  set θ := (α + min (colorExponent + ε) (1/2)) / 2 with hθdef
  have hm1 : α < min (colorExponent + ε) (1/2) := lt_min hcε (by linarith)
  have hαθ : α < θ := by rw [hθdef]; linarith
  have hθε : θ < colorExponent + ε := by
    have := min_le_left (colorExponent + ε) (1/2); rw [hθdef]; linarith
  have hθ1 : θ < 1 := by
    have := min_le_right (colorExponent + ε) (1/2); rw [hθdef]; linarith
  have hθ0 : 0 < θ := by linarith
  have hβ0 : 0 < β := by rw [hβdef]; unfold sparseExponent; positivity
  have hβ1 : β < 1 := by
    rw [hβdef]; unfold sparseExponent; rw [div_lt_one h53]; linarith
  have hβh : 1/2 < β := by
    rw [hβdef]; unfold sparseExponent; rw [lt_div_iff₀ h53]; linarith
  have hβα : (1 - β) / 2 = α := alpha_eq c hc0.le
  obtain ⟨C₁, hC₁, n₁, h15⟩ := theorem_1_5 c hc0 hcD
  obtain ⟨g, hg, C₂, hC₂, hB1⟩ := theorem_B_1
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 ((hg.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0:ℝ) < θ - α by linarith)))
  set n₀ := max n₁ (max n₂ 2) with hn₀
  set C := 1 / C₁ + C₂ with hCdef
  have hC : 0 < C := by positivity
  have hsparse : CongruencyTU.RandSolves encGraph graphSize (SparseDomain β n₀)
      graphSize (fun _ => True) (fun I out => IsProgressP1 C (softPower θ 0 I.n) I out) := by
    refine randSolves_mono h15 (fun I hI => ⟨hI.1, hI.2.1, le_trans (le_max_left _ _) hI.2.2⟩) ?_
    rintro I out ⟨-, -, hn⟩ ⟨S, hS, hInd, hcard⟩
    refine ⟨S, hS, hInd, ?_⟩
    have hn1 : (1:ℝ) ≤ I.n := by
      have : 2 ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      exact_mod_cast (by omega : 1 ≤ I.n)
    have hn0 : (0:ℝ) < I.n := by linarith
    unfold softPower; rw [pow_zero, mul_one]
    unfold independentExponent at hcard
    have hsplit : (I.n:ℝ) = (I.n:ℝ) ^ α * (I.n:ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hn0, add_sub_cancel, Real.rpow_one]
    have hαθ' : (I.n:ℝ) ^ α ≤ (I.n:ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hn1 hαθ.le
    have hpow : (I.n:ℝ) ^ (1 - α) ≤ (S.card:ℝ) / C₁ := by
      rw [le_div_iff₀ hC₁]; rw [← hαdef] at hcard; linarith
    calc (I.n:ℝ) = (I.n:ℝ) ^ α * (I.n:ℝ) ^ (1 - α) := hsplit
      _ ≤ (I.n:ℝ) ^ θ * ((S.card:ℝ) / C₁) := by gcongr
      _ = (1 / C₁) * (I.n:ℝ) ^ θ * S.card := by ring
      _ ≤ C * (I.n:ℝ) ^ θ * S.card := by
        have hCle : 1 / C₁ ≤ C := by rw [hCdef]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle (by positivity))
          (Nat.cast_nonneg _)
  have hdense : CongruencyTU.DetSolves encGraph graphSize (DenseDomain β n₀)
      (fun I out => IsProgress C (softPower θ 0 I.n) I out) := by
    refine detSolves_mono hB1 ?_ ?_
    · rintro I ⟨h3, hmin, hn⟩
      refine ⟨h3, lt_of_lt_of_le ?_ hmin⟩
      have h2 : 2 ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hn1 : (1:ℝ) < I.n := by exact_mod_cast (by omega : 1 < I.n)
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_lt_rpow_of_exponent_lt hn1 hβh
    · rintro I out ⟨-, hmin, hn⟩ hP
      refine isProgress_mono I out ?_ hP
      have h2 : 2 ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hn1 : (1:ℝ) ≤ I.n := by exact_mod_cast (by omega : 1 ≤ I.n)
      have hn0 : (0:ℝ) < I.n := by linarith
      have hgn : g I.n < θ - α := hn₂ I.n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
      have hmd : (0:ℝ) < minDeg I := lt_of_lt_of_le (by positivity) hmin
      unfold softPower; rw [pow_zero, mul_one]
      have hsq : Real.sqrt ((I.n:ℝ) / minDeg I) ≤ (I.n:ℝ) ^ α := by
        rw [Real.sqrt_le_left (by positivity)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, div_le_iff₀ hmd]
        calc (I.n:ℝ) = (I.n:ℝ) ^ (α * ((2:ℕ):ℝ)) * (I.n:ℝ) ^ β := by
              rw [← Real.rpow_add hn0, ← hβα]; push_cast; ring_nf; simp
          _ ≤ _ := by gcongr
      have hgp : (I.n:ℝ) ^ (g I.n) ≤ (I.n:ℝ) ^ (θ - α) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hgn.le
      calc C₂ * ((I.n:ℝ) ^ (g I.n) * Real.sqrt ((I.n:ℝ) / minDeg I))
          ≤ C * ((I.n:ℝ) ^ (θ - α) * (I.n:ℝ) ^ α) := by
            gcongr; rw [hCdef]; have : 0 < 1/C₁ := by positivity
            linarith
        _ = C * (I.n:ℝ) ^ θ := by rw [← Real.rpow_add hn0]; ring_nf
  obtain ⟨k', C', hC', hfin⟩ := (theorem_B_2 θ β hθ0 hθ1 hβ0 hβ1).2 ⟨0, C, hC, n₀, hsparse, hdense⟩
  obtain ⟨K, hK, hKb⟩ := log_pow_le k' (colorExponent + ε - θ) (by linarith)
  refine ⟨C' * K, by positivity, randSolves_mono hfin (fun _ h => h) ?_⟩
  rintro I out - ⟨hl, hp, hcard⟩
  refine ⟨hl, hp, hcard.trans ?_⟩
  unfold softPower
  rcases Nat.eq_zero_or_pos I.n with h0 | hpos
  · rw [h0]; push_cast
    rw [Real.zero_rpow hθ0.ne', Real.zero_rpow (by linarith)]; simp
  · have hn1 : 1 ≤ I.n := hpos
    have hn0 : (0:ℝ) < I.n := by exact_mod_cast hpos
    have := hKb I.n hn1
    calc C' * ((I.n:ℝ) ^ θ * Real.log ((I.n:ℝ) + 2) ^ k')
        ≤ C' * ((I.n:ℝ) ^ θ * (K * (I.n:ℝ) ^ (colorExponent + ε - θ))) := by gcongr
      _ = C' * K * ((I.n:ℝ) ^ θ * (I.n:ℝ) ^ (colorExponent + ε - θ)) := by ring
      _ = C' * K * (I.n:ℝ) ^ (colorExponent + ε) := by rw [← Real.rpow_add hn0]; ring_nf
