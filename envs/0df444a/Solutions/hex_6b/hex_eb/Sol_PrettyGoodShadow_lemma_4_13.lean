-- Prove2me | solution 1 for PrettyGoodShadow.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:10:23.370081+00:00
-- url     : https://prove2.me/submissions/038fca2b-a0ad-48fc-a152-40618583cd0f

import Mathlib
import Definitions.hex_35.hex_07.Def_PrettyGoodShadow_laplaceRisk

open MeasureTheory

open PrettyGoodShadow

/-- generic weight -/
private noncomputable def gW (c : Bool) (a b : ℝ) {m : ℕ} (z : Fin m → Bool) : ℝ :=
  ∏ i, if z i = c then a else b

private noncomputable def gT (c : Bool) {m : ℕ} (z : Fin m → Bool) : ℝ :=
  ∑ i, if z i = c then (1 : ℝ) else 0

private lemma gW_nonneg (c : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (z : Fin m → Bool) :
    0 ≤ gW c a b z := by
  unfold gW
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> assumption

private lemma gW_sum (c : Bool) (a b : ℝ) (hab : a + b = 1) (m : ℕ) :
    ∑ z : Fin m → Bool, gW c a b z = 1 := by
  unfold gW
  have := (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun _ (x : Bool) => if x = c then a else b)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  have h2 : (∑ x : Bool, if x = c then a else b) = 1 := by
    cases c <;> simp <;> linarith
  simp only [h2, Finset.prod_const_one]

private lemma gT_nonneg (c : Bool) {m : ℕ} (z : Fin m → Bool) : 0 ≤ gT c z := by
  unfold gT
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

private lemma gT_add {m : ℕ} (z : Fin m → Bool) : gT true z + gT false z = m := by
  unfold gT
  rw [← Finset.sum_add_distrib]
  have : ∀ i : Fin m, ((if z i = true then (1:ℝ) else 0) + if z i = false then (1:ℝ) else 0) = 1 := by
    intro i; cases z i <;> simp
  simp [this]

private lemma key (c : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m : ℕ) :
    ∑ z : Fin m → Bool, gW c a b z * (((m : ℝ) + 1) * a / (gT c z + 1)) ≤ 1 := by
  -- h on strings of length m+1
  set h : (Fin (m + 1) → Bool) → ℝ := fun z' => gW c a b z' / gT c z' with hh
  have h1 : ∀ (i : Fin (m + 1)) (z : Fin m → Bool),
      h (Fin.insertNth i c z) = gW c a b z * (a / (gT c z + 1)) := by
    intro i z
    simp only [hh, gW, gT]
    rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, if_true]
    ring
  have h2 : ∀ i : Fin (m + 1),
      ∑ z' : Fin (m + 1) → Bool, (if z' i = c then h z' else 0) =
        ∑ z : Fin m → Bool, h (Fin.insertNth i c z) := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    cases c <;> simp <;> exact Finset.sum_congr rfl (fun _ _ => rfl)
  have h3 : ∑ z' : Fin (m + 1) → Bool, gT c z' * h z' =
      ∑ z : Fin m → Bool, gW c a b z * (((m : ℝ) + 1) * a / (gT c z + 1)) := by
    have : ∀ z' : Fin (m + 1) → Bool, gT c z' * h z' = ∑ i, (if z' i = c then h z' else 0) := by
      intro z'
      simp only [gT, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_comm]
    simp only [h2, h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    push_cast
    ring
  rw [← h3]
  calc ∑ z' : Fin (m + 1) → Bool, gT c z' * h z'
      ≤ ∑ z' : Fin (m + 1) → Bool, gW c a b z' := by
        apply Finset.sum_le_sum
        intro z' _
        have hw := gW_nonneg c ha hb z'
        simp only [hh]
        by_cases h0 : gT c z' = 0
        · simp [h0, hw]
        · rw [mul_div_cancel₀ _ h0]
    _ = 1 := gW_sum c a b hab _

private lemma coinWeight_eq {m : ℕ} (θ : ℝ) (z : Fin m → Bool) :
    coinWeight θ z = gW true θ (1 - θ) z := by
  simp [coinWeight, gW]

private lemma coinWeight_eq' {m : ℕ} (θ : ℝ) (z : Fin m → Bool) :
    coinWeight θ z = gW false (1 - θ) θ z := by
  simp only [coinWeight, gW]
  apply Finset.prod_congr rfl
  intro i _
  cases z i <;> simp

private lemma term_le {θ c u : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hu : 0 < u) :
    θ * Real.log (θ / (u / c)) ≤ θ * (Real.log c + θ / u - 1) := by
  rcases hθ.eq_or_lt with h | h
  · simp [← h]
  · apply mul_le_mul_of_nonneg_left _ hθ
    have : θ / (u / c) = c * (θ / u) := by field_simp
    rw [this, Real.log_mul hc.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < θ / u by positivity)
    linarith

private lemma term_ge {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 < a) :
    θ - a ≤ θ * Real.log (θ / a) := by
  rcases hθ.eq_or_lt with h | h
  · simp [← h]; exact ha.le
  · have := Real.one_sub_inv_le_log_of_pos (show 0 < θ / a by positivity)
    have h2 : θ * (1 - (θ / a)⁻¹) = θ - a := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this hθ]

private lemma risk_le (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    laplaceRisk m θ ≤ Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
  obtain ⟨h0, h1⟩ := hθ
  have h1' : 0 ≤ 1 - θ := by linarith
  set c : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 1) with hc
  have hcpos : 0 < c := by positivity
  have hsum := gW_sum true θ (1 - θ) (by ring) m
  have k1 := key true h0 h1' (by ring) m
  have k2 := key false h1' h0 (by ring) m
  have hterm : ∀ z : Fin m → Bool,
      coinWeight θ z * klBern θ (((∑ i, if z i then (1 : ℝ) else 0) + 1) / ((m : ℝ) + 2)) ≤
        gW true θ (1 - θ) z * (Real.log c - 1) +
          θ * (gW true θ (1 - θ) z * (((m : ℝ) + 1) * θ / (gT true z + 1))) +
          (1 - θ) * (gW false (1 - θ) θ z * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1))) := by
    intro z
    have hw := gW_nonneg true h0 h1' z
    rw [← coinWeight_eq' θ z, coinWeight_eq θ z]
    have hS : (∑ i, if z i then (1 : ℝ) else 0) = gT true z := by simp [gT]
    rw [hS]
    have hT := gT_add z
    have hTn := gT_nonneg true z
    have hFn := gT_nonneg false z
    have e1 : (gT true z + 1) / ((m : ℝ) + 2) = ((gT true z + 1) / ((m : ℝ) + 1)) / c := by
      rw [hc]; field_simp
    have e2 : 1 - (gT true z + 1) / ((m : ℝ) + 2) = ((gT false z + 1) / ((m : ℝ) + 1)) / c := by
      rw [hc]; field_simp; linarith
    have t1 := term_le (u := (gT true z + 1) / ((m : ℝ) + 1)) h0 hcpos (by positivity)
    have t2 := term_le (u := (gT false z + 1) / ((m : ℝ) + 1)) h1' hcpos (by positivity)
    have hk : klBern θ ((gT true z + 1) / ((m : ℝ) + 2)) ≤
        (Real.log c - 1) + θ * (((m : ℝ) + 1) * θ / (gT true z + 1)) +
          (1 - θ) * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1)) := by
      unfold klBern
      rw [e2, e1]
      have e3 : θ / ((gT true z + 1) / ((m : ℝ) + 1)) = ((m : ℝ) + 1) * θ / (gT true z + 1) := by
        field_simp
      have e4 : (1 - θ) / ((gT false z + 1) / ((m : ℝ) + 1)) =
          ((m : ℝ) + 1) * (1 - θ) / (gT false z + 1) := by
        field_simp
      rw [e3] at t1
      rw [e4] at t2
      nlinarith [t1, t2]
    calc gW true θ (1 - θ) z * klBern θ ((gT true z + 1) / ((m : ℝ) + 2))
        ≤ gW true θ (1 - θ) z * ((Real.log c - 1) + θ * (((m : ℝ) + 1) * θ / (gT true z + 1)) +
          (1 - θ) * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1))) :=
          mul_le_mul_of_nonneg_left hk hw
      _ = _ := by ring
  unfold laplaceRisk
  calc _ ≤ ∑ z : Fin m → Bool, (gW true θ (1 - θ) z * (Real.log c - 1) +
          θ * (gW true θ (1 - θ) z * (((m : ℝ) + 1) * θ / (gT true z + 1))) +
          (1 - θ) * (gW false (1 - θ) θ z * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1)))) :=
        Finset.sum_le_sum (fun z _ => hterm z)
    _ = (Real.log c - 1) + θ * (∑ z : Fin m → Bool,
            gW true θ (1 - θ) z * (((m : ℝ) + 1) * θ / (gT true z + 1))) +
          (1 - θ) * (∑ z : Fin m → Bool,
            gW false (1 - θ) θ z * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.mul_sum, hsum]
        ring
    _ ≤ Real.log c := by nlinarith [mul_le_mul_of_nonneg_left k1 h0, mul_le_mul_of_nonneg_left k2 h1']


private lemma cnt_bounds {j : ℕ} (z : Fin j → Bool) :
    0 ≤ (∑ i, if z i then (1 : ℝ) else 0) ∧ (∑ i, if z i then (1 : ℝ) else 0) ≤ j := by
  constructor
  · apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num
  · calc (∑ i, if z i then (1 : ℝ) else 0) ≤ ∑ _i : Fin j, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro i _; split_ifs <;> norm_num
      _ = j := by simp

private lemma sum_ins {j : ℕ} (f : (Fin (j + 1) → Bool) → ℝ) :
    ∑ z' : Fin (j + 1) → Bool, f z' =
      ∑ z : Fin j → Bool, (f (Fin.insertNth 0 true z) + f (Fin.insertNth 0 false z)) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) 0).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

private lemma cw_ins {j : ℕ} (θ : ℝ) (b : Bool) (z : Fin j → Bool) :
    coinWeight θ (Fin.insertNth 0 b z : Fin (j + 1) → Bool) =
      coinWeight θ z * (if b then θ else 1 - θ) := by
  unfold coinWeight
  rw [Fin.prod_univ_succAbove _ 0]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

private lemma cw_cont {j : ℕ} (z : Fin j → Bool) : Continuous (fun θ : ℝ => coinWeight θ z) := by
  unfold coinWeight
  refine continuous_finset_prod _ (fun i _ => ?_)
  split_ifs
  · exact continuous_id
  · exact continuous_const.sub continuous_id

private lemma intC (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ θ ∂μ, θ ∈ Set.Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ := by
  have h : μ.restrict (Set.Icc (0 : ℝ) 1) = μ := Measure.restrict_eq_self_of_ae_mem hμ
  rw [← h]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

private lemma gibbs {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 < q) (hq1 : q < 1) :
    Real.negMulLog A + Real.negMulLog B - Real.negMulLog (A + B) ≤
      A * (-Real.log q) + B * (-Real.log (1 - q)) := by
  have hq1' : 0 < 1 - q := by linarith
  have l1 : Real.log q ≤ 0 := Real.log_nonpos hq.le hq1.le
  have l2 : Real.log (1 - q) ≤ 0 := Real.log_nonpos hq1'.le (by linarith)
  rcases hA.eq_or_lt with h | hA'
  · subst h
    simp
    nlinarith
  rcases hB.eq_or_lt with h | hB'
  · subst h
    simp
    nlinarith
  have hAB : 0 < A + B := by linarith
  have e1 := Real.log_le_sub_one_of_pos (show 0 < q * (A + B) / A by positivity)
  have e2 := Real.log_le_sub_one_of_pos (show 0 < (1 - q) * (A + B) / B by positivity)
  rw [Real.log_div (by positivity) hA'.ne', Real.log_mul hq.ne' hAB.ne'] at e1
  rw [Real.log_div (by positivity) hB'.ne', Real.log_mul hq1'.ne' hAB.ne'] at e2
  have f1 : A * (q * (A + B) / A - 1) = q * (A + B) - A := by field_simp
  have f2 : B * ((1 - q) * (A + B) / B - 1) = (1 - q) * (A + B) - B := by field_simp
  have g1 := mul_le_mul_of_nonneg_left e1 hA
  have g2 := mul_le_mul_of_nonneg_left e2 hB
  rw [f1] at g1
  rw [f2] at g2
  simp only [Real.negMulLog]
  nlinarith

private lemma split_term {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x * (-Real.log q) = Real.negMulLog x + x * Real.log (x / q) := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_div h.ne' hq.ne', Real.negMulLog]; ring

private lemma step (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ θ ∂μ, θ ∈ Set.Icc (0 : ℝ) 1)
    (j : ℕ) :
    coinEntropy μ (j + 1) - coinEntropy μ j ≤
      ∫ θ, Real.binEntropy θ ∂μ + Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
  set Q : (Fin j → Bool) → ℝ := fun z => ((∑ i, if z i then (1 : ℝ) else 0) + 1) / ((j : ℝ) + 2)
    with hQ
  have hQ0 : ∀ z, 0 < Q z := by
    intro z; have := (cnt_bounds z).1; simp only [hQ]; positivity
  have hQ1 : ∀ z, Q z < 1 := by
    intro z; have := (cnt_bounds z).2; simp only [hQ]
    rw [div_lt_one (by positivity)]; linarith
  set A : (Fin j → Bool) → ℝ := fun z => ∫ θ, coinWeight θ z * θ ∂μ with hA
  set B : (Fin j → Bool) → ℝ := fun z => ∫ θ, coinWeight θ z * (1 - θ) ∂μ with hB
  have iA : ∀ z : Fin j → Bool, Integrable (fun θ => coinWeight θ z * θ) μ := fun z =>
    intC μ hμ _ ((cw_cont z).mul continuous_id)
  have iB : ∀ z : Fin j → Bool, Integrable (fun θ => coinWeight θ z * (1 - θ)) μ := fun z =>
    intC μ hμ _ ((cw_cont z).mul (continuous_const.sub continuous_id))
  have cwnn : ∀ (z : Fin j → Bool) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ coinWeight θ z := by
    intro z θ hθ
    rw [coinWeight_eq]
    exact gW_nonneg true hθ.1 (by linarith [hθ.2]) z
  have hA0 : ∀ z, 0 ≤ A z := by
    intro z
    apply integral_nonneg_of_ae
    filter_upwards [hμ] with θ hθ using mul_nonneg (cwnn z θ hθ) hθ.1
  have hB0 : ∀ z, 0 ≤ B z := by
    intro z
    apply integral_nonneg_of_ae
    filter_upwards [hμ] with θ hθ using mul_nonneg (cwnn z θ hθ) (by linarith [hθ.2])
  have lawT : ∀ z : Fin j → Bool, coinLaw μ (Fin.insertNth 0 true z : Fin (j + 1) → Bool) = A z := by
    intro z; simp only [coinLaw, hA, cw_ins]; simp
  have lawF : ∀ z : Fin j → Bool, coinLaw μ (Fin.insertNth 0 false z : Fin (j + 1) → Bool) = B z := by
    intro z; simp only [coinLaw, hB, cw_ins]; simp
  have law : ∀ z : Fin j → Bool, coinLaw μ z = A z + B z := by
    intro z
    simp only [coinLaw, hA, hB]
    rw [← integral_add (iA z) (iB z)]
    congr 1; funext θ; ring
  have hH : coinEntropy μ (j + 1) - coinEntropy μ j =
      ∑ z : Fin j → Bool, (Real.negMulLog (A z) + Real.negMulLog (B z) - Real.negMulLog (A z + B z)) := by
    unfold coinEntropy
    rw [sum_ins, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [lawT, lawF, law]
  set G : (Fin j → Bool) → ℝ → ℝ := fun z θ =>
    coinWeight θ z * θ * (-Real.log (Q z)) + coinWeight θ z * (1 - θ) * (-Real.log (1 - Q z)) with hG
  have iG : ∀ z, Integrable (G z) μ := fun z =>
    ((iA z).mul_const _).add ((iB z).mul_const _)
  have hGint : ∀ z, A z * (-Real.log (Q z)) + B z * (-Real.log (1 - Q z)) = ∫ θ, G z θ ∂μ := by
    intro z
    simp only [hG, hA, hB]
    rw [integral_add ((iA z).mul_const _) ((iB z).mul_const _), integral_mul_const,
      integral_mul_const]
  set c : ℝ := Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) with hc
  have ibin : Integrable Real.binEntropy μ := intC μ hμ _ Real.binEntropy_continuous
  have pt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ z, G z θ ≤ Real.binEntropy θ + c := by
    intro θ hθ
    have h0 := hθ.1
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hsum : ∑ z : Fin j → Bool, coinWeight θ z = 1 := by
      simp only [coinWeight_eq]
      exact gW_sum true θ (1 - θ) (by ring) j
    have hterm : ∀ z, G z θ = coinWeight θ z * Real.binEntropy θ +
        coinWeight θ z * klBern θ (Q z) := by
      intro z
      have s1 := split_term h0 (hQ0 z)
      have s2 := split_term h1 (show 0 < 1 - Q z by linarith [hQ1 z])
      simp only [hG]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, klBern]
      linear_combination coinWeight θ z * s1 + coinWeight θ z * s2
    have hr := risk_le j θ hθ
    have : ∑ z, G z θ = Real.binEntropy θ + laplaceRisk j θ := by
      simp only [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      rfl
    rw [this]
    linarith
  rw [hH]
  calc ∑ z : Fin j → Bool, (Real.negMulLog (A z) + Real.negMulLog (B z) - Real.negMulLog (A z + B z))
      ≤ ∑ z : Fin j → Bool, (A z * (-Real.log (Q z)) + B z * (-Real.log (1 - Q z))) :=
        Finset.sum_le_sum (fun z _ => gibbs (hA0 z) (hB0 z) (hQ0 z) (hQ1 z))
    _ = ∫ θ, ∑ z, G z θ ∂μ := by
        rw [integral_finset_sum _ (fun z _ => iG z)]
        exact Finset.sum_congr rfl (fun z _ => hGint z)
    _ ≤ ∫ θ, (Real.binEntropy θ + c) ∂μ := by
        apply integral_mono_ae (integrable_finset_sum _ (fun z _ => iG z))
          (ibin.add (integrable_const _))
        filter_upwards [hμ] with θ hθ using pt θ hθ
    _ = ∫ θ, Real.binEntropy θ ∂μ + c := by
        rw [integral_add ibin (integrable_const _)]
        simp

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ θ ∂μ, θ ∈ Set.Icc (0 : ℝ) 1)
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    coinEntropy μ n - coinEntropy μ m ≤
      ((n : ℝ) - m) * ∫ θ, Real.binEntropy θ ∂μ + Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have : ((m : ℝ) + 1) / ((m : ℝ) + 1) = 1 := div_self (by positivity)
    simp [this]
  | succ n hmn ih =>
    have hs := step μ hμ n
    have hlog : Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) + Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) =
        Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      push_cast
      ring_nf
    push_cast at hlog ⊢
    linarith
