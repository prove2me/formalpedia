-- Prove2me | solution 1 for PrivBayesTest.Supplement.theorem_4_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:40:36.920328+00:00
-- url     : https://prove2.me/submissions/a237a8b4-65c6-40f1-866a-92b2e9fe327d

import Mathlib
import Definitions.hex_c7.hex_79.Def_PrivBayesTest_Supplement_dEps
import Definitions.hex_78.hex_1e.Def_PrivBayesTest_Supplement_fourQ
import Definitions.hex_fc.hex_64.Def_PrivBayesTest_Supplement_exactRecoveryProb
import Definitions.hex_b6.hex_0e.Def_PrivBayesTest_Supplement_sbmWeight

section
set_option autoImplicit false

open scoped ENNReal

namespace PrivBayesTest.Dev.T48

open PrivBayesTest.Supplement

/-- Real value of the scalar Poisson divergence. -/
noncomputable def rp (θ x : ℝ) : ℝ := x * Real.log (x / θ) - x + θ

lemma rp_zero : rp 0 0 = 0 := by simp [rp]

lemma rp_nonneg_pos {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) : 0 ≤ rp m x := by
  unfold rp
  rcases hx.eq_or_lt with h | h
  · subst h; simp; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hm h)
    have h2 : Real.log (m / x) = - Real.log (x / m) := by
      rw [← Real.log_inv, inv_div]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 h.le
    have h4 : x * (m / x - 1) = m - x := by field_simp
    rw [h4] at h3
    linarith

lemma rp_nonneg {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (h : θ = 0 → x = 0) : 0 ≤ rp θ x := by
  rcases hθ.eq_or_lt with h' | h'
  · rw [← h', h h'.symm, rp_zero]
  · exact rp_nonneg_pos h' hx

lemma rp_shift {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) (c : ℝ) :
    rp θ x + c * x = rp (θ * Real.exp (-c)) x + θ * (1 - Real.exp (-c)) := by
  unfold rp
  rcases hx.eq_or_lt with h | h
  · subst h; simp; ring
  · have : Real.log (x / (θ * Real.exp (-c))) = Real.log (x / θ) + c := by
      rw [Real.log_div h.ne' (by positivity), Real.log_mul hθ.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_div h.ne' hθ.ne']
      ring
    rw [this]; ring

lemma young {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (h : θ = 0 → x = 0) (c : ℝ) :
    θ * (1 - Real.exp (-c)) ≤ rp θ x + c * x := by
  rcases hθ.eq_or_lt with h' | h'
  · rw [← h', h h'.symm, rp_zero]; simp
  · rw [rp_shift h' hx c]
    have := rp_nonneg_pos (mul_pos h' (Real.exp_pos (-c))) hx
    linarith

lemma young_eq {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    rp θ (θ * Real.exp (-c)) + c * (θ * Real.exp (-c)) = θ * (1 - Real.exp (-c)) := by
  rw [rp_shift hθ (by positivity) c]
  have : rp (θ * Real.exp (-c)) (θ * Real.exp (-c)) = 0 := by
    unfold rp
    rw [div_self (by positivity : θ * Real.exp (-c) ≠ 0)]
    simp
  rw [this, zero_add]

lemma poisDiv_fin {θ x : ℝ} (hθ : 0 ≤ θ) (h : θ = 0 → x = 0) :
    poisDiv θ x = ENNReal.ofReal (rp θ x) := by
  unfold poisDiv
  rcases hθ.eq_or_lt with h' | h'
  · rw [← h', h h'.symm]; simp [rp_zero]
  · rw [if_pos h']; rfl

lemma measDiv_fin {k : ℕ} {θ r : Fin k → ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r) (h : ∀ ℓ, θ ℓ = 0 → r ℓ = 0) :
    measDiv θ r = ENNReal.ofReal (∑ ℓ, rp (θ ℓ) (r ℓ)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun ℓ _ => rp_nonneg (hθ ℓ) (hr ℓ) (h ℓ))]
  unfold measDiv
  exact Finset.sum_congr rfl (fun ℓ _ => poisDiv_fin (hθ ℓ) (h ℓ))

lemma measDiv_top {k : ℕ} {θ r : Fin k → ℝ} (hθ : 0 ≤ θ) (h : ¬ ∀ ℓ, θ ℓ = 0 → r ℓ = 0) :
    measDiv θ r = ⊤ := by
  push Not at h
  obtain ⟨ℓ, h1, h2⟩ := h
  unfold measDiv
  refine ENNReal.sum_eq_top.2 ⟨ℓ, Finset.mem_univ _, ?_⟩
  unfold poisDiv
  rw [if_neg (by rw [h1]; exact lt_irrefl _), if_neg h2]

lemma term_eq {k : ℕ} {θ θ' r s : Fin k → ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ∀ ℓ, θ ℓ = 0 → r ℓ = 0) (h' : ∀ ℓ, θ' ℓ = 0 → s ℓ = 0) {α w ε : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 ≤ w * ε) :
    ENNReal.ofReal α * measDiv θ r + ENNReal.ofReal (1 - α) * measDiv θ' s +
      ENNReal.ofReal (w * ε * ∑ ℓ, |r ℓ - s ℓ|)
    = ENNReal.ofReal (α * (∑ ℓ, rp (θ ℓ) (r ℓ)) + (1 - α) * (∑ ℓ, rp (θ' ℓ) (s ℓ)) +
        w * ε * ∑ ℓ, |r ℓ - s ℓ|) := by
  have h1 : 0 ≤ ∑ ℓ, rp (θ ℓ) (r ℓ) :=
    Finset.sum_nonneg (fun ℓ _ => rp_nonneg (hθ ℓ) (hr ℓ) (h ℓ))
  have h2 : 0 ≤ ∑ ℓ, rp (θ' ℓ) (s ℓ) :=
    Finset.sum_nonneg (fun ℓ _ => rp_nonneg (hθ' ℓ) (hs ℓ) (h' ℓ))
  have h3 : 0 ≤ ∑ ℓ, |r ℓ - s ℓ| := Finset.sum_nonneg (fun ℓ _ => abs_nonneg _)
  have h4 : 0 ≤ 1 - α := by linarith
  rw [measDiv_fin hθ hr h, measDiv_fin hθ' hs h', ← ENNReal.ofReal_mul hα,
    ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_add (mul_nonneg hα h1) (mul_nonneg h4 h2),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hα h1) (mul_nonneg h4 h2)) (mul_nonneg hw h3)]

lemma le_privCH {k : ℕ} (w : ℝ → ℝ) {θ θ' : Fin k → ℝ} {ε B α : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : 0 ≤ w α * ε)
    (H : ∀ r s : Fin k → ℝ, 0 ≤ r → 0 ≤ s → (∀ ℓ, θ ℓ = 0 → r ℓ = 0) → (∀ ℓ, θ' ℓ = 0 → s ℓ = 0) →
      B ≤ α * (∑ ℓ, rp (θ ℓ) (r ℓ)) + (1 - α) * (∑ ℓ, rp (θ' ℓ) (s ℓ)) +
        w α * ε * ∑ ℓ, |r ℓ - s ℓ|) :
    ENNReal.ofReal B ≤ privCH w θ θ' ε := by
  unfold privCH
  refine le_trans ?_ (le_iSup₂ (α := ℝ≥0∞) α hα)
  refine le_iInf fun r => le_iInf fun hr => le_iInf fun s => le_iInf fun hs => ?_
  have hα0 : ENNReal.ofReal α ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hα.1
  have hα1 : ENNReal.ofReal (1 - α) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith [hα.2]
  by_cases h : ∀ ℓ, θ ℓ = 0 → r ℓ = 0
  swap
  · rw [measDiv_top hθ h, ENNReal.mul_top hα0]; simp
  by_cases h' : ∀ ℓ, θ' ℓ = 0 → s ℓ = 0
  swap
  · rw [measDiv_top hθ' h', ENNReal.mul_top hα1]; simp
  rw [term_eq hθ hθ' hr hs h h' hα.1.le hα.2.le hw]
  exact ENNReal.ofReal_le_ofReal (H r s hr hs h h')

lemma privCH_le {k : ℕ} (w : ℝ → ℝ) {θ θ' : Fin k → ℝ} {ε B : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (H : ∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w α * ε ∧ ∃ r s : Fin k → ℝ, 0 ≤ r ∧ 0 ≤ s ∧
      (∀ ℓ, θ ℓ = 0 → r ℓ = 0) ∧ (∀ ℓ, θ' ℓ = 0 → s ℓ = 0) ∧
      α * (∑ ℓ, rp (θ ℓ) (r ℓ)) + (1 - α) * (∑ ℓ, rp (θ' ℓ) (s ℓ)) +
        w α * ε * ∑ ℓ, |r ℓ - s ℓ| ≤ B) :
    privCH w θ θ' ε ≤ ENNReal.ofReal B := by
  unfold privCH
  refine iSup₂_le fun α hα => ?_
  obtain ⟨hw, r, s, hr, hs, h, h', hB⟩ := H α hα
  refine iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le s (iInf_le_of_le hs ?_)))
  rw [term_eq hθ hθ' hr hs h h' hα.1.le hα.2.le hw]
  exact ENNReal.ofReal_le_ofReal hB

/-! ### The four-community instance -/

lemma prof0 (K L : ℝ) : profile fourP (fourQ K L) 0 = ![K, 0, L, 0] := by
  funext ℓ; fin_cases ℓ <;> simp [profile, fourP, fourQ]

lemma prof1 (K L : ℝ) : profile fourP (fourQ K L) 1 = ![0, 2 * K, 0, L] := by
  funext ℓ; fin_cases ℓ <;> simp [profile, fourP, fourQ]

lemma prof2 (K L : ℝ) : profile fourP (fourQ K L) 2 = ![L, 0, 0, 0] := by
  funext ℓ; fin_cases ℓ <;> simp [profile, fourP, fourQ]

lemma prof3 (K L : ℝ) : profile fourP (fourQ K L) 3 = ![0, L, 0, 0] := by
  funext ℓ; fin_cases ℓ <;> simp [profile, fourP, fourQ]

lemma prof_nonneg {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (i : Fin 4) :
    0 ≤ profile fourP (fourQ K L) i := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prof0, prof1, prof2, prof3] <;>
    intro ℓ <;> fin_cases ℓ <;> simp <;> linarith

/-- The unit vector pair `e a`, `e b` value of the two "hard" communities. -/
lemma hard_lower {a b : Fin 4} (hab : a ≠ b) {L ε y α : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hαy : Real.exp (-(α * ε / (1 - α))) = y) {θ θ' : Fin 4 → ℝ}
    (hθ : θ = Pi.single a L) (hθ' : θ' = Pi.single b L) :
    ENNReal.ofReal (α * (L * (1 - Real.exp (-ε))) + (1 - α) * (L * (1 - y)))
      ≤ privCH (fun α => α) θ θ' ε := by
  have h0 : ∀ c : Fin 4, 0 ≤ (Pi.single c L : Fin 4 → ℝ) := by
    intro c ℓ
    rcases eq_or_ne ℓ c with h | h
    · subst h; simp [hL.le]
    · simp [h]
  subst hθ hθ'
  refine le_privCH (α := α) _ (h0 a) (h0 b) hα (mul_nonneg hα.1.le hε.le) ?_
  intro r s hr hs h h'
  have hr' : r = Pi.single a (r a) := by
    funext ℓ
    rcases eq_or_ne ℓ a with e | e
    · subst e; simp
    · rw [Pi.single_eq_of_ne e]; exact h ℓ (Pi.single_eq_of_ne e _)
  have hs' : s = Pi.single b (s b) := by
    funext ℓ
    rcases eq_or_ne ℓ b with e | e
    · subst e; simp
    · rw [Pi.single_eq_of_ne e]; exact h' ℓ (Pi.single_eq_of_ne e _)
  have sum1 : ∀ (c : Fin 4) (x : ℝ),
      ∑ ℓ, rp ((Pi.single c L : Fin 4 → ℝ) ℓ) ((Pi.single c x : Fin 4 → ℝ) ℓ) = rp L x := by
    intro c x
    rw [Finset.sum_eq_single c]
    · simp
    · intro ℓ _ e; simp [Pi.single_eq_of_ne e, rp_zero]
    · simp
  have e1 : ∑ ℓ, rp ((Pi.single a L : Fin 4 → ℝ) ℓ) (r ℓ) = rp L (r a) := by
    conv_lhs => rw [hr']
    exact sum1 a (r a)
  have e2 : ∑ ℓ, rp ((Pi.single b L : Fin 4 → ℝ) ℓ) (s ℓ) = rp L (s b) := by
    conv_lhs => rw [hs']
    exact sum1 b (s b)
  have e3 : r a + s b ≤ ∑ ℓ, |r ℓ - s ℓ| := by
    have hsa : s a = 0 := by rw [hs', Pi.single_eq_of_ne hab]
    have hrb : r b = 0 := by rw [hr', Pi.single_eq_of_ne hab.symm]
    have hsub : ∑ ℓ ∈ ({a, b} : Finset (Fin 4)), |r ℓ - s ℓ| ≤ ∑ ℓ, |r ℓ - s ℓ| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    rw [Finset.sum_pair hab, hsa, hrb, sub_zero, zero_sub, abs_neg, abs_of_nonneg (hr a),
      abs_of_nonneg (hs b)] at hsub
    exact hsub
  rw [e1, e2]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have y1 := young hL.le (hr a) (fun h => absurd h hL.ne') ε
  have y2 := young hL.le (hs b) (fun h => absurd h hL.ne') (α * ε / (1 - α))
  rw [hαy] at y2
  have z1 := mul_le_mul_of_nonneg_left y1 hα.1.le
  have z2 := mul_le_mul_of_nonneg_left y2 h1α.le
  have z3 : (1 - α) * (rp L (s b) + α * ε / (1 - α) * s b)
      = (1 - α) * rp L (s b) + α * ε * s b := by
    field_simp
  have z4 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hα.1.le hε.le)
  rw [z3] at z2
  linarith

lemma single0 (L : ℝ) : (![L, 0, 0, 0] : Fin 4 → ℝ) = Pi.single 0 L := by
  funext ℓ; fin_cases ℓ <;> simp

lemma single1 (L : ℝ) : (![0, L, 0, 0] : Fin 4 → ℝ) = Pi.single 1 L := by
  funext ℓ; fin_cases ℓ <;> simp

lemma easy_pair {K L ε η : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hε : 0 < ε)
    {θ θ' : Fin 4 → ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (ℓ₀ : Fin 4)
    (hbig : (K ≤ θ ℓ₀ ∧ θ' ℓ₀ ≤ L) ∨ (K ≤ θ' ℓ₀ ∧ θ ℓ₀ ≤ L))
    (hKbig : 2 * (1 + η) ≤ K * (1 - Real.exp (-ε)) - L * (Real.exp ε - 1)) :
    ENNReal.ofReal (1 + η) ≤ privCH (fun α => α) θ θ' ε := by
  refine le_privCH (α := 1/2) _ hθ hθ' ⟨by norm_num, by norm_num⟩ (by positivity) ?_
  intro r s hr hs h h'
  have h1 : rp (θ ℓ₀) (r ℓ₀) ≤ ∑ ℓ, rp (θ ℓ) (r ℓ) :=
    Finset.single_le_sum (f := fun ℓ => rp (θ ℓ) (r ℓ))
      (fun ℓ _ => rp_nonneg (hθ ℓ) (hr ℓ) (h ℓ)) (Finset.mem_univ ℓ₀)
  have h2 : rp (θ' ℓ₀) (s ℓ₀) ≤ ∑ ℓ, rp (θ' ℓ) (s ℓ) :=
    Finset.single_le_sum (f := fun ℓ => rp (θ' ℓ) (s ℓ))
      (fun ℓ _ => rp_nonneg (hθ' ℓ) (hs ℓ) (h' ℓ)) (Finset.mem_univ ℓ₀)
  have h3 : |r ℓ₀ - s ℓ₀| ≤ ∑ ℓ, |r ℓ - s ℓ| :=
    Finset.single_le_sum (f := fun ℓ => |r ℓ - s ℓ|)
      (fun ℓ _ => abs_nonneg _) (Finset.mem_univ ℓ₀)
  have e1 : 0 ≤ 1 - Real.exp (-ε) := by
    have : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have e2 : 0 ≤ Real.exp ε - 1 := by
    have := Real.one_le_exp hε.le
    linarith
  have key : K * (1 - Real.exp (-ε)) - L * (Real.exp ε - 1)
      ≤ rp (θ ℓ₀) (r ℓ₀) + rp (θ' ℓ₀) (s ℓ₀) + ε * |r ℓ₀ - s ℓ₀| := by
    rcases hbig with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · have y1 := young (hθ ℓ₀) (hr ℓ₀) (h ℓ₀) ε
      have y2 := young (hθ' ℓ₀) (hs ℓ₀) (h' ℓ₀) (-ε)
      rw [neg_neg] at y2
      have a1 := mul_le_mul_of_nonneg_right b1 e1
      have a2 := mul_le_mul_of_nonneg_right b2 e2
      have a3 := mul_le_mul_of_nonneg_left (le_abs_self (r ℓ₀ - s ℓ₀)) hε.le
      linarith
    · have y1 := young (hθ' ℓ₀) (hs ℓ₀) (h' ℓ₀) ε
      have y2 := young (hθ ℓ₀) (hr ℓ₀) (h ℓ₀) (-ε)
      rw [neg_neg] at y2
      have a1 := mul_le_mul_of_nonneg_right b1 e1
      have a2 := mul_le_mul_of_nonneg_right b2 e2
      have a3 := mul_le_mul_of_nonneg_left (neg_le_abs (r ℓ₀ - s ℓ₀)) hε.le
      linarith
  have a3 := mul_le_mul_of_nonneg_left h3 hε.le
  linarith

/-- All the facts about the parameters that the rest of the proof uses. -/
theorem params (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ L y : ℝ, 0 < L ∧ 0 < y ∧ y < 1 ∧ L * (y * Real.log y - y + 1) = 1 + η ∧
        1 < 2 * ε * (L * y) ∧
        ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → 0 < K →
          DEps fourP (fourQ K L) ε = ENNReal.ofReal (1 + η) ∧
          CEps fourP (fourQ K L) ε < 1 := by
  set t : ℝ := max η (1 / (1 + 2 * η)) with ht
  have ht0 : 0 < t := lt_max_of_lt_left hη0
  have ht1 : t < 1 := by
    refine max_lt hη1 ?_
    rw [div_lt_one (by linarith)]; linarith
  have hIt : 0 < t * Real.log t - t + 1 := by
    have h1 := Real.log_lt_sub_one_of_pos (inv_pos.2 ht0)
      (by
        intro h
        rw [inv_eq_one] at h
        exact ht1.ne h)
    rw [Real.log_inv] at h1
    have h2 := mul_lt_mul_of_pos_left h1 ht0
    have h3 : t * (t⁻¹ - 1) = 1 - t := by field_simp
    rw [h3] at h2
    linarith
  refine ⟨(t * Real.log t - t + 1) / 2, by positivity, fun ε hε hεlt => ?_⟩
  have hexp1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hexp2 : 1 - ε ≤ Real.exp (-ε) := by
    have := Real.add_one_le_exp (-ε); linarith
  -- the root y
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ : ∃ y ∈ Set.Ioo (0:ℝ) 1,
      y * Real.log y - y + 1 - (1 - Real.exp (-ε) + ε * y) = 0 := by
    have hc : Continuous (fun y : ℝ => y * Real.log y - y + 1 - (1 - Real.exp (-ε) + ε * y)) :=
      (((Real.continuous_mul_log.sub continuous_id).add continuous_const).sub
        (continuous_const.add (continuous_const.mul continuous_id)))
    have := intermediate_value_Ioo' (zero_le_one' ℝ) hc.continuousOn
    apply this
    constructor
    · simp; linarith
    · simp [Real.exp_pos]
  have hI : y * Real.log y - y + 1 = 1 - Real.exp (-ε) + ε * y := by linarith
  set D : ℝ := 1 - Real.exp (-ε) + ε * y with hD
  have hD0 : 0 < D := by
    have := mul_pos hε hy0
    linarith
  have hyt : t < y := by
    by_contra hcon
    push Not at hcon
    have h1 := rp_nonneg_pos ht0 hy0.le
    unfold rp at h1
    rw [Real.log_div hy0.ne' ht0.ne'] at h1
    have h2 : 0 ≤ Real.log t * (y - t) :=
      mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos ht0.le ht1.le) (by linarith)
    have h3 : t * Real.log t - t + 1 ≤ y * Real.log y - y + 1 := by linarith
    have h4 : ε * y ≤ ε := mul_le_of_le_one_right hε.le hy1.le
    linarith
  set L : ℝ := (1 + η) / D with hLdef
  have hL : 0 < L := div_pos (by linarith) hD0
  have hLD : L * D = 1 + η := div_mul_cancel₀ _ hD0.ne'
  have h2εLy : 1 < 2 * ε * (L * y) := by
    have h1 : 1 / (1 + 2 * η) < y := lt_of_le_of_lt (le_max_right _ _) hyt
    rw [div_lt_iff₀ (by linarith)] at h1
    have h2 : D < 2 * ε * y * (1 + η) := by
      have := mul_lt_mul_of_pos_left h1 hε
      have e : D ≤ ε + ε * y := by linarith
      nlinarith
    have h3 : 2 * ε * (L * y) = 2 * ε * y * (1 + η) / D := by
      rw [hLdef]; ring
    rw [h3, lt_div_iff₀ hD0]; linarith
  have hC1 : L * (1 - Real.exp (-ε)) < 1 := by
    have h1 : η < y := lt_of_le_of_lt (le_max_left _ _) hyt
    have h2 : η * (1 - Real.exp (-ε)) < ε * y := by
      have a : η * (1 - Real.exp (-ε)) ≤ η * ε :=
        mul_le_mul_of_nonneg_left (by linarith) hη0.le
      have b : η * ε < y * ε := mul_lt_mul_of_pos_right h1 hε
      linarith
    have h3 : L * (1 - Real.exp (-ε)) = (1 + η) * (1 - Real.exp (-ε)) / D := by
      rw [hLdef]; ring
    rw [h3, div_lt_one hD0]
    linarith
  refine ⟨L, y, hL, hy0, hy1, by rw [hI]; exact hLD, h2εLy,
    max L ((2 * (1 + η) + L * (Real.exp ε - 1)) / (1 - Real.exp (-ε))), fun K hKK hK => ?_⟩
  have hKL : L ≤ K := le_trans (le_max_left _ _) hKK
  have hKbig : 2 * (1 + η) ≤ K * (1 - Real.exp (-ε)) - L * (Real.exp ε - 1) := by
    have := le_trans (le_max_right _ _) hKK
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hnn := fun i => prof_nonneg hK.le hL.le i
  -- the hard pair
  have hard_ge : ∀ a b : Fin 4, a ≠ b → ENNReal.ofReal (1 + η)
      ≤ privCH (fun α => α) (Pi.single a L) (Pi.single b L) ε := by
    intro a b hab
    set β : ℝ := - Real.log y with hβ
    have hβ0 : 0 < β := by
      have := Real.log_neg hy0 hy1
      linarith
    set α : ℝ := β / (ε + β) with hα
    have hα0 : 0 < α := div_pos hβ0 (by linarith)
    have hα1 : α < 1 := by
      rw [hα, div_lt_one (by linarith)]; linarith
    have h1α : 1 - α = ε / (ε + β) := by
      rw [hα]; field_simp; ring
    have hrat : α * ε / (1 - α) = β := by
      rw [h1α, hα]
      have : ε + β ≠ 0 := by linarith
      field_simp
    have hαy : Real.exp (-(α * ε / (1 - α))) = y := by
      rw [hrat, hβ, neg_neg, Real.exp_log hy0]
    have h := hard_lower hab hL hε ⟨hα0, hα1⟩ hαy rfl rfl
    refine le_trans (le_of_eq ?_) h
    congr 1
    have hlog : (1 - α) * Real.log y = -(α * ε) := by
      have : Real.log y = -β := by rw [hβ, neg_neg]
      rw [this, ← hrat]
      have : (1 - α) ≠ 0 := by linarith
      field_simp
    have key : (1 - α) * (1 - y) = (1 - α) * (1 - Real.exp (-ε)) + ε * y := by
      have e : (1 - α) * (y * Real.log y - y + 1) = (1 - α) * D := by rw [hI]
      have : (1 - α) * (y * Real.log y - y + 1) = y * (-(α * ε)) + (1 - α) * (1 - y) := by
        rw [← hlog]; ring
      rw [this, hD] at e
      linear_combination e
    have : (1 - α) * (L * (1 - y)) = L * ((1 - α) * (1 - Real.exp (-ε)) + ε * y) := by
      rw [← key]; ring
    rw [this, ← hLD, hD]; ring
  constructor
  · apply le_antisymm
    · refine iInf_le_of_le 2 (iInf_le_of_le 3 (iInf_le_of_le (by decide) ?_))
      unfold dEps
      refine privCH_le _ (hnn 2) (hnn 3) fun α hα => ⟨mul_nonneg hα.1.le hε.le, ?_⟩
      rw [prof2, prof3]
      refine ⟨![L * Real.exp (-ε), 0, 0, 0], ![0, L * y, 0, 0], ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ; fin_cases ℓ <;> simp <;> positivity
      · intro ℓ; fin_cases ℓ <;> simp <;> positivity
      · intro ℓ; fin_cases ℓ <;> simp [hL.ne']
      · intro ℓ; fin_cases ℓ <;> simp [hL.ne']
      · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
          rp_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self, abs_zero, abs_neg]
        have a1 : 0 ≤ L * Real.exp (-ε) := by positivity
        have a2 : 0 ≤ L * y := by positivity
        rw [abs_of_nonneg a1, abs_of_nonneg a2]
        have q1 := young_eq hL ε
        have q2 : rp L (L * y) = L * (y * Real.log y - y + 1) := by
          unfold rp
          rw [mul_div_cancel_left₀ _ hL.ne']; ring
        rw [q2, hI]
        apply le_of_eq
        rw [← hLD, hD]
        linear_combination α * q1
    · refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_
      unfold dEps
      have easy : ∀ ℓ₀ : Fin 4,
          ((K ≤ profile fourP (fourQ K L) i ℓ₀ ∧ profile fourP (fourQ K L) j ℓ₀ ≤ L) ∨
            (K ≤ profile fourP (fourQ K L) j ℓ₀ ∧ profile fourP (fourQ K L) i ℓ₀ ≤ L)) →
          ENNReal.ofReal (1 + η) ≤ privCH (fun α => α) (profile fourP (fourQ K L) i)
            (profile fourP (fourQ K L) j) ε :=
        fun ℓ₀ h => easy_pair hK.le hL.le hε (hnn i) (hnn j) ℓ₀ h hKbig
      have h2K : K ≤ 2 * K := by linarith
      have hL0 : (0:ℝ) ≤ L := hL.le
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (refine easy 0 (Or.inl ?_); simp [prof0, prof1, prof2, prof3, hL0]; done)
        | (refine easy 0 (Or.inr ?_); simp [prof0, prof1, prof2, prof3, hL0]; done)
        | (refine easy 1 (Or.inl ?_); simp [prof0, prof1, prof2, prof3, hL0, h2K]; done)
        | (refine easy 1 (Or.inr ?_); simp [prof0, prof1, prof2, prof3, hL0, h2K]; done)
        | (simp only [Fin.reduceFinMk, prof2, prof3, single0, single1]
           exact hard_ge _ _ (by decide))
  · have hc : cEps fourP (fourQ K L) ε 2 3 ≤ ENNReal.ofReal (L * (1 - Real.exp (-ε))) := by
      unfold cEps
      refine privCH_le _ (hnn 2) (hnn 3) fun α hα => ?_
      have hm : 0 ≤ min α (1 - α) := le_min hα.1.le (by linarith [hα.2])
      refine ⟨mul_nonneg hm hε.le, ?_⟩
      rw [prof2, prof3]
      refine ⟨![L * Real.exp (-ε), 0, 0, 0], ![0, L * Real.exp (-ε), 0, 0], ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ; fin_cases ℓ <;> simp <;> positivity
      · intro ℓ; fin_cases ℓ <;> simp <;> positivity
      · intro ℓ; fin_cases ℓ <;> simp [hL.ne']
      · intro ℓ; fin_cases ℓ <;> simp [hL.ne']
      · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
          rp_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self, abs_zero, abs_neg]
        have a1 : 0 ≤ L * Real.exp (-ε) := by positivity
        rw [abs_of_nonneg a1]
        have q1 := young_eq hL ε
        have w1 : min α (1 - α) * (ε * (L * Real.exp (-ε))) ≤ α * (ε * (L * Real.exp (-ε))) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        have w2 : min α (1 - α) * (ε * (L * Real.exp (-ε)))
            ≤ (1 - α) * (ε * (L * Real.exp (-ε))) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        have e : L * (1 - Real.exp (-ε)) = α * (rp L (L * Real.exp (-ε)) + ε * (L * Real.exp (-ε)))
            + (1 - α) * (rp L (L * Real.exp (-ε)) + ε * (L * Real.exp (-ε))) := by
          rw [q1]; ring
        rw [e]; linarith
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_one.2 hC1)
    exact iInf_le_of_le 2 (iInf_le_of_le 3 (iInf_le_of_le (by decide) hc))

end PrivBayesTest.Dev.T48
end

section
set_option autoImplicit false

open scoped ENNReal Classical

namespace PrivBayesTest.Dev.T48

open PrivBayesTest.Supplement

variable {n : ℕ}

/-! ### Stage 1: crude degree classification -/

noncomputable def deg (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => G.Adj v u)).card

noncomputable def dist (a b : ℝ) (c : Fin 3) (d : ℝ) : ℝ :=
  if c = 0 then max 0 (max (a - d) (d - b)) else if c = 1 then max 0 (b - d) else max 0 (d - a)

lemma dist_lip (a b : ℝ) (c : Fin 3) {d d' : ℝ} (h : |d - d'| ≤ 1) :
    dist a b c d' ≤ dist a b c d + 1 := by
  rw [abs_le] at h
  have key : ∀ x y : ℝ, y ≤ x + 1 → max 0 y ≤ max 0 x + 1 := by
    intro x y hxy
    refine max_le ?_ ?_
    · have := le_max_left (0:ℝ) x; linarith
    · have := le_max_right (0:ℝ) x; linarith
  unfold dist
  split_ifs
  · refine key _ _ (max_le ?_ ?_)
    · have := le_max_left (a - d) (d - b); linarith
    · have := le_max_right (a - d) (d - b); linarith
  · exact key _ _ (by linarith)
  · exact key _ _ (by linarith)

noncomputable def wt (a b ε₁ : ℝ) (c : Fin 3) (d : ℝ) : ℝ := Real.exp (-(ε₁ / 4) * dist a b c d)

noncomputable def pv (a b ε₁ : ℝ) (c : Fin 3) (d : ℝ) : ℝ := wt a b ε₁ c d / ∑ c', wt a b ε₁ c' d

lemma wt_pos (a b ε₁ : ℝ) (c : Fin 3) (d : ℝ) : 0 < wt a b ε₁ c d := Real.exp_pos _

lemma wtsum_pos (a b ε₁ : ℝ) (d : ℝ) : 0 < ∑ c, wt a b ε₁ c d :=
  Finset.sum_pos (fun c _ => wt_pos a b ε₁ c d) Finset.univ_nonempty

lemma pv_nonneg (a b ε₁ : ℝ) (c : Fin 3) (d : ℝ) : 0 ≤ pv a b ε₁ c d :=
  div_nonneg (wt_pos _ _ _ _ _).le (wtsum_pos _ _ _ _).le

lemma pv_sum (a b ε₁ : ℝ) (d : ℝ) : ∑ c, pv a b ε₁ c d = 1 := by
  unfold pv
  rw [← Finset.sum_div, div_self (wtsum_pos _ _ _ _).ne']

lemma wt_ratio (a b : ℝ) {ε₁ : ℝ} (hε : 0 ≤ ε₁) (c : Fin 3) {d d' : ℝ} (h : |d - d'| ≤ 1) :
    wt a b ε₁ c d ≤ Real.exp (ε₁ / 4) * wt a b ε₁ c d' := by
  unfold wt
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h' : |d' - d| ≤ 1 := by rwa [abs_sub_comm]
  have := mul_le_mul_of_nonneg_left (dist_lip a b c (d := d) (d' := d') h)
    (show 0 ≤ ε₁ / 4 by linarith)
  linarith

lemma pv_ratio (a b : ℝ) {ε₁ : ℝ} (hε : 0 ≤ ε₁) (c : Fin 3) {d d' : ℝ} (h : |d - d'| ≤ 1) :
    pv a b ε₁ c d ≤ Real.exp (ε₁ / 2) * pv a b ε₁ c d' := by
  have h' : |d' - d| ≤ 1 := by rwa [abs_sub_comm]
  have hS : ∑ c, wt a b ε₁ c d' ≤ Real.exp (ε₁ / 4) * ∑ c, wt a b ε₁ c d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => wt_ratio a b hε c h')
  have h1 := wt_ratio a b hε c h
  unfold pv
  rw [mul_div_assoc', div_le_div_iff₀ (wtsum_pos _ _ _ _) (wtsum_pos _ _ _ _)]
  have e : Real.exp (ε₁ / 2) = Real.exp (ε₁ / 4) * Real.exp (ε₁ / 4) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := mul_le_mul h1 hS (wtsum_pos _ _ _ _).le
    (mul_nonneg (Real.exp_pos _).le (wt_pos _ _ _ _ _).le)
  linarith

/-- Probability that the vertex gets its right class. -/
lemma pv_correct (a b : ℝ) {ε₁ R : ℝ} (hε : 0 ≤ ε₁) (c : Fin 3) (d : ℝ)
    (h0 : dist a b c d = 0) (h1 : ∀ c', c' ≠ c → R ≤ dist a b c' d) :
    1 - 2 * Real.exp (-(ε₁ / 4) * R) ≤ pv a b ε₁ c d := by
  have hw : wt a b ε₁ c d = 1 := by simp [wt, h0]
  have hsum : ∑ c', wt a b ε₁ c' d ≤ 1 + 2 * Real.exp (-(ε₁ / 4) * R) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c), hw, add_comm]
    refine add_le_add le_rfl ?_
    have : ∀ c' ∈ Finset.univ.erase c, wt a b ε₁ c' d ≤ Real.exp (-(ε₁ / 4) * R) := by
      intro c' hc'
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (h1 c' (Finset.ne_of_mem_erase hc')) ?_)
      linarith
    refine le_trans (Finset.sum_le_sum this) ?_
    simp
  unfold pv
  rw [hw, le_div_iff₀ (wtsum_pos _ _ _ _)]
  set β := 2 * Real.exp (-(ε₁ / 4) * R) with hβ
  have hβ0 : 0 ≤ β := by positivity
  rcases le_or_gt β 1 with h | h
  · have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 - β by linarith)
    nlinarith [mul_nonneg hβ0 hβ0]
  · have := mul_nonpos_of_nonpos_of_nonneg (show 1 - β ≤ 0 by linarith)
      (wtsum_pos a b ε₁ d).le
    linarith

noncomputable def stage1 (a b ε₁ : ℝ) (G : SimpleGraph (Fin n)) : PMF (Fin n → Fin 3) :=
  PMF.ofFintype (fun cl => ENNReal.ofReal (∏ v, pv a b ε₁ (cl v) (deg G v))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun cl _ => Finset.prod_nonneg (fun v _ => pv_nonneg _ _ _ _ _))]
    have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 3)))
      (fun v c => pv a b ε₁ c (deg G v))).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    simp [pv_sum])

/-! ### Edge neighbours -/

lemma neighbors_data {G G' : SimpleGraph (Fin n)} (h : LEDPCount.EdgeNeighbors G G') :
    ∃ p q : Fin n, p ≠ q ∧ ∀ u v, s(u, v) ≠ s(p, q) → (G.Adj u v ↔ G'.Adj u v) := by
  obtain ⟨e, he⟩ := h
  induction e using Sym2.ind with
  | _ p q =>
    refine ⟨p, q, ?_, ?_⟩
    · have : s(p, q) ∈ symmDiff G.edgeSet G'.edgeSet := by rw [he]; rfl
      rcases Set.mem_symmDiff.1 this with ⟨h, _⟩ | ⟨h, _⟩
      · exact ((SimpleGraph.mem_edgeSet _).1 h).ne
      · exact ((SimpleGraph.mem_edgeSet _).1 h).ne
    · intro u v huv
      have : s(u, v) ∉ symmDiff G.edgeSet G'.edgeSet := by
        rw [he]; exact huv
      rw [Set.mem_symmDiff] at this
      simp only [SimpleGraph.mem_edgeSet] at this
      tauto

/-- Counting neighbours satisfying a predicate: changing one edge `pq` changes the count of `v`
only if `v ∈ {p, q}`, and then by at most one. -/
noncomputable def cnt (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => G.Adj v u ∧ P u)).card

lemma cnt_congr {G G' : SimpleGraph (Fin n)} (P : Fin n → Prop) (v : Fin n)
    (h : ∀ u, P u → (G.Adj v u ↔ G'.Adj v u)) : cnt G P v = cnt G' P v := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro u _
  exact and_congr_left (h u)

lemma cnt_le {G G' : SimpleGraph (Fin n)} (P : Fin n → Prop) (v w : Fin n)
    (h : ∀ u, u ≠ w → (G.Adj v u ↔ G'.Adj v u)) : cnt G P v ≤ cnt G' P v + 1 := by
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le w _)
  intro u hu
  rw [Finset.mem_insert]
  rcases eq_or_ne u w with e | e
  · exact Or.inl e
  · right
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨(h u e).1 hu.1, hu.2⟩

lemma cnt_zero (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (v : Fin n)
    (h : ∀ u, G.Adj v u → P u → False) : cnt G P v = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  exact h u hu.1 hu.2

section Pair

variable {G G' : SimpleGraph (Fin n)} {p q : Fin n}
  (hpq : p ≠ q) (hG : ∀ u v, s(u, v) ≠ s(p, q) → (G.Adj u v ↔ G'.Adj u v))
include hpq hG

lemma adj_off {v : Fin n} (hvp : v ≠ p) (hvq : v ≠ q) (u : Fin n) : G.Adj v u ↔ G'.Adj v u := by
  refine hG v u ?_
  rw [Ne, Sym2.eq_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact hvp h
  · exact hvq h

lemma adj_p {u : Fin n} (hu : u ≠ q) : G.Adj p u ↔ G'.Adj p u := by
  refine hG p u ?_
  rw [Ne, Sym2.eq_iff]
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact hu h
  · exact hpq h

lemma adj_q {u : Fin n} (hu : u ≠ p) : G.Adj q u ↔ G'.Adj q u := by
  refine hG q u ?_
  rw [Ne, Sym2.eq_iff]
  rintro (⟨h, _⟩ | ⟨_, h⟩)
  · exact hpq h.symm
  · exact hu h

end Pair

lemma deg_eq_cnt (G : SimpleGraph (Fin n)) (v : Fin n) : deg G v = cnt G (fun _ => True) v := by
  unfold deg cnt
  simp

lemma stage1_priv (a b : ℝ) {ε₁ : ℝ} (hε : 0 ≤ ε₁) {G G' : SimpleGraph (Fin n)}
    (h : LEDPCount.EdgeNeighbors G G') (cl : Fin n → Fin 3) :
    stage1 a b ε₁ G cl ≤ ENNReal.ofReal (Real.exp ε₁) * stage1 a b ε₁ G' cl := by
  obtain ⟨p, q, hpq, hG⟩ := neighbors_data h
  have hG' : ∀ u v, s(u, v) ≠ s(p, q) → (G'.Adj u v ↔ G.Adj u v) := fun u v h => (hG u v h).symm
  simp only [stage1, PMF.ofFintype_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  let f : Fin n → ℝ := fun v => if v ∈ ({p, q} : Finset (Fin n)) then Real.exp (ε₁ / 2) else 1
  have hf : ∏ v, f v = Real.exp ε₁ := by
    simp only [f]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_pair hpq,
      sq, ← Real.exp_add]
    ring_nf
  rw [← hf, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun v _ => pv_nonneg _ _ _ _ _) (fun v _ => ?_)
  simp only [f]
  split_ifs with hv
  · refine pv_ratio a b hε _ ?_
    have hle : ∀ (H H' : SimpleGraph (Fin n)),
        (∀ u v, s(u, v) ≠ s(p, q) → (H.Adj u v ↔ H'.Adj u v)) → deg H v ≤ deg H' v + 1 := by
      intro H H' hH
      rw [deg_eq_cnt, deg_eq_cnt]
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e <;> subst e
      · exact cnt_le _ _ q (fun u hu => adj_p hpq hH hu)
      · exact cnt_le _ _ p (fun u hu => adj_q hpq hH hu)
    have h1 : (deg G v : ℝ) ≤ deg G' v + 1 := by exact_mod_cast hle G G' hG
    have h2 : (deg G' v : ℝ) ≤ deg G v + 1 := by exact_mod_cast hle G' G hG'
    rw [abs_le]; constructor <;> linarith
  · rw [one_mul]
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have : deg G v = deg G' v := by
      rw [deg_eq_cnt, deg_eq_cnt]
      exact cnt_congr _ _ (fun u _ => adj_off hpq hG hv.1 hv.2 u)
    rw [this]

/-! ### Stage 2: the abstaining mechanism -/

def allowed (cl : Fin n → Fin 3) (v : Fin n) : Finset (Fin 4) :=
  if cl v = 0 then {0} else if cl v = 1 then {1} else {2, 3}

def hyps (cl : Fin n → Fin 3) : Finset (Fin n → Fin 4) := Fintype.piFinset (allowed cl)

noncomputable def dlt (t : ℕ) (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) (v : Fin n)
    (c : Fin 4) : ℕ :=
  if c = 2 then (t - cnt G (fun u => cl u = 0) v) + cnt G (fun u => cl u = 1) v
  else if c = 3 then (t - cnt G (fun u => cl u = 1) v) + cnt G (fun u => cl u = 0) v
  else 0

noncomputable def dh (t : ℕ) (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) (τ : Fin n → Fin 4) :
    ℕ := ∑ v, dlt t G cl v (τ v)

lemma allowed_nonempty (cl : Fin n → Fin 3) (v : Fin n) : (allowed cl v).Nonempty := by
  unfold allowed; split_ifs <;> simp

lemma hyps_nonempty (cl : Fin n → Fin 3) : (hyps cl).Nonempty :=
  Fintype.piFinset_nonempty.2 (allowed_nonempty cl)

lemma dh_lip (t : ℕ) {G G' : SimpleGraph (Fin n)}
    (h : LEDPCount.EdgeNeighbors G G') (cl : Fin n → Fin 3) {τ : Fin n → Fin 4}
    (hτ : τ ∈ hyps cl) : dh t G cl τ ≤ dh t G' cl τ + 1 := by
  obtain ⟨p, q, hpq, hG⟩ := neighbors_data h
  have hτ' : ∀ v, τ v ∈ allowed cl v := Fintype.mem_piFinset.1 hτ
  have zero : ∀ (H : SimpleGraph (Fin n)) v, cl v ≠ 2 → dlt t H cl v (τ v) = 0 := by
    intro H v hv
    have := hτ' v
    unfold allowed at this
    unfold dlt
    split_ifs at this with h0 h1
    · rw [Finset.mem_singleton] at this
      rw [this]; simp
    · rw [Finset.mem_singleton] at this
      rw [this]; simp
    · exfalso
      revert h0 h1 hv
      generalize cl v = c
      revert c; decide
  -- a single vertex can change
  have main : ∀ w o : Fin n, (∀ u, u ≠ o → (G.Adj w u ↔ G'.Adj w u)) →
      dlt t G cl w (τ w) ≤ dlt t G' cl w (τ w) + 1 := by
    intro w o hwo
    have le1 : ∀ P : Fin n → Prop, cnt G P w ≤ cnt G' P w + 1 :=
      fun P => cnt_le P w o hwo
    have le2 : ∀ P : Fin n → Prop, cnt G' P w ≤ cnt G P w + 1 :=
      fun P => cnt_le P w o (fun u hu => (hwo u hu).symm)
    have same : ∀ i : Fin 3, cl o ≠ i → cnt G (fun u => cl u = i) w = cnt G' (fun u => cl u = i) w := by
      intro i hi
      refine cnt_congr _ _ (fun u hu => hwo u ?_)
      rintro rfl
      exact hi hu
    have one : cnt G (fun u => cl u = 0) w = cnt G' (fun u => cl u = 0) w ∨
        cnt G (fun u => cl u = 1) w = cnt G' (fun u => cl u = 1) w := by
      rcases eq_or_ne (cl o) 0 with e | e
      · exact Or.inr (same 1 (by rw [e]; decide))
      · exact Or.inl (same 0 e)
    have a1 := le1 (fun u => cl u = 0)
    have a2 := le1 (fun u => cl u = 1)
    have a3 := le2 (fun u => cl u = 0)
    have a4 := le2 (fun u => cl u = 1)
    unfold dlt
    split_ifs <;> omega
  have key : ∃ w, (∀ v, v ≠ w → dlt t G cl v (τ v) = dlt t G' cl v (τ v)) ∧
      dlt t G cl w (τ w) ≤ dlt t G' cl w (τ w) + 1 := by
    have off : ∀ v, v ≠ p → v ≠ q → dlt t G cl v (τ v) = dlt t G' cl v (τ v) := by
      intro v h1 h2
      have : ∀ P : Fin n → Prop, cnt G P v = cnt G' P v :=
        fun P => cnt_congr P v (fun u _ => adj_off hpq hG h1 h2 u)
      unfold dlt
      simp only [this]
    by_cases hp : cl p = 2
    · refine ⟨p, fun v hv => ?_, main p q (fun u hu => adj_p hpq hG hu)⟩
      rcases eq_or_ne v q with e | e
      · subst e
        by_cases hq : cl v = 2
        · have : ∀ i : Fin 3, i ≠ 2 → cnt G (fun u => cl u = i) v = cnt G' (fun u => cl u = i) v := by
            intro i hi
            refine cnt_congr _ _ (fun u hu => adj_q hpq hG ?_)
            rintro rfl
            exact hi (hu.symm.trans hp)
          unfold dlt
          rw [this 0 (by decide), this 1 (by decide)]
        · rw [zero G v hq, zero G' v hq]
      · exact off v hv e
    · refine ⟨q, fun v hv => ?_, main q p (fun u hu => adj_q hpq hG hu)⟩
      rcases eq_or_ne v p with e | e
      · subst e
        rw [zero G v hp, zero G' v hp]
      · exact off v e hv
  obtain ⟨w, h1, h2⟩ := key
  unfold dh
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ w),
    Finset.sum_congr rfl (fun v hv => h1 v (Finset.ne_of_mem_erase hv))]
  omega

noncomputable def ph (lam ρ : ℝ) (t : ℕ) (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3)
    (τ : Fin n → Fin 4) : ℝ := 1 / (1 + ρ * Real.exp (lam * dh t G cl τ))

/-- The numerical conditions under which the abstaining mechanism is private. -/
structure Good (n : ℕ) (lam lam' ρ : ℝ) (t : ℕ) : Prop where
  lam_pos : 0 < lam
  lam_le : lam ≤ lam'
  rho_pos : 0 < ρ
  rho_le : ρ ≤ 1
  theta : Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1)) < 1
  kappa_lt : 2 * (Real.exp (n * Real.exp (-(2 * lam * t))) - 1 +
      Real.exp (-lam * t) / (1 - (Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1))))) / ρ ^ 2 < 1
  kappa_small : (Real.exp lam' - Real.exp (-lam)) *
      (2 * (Real.exp (n * Real.exp (-(2 * lam * t))) - 1 +
      Real.exp (-lam * t) / (1 - (Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1))))) / ρ ^ 2)
      ≤ Real.exp lam' - Real.exp lam

lemma prod_diff {ι : Type*} (U : Finset ι) (x y : ι → ℝ) {η θ : ℝ} (hθ1 : θ ≤ 1)
    (hx : ∀ i ∈ U, 0 ≤ x i) (hy : ∀ i ∈ U, 0 ≤ y i) (hyη : ∀ i ∈ U, y i ≤ η)
    (hxy : ∀ i ∈ U, x i + y i ≤ θ) (hθ : 0 ≤ θ) (hη : 0 ≤ η) :
    ∏ i ∈ U, (x i + y i) - ∏ i ∈ U, x i ≤ η * ∑ j ∈ Finset.range U.card, θ ^ j := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    have hx' : ∀ i ∈ U, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hy' : ∀ i ∈ U, 0 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have ih' := ih hx' hy' (fun i hi => hyη i (Finset.mem_insert_of_mem hi))
      (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
    have hP : ∏ i ∈ U, (x i + y i) ≤ θ ^ U.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun i hi => add_nonneg (hx' i hi) (hy' i hi))
        (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ U, (x i + y i) :=
      Finset.prod_nonneg (fun i hi => add_nonneg (hx' i hi) (hy' i hi))
    have hB : ∏ i ∈ U, x i ≤ ∏ i ∈ U, (x i + y i) :=
      Finset.prod_le_prod hx' (fun i hi => by have := hy' i hi; linarith)
    have ha0 := hx a (Finset.mem_insert_self _ _)
    have ha1 := hy a (Finset.mem_insert_self _ _)
    have ha2 := hyη a (Finset.mem_insert_self _ _)
    have ha3 : x a ≤ θ := by
      have := hxy a (Finset.mem_insert_self _ _); linarith
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Finset.sum_range_succ']
    have t1 : x a * (∏ i ∈ U, (x i + y i) - ∏ i ∈ U, x i)
        ≤ θ * (η * ∑ j ∈ Finset.range U.card, θ ^ j) :=
      mul_le_mul ha3 ih' (by linarith) hθ
    have t2 : y a * ∏ i ∈ U, (x i + y i) ≤ η * 1 :=
      mul_le_mul ha2 (le_trans hP (pow_le_one₀ hθ hθ1)) hP0 hη
    have e : ∑ j ∈ Finset.range U.card, θ ^ (j + 1) = θ * ∑ j ∈ Finset.range U.card, θ ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => pow_succ' θ j)
    rw [e, pow_zero]
    linarith

section Dom

variable {lam lam' ρ : ℝ} {t : ℕ} (hg : Good n lam lam' ρ t)
include hg

lemma sum_diff_bound (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) (h0 : Fin n → Fin 4)
    (h0m : h0 ∈ hyps cl) (hmin : ∀ τ ∈ hyps cl, dh t G cl h0 ≤ dh t G cl τ) :
    ∑ τ ∈ hyps cl, Real.exp (-lam * dh t G cl τ) - Real.exp (-lam * dh t G cl h0)
      ≤ Real.exp (n * Real.exp (-(2 * lam * t))) - 1 +
      Real.exp (-lam * t) / (1 - (Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1)))) := by
  have hl := hg.lam_pos
  set θ := Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1)) with hθdef
  have hθ1 : θ < 1 := hg.theta
  have hθ0 : 0 ≤ θ := by positivity
  have h0a : ∀ v, h0 v ∈ allowed cl v := Fintype.mem_piFinset.1 h0m
  have coord : ∀ v, ∀ c ∈ allowed cl v, dlt t G cl v (h0 v) ≤ dlt t G cl v c := by
    intro v c hc
    have hm : Function.update h0 v c ∈ hyps cl := by
      refine Fintype.mem_piFinset.2 (fun u => ?_)
      rcases eq_or_ne u v with e | e
      · subst e; simpa using hc
      · rw [Function.update_of_ne e]; exact h0a u
    have := hmin _ hm
    unfold dh at this
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
      ← Finset.sum_erase_add (f := fun u => dlt t G cl u (Function.update h0 v c u))
        _ (Finset.mem_univ v)] at this
    have e : ∑ u ∈ Finset.univ.erase v, dlt t G cl u (Function.update h0 v c u)
        = ∑ u ∈ Finset.univ.erase v, dlt t G cl u (h0 u) :=
      Finset.sum_congr rfl (fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)])
    rw [e, Function.update_self] at this
    omega
  let x : Fin n → ℝ := fun v => Real.exp (-lam * dlt t G cl v (h0 v))
  let y : Fin n → ℝ := fun v =>
    ∑ c ∈ allowed cl v, Real.exp (-lam * dlt t G cl v c) - x v
  have hsum : ∑ τ ∈ hyps cl, Real.exp (-lam * dh t G cl τ) = ∏ v, (x v + y v) := by
    have e : ∀ v, x v + y v = ∑ c ∈ allowed cl v, Real.exp (-lam * dlt t G cl v c) :=
      fun v => by simp only [y]; ring
    simp only [e]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    unfold dh
    rw [← Real.exp_sum, Nat.cast_sum, Finset.mul_sum]
  have hx0 : Real.exp (-lam * dh t G cl h0) = ∏ v, x v := by
    unfold dh
    rw [← Real.exp_sum, Nat.cast_sum, Finset.mul_sum]
  -- bounds on y
  have yb : ∀ v, 0 ≤ y v ∧ (dlt t G cl v (h0 v) = 0 → y v ≤ Real.exp (-(2 * lam * t))) ∧
      (dlt t G cl v (h0 v) ≠ 0 → y v ≤ Real.exp (-lam * t)) := by
    intro v
    have one : ∀ c : Fin 4, allowed cl v = {c} → y v = 0 := by
      intro c hc
      have : h0 v = c := by
        have := h0a v
        rwa [hc, Finset.mem_singleton] at this
      simp only [y, x, hc, Finset.sum_singleton, this, sub_self]
    have triv : y v = 0 → 0 ≤ y v ∧
        (dlt t G cl v (h0 v) = 0 → y v ≤ Real.exp (-(2 * lam * t))) ∧
        (dlt t G cl v (h0 v) ≠ 0 → y v ≤ Real.exp (-lam * t)) := by
      intro h
      rw [h]
      exact ⟨le_rfl, fun _ => (Real.exp_pos _).le, fun _ => (Real.exp_pos _).le⟩
    by_cases c0 : cl v = 0
    · exact triv (one 0 (by simp [allowed, c0]))
    by_cases c1 : cl v = 1
    · exact triv (one 1 (by simp [allowed, c1]))
    have hal : allowed cl v = {2, 3} := by simp [allowed, c0, c1]
    have hsum2 : 2 * t ≤ dlt t G cl v 2 + dlt t G cl v 3 := by
      unfold dlt
      simp only [show ((3:Fin 4) = 2) = False by decide, if_true, if_false]
      omega
    obtain ⟨o, ho, hyv⟩ : ∃ o ∈ allowed cl v, y v = Real.exp (-lam * dlt t G cl v o) ∧
        2 * t ≤ dlt t G cl v (h0 v) + dlt t G cl v o := by
      have := h0a v
      rw [hal, Finset.mem_insert, Finset.mem_singleton] at this
      have pair : ∀ f : Fin 4 → ℝ, ∑ c ∈ ({2, 3} : Finset (Fin 4)), f c = f 2 + f 3 :=
        fun f => Finset.sum_pair (by decide)
      rcases this with e | e
      · refine ⟨3, by rw [hal]; decide, ?_, by rw [e]; exact hsum2⟩
        simp only [y, x, hal, pair, e]; ring
      · refine ⟨2, by rw [hal]; decide, ?_, by rw [e, add_comm]; exact hsum2⟩
        simp only [y, x, hal, pair, e]; ring
    obtain ⟨hy1, hy2⟩ := hyv
    have hmo := coord v o ho
    refine ⟨by rw [hy1]; positivity, fun h => ?_, fun h => ?_⟩
    · rw [hy1]
      apply Real.exp_le_exp.2
      have : (2 * t : ℝ) ≤ dlt t G cl v o := by
        exact_mod_cast (show 2 * t ≤ dlt t G cl v o by omega)
      have := mul_le_mul_of_nonneg_left this hl.le
      linarith
    · rw [hy1]
      apply Real.exp_le_exp.2
      have : (t : ℝ) ≤ dlt t G cl v o := by
        exact_mod_cast (show t ≤ dlt t G cl v o by omega)
      have := mul_le_mul_of_nonneg_left this hl.le
      linarith
  set U := Finset.univ.filter (fun v => dlt t G cl v (h0 v) ≠ 0) with hU
  set S := Finset.univ.filter (fun v => ¬ dlt t G cl v (h0 v) ≠ 0) with hS
  have split : ∀ f : Fin n → ℝ, ∏ v, f v = (∏ v ∈ S, f v) * ∏ v ∈ U, f v := by
    intro f
    rw [mul_comm, hU, hS, Finset.prod_filter_mul_prod_filter_not]
  have xS : ∀ v ∈ S, x v = 1 := by
    intro v hv
    rw [hS, Finset.mem_filter, not_not] at hv
    simp [x, hv.2]
  have PS1 : ∏ v ∈ S, (x v + y v) ≤ Real.exp (n * Real.exp (-(2 * lam * t))) := by
    have : ∀ v ∈ S, x v + y v ≤ Real.exp (Real.exp (-(2 * lam * t))) := by
      intro v hv
      rw [xS v hv]
      rw [hS, Finset.mem_filter, not_not] at hv
      have := (yb v).2.1 hv.2
      have := Real.add_one_le_exp (Real.exp (-(2 * lam * t)))
      linarith
    refine le_trans (Finset.prod_le_prod (fun v hv => ?_) this) ?_
    · rw [xS v hv]; have := (yb v).1; linarith
    rw [Finset.prod_const, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have PS0 : 1 ≤ ∏ v ∈ S, (x v + y v) := by
    refine Finset.one_le_prod (fun v hv => ?_)
    rw [xS v hv]; have := (yb v).1; linarith
  have uU : ∀ v ∈ U, 0 ≤ x v ∧ 0 ≤ y v ∧ y v ≤ Real.exp (-lam * t) ∧ x v + y v ≤ θ := by
    intro v hv
    rw [hU, Finset.mem_filter] at hv
    have h1 := (yb v).2.2 hv.2
    have h2 : x v ≤ Real.exp (-lam) := by
      apply Real.exp_le_exp.2
      have : (1:ℝ) ≤ dlt t G cl v (h0 v) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hv.2
      have := mul_le_mul_of_nonneg_left this hl.le
      linarith
    have h3 : Real.exp (-lam * t) ≤ Real.exp (-lam * ((t:ℝ) - 1)) :=
      Real.exp_le_exp.2 (by linarith)
    exact ⟨(Real.exp_pos _).le, (yb v).1, h1, by rw [hθdef]; linarith⟩
  have PU1 : ∏ v ∈ U, (x v + y v) ≤ 1 := by
    refine Finset.prod_le_one (fun v hv => ?_) (fun v hv => ?_)
    · have := uU v hv; linarith [this.1, this.2.1]
    · have := (uU v hv).2.2.2; linarith
  have PU0 : 0 ≤ ∏ v ∈ U, (x v + y v) :=
    Finset.prod_nonneg (fun v hv => by have := uU v hv; linarith [this.1, this.2.1])
  have diff : ∏ v ∈ U, (x v + y v) - ∏ v ∈ U, x v ≤ Real.exp (-lam * t) / (1 - θ) := by
    refine le_trans (prod_diff U x y hθ1.le (fun v hv => (uU v hv).1) (fun v hv => (uU v hv).2.1)
      (fun v hv => (uU v hv).2.2.1) (fun v hv => (uU v hv).2.2.2) hθ0 (Real.exp_pos _).le) ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := (summable_geometric_of_lt_one hθ0 hθ1).sum_le_tsum (Finset.range U.card)
      (fun i _ => pow_nonneg hθ0 i)
    rwa [tsum_geometric_of_lt_one hθ0 hθ1] at this
  rw [hsum, hx0, split (fun v => x v + y v), split x]
  rw [Finset.prod_eq_one xS, one_mul]
  have : (∏ v ∈ S, (x v + y v) - 1) * ∏ v ∈ U, (x v + y v)
      ≤ (Real.exp (n * Real.exp (-(2 * lam * t))) - 1) * 1 :=
    mul_le_mul (by linarith) PU1 PU0 (by linarith)
  linarith

lemma ph_pos (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) (τ : Fin n → Fin 4) :
    0 < ph lam ρ t G cl τ := by
  have := hg.rho_pos
  unfold ph; positivity

lemma ph_lt_one (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) (τ : Fin n → Fin 4) :
    ph lam ρ t G cl τ < 1 := by
  have := hg.rho_pos
  have h : 0 < ρ * Real.exp (lam * dh t G cl τ) := by positivity
  unfold ph
  rw [div_lt_one (by linarith)]; linarith

/-- Dominance (Lemma 4.9). -/
lemma dominance (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) (h0 : Fin n → Fin 4)
    (h0m : h0 ∈ hyps cl) (hmin : ∀ τ ∈ hyps cl, dh t G cl h0 ≤ dh t G cl τ) :
    ∑ τ ∈ (hyps cl).erase h0, ph lam ρ t G cl τ ≤
      (2 * (Real.exp (n * Real.exp (-(2 * lam * t))) - 1 +
      Real.exp (-lam * t) / (1 - (Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1))))) / ρ ^ 2)
        * (1 - ph lam ρ t G cl h0) := by
  have hρ := hg.rho_pos
  have hb := sum_diff_bound hg G cl h0 h0m hmin
  set Ψ := Real.exp (n * Real.exp (-(2 * lam * t))) - 1 +
      Real.exp (-lam * t) / (1 - (Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1)))) with hΨ
  have hΨ0 : 0 ≤ Ψ := by
    have h1 : 1 ≤ Real.exp (n * Real.exp (-(2 * lam * t))) := Real.one_le_exp (by positivity)
    have h2 : 0 < 1 - (Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1))) := by
      linarith [hg.theta]
    have h3 := div_nonneg (Real.exp_pos (-lam * t)).le h2.le
    linarith
  have h1 : ∑ τ ∈ (hyps cl).erase h0, ph lam ρ t G cl τ ≤ Ψ / ρ := by
    have : ∀ τ ∈ (hyps cl).erase h0,
        ph lam ρ t G cl τ ≤ Real.exp (-lam * dh t G cl τ) / ρ := by
      intro τ _
      unfold ph
      rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_div]
      apply one_div_le_one_div_of_le
      · positivity
      · rw [mul_comm]; linarith
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    rw [← Finset.sum_erase_add _ _ h0m] at hb
    linarith
  have h2 : ρ / 2 ≤ 1 - ph lam ρ t G cl h0 := by
    unfold ph
    set E := Real.exp (lam * dh t G cl h0) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hg.lam_pos.le (Nat.cast_nonneg _))
    have hρE : ρ ≤ ρ * E := le_mul_of_one_le_right hρ.le hE1
    have hpos : 0 < 1 + ρ * E := by linarith
    have e : 1 - 1 / (1 + ρ * E) = ρ * E / (1 + ρ * E) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ two_pos hpos]
    have := hg.rho_le
    have a : ρ * (ρ * E) ≤ 1 * (ρ * E) :=
      mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have h3 : Ψ / ρ = 2 * Ψ / ρ ^ 2 * (ρ / 2) := by
    field_simp
  refine le_trans h1 (h3 ▸ mul_le_mul_of_nonneg_left h2 ?_)
  exact div_nonneg (by linarith) (by positivity)

lemma exists_min (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) :
    ∃ h0 ∈ hyps cl, ∀ τ ∈ hyps cl, dh t G cl h0 ≤ dh t G cl τ :=
  Finset.exists_min_image _ _ (hyps_nonempty cl)

lemma ph_sum_le (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) :
    ∑ τ ∈ hyps cl, ph lam ρ t G cl τ ≤ 1 := by
  obtain ⟨h0, h0m, hmin⟩ := exists_min hg G cl
  have hd := dominance hg G cl h0 h0m hmin
  have hk := hg.kappa_lt
  rw [← Finset.sum_erase_add _ _ h0m]
  have h1 := ph_lt_one hg G cl h0
  have := mul_le_mul_of_nonneg_right hk.le (show 0 ≤ 1 - ph lam ρ t G cl h0 by linarith)
  linarith

noncomputable def mass (lam ρ : ℝ) (t : ℕ) (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3)
    (τ : Fin n → Fin 4) : ℝ :=
  (if τ ∈ hyps cl then ph lam ρ t G cl τ else 0) +
    (if τ = (fun _ => 0) then 1 - ∑ τ' ∈ hyps cl, ph lam ρ t G cl τ' else 0)

lemma mass_nonneg (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) (τ : Fin n → Fin 4) :
    0 ≤ mass lam ρ t G cl τ := by
  have h1 := ph_sum_le hg G cl
  have h2 := (ph_pos hg G cl τ).le
  unfold mass
  refine add_nonneg ?_ ?_
  · split_ifs
    exacts [h2, le_rfl]
  · split_ifs
    exacts [by linarith, le_rfl]

lemma mass_sum (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) :
    ∑ τ, mass lam ρ t G cl τ = 1 := by
  unfold mass
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq']
  simp

noncomputable def stage2 (G : SimpleGraph (Fin n)) (cl : Fin n → Fin 3) : PMF (Fin n → Fin 4) :=
  PMF.ofFintype (fun τ => ENNReal.ofReal (mass lam ρ t G cl τ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => mass_nonneg hg G cl τ), mass_sum hg,
      ENNReal.ofReal_one])

lemma mass_priv {G G' : SimpleGraph (Fin n)}
    (h : LEDPCount.EdgeNeighbors G G') (cl : Fin n → Fin 3) (τ : Fin n → Fin 4) :
    mass lam ρ t G cl τ ≤ Real.exp lam' * mass lam ρ t G' cl τ := by
  have hρ := hg.rho_pos
  have hl := hg.lam_pos
  have h' : LEDPCount.EdgeNeighbors G' G := by
    obtain ⟨e, he⟩ := h
    exact ⟨e, by rw [symmDiff_comm]; exact he⟩
  have lip : ∀ σ ∈ hyps cl, (dh t G' cl σ : ℝ) ≤ dh t G cl σ + 1 ∧
      (dh t G cl σ : ℝ) ≤ dh t G' cl σ + 1 := by
    intro σ hσ
    exact ⟨by exact_mod_cast dh_lip t h' cl hσ, by exact_mod_cast dh_lip t h cl hσ⟩
  -- ratio for p
  have pr : ∀ (H H' : SimpleGraph (Fin n)) σ, (dh t H' cl σ : ℝ) ≤ dh t H cl σ + 1 →
      ph lam ρ t H cl σ ≤ Real.exp lam * ph lam ρ t H' cl σ := by
    intro H H' σ hd
    unfold ph
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : 1 ≤ Real.exp lam := Real.one_le_exp hl.le
    have h2 : Real.exp (lam * dh t H' cl σ) ≤ Real.exp lam * Real.exp (lam * dh t H cl σ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hd hl.le
      linarith
    have := mul_le_mul_of_nonneg_left h2 hρ.le
    linarith
  have expl : Real.exp lam ≤ Real.exp lam' := Real.exp_le_exp.2 hg.lam_le
  have part1 : (if τ ∈ hyps cl then ph lam ρ t G cl τ else 0)
      ≤ Real.exp lam' * (if τ ∈ hyps cl then ph lam ρ t G' cl τ else 0) := by
    split_ifs with hτ
    · exact le_trans (pr G G' τ (lip τ hτ).1)
        (mul_le_mul_of_nonneg_right expl (ph_pos hg _ _ _).le)
    · simp
  have part2 : 1 - ∑ σ ∈ hyps cl, ph lam ρ t G cl σ
      ≤ Real.exp lam' * (1 - ∑ σ ∈ hyps cl, ph lam ρ t G' cl σ) := by
    obtain ⟨h0, h0m, hmin⟩ := exists_min hg G' cl
    have hd := dominance hg G' cl h0 h0m hmin
    have hks := hg.kappa_small
    set κ := 2 * (Real.exp (n * Real.exp (-(2 * lam * t))) - 1 +
      Real.exp (-lam * t) / (1 - (Real.exp (-lam) + Real.exp (-lam * ((t:ℝ) - 1))))) / ρ ^ 2 with hκ
    have key : 1 - ph lam ρ t G cl h0 ≤ Real.exp lam * (1 - ph lam ρ t G' cl h0) := by
      have hd' := (lip h0 h0m).2
      unfold ph
      set E := Real.exp (lam * dh t G' cl h0) with hE
      set E' := Real.exp (lam * dh t G cl h0) with hE'
      have h2 : E' ≤ Real.exp lam * E := by
        rw [hE, hE', ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hd' hl.le
        linarith
      have h1 : 1 ≤ Real.exp lam := Real.one_le_exp hl.le
      have hEp : 0 < E := Real.exp_pos _
      have hE'p : 0 < E' := Real.exp_pos _
      have p1 : 0 < 1 + ρ * E := by positivity
      have p2 : 0 < 1 + ρ * E' := by positivity
      have e1 : 1 - 1 / (1 + ρ * E) = ρ * E / (1 + ρ * E) := by field_simp; ring
      have e2 : 1 - 1 / (1 + ρ * E') = ρ * E' / (1 + ρ * E') := by field_simp; ring
      rw [e1, e2, mul_div_assoc', div_le_div_iff₀ p2 p1]
      have b : E' * (ρ * E) ≤ (Real.exp lam * E) * (ρ * E') := by
        have : E' * (ρ * E) = (1 * E) * (ρ * E') := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hEp.le) (by positivity)
      have c : E' * (1 + ρ * E) ≤ Real.exp lam * E * (1 + ρ * E') := by linarith
      have := mul_le_mul_of_nonneg_left c hρ.le
      linarith
    have q1 : ∑ σ ∈ (hyps cl).erase h0, ph lam ρ t G' cl σ
        ≤ Real.exp lam * ∑ σ ∈ (hyps cl).erase h0, ph lam ρ t G cl σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun σ hσ => pr G' G σ (lip σ (Finset.mem_of_mem_erase hσ)).2)
    rw [← Finset.sum_erase_add _ _ h0m, ← Finset.sum_erase_add (f := ph lam ρ t G' cl) _ h0m]
    set Q := ∑ σ ∈ (hyps cl).erase h0, ph lam ρ t G' cl σ
    set Q' := ∑ σ ∈ (hyps cl).erase h0, ph lam ρ t G cl σ
    set r := 1 - ph lam ρ t G' cl h0 with hr
    have hr0 : 0 ≤ r := by
      have := ph_lt_one hg G' cl h0
      rw [hr]; linarith
    have q2 : Real.exp (-lam) * Q ≤ Q' := by
      have := mul_le_mul_of_nonneg_left q1 (Real.exp_pos (-lam)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    have e1 : 0 ≤ Real.exp lam' - Real.exp (-lam) := by
      have : Real.exp (-lam) ≤ Real.exp lam' :=
        Real.exp_le_exp.2 (by linarith [hg.lam_le])
      linarith
    have a1 := mul_le_mul_of_nonneg_left hd e1
    have a2 := mul_le_mul_of_nonneg_right hks hr0
    have a3 : (Real.exp lam' - Real.exp (-lam)) * Q ≤ (Real.exp lam' - Real.exp lam) * r := by
      refine le_trans a1 ?_
      rw [← mul_assoc]; exact a2
    have e2 : 1 - (Q' + ph lam ρ t G cl h0) = (1 - ph lam ρ t G cl h0) - Q' := by ring
    have e3 : 1 - (Q + ph lam ρ t G' cl h0) = r - Q := by rw [hr]; ring
    rw [e2, e3]
    linarith
  unfold mass
  rw [mul_add]
  refine add_le_add part1 ?_
  split_ifs
  · exact part2
  · simp

lemma stage2_priv {G G' : SimpleGraph (Fin n)}
    (h : LEDPCount.EdgeNeighbors G G') (cl : Fin n → Fin 3) (S : Set (Fin n → Fin 4)) :
    (stage2 hg G cl).toOuterMeasure S
      ≤ ENNReal.ofReal (Real.exp lam') * (stage2 hg G' cl).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun τ => ?_)
  by_cases hτ : τ ∈ S
  · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
    simp only [stage2, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (mass_priv hg h cl τ)
  · rw [Set.indicator_of_notMem hτ]; simp

noncomputable def mech (a b ε₁ : ℝ) (G : SimpleGraph (Fin n)) : PMF (Fin n → Fin 4) :=
  (stage1 a b ε₁ G).bind (fun cl => stage2 hg G cl)

lemma mech_dp (a b : ℝ) {ε₁ ε : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ + lam' ≤ ε) :
    IsEdgeDP ε (mech hg a b ε₁) := by
  intro G G' h S
  unfold mech
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun cl => ?_)
  have h1 := stage1_priv a b hε₁ h cl
  have h2 := stage2_priv hg h cl S
  refine le_trans (mul_le_mul' h1 h2) ?_
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hε)) le_rfl

/-- Success probability of the mechanism: the right classes and then the right labelling. -/
lemma mech_success (a b ε₁ : ℝ) (G : SimpleGraph (Fin n)) (σ : Fin n → Fin 4)
    (cl : Fin n → Fin 3) (hσ : σ ∈ hyps cl) (hd : dh t G cl σ = 0) :
    (∏ v, pv a b ε₁ (cl v) (deg G v)) * (1 / (1 + ρ))
      ≤ ((mech hg a b ε₁ G).toOuterMeasure (recovers σ)).toReal := by
  have hρ := hg.rho_pos
  have hP : 0 ≤ ∏ v, pv a b ε₁ (cl v) (deg G v) :=
    Finset.prod_nonneg (fun v _ => pv_nonneg _ _ _ _ _)
  have hne : (mech hg a b ε₁ G).toOuterMeasure (recovers σ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    refine le_trans ((mech hg a b ε₁ G).toOuterMeasure.mono (Set.subset_univ _)) ?_
    exact le_of_eq (((mech hg a b ε₁ G).toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _))
  rw [← ENNReal.ofReal_le_iff_le_toReal hne, ENNReal.ofReal_mul hP]
  have h1 : mech hg a b ε₁ G σ ≤ (mech hg a b ε₁ G).toOuterMeasure (recovers σ) := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine (mech hg a b ε₁ G).toOuterMeasure.mono ?_
    rw [Set.singleton_subset_iff]
    exact ⟨Equiv.refl _, fun v => rfl⟩
  refine le_trans ?_ h1
  unfold mech
  rw [PMF.bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum cl)
  refine mul_le_mul' (le_of_eq (by simp [stage1])) ?_
  simp only [stage2, PMF.ofFintype_apply]
  apply ENNReal.ofReal_le_ofReal
  have hp : ph lam ρ t G cl σ = 1 / (1 + ρ) := by simp [ph, hd]
  have h2 := ph_sum_le hg G cl
  unfold mass
  rw [if_pos hσ, hp]
  have : 0 ≤ (if σ = (fun _ => 0) then 1 - ∑ τ' ∈ hyps cl, ph lam ρ t G cl τ' else 0) := by
    split_ifs
    exacts [by linarith, le_rfl]
  linarith

end Dom

end PrivBayesTest.Dev.T48
end

section
set_option autoImplicit false

open scoped Classical

namespace PrivBayesTest.Dev.T48

open PrivBayesTest.Supplement

variable {n k : ℕ}

abbrev Edge (n : ℕ) : Type := {x : Fin n × Fin n // x.1 < x.2}

noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (Edge n → Bool) where
  toFun G e := decide (G.Adj e.1.1 e.1.2)
  invFun f := SimpleGraph.fromRel (fun u v => ∃ h : u < v, f ⟨(u, v), h⟩ = true)
  left_inv G := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      refine ⟨h.ne, ?_⟩
      rcases lt_or_gt_of_ne h.ne with l | l
      · exact Or.inl ⟨l, h⟩
      · exact Or.inr ⟨l, h.symm⟩
  right_inv f := by
    funext ⟨⟨u, v⟩, h⟩
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨_, h'⟩ | ⟨h'', _⟩⟩
      · exact h'
      · exact absurd h'' (not_lt_of_gt h)
    · intro hf
      exact ⟨ne_of_lt h, Or.inl ⟨h, hf⟩⟩

lemma graph_sum (g : Edge n → Bool → ℝ) :
    ∑ G : SimpleGraph (Fin n), ∏ e : Edge n, g e (decide (G.Adj e.1.1 e.1.2))
      = ∏ e : Edge n, (g e true + g e false) := by
  have h1 : ∑ G : SimpleGraph (Fin n), ∏ e : Edge n, g e (decide (G.Adj e.1.1 e.1.2))
      = ∑ f : Edge n → Bool, ∏ e, g e (f e) :=
    Fintype.sum_equiv (graphEquiv n) _ _ (fun G => rfl)
  rw [h1, ← Fintype.prod_sum]
  simp only [Fintype.sum_bool]

noncomputable def base (W : Matrix (Fin k) (Fin k) ℝ) (σ : Fin n → Fin k) (e : Edge n)
    (b : Bool) : ℝ :=
  if b then W (σ e.1.1) (σ e.1.2) else 1 - W (σ e.1.1) (σ e.1.2)

lemma sbm_eq (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ) (σ : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) :
    sbmWeight p W σ G
      = (∏ v, p (σ v)) * ∏ e : Edge n, base W σ e (decide (G.Adj e.1.1 e.1.2)) := by
  unfold sbmWeight
  congr 1
  have h1 : ∏ e : Edge n, base W σ e (decide (G.Adj e.1.1 e.1.2))
      = ∏ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2),
          (if G.Adj x.1 x.2 then W (σ x.1) (σ x.2) else 1 - W (σ x.1) (σ x.2)) := by
    rw [Finset.prod_subtype (p := fun x : Fin n × Fin n => x.1 < x.2)
      (Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2)) (fun x => by simp)]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    simp [base]
  rw [h1]
  symm
  refine Finset.prod_finset_product _ _ _ (fun x => by simp)

lemma sbm_nonneg {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ} (hp : ∀ i, 0 ≤ p i)
    (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) (σ : Fin n → Fin k) (G : SimpleGraph (Fin n)) :
    0 ≤ sbmWeight p W σ G := by
  rw [sbm_eq]
  refine mul_nonneg (Finset.prod_nonneg (fun v _ => hp _)) (Finset.prod_nonneg (fun e _ => ?_))
  unfold base
  split_ifs
  · exact (hW _ _).1
  · have := (hW (σ e.1.1) (σ e.1.2)).2; linarith

lemma sbm_zero (p : Fin k → ℝ) {W : Matrix (Fin k) (Fin k) ℝ} (hWs : ∀ i j, W i j = W j i)
    (σ : Fin n → Fin k) (G : SimpleGraph (Fin n)) {u v : Fin n} (h : G.Adj u v)
    (h0 : W (σ u) (σ v) = 0) : sbmWeight p W σ G = 0 := by
  rw [sbm_eq]
  refine mul_eq_zero_of_right _ ?_
  rcases lt_or_gt_of_ne h.ne with l | l
  · refine Finset.prod_eq_zero (Finset.mem_univ (⟨(u, v), l⟩ : Edge n)) ?_
    simp [base, h, h0]
  · refine Finset.prod_eq_zero (Finset.mem_univ (⟨(v, u), l⟩ : Edge n)) ?_
    simp [base, h.symm, hWs (σ v), h0]

noncomputable def edgeTo (v u : Fin n) (h : u ≠ v) : Edge n :=
  if l : v < u then ⟨(v, u), l⟩ else ⟨(u, v), lt_of_le_of_ne (not_lt.1 l) h⟩

noncomputable def starF (f : Fin n → Bool → ℝ) (v : Fin n) (e : Edge n) (b : Bool) : ℝ :=
  if e.1.1 = v then f e.1.2 b else if e.1.2 = v then f e.1.1 b else 1

lemma prod_star (v : Fin n) (F : Edge n → ℝ)
    (hF : ∀ e : Edge n, e.1.1 ≠ v → e.1.2 ≠ v → F e = 1) (g : Fin n → ℝ)
    (hg : ∀ u (h : u ≠ v), F (edgeTo v u h) = g u) :
    ∏ e, F e = ∏ u ∈ Finset.univ.erase v, g u := by
  symm
  refine Finset.prod_bij_ne_one (fun u hu _ => edgeTo v u (Finset.ne_of_mem_erase hu))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro u1 h1 _ u2 h2 _ he
    have n1 := Finset.ne_of_mem_erase h1
    have n2 := Finset.ne_of_mem_erase h2
    unfold edgeTo at he
    split_ifs at he <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
    · exact he.2
    · exact absurd he.1.symm n2
    · exact absurd he.1 n1
    · exact he.1
  · intro e _ he
    have : e.1.1 = v ∨ e.1.2 = v := by
      by_contra hc
      rw [not_or] at hc
      exact he (hF e hc.1 hc.2)
    obtain ⟨⟨a, b⟩, hab⟩ := e
    rcases this with h | h
    · change a = v at h
      subst h
      have hb : b ≠ a := (ne_of_lt hab).symm
      have e1 : edgeTo a b hb = ⟨(a, b), hab⟩ := by unfold edgeTo; rw [dif_pos hab]
      refine ⟨b, Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩, ?_, e1⟩
      rw [← hg b hb, e1]; exact he
    · change b = v at h
      subst h
      have ha : a ≠ b := ne_of_lt hab
      have e1 : edgeTo b a ha = ⟨(a, b), hab⟩ := by
        unfold edgeTo; rw [dif_neg (not_lt_of_gt hab)]
      refine ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩, ?_, e1⟩
      rw [← hg a ha, e1]; exact he
  · intro u hu _
    exact (hg u _).symm

/-- The marginal of the star of the vertex `v`. -/
lemma star_marginal (W : Matrix (Fin 4) (Fin 4) ℝ) (hWs : ∀ i j, W i j = W j i)
    (v : Fin n) (i : Fin 4) (f : Fin 4 → Bool → ℝ) :
    ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
      sbmWeight (fun _ => 1/4) W σ G *
        (if σ v = i then ∏ u ∈ Finset.univ.erase v, f (σ u) (decide (G.Adj v u)) else 0)
    = 1/4 * (∑ j, 1/4 * (W i j * f j true + (1 - W i j) * f j false)) ^ (n - 1) := by
  set g : Fin 4 → ℝ := fun j => W i j * f j true + (1 - W i j) * f j false with hg
  have inner : ∀ σ : Fin n → Fin 4, σ v = i → ∑ G : SimpleGraph (Fin n),
      (∏ e : Edge n, base W σ e (decide (G.Adj e.1.1 e.1.2))) *
        ∏ u ∈ Finset.univ.erase v, f (σ u) (decide (G.Adj v u))
      = ∏ u ∈ Finset.univ.erase v, g (σ u) := by
    intro σ hσ
    have star : ∀ G : SimpleGraph (Fin n),
        ∏ u ∈ Finset.univ.erase v, f (σ u) (decide (G.Adj v u))
        = ∏ e : Edge n, starF (fun u => f (σ u)) v e (decide (G.Adj e.1.1 e.1.2)) := by
      intro G
      symm
      refine prod_star v _ ?_ _ ?_
      · intro e h1 h2
        simp [starF, h1, h2]
      · intro u hu
        unfold edgeTo
        split_ifs with l
        · simp [starF]
        · simp only [starF, if_neg hu, if_true]
          rw [decide_eq_decide.2 (G.adj_comm u v)]
    simp_rw [star, ← Finset.prod_mul_distrib]
    rw [graph_sum (fun e b => base W σ e b * starF (fun u => f (σ u)) v e b)]
    refine prod_star v _ ?_ _ ?_
    · intro e h1 h2
      simp [base, starF, h1, h2]
    · intro u hu
      unfold edgeTo
      split_ifs with l
      · simp [base, starF, hg, hσ]
      · simp only [base, starF, if_neg hu, if_true, hg, hσ, hWs (σ u) i]
        simp
  have step : ∀ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
      sbmWeight (fun _ => 1/4) W σ G *
        (if σ v = i then ∏ u ∈ Finset.univ.erase v, f (σ u) (decide (G.Adj v u)) else 0)
      = ∏ u, (if u = v then (if σ u = i then 1/4 else 0) else 1/4 * g (σ u)) := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), if_pos rfl]
    have e : ∏ u ∈ Finset.univ.erase v,
        (if u = v then (if σ u = i then (1:ℝ)/4 else 0) else 1/4 * g (σ u))
        = (∏ u ∈ Finset.univ.erase v, (1:ℝ)/4) * ∏ u ∈ Finset.univ.erase v, g (σ u) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun u hu => if_neg (Finset.ne_of_mem_erase hu))
    rw [e]
    split_ifs with h
    · simp_rw [sbm_eq, mul_assoc]
      rw [← Finset.mul_sum, inner σ h,
        ← Finset.mul_prod_erase Finset.univ (fun _ : Fin n => (1:ℝ)/4) (Finset.mem_univ v)]
      ring
    · simp
  simp_rw [step]
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 4)))
      (fun u j => if u = v then (if j = i then (1:ℝ)/4 else 0) else 1/4 * g j)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  congr 1
  · simp
  · rw [Finset.prod_congr rfl (g := fun _ => ∑ j, 1/4 * g j)
      (fun u hu => by simp only [if_neg (Finset.ne_of_mem_erase hu)]), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- The SBM law has total mass one. -/
lemma sbm_total (W : Matrix (Fin 4) (Fin 4) ℝ) (hWs : ∀ i j, W i j = W j i) (hn : 0 < n) :
    ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n), sbmWeight (fun _ => 1/4) W σ G = 1 := by
  let v : Fin n := ⟨0, hn⟩
  have h := fun i => star_marginal W hWs v i (fun _ _ => 1)
  have e : ∀ i : Fin 4, (∑ j, (1:ℝ)/4 * (W i j * 1 + (1 - W i j) * 1)) = 1 := by
    intro i
    have : ∀ j, (1:ℝ)/4 * (W i j * 1 + (1 - W i j) * 1) = 1/4 := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    simp
  simp only [e, one_pow, mul_one, Finset.prod_const_one] at h
  have : ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n), sbmWeight (fun _ => 1/4) W σ G
      = ∑ i : Fin 4, ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
          sbmWeight (fun _ => 1/4) W σ G * (if σ v = i then 1 else 0) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    simp
  rw [this, Finset.sum_congr rfl (fun i _ => h i)]
  simp

/-- Chernoff bound for the number of neighbours of `v` whose community satisfies `P`. -/
lemma chernoff_nbr (W : Matrix (Fin 4) (Fin 4) ℝ) (hWs : ∀ i j, W i j = W j i)
    (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) (v : Fin n) (i : Fin 4) (P : Fin 4 → Prop) [DecidablePred P]
    (s a q : ℝ) (hq : ∑ j, (if P j then W i j / 4 else 0) = q) :
    ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
      sbmWeight (fun _ => 1/4) W σ G *
        (if σ v = i ∧ s * a ≤ s * ((Finset.univ.filter
          (fun u => G.Adj v u ∧ P (σ u))).card : ℝ) then 1 else 0)
    ≤ Real.exp (((n - 1 : ℕ) : ℝ) * (q * (Real.exp s - 1)) - s * a) := by
  set f : Fin 4 → Bool → ℝ := fun j b => if b = true ∧ P j then Real.exp s else 1 with hf
  have hprod : ∀ (σ : Fin n → Fin 4) (G : SimpleGraph (Fin n)),
      ∏ u ∈ Finset.univ.erase v, f (σ u) (decide (G.Adj v u))
      = Real.exp (s * ((Finset.univ.filter (fun u => G.Adj v u ∧ P (σ u))).card : ℝ)) := by
    intro σ G
    have e : Finset.univ.filter (fun u => G.Adj v u ∧ P (σ u))
        = (Finset.univ.erase v).filter (fun u => G.Adj v u ∧ P (σ u)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => ⟨h.1.ne', h⟩, fun h => h.2⟩
    simp only [hf, decide_eq_true_eq]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← e, mul_comm,
      Real.exp_nat_mul]
  have hnn := fun (σ : Fin n → Fin 4) G =>
    sbm_nonneg (p := fun _ : Fin 4 => (1:ℝ)/4) (fun _ => by norm_num) hW σ G
  have step : ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
      sbmWeight (fun _ => 1/4) W σ G *
        (if σ v = i ∧ s * a ≤ s * ((Finset.univ.filter
          (fun u => G.Adj v u ∧ P (σ u))).card : ℝ) then 1 else 0)
      ≤ ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
        sbmWeight (fun _ => 1/4) W σ G *
          (if σ v = i then ∏ u ∈ Finset.univ.erase v, f (σ u) (decide (G.Adj v u)) else 0)
          * Real.exp (-(s * a)) := by
    refine Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun G _ => ?_))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hnn σ G)
    rw [hprod]
    by_cases h1 : σ v = i
    swap
    · simp [h1]
    rw [if_pos h1, ← Real.exp_add]
    split_ifs with h2
    · exact Real.one_le_exp (by linarith [h2.2])
    · exact (Real.exp_pos _).le
  refine le_trans step ?_
  simp_rw [← Finset.sum_mul]
  rw [star_marginal W hWs v i f]
  have hsum : ∑ j, 1/4 * (W i j * f j true + (1 - W i j) * f j false)
      = 1 + q * (Real.exp s - 1) := by
    have : ∀ j, 1/4 * (W i j * f j true + (1 - W i j) * f j false)
        = 1/4 + (if P j then W i j / 4 else 0) * (Real.exp s - 1) := by
      intro j
      simp only [hf, true_and, Bool.false_eq_true, false_and, if_false]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ← Finset.sum_mul, hq]
    simp
  have hbase : 0 ≤ 1 + q * (Real.exp s - 1) := by
    rw [← hsum]
    refine Finset.sum_nonneg (fun j _ => mul_nonneg (by norm_num) (add_nonneg ?_ ?_))
    · refine mul_nonneg (hW i j).1 ?_
      simp only [hf]; split_ifs <;> positivity
    · refine mul_nonneg (by linarith [(hW i j).2]) ?_
      simp [hf]
  rw [hsum, sub_eq_add_neg _ (s * a), Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h2 : (1 + q * (Real.exp s - 1)) ^ (n - 1)
      ≤ Real.exp (((n - 1 : ℕ) : ℝ) * (q * (Real.exp s - 1))) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ hbase ?_ _
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h3 := pow_nonneg hbase (n - 1)
  linarith

end PrivBayesTest.Dev.T48
end

section
set_option autoImplicit false

open Filter Topology
open scoped Classical

namespace PrivBayesTest.Dev.T48

open PrivBayesTest.Supplement

lemma tlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma texp {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.exp (-(d * Real.log n))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tlog.const_mul_atTop hd)

lemma eventually_good {lam lam' L y γ c : ℝ} (hlam : 0 < lam) (hll : lam < lam') (hLy : 0 < L * y)
    (hc : 0 < c) (hlc : 2 * lam * (L * y) = 1 + c) (hγ0 : 0 < γ) (hγc : γ ≤ c / 4)
    (hγ1 : γ ≤ 1 / 8) :
    ∀ᶠ n : ℕ in atTop,
      Good n lam lam' (Real.exp (-(γ * Real.log n))) ⌈L * y * Real.log n⌉₊ := by
  set t : ℕ → ℕ := fun n => ⌈L * y * Real.log n⌉₊ with ht
  have htl : ∀ n : ℕ, L * y * Real.log n ≤ t n := fun n => Nat.le_ceil _
  have htt : Tendsto (fun n => (t n : ℝ)) atTop atTop :=
    tendsto_atTop_mono htl (tlog.const_mul_atTop hLy)
  set θ : ℕ → ℝ := fun n => Real.exp (-lam) + Real.exp (-lam * ((t n : ℝ) - 1)) with hθ
  set θ₀ : ℝ := (Real.exp (-lam) + 1) / 2 with hθ0
  have hexp : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hθ01 : θ₀ < 1 := by rw [hθ0]; linarith
  have hθt : Tendsto θ atTop (𝓝 (Real.exp (-lam))) := by
    have h1 : Tendsto (fun n => lam * ((t n : ℝ) - 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1) htt).const_mul_atTop hlam
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_add (Real.exp (-lam))
    rw [add_zero] at h2
    refine h2.congr (fun n => ?_)
    simp only [Function.comp, hθ, neg_mul]
  have hθev : ∀ᶠ n in atTop, θ n < θ₀ :=
    hθt.eventually (gt_mem_nhds (by rw [hθ0]; linarith))
  set κ : ℕ → ℝ := fun n => 2 * (Real.exp (n * Real.exp (-(2 * lam * t n))) - 1 +
      Real.exp (-lam * t n) / (1 - θ n)) / Real.exp (-(γ * Real.log n)) ^ 2 with hκ
  set B : ℕ → ℝ := fun n => 4 * Real.exp (-((c - 2 * γ) * Real.log n)) +
    2 / (1 - θ₀) * Real.exp (-(((1 + c) / 2 - 2 * γ) * Real.log n)) with hB
  have hBt : Tendsto B atTop (𝓝 0) := by
    have h1 := (texp (show 0 < c - 2 * γ by linarith)).const_mul 4
    have h2 := (texp (show 0 < (1 + c) / 2 - 2 * γ by linarith)).const_mul (2 / (1 - θ₀))
    have := h1.add h2
    simpa only [mul_zero, add_zero] using this
  have hz : ∀ᶠ n : ℕ in atTop, Real.exp (-(c * Real.log n)) ≤ 1 :=
    (texp hc).eventually (ge_mem_nhds one_pos)
  have hκB : ∀ᶠ n in atTop, 0 ≤ κ n ∧ κ n ≤ B n := by
    filter_upwards [hθev, hz, eventually_ge_atTop 1] with n h1 h2 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have htn := mul_le_mul_of_nonneg_left (htl n) hlam.le
    have hmul : lam * (L * y * Real.log n) = (1 + c) / 2 * Real.log n := by
      rw [← hlc]; ring
    rw [hmul] at htn
    set z : ℝ := n * Real.exp (-(2 * lam * t n)) with hzdef
    have hz0 : 0 ≤ z := by positivity
    have hzle : z ≤ Real.exp (-(c * Real.log n)) := by
      have : z = Real.exp (Real.log n - 2 * lam * t n) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn0]
      rw [this]
      apply Real.exp_le_exp.2
      linarith
    have hz1 : z ≤ 1 := le_trans hzle h2
    have he1 : Real.exp z - 1 ≤ 2 * z := by
      have := Real.abs_exp_sub_one_le (x := z) (by rwa [abs_of_nonneg hz0])
      rw [abs_of_nonneg hz0] at this
      exact le_trans (le_abs_self _) this
    have he0 : 0 ≤ Real.exp z - 1 := by
      have := Real.one_le_exp hz0; linarith
    have he2 : Real.exp (-lam * t n) ≤ Real.exp (-((1 + c) / 2 * Real.log n)) := by
      apply Real.exp_le_exp.2; linarith
    have hd : 0 < 1 - θ₀ := by linarith
    have hd' : 1 - θ₀ ≤ 1 - θ n := by linarith
    have he3 : Real.exp (-lam * t n) / (1 - θ n)
        ≤ Real.exp (-((1 + c) / 2 * Real.log n)) / (1 - θ₀) :=
      div_le_div₀ (Real.exp_pos _).le he2 hd hd'
    have hρ2 : Real.exp (-(γ * Real.log n)) ^ 2 = (Real.exp (2 * γ * Real.log n))⁻¹ := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; ring_nf
    have hκn : κ n = 2 * (Real.exp z - 1 + Real.exp (-lam * t n) / (1 - θ n))
        * Real.exp (2 * γ * Real.log n) := by
      simp only [hκ, hρ2, div_inv_eq_mul, hzdef]
    have hfrac : 0 ≤ Real.exp (-lam * t n) / (1 - θ n) :=
      div_nonneg (Real.exp_pos _).le (le_trans hd.le hd')
    refine ⟨?_, ?_⟩
    · rw [hκn]
      exact mul_nonneg (mul_nonneg zero_le_two (add_nonneg he0 hfrac)) (Real.exp_pos _).le
    · rw [hκn]
      have hsum : 2 * (Real.exp z - 1 + Real.exp (-lam * t n) / (1 - θ n))
          ≤ 4 * Real.exp (-(c * Real.log n))
            + 2 * (Real.exp (-((1 + c) / 2 * Real.log n)) / (1 - θ₀)) := by linarith
      refine le_trans (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le) (le_of_eq ?_)
      have a : Real.exp (-((c - 2 * γ) * Real.log n))
          = Real.exp (-(c * Real.log n)) * Real.exp (2 * γ * Real.log n) := by
        rw [← Real.exp_add]; ring_nf
      have b : Real.exp (-(((1 + c) / 2 - 2 * γ) * Real.log n))
          = Real.exp (-((1 + c) / 2 * Real.log n)) * Real.exp (2 * γ * Real.log n) := by
        rw [← Real.exp_add]; ring_nf
      simp only [hB, a, b]
      ring
  have hκt : Tendsto κ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBt
      (hκB.mono fun n h => h.1) (hκB.mono fun n h => h.2)
  have hlam' : 0 < Real.exp lam' - Real.exp lam := by
    have := Real.exp_lt_exp.2 hll; linarith
  have hk1 : ∀ᶠ n in atTop, κ n < 1 := hκt.eventually (gt_mem_nhds one_pos)
  have hk2 : ∀ᶠ n in atTop, (Real.exp lam' - Real.exp (-lam)) * κ n
      < Real.exp lam' - Real.exp lam := by
    have := hκt.const_mul (Real.exp lam' - Real.exp (-lam))
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hlam')
  filter_upwards [hθev, hk1, hk2, eventually_ge_atTop 1] with n h1 h2 h3 hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  refine ⟨hlam, hll.le, Real.exp_pos _, Real.exp_le_one_iff.2 ?_, lt_trans h1 hθ01, h2, h3.le⟩
  have := mul_nonneg hγ0.le hl
  linarith

/-- The community-mean degrees divided by `log n`. -/
def mu (K L : ℝ) : Fin 4 → ℝ := ![K + L, 2 * K + L, L, L]

def Mm (K L : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![K, 0, L, 0; 0, 2 * K, 0, L; L, 0, 0, 0; 0, L, 0, 0]

lemma fourQ_eq (K L : ℝ) (i j : Fin 4) : fourQ K L i j = 4 * Mm K L i j := by
  simp [fourQ, Mm]

lemma Mm_symm (K L : ℝ) (i j : Fin 4) : Mm K L i j = Mm K L j i := by
  fin_cases i <;> fin_cases j <;> simp [Mm]

lemma Mm_bounds {K L : ℝ} (hL : 0 ≤ L) (hKL : L ≤ K) (i j : Fin 4) :
    0 ≤ Mm K L i j ∧ Mm K L i j ≤ 2 * K := by
  fin_cases i <;> fin_cases j <;> simp [Mm] <;> (try constructor) <;> linarith

lemma Mm_sum (K L : ℝ) (i : Fin 4) : ∑ j, Mm K L i j = mu K L i := by
  fin_cases i <;> simp [Mm, mu, Fin.sum_univ_four]

def cstar {n : ℕ} (σ : Fin n → Fin 4) (v : Fin n) : Fin 3 :=
  if σ v = 0 then 0 else if σ v = 1 then 1 else 2

lemma cstar_zero {n : ℕ} (σ : Fin n → Fin 4) (v : Fin n) : cstar σ v = 0 ↔ σ v = 0 := by
  unfold cstar
  split_ifs with h1 h2 <;> simp [h1]

lemma cstar_one {n : ℕ} (σ : Fin n → Fin 4) (v : Fin n) : cstar σ v = 1 ↔ σ v = 1 := by
  unfold cstar
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h2]

lemma mem_hyps_cstar {n : ℕ} (σ : Fin n → Fin 4) : σ ∈ hyps (cstar σ) := by
  refine Fintype.mem_piFinset.2 (fun v => ?_)
  unfold allowed
  split_ifs with h0 h1
  · rw [cstar_zero] at h0; simp [h0]
  · rw [cstar_one] at h1; simp [h1]
  · rw [cstar_zero] at h0
    rw [cstar_one] at h1
    revert h0 h1
    generalize σ v = x
    revert x; decide

/-- The good event on `(σ, G)`. -/
def GoodEv {n : ℕ} (K L y : ℝ) (σ : Fin n → Fin 4) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, ((deg G v : ℝ) < (mu K L (σ v) + K / 4) * Real.log n ∧
      (mu K L (σ v) - K / 4) * Real.log n < deg G v) ∧
    (σ v = 2 → L * y * Real.log n < cnt G (fun u => σ u = 0) v) ∧
    (σ v = 3 → L * y * Real.log n < cnt G (fun u => σ u = 1) v)

/-- On the good event (and if `(σ, G)` is possible) the right classes give distance zero, and
are chosen with high probability. -/
lemma good_success {n : ℕ} {K L y ε₁ : ℝ} (hn : 2 ≤ n) (hK : 0 ≤ K) (hε₁ : 0 ≤ ε₁)
    (hεK : 32 ≤ ε₁ * K) (σ : Fin n → Fin 4) (G : SimpleGraph (Fin n)) (hev : GoodEv K L y σ G)
    (h20 : ∀ u v, G.Adj u v → σ u = 2 → σ v ≠ 1)
    (h30 : ∀ u v, G.Adj u v → σ u = 3 → σ v ≠ 0) :
    dh ⌈L * y * Real.log n⌉₊ G (cstar σ) σ = 0 ∧
      1 - 2 / (n:ℝ) ≤ ∏ v, pv ((L + K / 2) * Real.log n) ((L + 3 * K / 2) * Real.log n) ε₁
        (cstar σ v) (deg G v) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hKl : 0 ≤ K * Real.log n := mul_nonneg hK hl
  constructor
  · unfold dh
    refine Finset.sum_eq_zero (fun v _ => ?_)
    have e0 : (fun u => cstar σ u = 0) = (fun u => σ u = 0) :=
      funext fun u => propext (cstar_zero σ u)
    have e1 : (fun u => cstar σ u = 1) = (fun u => σ u = 1) :=
      funext fun u => propext (cstar_one σ u)
    unfold dlt
    rw [e0, e1]
    split_ifs with h2 h3
    · have a := (hev v).2.1 h2
      have a' : ⌈L * y * Real.log n⌉₊ ≤ cnt G (fun u => σ u = 0) v := Nat.ceil_le.2 a.le
      have b : cnt G (fun u => σ u = 1) v = 0 :=
        cnt_zero _ _ _ (fun u a b => h20 v u a h2 b)
      omega
    · have a := (hev v).2.2 h3
      have a' : ⌈L * y * Real.log n⌉₊ ≤ cnt G (fun u => σ u = 1) v := Nat.ceil_le.2 a.le
      have b : cnt G (fun u => σ u = 0) v = 0 :=
        cnt_zero _ _ _ (fun u a b => h30 v u a h3 b)
      omega
    · rfl
  · set β : ℝ := 2 * Real.exp (-(ε₁ / 4) * (K * Real.log n / 4)) with hβ
    have hβ0 : 0 ≤ β := by positivity
    have hβ2 : β ≤ 2 / (n:ℝ) ^ 2 := by
      have e : 2 / (n:ℝ) ^ 2 = 2 * Real.exp (-(2 * Real.log n)) := by
        rw [Real.exp_neg, two_mul (Real.log n), Real.exp_add, Real.exp_log hn0, sq, div_eq_mul_inv]
      rw [e, hβ]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
      have := mul_le_mul_of_nonneg_right hεK hl
      linarith
    have hβ1 : β ≤ 1 := by
      refine le_trans hβ2 ?_
      rw [div_le_one (by positivity)]
      nlinarith
    have each : ∀ v, 1 - β ≤ pv ((L + K / 2) * Real.log n) ((L + 3 * K / 2) * Real.log n) ε₁
        (cstar σ v) (deg G v) := by
      intro v
      obtain ⟨hu, hlo⟩ := (hev v).1
      have far : ∀ x : ℝ, K * Real.log n / 4 ≤ x → K * Real.log n / 4 ≤ max 0 x :=
        fun x h => le_trans h (le_max_right _ _)
      have cases3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
      have cases4 : (σ v = 0) ∨ (σ v = 1) ∨ (mu K L (σ v) = L ∧ σ v ≠ 0 ∧ σ v ≠ 1) := by
        generalize σ v = x
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)
        · exact Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)
      have d0 : ∀ a b d : ℝ, dist a b 0 d = max 0 (max (a - d) (d - b)) := fun _ _ _ => rfl
      have d1 : ∀ a b d : ℝ, dist a b 1 d = max 0 (b - d) := fun _ _ _ => rfl
      have d2 : ∀ a b d : ℝ, dist a b 2 d = max 0 (d - a) := fun _ _ _ => rfl
      rcases cases4 with h | h | ⟨hm, h0, h1⟩
      · have hc : cstar σ v = 0 := (cstar_zero σ v).2 h
        rw [h, show mu K L 0 = K + L from rfl] at hu hlo
        rw [hc]
        refine pv_correct _ _ hε₁ _ _ ?_ ?_
        · rw [d0]
          refine max_eq_left (max_le ?_ ?_) <;> linarith
        · intro c' hc'
          rcases cases3 c' with e | e | e
          · exact absurd e hc'
          · rw [e, d1]; apply far; linarith
          · rw [e, d2]; apply far; linarith
      · have hc : cstar σ v = 1 := (cstar_one σ v).2 h
        rw [h, show mu K L 1 = 2 * K + L from rfl] at hu hlo
        rw [hc]
        refine pv_correct _ _ hε₁ _ _ ?_ ?_
        · rw [d1]
          refine max_eq_left ?_; linarith
        · intro c' hc'
          rcases cases3 c' with e | e | e
          · rw [e, d0]; apply far; refine le_trans ?_ (le_max_right _ _); linarith
          · exact absurd e hc'
          · rw [e, d2]; apply far; linarith
      · have hc : cstar σ v = 2 := by unfold cstar; rw [if_neg h0, if_neg h1]
        rw [hm] at hu hlo
        rw [hc]
        refine pv_correct _ _ hε₁ _ _ ?_ ?_
        · rw [d2]
          refine max_eq_left ?_; linarith
        · intro c' hc'
          rcases cases3 c' with e | e | e
          · rw [e, d0]; apply far; refine le_trans ?_ (le_max_left _ _); linarith
          · rw [e, d1]; apply far; linarith
          · exact absurd e hc'
    have h1 : (1 - β) ^ n ≤ ∏ v : Fin n, pv ((L + K / 2) * Real.log n)
        ((L + 3 * K / 2) * Real.log n) ε₁ (cstar σ v) (deg G v) := by
      have := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin n => 1 - β)
        (fun _ _ => by linarith) (fun v _ => each v)
      simpa using this
    refine le_trans ?_ h1
    have h2 := one_add_mul_le_pow (a := -β) (by linarith) n
    rw [← sub_eq_add_neg] at h2
    refine le_trans ?_ h2
    have h3 : (n:ℝ) * β ≤ 2 / n := by
      refine le_trans (mul_le_mul_of_nonneg_left hβ2 hn0.le) (le_of_eq ?_)
      field_simp
    linarith

lemma ite_congr' {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) {a b : ℝ} :
    @ite ℝ p dp a b = @ite ℝ q dq a b := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (mt h.2 hp)]

/-- The probability of the bad event. -/
lemma bad_prob {n : ℕ} {K L y η : ℝ} (hn : 1 ≤ n) (hL : 0 < L) (hKL : L ≤ K) (hK : 384 ≤ K)
    (hy0 : 0 < y) (hy1 : y < 1) (hI : L * (y * Real.log y - y + 1) = 1 + η)
    (hsmall : 8 * K * Real.log n ≤ n) (W : Matrix (Fin 4) (Fin 4) ℝ)
    (hWdef : W = logRegime (fourQ K L) n) (hWs : ∀ i j, W i j = W j i)
    (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) :
    1 - (8 * Real.exp (3 * K) * Real.exp (-(1 * Real.log n))
        + 2 * Real.exp L * Real.exp (-(η * Real.log n)))
      ≤ ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
          sbmWeight (fun _ => 1/4) W σ G * (if GoodEv K L y σ G then 1 else 0) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hln : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have hK0 : 0 < K := by linarith
  have hWv : ∀ i j, W i j / 4 = Real.log n * Mm K L i j / n := by
    intro i j
    rw [hWdef]
    unfold logRegime
    rw [fourQ_eq, min_eq_right]
    · ring
    rw [div_le_one hn0]
    have := mul_le_mul_of_nonneg_left (Mm_bounds hL.le hKL i j).2 hl
    linarith
  have hcast : (((n - 1 : ℕ)) : ℝ) = (n:ℝ) - 1 := by
    rw [Nat.cast_sub hn]; simp
  set P : (Fin n → Fin 4) → SimpleGraph (Fin n) → ℝ := fun σ G =>
    sbmWeight (fun _ => 1/4) W σ G with hP
  have hP0 : ∀ σ G, 0 ≤ P σ G := fun σ G =>
    sbm_nonneg (p := fun _ : Fin 4 => (1:ℝ)/4) (fun _ => by norm_num) hW σ G
  set Pr : ((Fin n → Fin 4) → SimpleGraph (Fin n) → Prop) → ℝ := fun E =>
    ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n), P σ G * (if E σ G then 1 else 0) with hPr
  -- degree tails
  have degq : ∀ i : Fin 4, ∑ j, (if (fun _ : Fin 4 => True) j then W i j / 4 else 0)
      = Real.log n * mu K L i / n := by
    intro i
    simp only [if_true, hWv]
    rw [← Finset.sum_div, ← Finset.mul_sum, Mm_sum]
  have hmu : ∀ i, 0 ≤ mu K L i ∧ mu K L i ≤ 3 * K := by
    intro i
    fin_cases i <;> simp [mu] <;> (try constructor) <;> linarith
  have degcard : ∀ (G : SimpleGraph (Fin n)) (v : Fin n),
      (Finset.univ.filter (fun u => G.Adj v u ∧ True)).card = deg G v := by
    intro G v; unfold deg; simp
  have tailbound : ∀ x : ℝ, x ≤ 3 * K - K / 192 * Real.log n →
      -(2 * Real.log n) * 1 ≤ 0 → Real.exp x ≤
      Real.exp (3 * K) * Real.exp (-(2 * Real.log n)) := by
    intro x hx _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right (show 2 ≤ K / 192 by linarith) hl
    linarith
  have triv : -(2 * Real.log n) * 1 ≤ 0 := by linarith
  have es1 : Real.exp (1/24) - 1 ≤ 1/24 + (1/24)^2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := (1/24 : ℝ)) (by norm_num [abs_of_nonneg])
    have := le_trans (le_abs_self _) this
    linarith
  have es1' : 0 ≤ Real.exp (1/24) - 1 := by
    have := Real.one_le_exp (show (0:ℝ) ≤ 1/24 by norm_num); linarith
  have es2 : Real.exp (-(1/24)) - 1 ≤ -(1/24) + (1/24)^2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := (-(1/24) : ℝ))
      (by rw [abs_neg, abs_of_nonneg] <;> norm_num)
    have := le_trans (le_abs_self _) this
    rw [neg_sq] at this
    linarith
  have upper : ∀ v i, Pr (fun σ G => σ v = i ∧ (mu K L i + K / 4) * Real.log n ≤ deg G v)
      ≤ Real.exp (3 * K) * Real.exp (-(2 * Real.log n)) := by
    intro v i
    have h := chernoff_nbr W hWs hW v i (fun _ => True) (1/24)
      ((mu K L i + K / 4) * Real.log n) _ (degq i)
    refine le_trans (le_of_eq ?_) (le_trans h (tailbound _ ?_ triv))
    · refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun G _ => ?_))
      simp only [hP, degcard]
      congr 1
      refine ite_congr' (and_congr_right' ?_)
      exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 1/24)).symm
    · rw [hcast]
      have a1 : ((n:ℝ) - 1) * (Real.log n * mu K L i / n * (Real.exp (1/24) - 1))
          ≤ Real.log n * mu K L i * (1/24 + (1/24)^2) := by
        have e : ((n:ℝ) - 1) * (Real.log n * mu K L i / n * (Real.exp (1/24) - 1))
            = (((n:ℝ) - 1) / n) * (Real.log n * mu K L i * (Real.exp (1/24) - 1)) := by ring
        rw [e]
        have m0 : 0 ≤ Real.log n * mu K L i := mul_nonneg hl (hmu i).1
        refine le_trans (mul_le_of_le_one_left (mul_nonneg m0 es1') ?_)
          (mul_le_mul_of_nonneg_left es1 m0)
        rw [div_le_one hn0]; linarith
      have a2 := mul_le_mul_of_nonneg_left (hmu i).2 hl
      have a3 : 0 ≤ K * Real.log n := mul_nonneg hK0.le hl
      linarith
  have lower : ∀ v i, Pr (fun σ G => σ v = i ∧ (deg G v : ℝ) ≤ (mu K L i - K / 4) * Real.log n)
      ≤ Real.exp (3 * K) * Real.exp (-(2 * Real.log n)) := by
    intro v i
    have h := chernoff_nbr W hWs hW v i (fun _ => True) (-(1/24))
      ((mu K L i - K / 4) * Real.log n) _ (degq i)
    refine le_trans (le_of_eq ?_) (le_trans h (tailbound _ ?_ triv))
    · refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun G _ => ?_))
      simp only [hP, degcard]
      congr 1
      refine ite_congr' (and_congr_right' ?_)
      constructor <;> intro h <;> linarith
    · rw [hcast]
      have m0 : 0 ≤ Real.log n * mu K L i := mul_nonneg hl (hmu i).1
      have q0 : 0 ≤ ((n:ℝ) - 1) * (Real.log n * mu K L i / n) := by
        have : (1:ℝ) ≤ n := by exact_mod_cast hn
        exact mul_nonneg (by linarith) (div_nonneg m0 hn0.le)
      have a1 := mul_le_mul_of_nonneg_left es2 q0
      have e : ((n:ℝ) - 1) * (Real.log n * mu K L i / n) * (-(1/24) + (1/24)^2)
          = Real.log n * mu K L i * (-(1/24) + (1/24)^2)
            + mu K L i * (Real.log n / n) * (1/24 - (1/24)^2) := by
        field_simp
        ring
      have b1 : Real.log n / n ≤ 1 := by rw [div_le_one hn0]; exact hln
      have b2 : mu K L i * (Real.log n / n) ≤ 3 * K * 1 :=
        mul_le_mul (hmu i).2 b1 (div_nonneg hl hn0.le) (by linarith)
      have b3 : 0 ≤ mu K L i * (Real.log n / n) :=
        mul_nonneg (hmu i).1 (div_nonneg hl hn0.le)
      have a2 := mul_le_mul_of_nonneg_left (hmu i).2 hl
      have a3 : 0 ≤ K * Real.log n := mul_nonneg hK0.le hl
      rw [← mul_assoc]
      linarith
  have nbr : ∀ (v : Fin n) (i j0 : Fin 4), Mm K L i j0 = L →
      Pr (fun σ G => σ v = i ∧ (cnt G (fun u => σ u = j0) v : ℝ) ≤ L * y * Real.log n)
      ≤ Real.exp L * Real.exp (-((1 + η) * Real.log n)) := by
    intro v i j0 hM
    have hq : ∑ j, (if (fun j : Fin 4 => j = j0) j then W i j / 4 else 0)
        = Real.log n * L / n := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hWv, hM]
    have h := chernoff_nbr W hWs hW v i (fun j => j = j0) (Real.log y)
      (L * y * Real.log n) _ hq
    have hs : Real.log y < 0 := Real.log_neg hy0 hy1
    refine le_trans (le_of_eq ?_) (le_trans h ?_)
    · refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun G _ => ?_))
      simp only [hP, cnt]
      congr 1
      refine ite_congr' (and_congr_right' ?_)
      exact (mul_le_mul_left_of_neg hs).symm
    · rw [← Real.exp_add, hcast, Real.exp_log hy0]
      apply Real.exp_le_exp.2
      have e : ((n:ℝ) - 1) * (Real.log n * L / n * (y - 1))
          = Real.log n * L * (y - 1) + L * (Real.log n / n) * (1 - y) := by
        field_simp
        ring
      have b1 : Real.log n / n ≤ 1 := by rw [div_le_one hn0]; exact hln
      have b2 : L * (Real.log n / n) ≤ L * 1 := mul_le_mul_of_nonneg_left b1 hL.le
      have b3 : 0 ≤ L * (Real.log n / n) := mul_nonneg hL.le (div_nonneg hl hn0.le)
      have b4 : L * (Real.log n / n) * (1 - y) ≤ L * 1 * 1 :=
        mul_le_mul b2 (by linarith) (by linarith) (by linarith)
      have f : -((1 + η) * Real.log n) = -(L * (y * Real.log y - y + 1) * Real.log n) := by
        rw [hI]
      rw [e, f]
      linarith
  -- union bound
  set bad : Fin n → (Fin n → Fin 4) → SimpleGraph (Fin n) → ℝ := fun v σ G =>
    (∑ i : Fin 4,
      ((if σ v = i ∧ (mu K L i + K / 4) * Real.log n ≤ deg G v then (1:ℝ) else 0) +
       (if σ v = i ∧ (deg G v : ℝ) ≤ (mu K L i - K / 4) * Real.log n then 1 else 0))) +
    (if σ v = 2 ∧ (cnt G (fun u => σ u = 0) v : ℝ) ≤ L * y * Real.log n then 1 else 0) +
    (if σ v = 3 ∧ (cnt G (fun u => σ u = 1) v : ℝ) ≤ L * y * Real.log n then 1 else 0) with hbad
  have ind0 : ∀ (p : Prop) [Decidable p], (0:ℝ) ≤ if p then 1 else 0 := by
    intro p _; split_ifs <;> norm_num
  have bad0 : ∀ v σ G, 0 ≤ bad v σ G := by
    intro v σ G
    refine add_nonneg (add_nonneg (Finset.sum_nonneg (fun i _ => add_nonneg (ind0 _) (ind0 _)))
      (ind0 _)) (ind0 _)
  have cover : ∀ σ G, (1:ℝ) ≤ (if GoodEv K L y σ G then 1 else 0) + ∑ v, bad v σ G := by
    intro σ G
    split_ifs with h
    · have := Finset.sum_nonneg (s := Finset.univ) (fun v _ => bad0 v σ G)
      linarith
    rw [zero_add]
    unfold GoodEv at h
    rw [not_forall] at h
    obtain ⟨v, hv⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (fun v _ => bad0 v σ G) (Finset.mem_univ v))
    have s0 : 0 ≤ ∑ i : Fin 4,
        ((if σ v = i ∧ (mu K L i + K / 4) * Real.log n ≤ deg G v then (1:ℝ) else 0) +
         (if σ v = i ∧ (deg G v : ℝ) ≤ (mu K L i - K / 4) * Real.log n then 1 else 0)) :=
      Finset.sum_nonneg (fun i _ => add_nonneg (ind0 _) (ind0 _))
    have single := Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin 4 =>
        ((if σ v = i ∧ (mu K L i + K / 4) * Real.log n ≤ deg G v then (1:ℝ) else 0) +
         (if σ v = i ∧ (deg G v : ℝ) ≤ (mu K L i - K / 4) * Real.log n then 1 else 0)))
      (fun i _ => add_nonneg (ind0 _) (ind0 _)) (Finset.mem_univ (σ v))
    have i1 := ind0 (σ v = 2 ∧ (cnt G (fun u => σ u = 0) v : ℝ) ≤ L * y * Real.log n)
    have i2 := ind0 (σ v = 3 ∧ (cnt G (fun u => σ u = 1) v : ℝ) ≤ L * y * Real.log n)
    simp only [hbad]
    by_cases c1 : (deg G v : ℝ) < (mu K L (σ v) + K / 4) * Real.log n
    swap
    · rw [not_lt] at c1
      have := ind0 (σ v = σ v ∧ (deg G v : ℝ) ≤ (mu K L (σ v) - K / 4) * Real.log n)
      rw [if_pos (show σ v = σ v ∧ _ from ⟨rfl, c1⟩)] at single
      linarith
    by_cases c2 : (mu K L (σ v) - K / 4) * Real.log n < deg G v
    swap
    · rw [not_lt] at c2
      have := ind0 (σ v = σ v ∧ (mu K L (σ v) + K / 4) * Real.log n ≤ deg G v)
      rw [if_pos (show σ v = σ v ∧ (deg G v : ℝ) ≤ _ from ⟨rfl, c2⟩)] at single
      linarith
    by_cases c3 : σ v = 2 → L * y * Real.log n < cnt G (fun u => σ u = 0) v
    swap
    · rw [Classical.not_imp, not_lt] at c3
      rw [if_pos c3]
      linarith
    by_cases c4 : σ v = 3 → L * y * Real.log n < cnt G (fun u => σ u = 1) v
    swap
    · rw [Classical.not_imp, not_lt] at c4
      rw [if_pos c4]
      linarith
    exact absurd ⟨⟨c1, c2⟩, c3, c4⟩ hv
  have total := sbm_total (n := n) W hWs (by omega)
  have step : 1 ≤ Pr (GoodEv K L y) + ∑ v : Fin n, ∑ σ : Fin n → Fin 4,
      ∑ G : SimpleGraph (Fin n), P σ G * bad v σ G := by
    have h1 : ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n), P σ G
        ≤ ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
          (P σ G * (if GoodEv K L y σ G then 1 else 0) + ∑ v, P σ G * bad v σ G) := by
      refine Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun G _ => ?_))
      have := mul_le_mul_of_nonneg_left (cover σ G) (hP0 σ G)
      rwa [mul_one, mul_add, Finset.mul_sum] at this
    rw [total] at h1
    refine le_trans h1 (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, hPr]
    congr 1
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_comm]
  have each : ∀ v : Fin n, ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n), P σ G * bad v σ G
      ≤ 8 * (Real.exp (3 * K) * Real.exp (-(2 * Real.log n)))
        + 2 * (Real.exp L * Real.exp (-((1 + η) * Real.log n))) := by
    intro v
    have e : ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n), P σ G * bad v σ G
        = (∑ i : Fin 4,
            (Pr (fun σ G => σ v = i ∧ (mu K L i + K / 4) * Real.log n ≤ deg G v)
             + Pr (fun σ G => σ v = i ∧ (deg G v : ℝ) ≤ (mu K L i - K / 4) * Real.log n)))
          + Pr (fun σ G => σ v = 2 ∧ (cnt G (fun u => σ u = 0) v : ℝ) ≤ L * y * Real.log n)
          + Pr (fun σ G => σ v = 3 ∧ (cnt G (fun u => σ u = 1) v : ℝ) ≤ L * y * Real.log n) := by
      have swap : ∀ f : (Fin n → Fin 4) → SimpleGraph (Fin n) → Fin 4 → ℝ,
          ∑ σ, ∑ G, ∑ i, f σ G i = ∑ i, ∑ σ, ∑ G, f σ G i := by
        intro f
        rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_comm), Finset.sum_comm]
      simp only [hbad, hPr, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [swap, swap]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
      all_goals
        repeat' refine Finset.sum_congr rfl (fun _ _ => ?_)
      all_goals exact congrArg _ (ite_congr' Iff.rfl)
    rw [e]
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      add_le_add (upper v i) (lower v i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := nbr v 2 0 (by simp [Mm])
    have h3 := nbr v 3 1 (by simp [Mm])
    push_cast at h1
    linarith
  have sumle := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) => each v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sumle
  have f1 : (n:ℝ) * Real.exp (-(2 * Real.log n)) = Real.exp (-(1 * Real.log n)) := by
    conv_lhs => lhs; rw [← Real.exp_log hn0]
    rw [← Real.exp_add]
    ring_nf
  have f2 : (n:ℝ) * Real.exp (-((1 + η) * Real.log n)) = Real.exp (-(η * Real.log n)) := by
    conv_lhs => lhs; rw [← Real.exp_log hn0]
    rw [← Real.exp_add]
    ring_nf
  have f3 : (n:ℝ) * (8 * (Real.exp (3 * K) * Real.exp (-(2 * Real.log n)))
        + 2 * (Real.exp L * Real.exp (-((1 + η) * Real.log n))))
      = 8 * Real.exp (3 * K) * Real.exp (-(1 * Real.log n))
        + 2 * Real.exp L * Real.exp (-(η * Real.log n)) := by
    rw [← f1, ← f2]; ring
  rw [f3] at sumle
  have : Pr (GoodEv K L y) = ∑ σ : Fin n → Fin 4, ∑ G : SimpleGraph (Fin n),
      sbmWeight (fun _ => 1/4) W σ G * (if GoodEv K L y σ G then 1 else 0) := rfl
  rw [← this]
  linarith

end PrivBayesTest.Dev.T48

namespace PrivBayesTest

namespace Supplement

open PrivBayesTest.Dev.T48

theorem chk_theorem_4_8 (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
        DEps fourP (fourQ K L) ε = ENNReal.ofReal (1 + η) ∧
        CEps fourP (fourQ K L) ε < 1 ∧
        ∃ A : ∀ n : ℕ, SimpleGraph (Fin n) → PMF (Fin n → Fin 4),
          (∀ n, IsEdgeDP ε (A n)) ∧
          Tendsto (fun n => exactRecoveryProb fourP (logRegime (fourQ K L) n) (A n))
            atTop (𝓝 1) := by
  obtain ⟨ε₀, hε₀, H⟩ := params η hη0 hη1
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  obtain ⟨L, y, hL, hy0, hy1, hI, h2, K₀, HK⟩ := H ε hε hεlt
  have hLy : 0 < L * y := mul_pos hL hy0
  set lam : ℝ := (ε + 1 / (2 * (L * y))) / 2 with hlam
  set lam' : ℝ := (lam + ε) / 2 with hlam'
  set ε₁ : ℝ := ε - lam' with hε₁def
  have hinv : 1 / (2 * (L * y)) < ε := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hinv0 : 0 < 1 / (2 * (L * y)) := by positivity
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  have hll : lam < lam' := by rw [hlam', hlam]; linarith
  have hε₁ : 0 < ε₁ := by rw [hε₁def, hlam', hlam]; linarith
  set c : ℝ := 2 * lam * (L * y) - 1 with hcdef
  have hc : 0 < c := by
    have : 1 / (2 * (L * y)) < lam := by rw [hlam]; linarith
    rw [div_lt_iff₀ (by positivity)] at this
    rw [hcdef]; linarith
  set γ : ℝ := min (c / 4) (1 / 8) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (by norm_num)
  set K : ℝ := max K₀ (max 384 (max (32 / ε₁) L)) with hKdef
  have hK0' : K₀ ≤ K := le_max_left _ _
  have hK384 : 384 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKε : 32 / ε₁ ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hKL : L ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hK : 0 < K := by linarith
  have hεK : 32 ≤ ε₁ * K := by
    rw [div_le_iff₀ hε₁] at hKε; linarith
  obtain ⟨hD, hC⟩ := HK K hK0' hK
  refine ⟨K, L, hK, hL, hD, hC, ?_⟩
  set ρ : ℕ → ℝ := fun n => Real.exp (-(γ * Real.log n)) with hρ
  set t : ℕ → ℕ := fun n => ⌈L * y * Real.log n⌉₊ with ht
  set A : ∀ n : ℕ, SimpleGraph (Fin n) → PMF (Fin n → Fin 4) := fun n =>
    if h : Good n lam lam' (ρ n) (t n) then
      mech h ((L + K / 2) * Real.log n) ((L + 3 * K / 2) * Real.log n) ε₁
    else fun _ => PMF.pure (fun _ => 0) with hA
  refine ⟨A, fun n => ?_, ?_⟩
  · simp only [hA]
    split_ifs with h
    · exact mech_dp h _ _ hε₁.le (by rw [hε₁def]; linarith)
    · intro G G' _ S
      refine le_mul_of_one_le_left' ?_
      exact ENNReal.one_le_ofReal.2 (Real.one_le_exp hε.le)
  have hgood : ∀ᶠ n : ℕ in atTop, Good n lam lam' (ρ n) (t n) :=
    eventually_good hlam0 hll hLy hc (by rw [hcdef]; ring) hγ0 (min_le_left _ _) (min_le_right _ _)
  have hsmall : ∀ᶠ n : ℕ in atTop, 8 * K * Real.log n ≤ n := by
    have h1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h2 : ∀ᶠ n : ℕ in atTop, Real.log n / n < 1 / (8 * K) :=
      h1.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h2, eventually_ge_atTop 1] with n h hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ hn0 (by positivity)] at h
    linarith
  set W : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => logRegime (fourQ K L) n with hWdef
  have hWs : ∀ n i j, W n i j = W n j i := by
    intro n i j
    simp only [hWdef, logRegime, fourQ_eq, Mm_symm K L i j]
  have hW : ∀ n i j, 0 ≤ W n i j ∧ W n i j ≤ 1 := by
    intro n i j
    refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    refine div_nonneg (mul_nonneg (Real.log_natCast_nonneg n) ?_) (Nat.cast_nonneg n)
    rw [fourQ_eq]
    exact mul_nonneg (by norm_num) (Mm_bounds hL.le hKL i j).1
  set low : ℕ → ℝ := fun n => (1 - 2 / (n:ℝ)) * (1 / (1 + ρ n)) *
    (1 - (8 * Real.exp (3 * K) * Real.exp (-(1 * Real.log n))
        + 2 * Real.exp L * Real.exp (-(η * Real.log n)))) with hlow
  have hlowt : Tendsto low atTop (𝓝 1) := by
    have a : Tendsto (fun n : ℕ => 1 - 2 / (n:ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 2)
    have b : Tendsto (fun n => 1 / (1 + ρ n)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (texp hγ0)) (by norm_num)
    have d : Tendsto (fun n : ℕ => 1 - (8 * Real.exp (3 * K) * Real.exp (-(1 * Real.log n))
        + 2 * Real.exp L * Real.exp (-(η * Real.log n)))) atTop
        (𝓝 (1 - (8 * Real.exp (3 * K) * 0 + 2 * Real.exp L * 0))) :=
      tendsto_const_nhds.sub (((texp one_pos).const_mul _).add ((texp hη0).const_mul _))
    have := (a.mul b).mul d
    simp only [hlow]
    simpa using this
  have hp : (fourP : Fin 4 → ℝ) = fun _ => 1/4 := rfl
  have hup : ∀ᶠ n : ℕ in atTop, exactRecoveryProb fourP (W n) (A n) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← sbm_total (n := n) (W n) (hWs n) (by omega)]
    unfold exactRecoveryProb
    rw [hp]
    refine Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun G _ => ?_))
    refine mul_le_of_le_one_right
      (sbm_nonneg (p := fun _ : Fin 4 => (1:ℝ)/4) (fun _ => by norm_num) (hW n) σ G) ?_
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    refine le_trans ((A n G).toOuterMeasure.mono (Set.subset_univ _)) ?_
    exact le_of_eq (((A n G).toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _))
  have hlo : ∀ᶠ n : ℕ in atTop, low n ≤ exactRecoveryProb fourP (W n) (A n) := by
    filter_upwards [hgood, hsmall, eventually_ge_atTop 2] with n hg hs hn
    have hbp := bad_prob (n := n) (K := K) (L := L) (y := y) (η := η) (by omega) hL hKL hK384
      hy0 hy1 hI hs (W n) rfl (hWs n) (hW n)
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h2n : 0 ≤ 1 - 2 / (n:ℝ) := by
      have : 2 / (n:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn2
      linarith
    have hρ0 : 0 < ρ n := Real.exp_pos _
    set κ : ℝ := (1 - 2 / (n:ℝ)) * (1 / (1 + ρ n)) with hκ
    have hκ0 : 0 ≤ κ := mul_nonneg h2n (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left hbp hκ0) ?_
    unfold exactRecoveryProb
    rw [hp, Finset.mul_sum]
    refine Finset.sum_le_sum (fun σ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun G _ => ?_)
    have hP := sbm_nonneg (p := fun _ : Fin 4 => (1:ℝ)/4) (fun _ => by norm_num) (hW n) σ G
    rcases hP.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hP
    split_ifs with hev
    swap
    · rw [mul_zero]; exact ENNReal.toReal_nonneg
    rw [mul_one]
    have imposs : ∀ u v, G.Adj u v → W n (σ u) (σ v) = 0 → False := by
      intro u v h h0
      exact hpos.ne' (sbm_zero _ (hWs n) σ G h h0)
    have Wz : ∀ i j : Fin 4, Mm K L i j = 0 → W n i j = 0 := by
      intro i j h
      simp only [hWdef, logRegime, fourQ_eq, h, mul_zero, zero_div]
      exact min_eq_right zero_le_one
    have gs := good_success (n := n) (K := K) (L := L) (y := y) (ε₁ := ε₁) hn hK.le hε₁.le hεK
      σ G hev
      (fun u v h a b => imposs u v h (by rw [a, b]; exact Wz 2 1 (by simp [Mm])))
      (fun u v h a b => imposs u v h (by rw [a, b]; exact Wz 3 0 (by simp [Mm])))
    have hAn : A n = mech hg ((L + K / 2) * Real.log n) ((L + 3 * K / 2) * Real.log n) ε₁ := by
      simp only [hA]
      rw [dif_pos hg]
    rw [hAn]
    refine le_trans ?_ (mech_success hg _ _ _ G σ (cstar σ) (mem_hyps_cstar σ) gs.1)
    exact mul_le_mul_of_nonneg_right gs.2 (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowt tendsto_const_nhds hlo hup

end Supplement

end PrivBayesTest

end

theorem solution : type_of% @PrivBayesTest.Supplement.chk_theorem_4_8 := @PrivBayesTest.Supplement.chk_theorem_4_8
