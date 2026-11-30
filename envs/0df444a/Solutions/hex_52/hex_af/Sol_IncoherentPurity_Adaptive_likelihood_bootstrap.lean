-- Prove2me | solution 1 for IncoherentPurity.Adaptive.likelihood_bootstrap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:50.096576+00:00
-- url     : https://prove2.me/submissions/0f212dab-3d3a-4cd3-9b66-672c2216b2c2

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-- the Euclidean embedding -/
def aux_lb_E (m : ℕ) : Vec m →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap

theorem aux_lb_E_apply {m : ℕ} (a : Vec m) : aux_lb_E m a = WithLp.toLp 2 a := rfl

theorem aux_lb_dot {m : ℕ} (a b : Vec m) : dot a b = inner ℝ (aux_lb_E m a) (aux_lb_E m b) := by
  rw [aux_lb_E_apply, aux_lb_E_apply, EuclideanSpace.inner_toLp_toLp]
  simp [dot, dotProduct, mul_comm]

theorem aux_lb_normSq {m : ℕ} (a : Vec m) : normSq a = ‖aux_lb_E m a‖ ^ 2 := by
  rw [normSq, aux_lb_dot, real_inner_self_eq_norm_sq]

theorem aux_lb_sqrt {m : ℕ} (a : Vec m) : Real.sqrt (normSq a) = ‖aux_lb_E m a‖ := by
  rw [aux_lb_normSq, Real.sqrt_sq (norm_nonneg _)]

theorem aux_lb_dot_sum {m : ℕ} (a : Vec m) (S : Finset ℕ) (c : ℕ → ℝ) (z : ℕ → Vec m) :
    dot a (∑ i ∈ S, c i • z i) = ∑ i ∈ S, c i * dot (z i) a := by
  rw [aux_lb_dot, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_right, aux_lb_dot, real_inner_comm]

theorem aux_lb_abs_dot {m : ℕ} (a b : Vec m) :
    |dot a b| ≤ ‖aux_lb_E m a‖ * ‖aux_lb_E m b‖ := by
  rw [aux_lb_dot]; exact abs_real_inner_le_norm _ _

/-- scaled signed-sum bound -/
theorem aux_lb_signed {m : ℕ} (B : ℝ) (z : ℕ → Vec m) (T : Finset ℕ)
    (hsigned : ∀ S ⊆ T, ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 1) → normSq (∑ i ∈ S, b i • z i) ≤ B ^ 2)
    (hB : 0 ≤ B) (S : Finset ℕ) (hS : S ⊆ T) (c : ℝ) (hc : 0 ≤ c) (b : ℕ → ℝ)
    (hb : ∀ i ∈ S, |b i| ≤ c) : ‖aux_lb_E m (∑ i ∈ S, b i • z i)‖ ≤ c * B := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    have : ∑ i ∈ S, b i • z i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := hb i hi; rw [abs_nonpos_iff.mp this, zero_smul]
    simp [this]
  · set b' : ℕ → ℝ := fun i => if i ∈ S then b i / c else 0 with hb'
    have hb'1 : ∀ i, |b' i| ≤ 1 := by
      intro i; simp only [hb']
      split_ifs with hi
      · rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hb i hi
      · simp
    have hsum : ∑ i ∈ S, b i • z i = c • ∑ i ∈ S, b' i • z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hb', if_pos hi, smul_smul]
      congr 1; field_simp
    have h := hsigned S hS b' hb'1
    rw [aux_lb_normSq] at h
    have h2 : ‖aux_lb_E m (∑ i ∈ S, b' i • z i)‖ ≤ B := by
      nlinarith [norm_nonneg (aux_lb_E m (∑ i ∈ S, b' i • z i))]
    rw [hsum, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left h2 hpos.le

theorem solution (m : ℕ) (v δ B κ : ℝ) (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hκ : 0 ≤ κ) (z : ℕ → Vec m) (T : Finset ℕ) (L : Finset ℕ → ℝ) (hL0 : L ∅ = 1)
    (hrec : ∀ S ⊆ T, ∀ j ∈ T, j ∉ S →
      L (insert j S) = L S + v * ∑ i ∈ S, dot (z i) (z j) * L (S.erase i))
    (hz : ∀ i ∈ T, normSq (z i) ≤ δ ^ 2)
    (hsigned : ∀ S ⊆ T, ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 1) → normSq (∑ i ∈ S, b i • z i) ≤ B ^ 2)
    (hK : normSq (∑ i ∈ T, z i) ≤ κ ^ 2) (hsmall : 20 * v * δ * B ≤ 1) :
  (∀ S ⊆ T, 0 < L S) ∧ ∀ D : ℕ,
    Real.sqrt (normSq (∑ i ∈ T, (L (T.erase i) / L T) • z i)) ≤
      2 * (κ + δ * D) + 2 * B / 8 ^ D := by
  set E := aux_lb_E m with hE
  set H : Finset ℕ → Vec m := fun S => ∑ i ∈ S, (L (S.erase i) / L S) • z i with hH
  have hzN : ∀ i ∈ T, ‖E (z i)‖ ≤ δ := by
    intro i hi
    have h := hz i hi
    rw [aux_lb_normSq] at h
    nlinarith [norm_nonneg (E (z i))]
  have hKN : ‖E (∑ i ∈ T, z i)‖ ≤ κ := by
    rw [aux_lb_normSq] at hK
    nlinarith [norm_nonneg (E (∑ i ∈ T, z i))]
  have hratio : ∀ S ⊆ T, ∀ j ∈ T, j ∉ S → L S ≠ 0 →
      L (insert j S) = L S * (1 + v * dot (z j) (H S)) := by
    intro S hS j hj hjS hL
    rw [hrec S hS j hj hjS]
    simp only [hH]
    rw [aux_lb_dot_sum]
    have e : L S * (v * ∑ i ∈ S, L (S.erase i) / L S * dot (z i) (z j)) =
        v * ∑ i ∈ S, dot (z i) (z j) * L (S.erase i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [mul_add, mul_one, e]
  have hxbd : ∀ j ∈ T, ∀ X : Vec m, |v * dot (z j) X| ≤ v * δ * ‖E X‖ := by
    intro j hj X
    rw [abs_mul, abs_of_nonneg hv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hv
    exact (aux_lb_abs_dot _ _).trans
      (mul_le_mul_of_nonneg_right (hzN j hj) (norm_nonneg _))
  -- decomposition bound
  have hdecomp : ∀ S ⊆ T,
      (∀ i ∈ S, 0 < L (S.erase i) ∧
        L S = L (S.erase i) * (1 + v * dot (z i) (H (S.erase i))) ∧
        |v * dot (z i) (H (S.erase i))| ≤ 1 / 10) →
      ∀ c : ℝ, 0 ≤ c → (∀ i ∈ S, 10 / 9 * |v * dot (z i) (H (S.erase i))| ≤ c) →
      ‖E (H S)‖ ≤ ‖E (∑ i ∈ S, z i)‖ + c * B := by
    intro S hS hfac c hc hci
    set x : ℕ → ℝ := fun i => v * dot (z i) (H (S.erase i)) with hx
    have hsplit : H S = ∑ i ∈ S, z i + ∑ i ∈ S, (1 / (1 + x i) - 1) • z i := by
      rw [← Finset.sum_add_distrib]
      simp only [hH]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2, h3⟩ := hfac i hi
      have hpos : 0 < 1 + x i := by
        have := neg_abs_le (x i); simp only [hx] at *; linarith
      have : L (S.erase i) / L S = 1 / (1 + x i) := by
        rw [h2]
        change L (S.erase i) / (L (S.erase i) * (1 + x i)) = 1 / (1 + x i)
        field_simp
      rw [this, sub_smul, one_smul]; abel
    rw [hsplit, map_add]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine aux_lb_signed B z T hsigned hB S hS c hc _ fun i hi => ?_
    obtain ⟨h1, h2, h3⟩ := hfac i hi
    have hpos : (9:ℝ) / 10 ≤ 1 + x i := by
      have := neg_abs_le (x i); simp only [hx] at *; linarith
    have e : 1 / (1 + x i) - 1 = -(x i) / (1 + x i) := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos (by linarith : (0:ℝ) < 1 + x i)]
    refine (div_le_iff₀ (by linarith)).mpr ?_
    have := hci i hi
    simp only [hx] at *
    nlinarith [abs_nonneg (v * dot (z i) (H (S.erase i)))]
  -- base case
  have base : ∀ S, S ⊆ T → 0 < L S ∧ ‖E (H S)‖ ≤ 2 * B := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hST
      have hfac : ∀ i ∈ S, 0 < L (S.erase i) ∧
          L S = L (S.erase i) * (1 + v * dot (z i) (H (S.erase i))) ∧
          |v * dot (z i) (H (S.erase i))| ≤ 1 / 10 := by
        intro i hi
        obtain ⟨h1, h2⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
          ((Finset.erase_subset _ _).trans hST)
        have h3 := hratio (S.erase i) ((Finset.erase_subset _ _).trans hST) i (hST hi)
          (Finset.notMem_erase i S) h1.ne'
        rw [Finset.insert_erase hi] at h3
        refine ⟨h1, h3, (hxbd i (hST hi) _).trans ?_⟩
        have : v * δ * ‖E (H (S.erase i))‖ ≤ v * δ * (2 * B) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hv hδ)
        linarith
      have hLpos : 0 < L S := by
        rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · rw [h, hL0]; norm_num
        · obtain ⟨h1, h3, h4⟩ := hfac i hi
          rw [h3]
          refine mul_pos h1 ?_
          have := neg_abs_le (v * dot (z i) (H (S.erase i)))
          linarith
      refine ⟨hLpos, ?_⟩
      have hd := hdecomp S hST hfac (1 / 9) (by norm_num) (fun i hi => by
        have := (hfac i hi).2.2; linarith)
      have hK1 : ‖E (∑ i ∈ S, z i)‖ ≤ 1 * B := by
        have := aux_lb_signed B z T hsigned hB S hST 1 zero_le_one (fun _ => 1) (fun _ _ => by simp)
        simpa using this
      linarith
  -- contraction
  have contr : ∀ D : ℕ, ∀ S ⊆ T,
      ‖E (H S)‖ ≤ 2 * (κ + δ * (((T \ S).card : ℝ) + D)) + 2 * B / 8 ^ D := by
    intro D
    induction D with
    | zero =>
      intro S hS
      have := (base S hS).2
      have : 0 ≤ δ * ((T \ S).card : ℝ) := mul_nonneg hδ (Nat.cast_nonneg _)
      simp only [Nat.cast_zero, add_zero, pow_zero, div_one]
      linarith
    | succ D ih =>
      intro S hS
      set c : ℝ := ((T \ S).card : ℝ) with hc
      set M : ℝ := 2 * (κ + δ * (c + 1 + D)) + 2 * B / 8 ^ D with hM
      have hM0 : 0 ≤ M := by
        have : 0 ≤ c := Nat.cast_nonneg _
        have : 0 ≤ 2 * B / 8 ^ D := by positivity
        have : 0 ≤ δ * (c + 1 + D) := mul_nonneg hδ (by positivity)
        linarith
      have hfac : ∀ i ∈ S, 0 < L (S.erase i) ∧
          L S = L (S.erase i) * (1 + v * dot (z i) (H (S.erase i))) ∧
          |v * dot (z i) (H (S.erase i))| ≤ 1 / 10 := by
        intro i hi
        obtain ⟨h1, h2⟩ := base (S.erase i) ((Finset.erase_subset _ _).trans hS)
        have h3 := hratio (S.erase i) ((Finset.erase_subset _ _).trans hS) i (hS hi)
          (Finset.notMem_erase i S) h1.ne'
        rw [Finset.insert_erase hi] at h3
        refine ⟨h1, h3, (hxbd i (hS hi) _).trans ?_⟩
        have : v * δ * ‖E (H (S.erase i))‖ ≤ v * δ * (2 * B) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hv hδ)
        linarith
      have hHi : ∀ i ∈ S, ‖E (H (S.erase i))‖ ≤ M := by
        intro i hi
        have := ih (S.erase i) ((Finset.erase_subset _ _).trans hS)
        rw [Finset.sdiff_erase (hS hi), Finset.card_insert_of_notMem (by simp [hi])] at this
        rw [hM, hc]; push_cast at this ⊢; linarith
      have hd := hdecomp S hS hfac (10 / 9 * (v * δ * M)) (by positivity) (fun i hi => by
        have h1 := hxbd i (hS hi) (H (S.erase i))
        have h2 : v * δ * ‖E (H (S.erase i))‖ ≤ v * δ * M :=
          mul_le_mul_of_nonneg_left (hHi i hi) (mul_nonneg hv hδ)
        linarith)
      have hKS : ‖E (∑ i ∈ S, z i)‖ ≤ κ + δ * c := by
        have hs := Finset.sum_sdiff hS (f := z)
        have : ∑ i ∈ S, z i = ∑ i ∈ T, z i - ∑ i ∈ T \ S, z i := by rw [← hs]; abel
        rw [this, map_sub]
        refine (norm_sub_le _ _).trans (add_le_add hKN ?_)
        rw [map_sum]
        refine (norm_sum_le _ _).trans ?_
        have := Finset.sum_le_card_nsmul (T \ S) (fun i => ‖E (z i)‖) δ
          (fun i hi => hzN i (Finset.mem_sdiff.mp hi).1)
        rw [nsmul_eq_mul] at this
        rw [hc]; linarith
      have hvB : 10 / 9 * (v * δ * M) * B ≤ M / 18 := by
        have : v * δ * B ≤ 1 / 20 := by linarith
        nlinarith
      have h8 : 2 * B / 8 ^ (D + 1) = (2 * B / 8 ^ D) / 8 := by
        rw [pow_succ]; field_simp
      have hy : 0 ≤ 2 * B / 8 ^ D := by positivity
      have hc0 : 0 ≤ c := Nat.cast_nonneg _
      have hδc : 0 ≤ δ * c := mul_nonneg hδ hc0
      have hδD : 0 ≤ δ * (D : ℝ) := mul_nonneg hδ (Nat.cast_nonneg _)
      rw [h8]
      push_cast
      rw [hM] at hvB
      nlinarith
  refine ⟨fun S hS => (base S hS).1, fun D => ?_⟩
  have := contr D T subset_rfl
  simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_add] at this
  rw [aux_lb_sqrt]
  exact this
