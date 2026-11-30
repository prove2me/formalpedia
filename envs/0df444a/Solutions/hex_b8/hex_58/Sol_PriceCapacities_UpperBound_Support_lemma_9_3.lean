-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.lemma_9_3
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:26:56.263528+00:00
-- url     : https://prove2.me/submissions/bafde402-4c20-4c1f-8d9a-bfec5022c2e3

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_4_2)
end CapCoreset
namespace CapCoreset.RefClustering

theorem selected_spec {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (j : Fin A.κ) :
    (∀ s, 0 ≤ A.t j s) ∧ (∀ s, IsBalancedPair (A.part j) (A.rz j)
        (wsum (A.part j) (A.rz j) / mass (A.part j)) (A.B j s)) ∧
      ∑ s, A.t j s = mass (A.part j) ∧
      ∑ s, (A.t j s / mass (A.part j)) • A.B j s = (mass (A.part j))⁻¹ • A.part j := by
  change IsDecomposition (A.part j) (A.rz j) (A.selected j)
  apply Classical.epsilon_spec
  obtain ⟨l, t, B, h⟩ := lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)
  exact ⟨⟨l, t, B⟩, h⟩

end CapCoreset.RefClustering
section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

section wsum

lemma wsum_eq_sum_of_subset (W : WSet X) (f : X → ℝ) {s : Finset X}
    (hs : W.support ⊆ s) : wsum W f = ∑ x ∈ s, W x * f x := by
  unfold wsum
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wsum_zero (f : X → ℝ) : wsum (0 : WSet X) f = 0 := by simp [wsum]

lemma wsum_add (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ + W₂) f = wsum W₁ f + wsum W₂ f := by
  classical
  have h1 := wsum_eq_sum_of_subset (W₁ + W₂) f
    (s := W₁.support ∪ W₂.support) Finsupp.support_add
  have h2 := wsum_eq_sum_of_subset W₁ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_left
  have h3 := wsum_eq_sum_of_subset W₂ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_mul]

lemma wsum_smul (a : ℝ) (W : WSet X) (f : X → ℝ) :
    wsum (a • W) f = a * wsum W f := by
  classical
  rw [wsum_eq_sum_of_subset (a • W) f (s := W.support) Finsupp.support_smul, wsum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

end wsum

lemma wsum_fadd (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x + g x) = wsum W f + wsum W g := by
  simp [wsum, mul_add, Finset.sum_add_distrib]

lemma wsum_fsub (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x - g x) = wsum W f - wsum W g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

lemma wsum_fsmul (W : WSet X) (c : ℝ) (f : X → ℝ) :
    wsum W (fun x => c * f x) = c * wsum W f := by
  simp [wsum, Finset.mul_sum, mul_left_comm]

lemma wsum_const (W : WSet X) (c : ℝ) : wsum W (fun _ => c) = c * mass W := by
  simp [wsum, mass, Finset.mul_sum, mul_comm]

lemma wsum_mono {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_eq_sum (W : WSet X) : mass W = ∑ x ∈ W.support, W x := by
  simp [mass, wsum]

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

lemma mem_tight {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι} :
    i ∈ tight D β x ↔ D x i + β i = dualF D β x := by
  classical simp [tight]

lemma dualF_le (D : X → ι → ℝ) (β : ι → ℝ) (x : X) (i : ι) :
    dualF D β x ≤ D x i + β i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_assignL (D : X → ι → ℝ) (β : ι → ℝ) (x : X) :
    ∃ i ∈ tight D β x, assignL D β x = D x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (tight_nonempty D β x) fun i => D x i
  exact ⟨i, hi, h⟩

lemma assignL_nonneg {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) (β : ι → ℝ) (x : X) :
    0 ≤ assignL D β x := by
  obtain ⟨i, -, h⟩ := exists_assignL D β x
  rw [h]; exact hD x i

end CapCoreset
end

section
namespace CapCoreset

open Finset

theorem lemma_9_2 {X : Type*} [PseudoMetricSpace X] (z : ℕ) (hz : 1 ≤ z) {η : ℝ}
    (hη0 : 0 < η) (hη : η < 1 / 2) (x a c : X) :
    |modCost η z x a c - dist x c ^ z| ≤ z * 2 ^ z * η * dist x c ^ z ∧
      |modCost η z x a c - dist a c ^ z| * η ^ (z - 1) ≤ z * 2 ^ z * dist x a ^ z := by
  set r := dist x a with hr
  set d := dist x c with hd
  set A := dist a c with hA
  have hr0 : 0 ≤ r := dist_nonneg
  have hd0 : 0 ≤ d := dist_nonneg
  have hA0 : 0 ≤ A := dist_nonneg
  have hdA : |d - A| ≤ r := by
    rw [abs_le]; constructor
    · have := dist_triangle a x c; rw [dist_comm a x] at this; linarith
    · have := dist_triangle x a c; linarith
  have hz0 : z ≠ 0 := by omega
  have key := abs_pow_sub_pow_le d A z
  rw [abs_of_nonneg hd0, abs_of_nonneg hA0] at key
  have hzpos : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  unfold modCost
  rw [← hr, ← hd, ← hA]
  split_ifs with h
  ·
    refine ⟨by simp; positivity, ?_⟩
    have hηA : η * A ≤ r := by
      rw [← mul_pow] at h
      exact (pow_le_pow_iff_left₀ (by positivity) hr0 hz0).mp h
    have hmax : η * max d A ≤ 2 * r := by
      rcases le_total d A with h1 | h1
      · rw [max_eq_right h1]; nlinarith
      · rw [max_eq_left h1]
        have : d ≤ r + A := by have := (abs_le.mp hdA).2; linarith
        nlinarith
    have hpow : (η * max d A) ^ (z - 1) ≤ (2 * r) ^ (z - 1) :=
      pow_le_pow_left₀ (by positivity) hmax _
    calc |d ^ z - A ^ z| * η ^ (z - 1)
        ≤ |d - A| * z * max d A ^ (z - 1) * η ^ (z - 1) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = |d - A| * z * (η * max d A) ^ (z - 1) := by rw [mul_pow]; ring
      _ ≤ r * z * (2 * r) ^ (z - 1) := by
          gcongr
      _ = z * 2 ^ (z - 1) * r ^ z := by
          rw [mul_pow]
          have : r * r ^ (z - 1) = r ^ z := by rw [← pow_succ', Nat.sub_add_cancel hz]
          rw [← this]; ring
      _ ≤ z * 2 ^ z * r ^ z := by
          gcongr
          · norm_num
          · omega
  ·
    refine ⟨?_, by simp; positivity⟩
    push Not at h
    have hrA : r < η * A := by
      rw [← mul_pow] at h
      exact (pow_lt_pow_iff_left₀ hr0 (by positivity) hz0).mp h
    have hA2 : A ≤ 2 * d := by
      have : A - d ≤ r := by have := (abs_le.mp hdA).1; linarith
      nlinarith
    have hmax : max d A ≤ 2 * d := max_le (by linarith) hA2
    rw [abs_sub_comm]
    calc |d ^ z - A ^ z| ≤ |d - A| * z * max d A ^ (z - 1) := key
      _ ≤ (η * (2 * d)) * z * (2 * d) ^ (z - 1) := by
          gcongr
          · exact hdA.trans (hrA.le.trans (by nlinarith))
      _ = z * 2 ^ z * η * d ^ z := by
          have e : (2 * d) * (2 * d) ^ (z - 1) = (2 * d) ^ z := by
            rw [← pow_succ', Nat.sub_add_cancel hz]
          calc η * (2 * d) * z * (2 * d) ^ (z - 1) = z * η * ((2 * d) * (2 * d) ^ (z - 1)) :=
                by ring
            _ = z * η * (2 * d) ^ z := by rw [e]
            _ = z * 2 ^ z * η * d ^ z := by rw [mul_pow]; ring

lemma young_nat {s D μ : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) (hμ : 0 < μ) (n : ℕ) :
    s * D ^ n ≤ μ ^ n * s ^ (n + 1) + μ⁻¹ * D ^ (n + 1) := by
  have h1 : 0 ≤ μ ^ n * s ^ (n + 1) := by positivity
  have h2 : 0 ≤ μ⁻¹ * D ^ (n + 1) := by positivity
  rcases le_total (μ * s) D with h | h
  · have : s ≤ μ⁻¹ * D := by rw [inv_mul_eq_div, le_div_iff₀ hμ]; linarith
    calc s * D ^ n ≤ μ⁻¹ * D * D ^ n := by gcongr
      _ = μ⁻¹ * D ^ (n + 1) := by ring
      _ ≤ _ := by linarith
  · calc s * D ^ n ≤ s * (μ * s) ^ n := by gcongr
      _ = μ ^ n * s ^ (n + 1) := by ring
      _ ≤ _ := by linarith

lemma add_pow_le_two_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    (u + v) ^ n ≤ 2 ^ n * (u ^ n + v ^ n) := by
  rcases le_total u v with h | h
  · calc (u + v) ^ n ≤ (2 * v) ^ n := by gcongr; linarith
      _ = 2 ^ n * v ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hu n]
  · calc (u + v) ^ n ≤ (2 * u) ^ n := by gcongr; linarith
      _ = 2 ^ n * u ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hv n]

lemma abs_sub_le_of_between {L u A : ℝ} (h1 : min u A ≤ L) (h2 : L ≤ max u A) :
    |L - A| ≤ |u - A| := by
  rcases le_total u A with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

lemma pair_centre_bound (m : ℕ) {rx ry D dx dy Lx Ly μ : ℝ} (hrx : 0 ≤ rx) (hry : 0 ≤ ry)
    (hD : 0 ≤ D) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hμ : 0 < μ)
    (hx : |dx - D| ≤ rx) (hy : |dy - D| ≤ ry)
    (hLx1 : min (dx ^ (m + 2)) (D ^ (m + 2)) ≤ Lx) (hLx2 : Lx ≤ max (dx ^ (m + 2)) (D ^ (m + 2)))
    (hLy1 : min (dy ^ (m + 2)) (D ^ (m + 2)) ≤ Ly) (hLy2 : Ly ≤ max (dy ^ (m + 2)) (D ^ (m + 2))) :
    |Lx - Ly| ≤ ((m : ℝ) + 2) * 4 ^ (m + 2) *
      ((1 + μ ^ (m + 1)) * (rx + ry) ^ (m + 2) + μ⁻¹ * Ly) := by
  set z : ℝ := (m : ℝ) + 2 with hz
  have hz0 : 0 ≤ z := by positivity

  have side : ∀ {d L r : ℝ}, 0 ≤ d → 0 ≤ r → |d - D| ≤ r →
      min (d ^ (m + 2)) (D ^ (m + 2)) ≤ L → L ≤ max (d ^ (m + 2)) (D ^ (m + 2)) →
      |L - D ^ (m + 2)| ≤ z * r * (D + r) ^ (m + 1) := by
    intro d L r hd hr hdr h1 h2
    refine (abs_sub_le_of_between h1 h2).trans ?_
    have key := abs_pow_sub_pow_le d D (m + 2)
    rw [abs_of_nonneg hd, abs_of_nonneg hD] at key
    have hmax : max d D ≤ D + r := max_le (by linarith [(abs_le.mp hdr).2]) (by linarith)
    calc |d ^ (m + 2) - D ^ (m + 2)| ≤ |d - D| * ((m + 2 : ℕ) : ℝ) * max d D ^ (m + 2 - 1) :=
          key
      _ ≤ r * z * (D + r) ^ (m + 1) := by
          have : ((m + 2 : ℕ) : ℝ) = z := by push_cast; ring
          rw [this, show m + 2 - 1 = m + 1 by omega]
          gcongr
      _ = z * r * (D + r) ^ (m + 1) := by ring
  have ex := side hdx hrx hx hLx1 hLx2
  have ey := side hdy hry hy hLy1 hLy2
  set s := rx + ry with hs
  have hs0 : 0 ≤ s := by positivity
  have hsum : |Lx - Ly| ≤ z * s * (D + s) ^ (m + 1) := by
    have h1 : (D + rx) ^ (m + 1) ≤ (D + s) ^ (m + 1) := by gcongr; linarith
    have h2 : (D + ry) ^ (m + 1) ≤ (D + s) ^ (m + 1) := by gcongr; linarith
    calc |Lx - Ly| ≤ |Lx - D ^ (m + 2)| + |Ly - D ^ (m + 2)| := by
          rw [abs_sub_comm Ly]; exact abs_sub_le _ _ _
      _ ≤ z * rx * (D + rx) ^ (m + 1) + z * ry * (D + ry) ^ (m + 1) := add_le_add ex ey
      _ ≤ z * rx * (D + s) ^ (m + 1) + z * ry * (D + s) ^ (m + 1) := by gcongr
      _ = z * s * (D + s) ^ (m + 1) := by ring
  have hK : z * s * (D + s) ^ (m + 1) ≤
      z * 4 ^ (m + 2) * ((1 + μ ^ (m + 1)) * s ^ (m + 2) + μ⁻¹ * Ly) := by
    have hLy0 : 0 ≤ Ly := le_trans (le_min (by positivity) (by positivity)) hLy1
    have hμn : 0 ≤ μ ^ (m + 1) := by positivity
    rcases le_total D (2 * s) with hDs | hDs
    ·
      calc z * s * (D + s) ^ (m + 1) ≤ z * s * (4 * s) ^ (m + 1) := by gcongr; linarith
        _ = z * 4 ^ (m + 1) * s ^ (m + 2) := by ring
        _ ≤ z * 4 ^ (m + 2) * (1 * s ^ (m + 2)) := by
            rw [one_mul]; gcongr; norm_num; omega
        _ ≤ _ := by
            have h3 : 1 * s ^ (m + 2) ≤ (1 + μ ^ (m + 1)) * s ^ (m + 2) + μ⁻¹ * Ly := by
              have := mul_nonneg hμn (pow_nonneg hs0 (m + 2))
              have : 0 ≤ μ⁻¹ * Ly := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
    ·
      have hry2 : ry ≤ D / 2 := by linarith
      have hDy : D / 2 ≤ dy := by linarith [(abs_le.mp hy).1]
      have hLyD : (D / 2) ^ (m + 2) ≤ Ly := by
        refine le_trans (le_min ?_ ?_) hLy1
        · exact pow_le_pow_left₀ (by positivity) hDy _
        · exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hDz : D ^ (m + 2) ≤ 2 ^ (m + 2) * Ly := by
        have : D ^ (m + 2) = 2 ^ (m + 2) * (D / 2) ^ (m + 2) := by
          rw [← mul_pow]; ring
        rw [this]; gcongr
      have hY := young_nat hs0 hD hμ (m + 1)
      calc z * s * (D + s) ^ (m + 1) ≤ z * s * (2 * D) ^ (m + 1) := by gcongr; linarith
        _ = z * 2 ^ (m + 1) * (s * D ^ (m + 1)) := by ring
        _ ≤ z * 2 ^ (m + 1) * (μ ^ (m + 1) * s ^ (m + 2) + μ⁻¹ * (2 ^ (m + 2) * Ly)) := by
            gcongr
            refine hY.trans ?_
            gcongr
        _ = z * (2 ^ (m + 1) * μ ^ (m + 1) * s ^ (m + 2) + 2 ^ (2 * m + 3) * (μ⁻¹ * Ly)) := by
            ring
        _ ≤ z * (4 ^ (m + 2) * μ ^ (m + 1) * s ^ (m + 2) + 4 ^ (m + 2) * (μ⁻¹ * Ly)) := by
            have e1 : (2 : ℝ) ^ (m + 1) ≤ 4 ^ (m + 2) := by
              calc (2 : ℝ) ^ (m + 1) ≤ 4 ^ (m + 1) := by gcongr; norm_num
                _ ≤ 4 ^ (m + 2) := by gcongr <;> norm_num
            have e2 : (2 : ℝ) ^ (2 * m + 3) ≤ 4 ^ (m + 2) := by
              calc (2 : ℝ) ^ (2 * m + 3) ≤ 2 ^ (2 * m + 4) := by gcongr <;> norm_num
                _ = 4 ^ (m + 2) := by rw [show 2 * m + 4 = 2 * (m + 2) by ring, pow_mul]; norm_num
            gcongr
        _ ≤ _ := by
            have : 0 ≤ s ^ (m + 2) := by positivity
            have : 0 ≤ (4 : ℝ) ^ (m + 2) := by positivity
            nlinarith [mul_nonneg hz0 (mul_nonneg this (pow_nonneg hs0 (m + 2)))]
  exact hsum.trans hK

lemma combine_96 (m : ℕ) {E c S lam K : ℝ} (hE : 0 ≤ E) (hc : 0 < c) (hS : 0 ≤ S)
    (hlam : 1 ≤ lam) (hK : 0 ≤ K) (h1 : E ≤ 2 * lam * c)
    (h2 : ∀ μ : ℝ, 0 < μ → E ≤ K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + μ⁻¹ * S)) :
    E ^ 2 ≤ ((K * (2 ^ (m + 3) + 1)) ^ 2 + 4) * lam ^ ((m : ℝ) / ((m : ℝ) + 1)) * c *
      (c + S) := by
  set t := (c + S) / c with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hc]; linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set u := t ^ (1 / ((m : ℝ) + 2)) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow ht1 (by positivity)
  have hut : u ^ (m + 2) = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : 1 / ((m : ℝ) + 2) * ((m + 2 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  set w := lam ^ (1 / ((m : ℝ) + 1)) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hlam (by positivity)
  have hwl : w ^ (m + 1) = lam := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : 1 / ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  have hwp : w ^ m = lam ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; field_simp
  rw [← hwp]
  have hcS : c * (c + S) = c ^ 2 * u ^ (m + 2) := by
    rw [hut, ht]; field_simp
  rw [mul_assoc _ c, hcS]
  have hu0 : 0 < u := by linarith

  have hE2 : E ≤ K * (2 ^ (m + 3) + 1) * c * u ^ (m + 1) := by
    refine (h2 u hu0).trans ?_
    have hSu : u⁻¹ * S ≤ c * u ^ (m + 1) := by
      have : S ≤ c * u ^ (m + 2) := by
        rw [hut, ht, mul_div_cancel₀ _ hc.ne']; linarith
      rw [inv_mul_le_iff₀ hu0]
      calc S ≤ c * u ^ (m + 2) := this
        _ = u * (c * u ^ (m + 1)) := by ring
    have hpu : 1 ≤ u ^ (m + 1) := one_le_pow₀ hu1
    have : (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S ≤
        (2 ^ (m + 3) + 1) * c * u ^ (m + 1) := by
      have e : (2 : ℝ) ^ (m + 3) = 2 * 2 ^ (m + 2) := by ring
      have h22 : (0 : ℝ) ≤ 2 ^ (m + 2) := by positivity
      rw [e]
      have := mul_nonneg (mul_nonneg h22 hc.le) (sub_nonneg.2 hpu)
      have : (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S ≤
          (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + c * u ^ (m + 1) := by linarith
      nlinarith
    calc K * ((1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S)
        ≤ K * ((2 ^ (m + 3) + 1) * c * u ^ (m + 1)) := mul_le_mul_of_nonneg_left this hK
      _ = _ := by ring
  have hC0 : 0 ≤ (K * (2 ^ (m + 3) + 1)) ^ 2 := sq_nonneg _
  have hX : 0 ≤ c ^ 2 * u ^ (m + 2) * w ^ m := by positivity
  rcases le_total u w with huw | huw
  · have hum : u ^ m ≤ w ^ m := pow_le_pow_left₀ hu0.le huw m
    have : E ^ 2 ≤ (K * (2 ^ (m + 3) + 1)) ^ 2 * (c ^ 2 * u ^ (m + 2) * w ^ m) := by
      calc E ^ 2 ≤ (K * (2 ^ (m + 3) + 1) * c * u ^ (m + 1)) ^ 2 := by gcongr
        _ = (K * (2 ^ (m + 3) + 1)) ^ 2 * (c ^ 2 * u ^ (m + 2) * u ^ m) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  · have hum : w ^ (m + 2) ≤ u ^ (m + 2) := pow_le_pow_left₀ (by linarith) huw _
    have : E ^ 2 ≤ 4 * (c ^ 2 * u ^ (m + 2) * w ^ m) := by
      calc E ^ 2 ≤ (2 * lam * c) ^ 2 := by gcongr
        _ = 4 * (c ^ 2 * w ^ (m + 2) * w ^ m) := by rw [← hwl]; ring
        _ ≤ _ := by gcongr
    nlinarith

section pairs

variable {X : Type*}

lemma double_sum_add (R R' : WSet X) (g h : X → ℝ) :
    ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (g x + h y) =
      wsum R g * mass R' + mass R * wsum R' h := by
  simp only [wsum, mass, mul_one, Finset.sum_mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma double_sum_sub (R R' : WSet X) (g h : X → ℝ) :
    ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (g x - h y) =
      wsum R g * mass R' - mass R * wsum R' h := by
  simp only [wsum, mass, mul_one, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma wsum_lin (W : WSet X) (p q : ℝ) (u v : X → ℝ) :
    wsum W (fun x => p * u x + q * v x) = p * wsum W u + q * wsum W v := by
  rw [wsum_fadd, wsum_fsmul, wsum_fsmul]

lemma mass_pos_of_wsum_pos {W : WSet X} (hW : IsNonneg W) {f : X → ℝ} (hf : 0 < wsum W f) :
    0 < mass W := by
  rcases (mass_nonneg hW).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [mass_eq_sum, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun x _ => hW x] at h
    have : wsum W f = 0 := Finset.sum_eq_zero fun x hx => by rw [h x hx, zero_mul]
    linarith

variable [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]

def Between96 (m : ℕ) (a : X) (C : ι → X) (L : X → ι → ℝ) (x : X) : Prop :=
  ∀ i, min (dist x (C i) ^ (m + 2)) (dist a (C i) ^ (m + 2)) ≤ L x i ∧
    L x i ≤ max (dist x (C i) ^ (m + 2)) (dist a (C i) ^ (m + 2))

lemma assignL_nonneg_of_between {m : ℕ} {a : X} {C : ι → X} {L : X → ι → ℝ} {x : X}
    (hx : Between96 m a C L x) (β : ι → ℝ) : 0 ≤ assignL L β x := by
  obtain ⟨i, -, h⟩ := exists_assignL L β x
  rw [h]; exact le_trans (le_min (by positivity) (by positivity)) (hx i).1

lemma dualF_pair_bound (m : ℕ) (a : X) (C : ι → X) (L : X → ι → ℝ) (β : ι → ℝ) {x y : X}
    (hx : Between96 m a C L x) (hy : Between96 m a C L y) {μ : ℝ} (hμ : 0 < μ) :
    |dualF L β x - dualF L β y| ≤ ((m : ℝ) + 2) * 4 ^ (m + 2) *
      ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
        μ⁻¹ * (assignL L β x + assignL L β y)) := by
  set K : ℝ := ((m : ℝ) + 2) * 4 ^ (m + 2)
  have hK : 0 ≤ K := by positivity
  have key : ∀ {x y : X}, Between96 m a C L x → Between96 m a C L y →
      dualF L β y - dualF L β x ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β x) := by
    intro x y hx hy
    obtain ⟨i, hi, hℓ⟩ := exists_assignL L β x
    have e1 := (mem_tight.mp hi)
    have e2 := dualF_le L β y i
    have pc := pair_centre_bound m (dist_nonneg (x := y) (y := a)) (dist_nonneg (x := x) (y := a))
      (dist_nonneg (x := a) (y := C i)) dist_nonneg dist_nonneg hμ
      (abs_dist_sub_le y a (C i)) (abs_dist_sub_le x a (C i)) (hy i).1 (hy i).2 (hx i).1 (hx i).2
    rw [← hℓ, add_comm (dist y a)] at pc
    have := (abs_le.mp pc).2
    linarith
  have ℓx := assignL_nonneg_of_between hx β
  have ℓy := assignL_nonneg_of_between hy β
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have k1 := key hx hy
  have k2 := key hy hx
  rw [add_comm (dist y a)] at k2
  rw [abs_le]; constructor
  · have : K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β x) ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
          μ⁻¹ * (assignL L β x + assignL L β y)) := by
      gcongr; linarith
    linarith
  · have : K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β y) ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
          μ⁻¹ * (assignL L β x + assignL L β y)) := by
      gcongr; linarith
    linarith

end pairs

theorem lemma_9_6 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (a : X)
      (C : Fin k → X) (L : X → Fin k → ℝ) (lam : ℝ) (β : Fin k → ℝ) (R R' : WSet X)
      (c : ℝ), 1 ≤ lam → IsNonneg R → IsNonneg R' → mass R = mass R' →
      wsum R (fun x => dist x a ^ z) = c → wsum R' (fun x => dist x a ^ z) = c → 0 < c →
      (∀ x, (x ∈ R.support ∨ x ∈ R'.support) → ∀ i,
        min (dist x (C i) ^ z) (dist a (C i) ^ z) ≤ L x i ∧
        L x i ≤ max (dist x (C i) ^ z) (dist a (C i) ^ z) ∧
        |L x i - dist a (C i) ^ z| ≤ lam * dist x a ^ z) →
      (wsum R (dualF L β) - wsum R' (dualF L β)) ^ 2 ≤
        Cz * lam ^ (((z : ℝ) - 2) / ((z : ℝ) - 1)) * c *
          (c + wsum R (assignL L β) + wsum R' (assignL L β)) := by
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 2 := ⟨z - 2, by omega⟩
  set K : ℝ := ((m : ℝ) + 2) * 4 ^ (m + 2) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨(2 * K * (2 ^ (m + 3) + 1)) ^ 2 + 4, by positivity, ?_⟩
  intro X _ k _ a C L lam β R R' c hlam hR hR' hmass hcR hcR' hc hL
  have hexp : (((m + 2 : ℕ) : ℝ) - 2) / (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) / ((m : ℝ) + 1) := by
    push_cast; ring_nf
  rw [hexp, add_assoc]
  set F := dualF L β
  set ℓ := assignL L β
  set S := wsum R ℓ + wsum R' ℓ with hSdef
  have hbet : ∀ x, (x ∈ R.support ∨ x ∈ R'.support) → Between96 m a C L x :=
    fun x hx i => ⟨(hL x hx i).1, (hL x hx i).2.1⟩
  have hS : 0 ≤ S := add_nonneg
    (wsum_nonneg hR fun x hx => assignL_nonneg_of_between (hbet x (Or.inl hx)) β)
    (wsum_nonneg hR' fun x hx => assignL_nonneg_of_between (hbet x (Or.inr hx)) β)
  have ha : 0 < mass R := mass_pos_of_wsum_pos hR (hcR ▸ hc)
  set E := wsum R F - wsum R' F with hEdef
  rw [← sq_abs E]
  refine combine_96 m (abs_nonneg E) hc hS hlam (by positivity : 0 ≤ 2 * K) ?_ ?_
  ·
    set g : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => dist a (C i) ^ (m + 2) + β i
    have hfg : ∀ x, (x ∈ R.support ∨ x ∈ R'.support) →
        |F x - g| ≤ lam * dist x a ^ (m + 2) := by
      intro x hx
      rw [abs_le]; constructor
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
          fun i => L x i + β i
        have h1 : g ≤ dist a (C j) ^ (m + 2) + β j := Finset.inf'_le _ (Finset.mem_univ j)
        have h2 := (abs_le.mp (hL x hx j).2.2).1
        have h3 : F x = L x j + β j := hj
        linarith
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
          fun i => dist a (C i) ^ (m + 2) + β i
        have h1 : F x ≤ L x j + β j := dualF_le L β x j
        have h2 := (abs_le.mp (hL x hx j).2.2).2
        have h3 : g = dist a (C j) ^ (m + 2) + β j := hj
        linarith
    have hsplit : E = wsum R (fun x => F x - g) - wsum R' (fun x => F x - g) := by
      rw [wsum_fsub, wsum_fsub, wsum_const, wsum_const, hmass]; ring
    have b1 : |wsum R (fun x => F x - g)| ≤ lam * c := by
      have u := wsum_mono hR (f := fun x => F x - g)
        (g := fun x => lam * dist x a ^ (m + 2)) fun x hx => (abs_le.mp (hfg x (Or.inl hx))).2
      have l := wsum_mono hR (f := fun x => (-lam) * dist x a ^ (m + 2))
        (g := fun x => F x - g) fun x hx => by
          have := (abs_le.mp (hfg x (Or.inl hx))).1; simp only [neg_mul]; linarith
      rw [wsum_fsmul, hcR] at u l
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have b2 : |wsum R' (fun x => F x - g)| ≤ lam * c := by
      have u := wsum_mono hR' (f := fun x => F x - g)
        (g := fun x => lam * dist x a ^ (m + 2)) fun x hx => (abs_le.mp (hfg x (Or.inr hx))).2
      have l := wsum_mono hR' (f := fun x => (-lam) * dist x a ^ (m + 2))
        (g := fun x => F x - g) fun x hx => by
          have := (abs_le.mp (hfg x (Or.inr hx))).1; simp only [neg_mul]; linarith
      rw [wsum_fsmul, hcR'] at u l
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [hsplit]
    calc _ ≤ |wsum R (fun x => F x - g)| + |wsum R' (fun x => F x - g)| := abs_sub _ _
      _ ≤ lam * c + lam * c := add_le_add b1 b2
      _ = 2 * lam * c := by ring
  ·
    intro μ hμ
    set A : ℝ := mass R
    have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
    set G : X → ℝ := fun x => (K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2)) * dist x a ^ (m + 2) +
      (K * μ⁻¹) * ℓ x
    have hident : A * E = ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (F x - F y) := by
      rw [double_sum_sub, hEdef, ← hmass]; ring
    have hpt : ∀ x ∈ R.support, ∀ y ∈ R'.support, R x * R' y * |F x - F y| ≤
        R x * R' y * (G x + G y) := by
      intro x hx y hy
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hR x) (hR' y))
      refine (dualF_pair_bound m a C L β (hbet x (Or.inl hx)) (hbet y (Or.inr hy)) hμ).trans ?_
      have hp := add_pow_le_two_pow (dist_nonneg (x := x) (y := a)) (dist_nonneg (x := y) (y := a))
        (m + 2)
      have h0 : 0 ≤ K * (1 + μ ^ (m + 1)) := by positivity
      simp only [G]
      calc K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * (ℓ x + ℓ y))
          = K * (1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + K * μ⁻¹ * (ℓ x + ℓ y) := by
            ring
        _ ≤ K * (1 + μ ^ (m + 1)) * (2 ^ (m + 2) * (dist x a ^ (m + 2) + dist y a ^ (m + 2))) +
              K * μ⁻¹ * (ℓ x + ℓ y) := by gcongr
        _ = _ := by ring
    have hAE : A * |E| ≤ A * (wsum R G + wsum R' G) := by
      rw [← abs_of_pos ha, ← abs_mul, hident, abs_of_pos ha]
      calc |∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (F x - F y)|
          ≤ ∑ x ∈ R.support, ∑ y ∈ R'.support, |R x * R' y * (F x - F y)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * |F x - F y| := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hR x) (hR' y))]
        _ ≤ ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (G x + G y) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
        _ = wsum R G * mass R' + mass R * wsum R' G := double_sum_add _ _ _ _
        _ = A * (wsum R G + wsum R' G) := by rw [← hmass]; ring
    have hE' : |E| ≤ wsum R G + wsum R' G := le_of_mul_le_mul_left hAE ha
    have hGR : wsum R G = K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + K * μ⁻¹ * wsum R ℓ := by
      simp only [G]; rw [wsum_lin, hcR]
    have hGR' : wsum R' G = K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + K * μ⁻¹ * wsum R' ℓ := by
      simp only [G]; rw [wsum_lin, hcR']
    rw [hGR, hGR'] at hE'
    have : K * μ⁻¹ * S ≤ 2 * K * (μ⁻¹ * S) := by nlinarith [mul_nonneg hK (mul_nonneg hμi hS)]
    calc |E| ≤ _ := hE'
      _ = 2 * K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c) + K * μ⁻¹ * S := by rw [hSdef]; ring
      _ ≤ 2 * K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c) + 2 * K * (μ⁻¹ * S) := by linarith
      _ = _ := by ring

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

end PD83

section proj
variable {d : ℕ}

end proj

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma Φ_pos (j : Fin A.κ) : 0 < A.Φ j := A.cost_pos j

lemma Φtot_pos_of (j : Fin A.κ) : 0 < A.Φtot :=
  lt_of_lt_of_le (A.Φ_pos j)
    (Finset.single_le_sum (fun i _ => (A.Φ_pos i).le) (Finset.mem_univ j))

lemma sum_pair_wsum (T : ℝ) (ω : A.Ω T) (f : X → ℝ) :
    ∑ s, wsum (A.pair T ω s) f = wsum (A.sample T ω) f - wsum A.retained f := by
  rw [sample, wsum_add, wsum_finset_sum, Fintype.sum_sigma]
  simp only [pair, clusterSample, wsum_smul, wsum_finset_sum, Finset.mul_sum]
  ring

lemma pair_balanced (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    IsBalancedPair (A.part s.1) (A.rz s.1) (A.Φ s.1 / mass (A.part s.1))
      (A.B s.1 (ω s.1 s.2)) :=
  (A.selected_spec s.1).2.1 _

lemma pair_nonneg (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) : IsNonneg (A.pair T ω s) := fun x => by
  simp only [pair, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (mass_nonneg (A.nonneg _)) (Nat.cast_nonneg _))
    ((A.pair_balanced T ω s).nonneg x)

lemma pair_mass (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    mass (A.pair T ω s) = mass (A.part s.1) / A.m T s.1 := by
  rw [pair, mass_smul, (A.pair_balanced T ω s).mass_eq, mul_one]

lemma pair_cost (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    wsum (A.pair T ω s) (fun x => dist x (A.center s.1) ^ z) = A.Φ s.1 / A.m T s.1 := by
  rw [pair, wsum_smul]
  change mass (A.part s.1) / A.m T s.1 * wsum _ (A.rz s.1) = _
  rw [(A.pair_balanced T ω s).cost_eq]
  have := A.mass_pos s.1
  field_simp

lemma pair_support (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support ⊆ (A.part s.1).support :=
  (Finsupp.support_smul).trans (A.pair_balanced T ω s).supp_sub

lemma m_pos (T : ℝ) (s : A.Pairs T) : 0 < (A.m T s.1 : ℝ) := by
  have := s.2.pos; exact_mod_cast this

lemma cost_div_m_le (T : ℝ) (hT : 0 < T) (j : Fin A.κ) (hm : 0 < (A.m T j : ℝ)) :
    A.Φ j / A.m T j ≤ A.Φtot / T := by
  have hΦ := A.Φ_pos j
  have hΦt := A.Φtot_pos_of j
  have hle : T * A.Φ j / A.Φtot ≤ A.m T j := Nat.le_ceil _
  rw [div_le_div_iff₀ hm hT]
  rw [div_le_iff₀ hΦt] at hle
  nlinarith

lemma sum_cost_div_m_le (T : ℝ) : ∑ s : A.Pairs T, A.Φ s.1 / A.m T s.1 ≤ A.Φtot := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (A.m T j) with h | h
  · rw [h]; simp; exact (A.Φ_pos j).le
  · have : (0 : ℝ) < A.m T j := by exact_mod_cast h
    rw [mul_div_cancel₀ _ this.ne']

end RefClustering

theorem lemma_9_3 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T), 1 ≤ T → 0 < η →
      η < 1 / 2 → ∀ v ∈ A.modErrVecs T η ω ω', ∑ s, v s ^ 2 ≤ Cz := by
  obtain ⟨C6, hC6, h96⟩ := lemma_9_6 z hz
  have hz1 : 1 ≤ z := by omega
  set K : ℝ := z * 2 ^ z with hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have : (1 : ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨C6 * K, by positivity, ?_⟩
  intro X _ k _ P αref A T η ω ω' hT hη0 hη v hv
  obtain ⟨C, β, rfl⟩ := hv
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  obtain ⟨s0⟩ := hne
  have hΦt := A.Φtot_pos_of s0.1
  have hT0 : 0 < T := by linarith
  set L := A.modMat η C
  set lam : ℝ := K / η ^ (z - 1) with hlam
  have hηp : 0 < η ^ (z - 1) := by positivity
  have hηp1 : η ^ (z - 1) ≤ 1 := pow_le_one₀ hη0.le (by linarith)
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hηp]; nlinarith
  set p : ℝ := ((z : ℝ) - 2) / ((z : ℝ) - 1)

  have hlamp : lam ^ p ≤ K / η ^ (z - 2) := by
    have hz' : (1 : ℝ) < z := by exact_mod_cast (by omega : 1 < z)
    have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have hp0 : 0 ≤ p := div_nonneg (by linarith) (by linarith)
    have hp1 : p ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [hlam, Real.div_rpow (by positivity) hηp.le]
    have e : (η ^ (z - 1)) ^ p = η ^ (z - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub hz1, Nat.cast_sub hz]
      simp only [p, Nat.cast_one, Nat.cast_ofNat]
      have : (z : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    gcongr
    calc K ^ p ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hp1
      _ = K := Real.rpow_one K
  set ℓ := assignL L β
  have hLnn : ∀ x i, 0 ≤ L x i := fun x i => by
    simp only [L, RefClustering.modMat, modCost]; split_ifs <;> positivity
  have hℓ : ∀ x, 0 ≤ ℓ x := assignL_nonneg hLnn β
  set S : WSet X := A.sample T ω
  set S' : WSet X := A.sample T ω'
  set Den : ℝ := A.Φtot * (A.Φtot + wsum S ℓ + wsum S' ℓ) / (T * η ^ (z - 2))
  have hret : 0 ≤ wsum A.retained ℓ := wsum_nonneg A.retained_nonneg fun x _ => hℓ x
  have hP1 : 0 ≤ ∑ s, wsum (A.pair T ω s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
  have hP2 : 0 ≤ ∑ s, wsum (A.pair T ω' s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
  have e1 := A.sum_pair_wsum T ω ℓ
  have e2 := A.sum_pair_wsum T ω' ℓ
  have hSℓ : 0 ≤ wsum S ℓ := by linarith
  have hSℓ' : 0 ≤ wsum S' ℓ := by linarith
  have hDen : 0 < Den := by positivity

  set diff : A.Pairs T → ℝ := fun s =>
    wsum (A.pair T ω s) (dualF L β) - wsum (A.pair T ω' s) (dualF L β)
  set cs : A.Pairs T → ℝ := fun s => A.Φ s.1 / A.m T s.1
  have hpair : ∀ s, diff s ^ 2 ≤ C6 * (K / η ^ (z - 2)) * cs s *
      (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
    intro s
    have hcs : 0 < cs s := div_pos (A.Φ_pos s.1) (A.m_pos T s)
    have hsupp : ∀ x, (x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
        A.refc x = A.center s.1 := by
      intro x hx
      refine A.refc_spec s.1 x ?_
      rcases hx with hx | hx
      · exact A.pair_support T ω s hx
      · exact A.pair_support T ω' s hx
    have key := h96 X k (A.center s.1) C L lam β (A.pair T ω s) (A.pair T ω' s) (cs s) hlam1
      (A.pair_nonneg T ω s) (A.pair_nonneg T ω' s)
      (by rw [A.pair_mass, A.pair_mass]) (A.pair_cost T ω s) (A.pair_cost T ω' s) hcs
      (by
        intro x hx i
        have hr := hsupp x hx
        have e : L x i = modCost η z x (A.center s.1) (C i) := by
          simp only [L, RefClustering.modMat, hr]
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · unfold modCost; split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
        · unfold modCost; split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
        · have h2 := (lemma_9_2 z hz1 hη0 hη x (A.center s.1) (C i)).2
          rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hηp]
          linarith)
    refine key.trans ?_
    have h0 : 0 ≤ cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
      have := wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
      have := wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
      positivity
    calc C6 * lam ^ p * cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)
        = C6 * lam ^ p * (cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by
          ring
      _ ≤ C6 * (K / η ^ (z - 2)) *
            (cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by gcongr
      _ = _ := by ring

  have hcsT : ∀ s, cs s ≤ A.Φtot / T := fun s => A.cost_div_m_le T hT0 s.1 (A.m_pos T s)
  have hsum : ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) ≤
      A.Φtot / T * (A.Φtot + wsum S ℓ + wsum S' ℓ) := by
    have hl : ∀ s, 0 ≤ wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ := fun s =>
      add_nonneg (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
        (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
    have hc0 : ∀ s, 0 ≤ cs s := fun s => (div_pos (A.Φ_pos s.1) (A.m_pos T s)).le
    calc ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)
        ≤ ∑ s, (A.Φtot / T * cs s + A.Φtot / T *
            (wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have := mul_le_mul_of_nonneg_right (hcsT s) (hc0 s)
          have := mul_le_mul_of_nonneg_right (hcsT s) (hl s)
          nlinarith
      _ = A.Φtot / T * (∑ s, cs s + (∑ s, wsum (A.pair T ω s) ℓ + ∑ s, wsum (A.pair T ω' s) ℓ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
          ring
      _ ≤ A.Φtot / T * (A.Φtot + (wsum S ℓ + wsum S' ℓ)) := by
          have hsc := A.sum_cost_div_m_le T
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

  have hv : ∀ s, A.errVec T η ω ω' L β s ^ 2 = diff s ^ 2 / Den := by
    intro s
    have : A.errVec T η ω ω' L β s = diff s / Real.sqrt Den := rfl
    rw [this, div_pow, Real.sq_sqrt hDen.le]
  simp only [hv, ← Finset.sum_div]
  rw [div_le_iff₀ hDen]
  calc ∑ s, diff s ^ 2
      ≤ ∑ s, C6 * (K / η ^ (z - 2)) * cs s *
          (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) :=
        Finset.sum_le_sum fun s _ => hpair s
    _ = C6 * (K / η ^ (z - 2)) *
          ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ C6 * (K / η ^ (z - 2)) * (A.Φtot / T * (A.Φtot + wsum S ℓ + wsum S' ℓ)) := by
        gcongr
    _ = C6 * K * Den := by
        simp only [Den]
        have : η ^ (z - 2) ≠ 0 := by positivity
        field_simp

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

end L72

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

end L94

namespace A94

end A94

end CapCoreset
end

open CapCoreset
theorem solution (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T), 1 ≤ T → 0 < η →
      η < 1 / 2 → ∀ v ∈ A.modErrVecs T η ω ω', ∑ s, v s ^ 2 ≤ Cz := by
  exact CapCoreset.lemma_9_3 z hz
