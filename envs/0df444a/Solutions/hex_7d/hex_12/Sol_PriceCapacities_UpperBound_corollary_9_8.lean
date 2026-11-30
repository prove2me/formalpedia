-- Prove2me | solution 1 for PriceCapacities.UpperBound.corollary_9_8
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:33:16.120351+00:00
-- url     : https://prove2.me/submissions/724e1fb7-43ef-4182-9a21-3e006a6a77a5

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_31.hex_67.Thm_PriceCapacities_UpperBound_Support_powers_of_family
import Theorems.hex_d7.hex_3a.Thm_PriceCapacities_UpperBound_Support_clip_cover
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (powers_of_family)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound.Support (clip_cover)
end CapCoreset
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

lemma doubling_iter {X : Type*} [PseudoMetricSpace X] {q : ℕ} (hX : HasDoublingDim X q)
    (n : ℕ) (x : X) (r : ℝ) :
    ∃ T : Finset X, T.card ≤ (2 ^ q) ^ n ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ T, Metric.closedBall y (r / 2 ^ n) := by
  classical
  induction n with
  | zero => exact ⟨{x}, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨T, hT, hcov⟩ := ih
    choose S hS hSc using fun y : X => hX y (r / 2 ^ n)
    refine ⟨T.biUnion S, ?_, ?_⟩
    · calc (T.biUnion S).card ≤ T.card * 2 ^ q :=
            Finset.card_biUnion_le_card_mul _ _ _ fun y _ => hS y
        _ ≤ (2 ^ q) ^ n * 2 ^ q := Nat.mul_le_mul_right _ hT
        _ = (2 ^ q) ^ (n + 1) := by ring
    · intro p hp
      obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.mp (hcov hp)
      obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp (hSc y hpy)
      refine Set.mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hy, hw⟩, ?_⟩
      have : r / 2 ^ n / 2 = r / 2 ^ (n + 1) := by rw [pow_succ, div_div]
      rwa [this] at hpw

lemma count_bound_73 (m n q : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hn : (2 : ℝ) ^ n < 16 / ρ) :
    (2 * m + m * m * ((2 * n + 1) * (2 ^ q) ^ n) : ℝ) ≤ (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
  set X0 : ℝ := 2 * (m + 1) / ρ with hX0def
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2ρ : 4 < 2 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
  have hm1 : (m : ℝ) + 1 ≤ X0 := by
    rw [hX0def, mul_comm, mul_div_assoc]
    nlinarith
  have hX0 : 4 ≤ X0 := by
    have : 2 / ρ ≤ X0 := by
      rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
    linarith
  have hX1 : 1 ≤ X0 := by linarith
  have h2n : (2 : ℝ) ^ n ≤ X0 ^ 3 := by
    have : 16 / ρ ≤ 8 * X0 := by
      have : 2 / ρ ≤ X0 := by rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
      calc 16 / ρ = 8 * (2 / ρ) := by ring
        _ ≤ 8 * X0 := by linarith
    have hsq : 16 ≤ X0 ^ 2 := by nlinarith
    have : 8 * X0 ≤ X0 ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ X0)]
    linarith
  have hnn : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hn' : (2 * n + 1 : ℝ) ≤ X0 ^ 4 := by
    have : (2 * n + 1 : ℝ) ≤ 3 * 2 ^ n := by linarith
    nlinarith
  have hq : ((2 : ℝ) ^ q) ^ n ≤ (X0 ^ 3) ^ q := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h2n q
  set Pq : ℝ := ((2 : ℝ) ^ q) ^ n
  have hPq1 : 1 ≤ Pq := one_le_pow₀ (one_le_pow₀ (by norm_num))
  set Pn : ℝ := 2 * n + 1
  have hPn1 : 1 ≤ Pn := by simp only [Pn]; linarith
  have hP1 : 1 ≤ Pn * Pq := by nlinarith
  have step1 : (2 * m + m * m * (Pn * Pq) : ℝ) ≤ 3 * (m + 1) ^ 2 * (Pn * Pq) := by
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 2 * (m + 1) ^ 2)]
  have step2 : 3 * ((m : ℝ) + 1) ^ 2 * (Pn * Pq) ≤ X0 * X0 ^ 2 * (X0 ^ 4 * (X0 ^ 3) ^ q) := by
    have h3 : (3 : ℝ) ≤ X0 := by linarith
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ X0 ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
    gcongr
  have step3 : X0 * X0 ^ 2 * (X0 ^ 4 * (X0 ^ 3) ^ q) = X0 ^ (7 + 3 * q) := by
    rw [← pow_mul]; ring
  have step4 : X0 ^ (7 + 3 * q) ≤ X0 ^ (7 * (q + 1)) := pow_le_pow_right₀ hX1 (by omega)
  linarith

lemma single_centre_of_covers {X : Type*} [PseudoMetricSpace X] (S : Finset X)
    (hS : S.Nonempty) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (n : ℕ) (hn : 8 / ρ ≤ 2 ^ n)
    (G : ℕ) (cov : X → ℤ → Finset X) (hcovc : ∀ y t, (cov y t).card ≤ G)
    (hcov : ∀ y t, Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆
      ⋃ w ∈ cov y t, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4)) :
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      𝓑.card ≤ 2 * S.card + S.card * S.card * ((2 * n + 1) * G) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  classical
  set tL : X × X → ℤ := fun p => Int.log 2 (ρ * dist p.1 p.2 / 4)
  set B₁ : Finset (X → ℝ) := S.image fun y => fun x => dist x y
  set B₂ : Finset (X → ℝ) := S.image fun y => fun x => (1 + ρ / 4) * dist x y
  set B₃ : Finset (X → ℝ) := (S ×ˢ S).biUnion fun p => (Finset.range (2 * n + 1)).biUnion
    fun j => (cov p.1 (tL p + j)).image fun w => fun x => dist x w + ρ * (2 : ℝ) ^ (tL p + j) / 4
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, ?_, ?_⟩
  ·
    intro b hb x
    simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
    rcases hb with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨p, -, j, -, w, -, rfl⟩
    · exact dist_nonneg
    · have : 0 ≤ dist x y := dist_nonneg; positivity
    · have : 0 ≤ dist x w := dist_nonneg; positivity
  ·
    set m := S.card
    have c1 : B₁.card ≤ m := Finset.card_image_le
    have c2 : B₂.card ≤ m := Finset.card_image_le
    have c3 : B₃.card ≤ m * m * ((2 * n + 1) * G) := by
      refine (Finset.card_biUnion_le_card_mul _ _ ((2 * n + 1) * G)
        fun p _ => ?_).trans ?_
      · refine (Finset.card_biUnion_le_card_mul _ _ G fun j _ => ?_).trans ?_
        · exact Finset.card_image_le.trans (hcovc _ _)
        · rw [Finset.card_range]
      · rw [Finset.card_product]
    have hcard : (B₁ ∪ B₂ ∪ B₃).card ≤ 2 * m + m * m * ((2 * n + 1) * G) := by
      calc (B₁ ∪ B₂ ∪ B₃).card ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ _ := by omega
    exact hcard
  ·
    intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => dist c y) hS
    set D := dist c y with hDdef
    have hD0 : 0 ≤ D := dist_nonneg
    have hDx : ∀ x ∈ S, D ≤ dist x c := fun x hx => by rw [dist_comm x]; exact hy x hx
    by_cases hDz : D = 0
    ·
      refine ⟨fun x => dist x y, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hyS)), 0, le_rfl, fun x _ => ?_⟩
      have e : dist x c = dist x y := by
        have h1 := dist_triangle x c y
        have h2 := dist_triangle x y c
        rw [dist_comm y c, ← hDdef, hDz] at h2
        rw [← hDdef, hDz] at h1
        linarith
      rw [max_eq_right dist_nonneg, e]
      constructor
      · exact le_rfl
      · have := (dist_nonneg : 0 ≤ dist x y); nlinarith
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    by_cases hmid : ∃ z ∈ S, ρ * dist y z / 4 ≤ D ∧ D ≤ 4 * dist y z / ρ
    ·
      obtain ⟨z, hzS, h1, h2⟩ := hmid
      set L := dist y z
      have hL : 0 < L := by
        by_contra hL; push Not at hL
        have : L = 0 := le_antisymm hL dist_nonneg
        rw [this, mul_zero, zero_div] at h2; linarith
      set τ := Int.log 2 D with hτ
      have hτ1 : (2 : ℝ) ^ τ ≤ D := by
        have := Int.zpow_log_le_self (b := 2) (by norm_num) hDpos; simpa using this
      have hτ2 : D < (2 : ℝ) ^ (τ + 1) := by
        have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) D; simpa using this
      have hLpos : 0 < ρ * L / 4 := by positivity
      have ht0 : tL (y, z) ≤ τ := Int.log_mono_right hLpos h1
      have htn : τ ≤ tL (y, z) + 2 * n := by
        have hA : ρ * L / 4 < (2 : ℝ) ^ (tL (y, z) + 1) := by
          have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (ρ * L / 4); simpa using this
        have h16 : 16 / ρ ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
          have : (8 / ρ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
          rw [← pow_mul, mul_comm] at this
          refine le_trans ?_ this
          rw [div_pow]; gcongr; norm_num
        have hB : D ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := by
          calc D ≤ 4 * L / ρ := h2
            _ = ρ * L / 4 * (16 / ρ ^ 2) := by field_simp; ring
            _ ≤ _ := by gcongr
        have hC : (2 : ℝ) ^ τ < (2 : ℝ) ^ (tL (y, z) + 1 + 2 * (n : ℤ)) := by
          rw [zpow_add₀ (by norm_num), show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
          calc (2 : ℝ) ^ τ ≤ D := hτ1
            _ ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := hB
            _ < (2 : ℝ) ^ (tL (y, z) + 1) * (2 : ℝ) ^ (2 * n) := by gcongr
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hC
        omega
      set j : ℕ := (τ - tL (y, z)).toNat
      have hj : tL (y, z) + (j : ℤ) = τ := by
        simp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hjr : j < 2 * n + 1 := by simp only [j]; omega
      have hcball : c ∈ Metric.closedBall y (2 * (2 : ℝ) ^ τ) := by
        rw [Metric.mem_closedBall, ← hDdef]
        have : (2 : ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by rw [zpow_add_one₀ (by norm_num)]; ring
        linarith
      obtain ⟨w, hw, hcw⟩ := Set.mem_iUnion₂.mp (hcov y τ hcball)
      rw [Metric.mem_closedBall] at hcw
      have hs0 : 0 < (2 : ℝ) ^ τ := by positivity
      have hcw' : dist c w ≤ ρ * 2 ^ τ / 4 := hcw
      refine ⟨fun x => dist x w + ρ * (2 : ℝ) ^ τ / 4, ?_, 0, le_rfl, fun x hx => ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(y, z),
          Finset.mem_product.mpr ⟨hyS, hzS⟩, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjr,
            Finset.mem_image.mpr ⟨w, ?_, ?_⟩⟩⟩)
        · rw [hj]; exact hw
        · simp only [hj]
      · have hb0 : 0 ≤ dist x w + ρ * (2 : ℝ) ^ τ / 4 := by
          have := (dist_nonneg : 0 ≤ dist x w); positivity
        rw [max_eq_right hb0]
        have t1 := dist_triangle x w c
        have t2 := dist_triangle x c w
        rw [dist_comm w c] at t1
        have hsx : (2 : ℝ) ^ τ ≤ dist x c := hτ1.trans (hDx x hx)
        constructor
        · linarith
        · nlinarith
    ·
      push Not at hmid
      refine ⟨fun x => (1 + ρ / 4) * dist x y, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyS)), (1 + ρ / 4) * D,
        by positivity, fun x hx => ?_⟩
      have hxc := hDx x hx
      set Lx := dist x y with hLx
      have hLx0 : 0 ≤ Lx := dist_nonneg
      have t1 : dist x c ≤ Lx + D := by
        have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
      have t2 : Lx ≤ dist x c + D := dist_triangle x c y
      by_cases hnear : ρ * dist y x / 4 ≤ D
      · have hfar := hmid x hx hnear
        rw [dist_comm y x, ← hLx] at hfar
        have hLD : Lx ≤ ρ * D / 4 := by
          rw [div_lt_iff₀ hρ0] at hfar; nlinarith
        have hbu : (1 + ρ / 4) * Lx ≤ (1 + ρ / 4) * D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
        rw [max_eq_left hbu]
        constructor
        · nlinarith
        · nlinarith
      · push Not at hnear
        rw [dist_comm y x, ← hLx] at hnear
        constructor
        · refine le_trans ?_ (le_max_right _ _); nlinarith
        · refine max_le (by nlinarith) ?_
          nlinarith [mul_nonneg hρ0.le hLx0, mul_nonneg (mul_nonneg hρ0.le hρ0.le) hLx0]

theorem lemma_7_3 : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [PseudoMetricSpace X] (q : ℕ),
    HasDoublingDim X q → ∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 →
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤ C * (q + 1) * Real.log (2 * (S.card + 1) / ρ) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  refine ⟨7, by norm_num, ?_⟩
  intro X _ q hX S ρ hρ0 hρ
  classical
  have hlogpos : 0 ≤ Real.log (2 * (S.card + 1) / ρ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hρ0]
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨{fun _ => 0}, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    · intro c; exact ⟨_, Finset.mem_singleton_self _, 0, le_rfl, by simp [hS]⟩

  have hex : ∃ n : ℕ, 8 / ρ ≤ 2 ^ n :=
    (pow_unbounded_of_one_lt (8 / ρ) (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  set n := Nat.find hex with hndef
  have hn : 8 / ρ ≤ 2 ^ n := Nat.find_spec hex
  have hn16 : (2 : ℝ) ^ n < 16 / ρ := by
    have h8 : 1 < 8 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := hn; rw [h0, pow_zero] at this; linarith
    have hlt : ¬ 8 / ρ ≤ 2 ^ n' := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hn', pow_succ]
    have : 16 / ρ = 8 / ρ * 2 := by ring
    rw [this]; linarith
  have hρn : 2 / (2 : ℝ) ^ n ≤ ρ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ ρ / 4)
    have e : ρ / 4 * (8 / ρ) = 2 := by field_simp; norm_num
    linarith
  choose cov hcovc hcov using fun (y : X) (t : ℤ) => doubling_iter hX n y (2 * (2 : ℝ) ^ t)
  have hcov' : ∀ y t, Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆
      ⋃ w ∈ cov y t, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4) := by
    intro y t
    refine (hcov y t).trans (Set.iUnion₂_mono fun w _ => Metric.closedBall_subset_closedBall ?_)
    calc 2 * (2 : ℝ) ^ t / 2 ^ n = 2 ^ t * (2 / 2 ^ n) := by ring
      _ ≤ 2 ^ t * (ρ / 4) := by gcongr
      _ = ρ * 2 ^ t / 4 := by ring
  obtain ⟨𝓑, h𝓑0, hcard, h𝓑⟩ := single_centre_of_covers S hS hρ0 hρ n hn _ cov hcovc hcov'
  refine ⟨𝓑, h𝓑0, ?_, h𝓑⟩
  set m := S.card
  have hreal : (𝓑.card : ℝ) ≤ (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
    refine le_trans ?_ (count_bound_73 m n q hρ0 hρ hn16)
    exact_mod_cast hcard
  rcases Nat.eq_zero_or_pos 𝓑.card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · calc Real.log 𝓑.card ≤ Real.log ((2 * (m + 1) / ρ) ^ (7 * (q + 1))) :=
        Real.log_le_log (by exact_mod_cast h0) hreal
      _ = 7 * (q + 1) * Real.log (2 * (m + 1) / ρ) := by
        rw [Real.log_pow]; push_cast; ring

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

noncomputable def θ (s : ℝ) (h : ℕ) : ℝ := s * (1 + γ) ^ h

abbrev Tst := {x // x ∈ S} × Fin (H + 1)

open Classical in

noncomputable def pat (s : ℝ) (c : X) : Finset (Tst S H) :=
  univ.filter fun p => dist p.1.1 c ≤ θ γ s p.2.val

open Classical in

noncomputable def Φ (y : X) (s : ℝ) (A : Finset (Tst S H)) : X → ℝ := fun x =>
  if hx : x ∈ S then
    if dist x y ≤ s / γ then
      if hne : (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ A).Nonempty then
        (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ A).inf' hne
          fun h => θ γ s h.val
      else θ γ s H
    else (1 + 2 * γ) * dist x y
  else 0

open Classical in

noncomputable def fam (y : X) (s : ℝ) : Finset (X → ℝ) :=
  ((univ : Finset (Finset (Tst S H))).filter fun A => ∃ c, pat S γ H s c = A).image
    (Φ S γ H y s)

lemma Φ_mem_fam (y : X) (s : ℝ) (c : X) : Φ S γ H y s (pat S γ H s c) ∈ fam S γ H y s := by
  classical
  unfold fam
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, rfl⟩, rfl⟩

lemma sum_choose_le (N q : ℕ) : ∑ k ∈ Iic q, N.choose k ≤ (2 * (N + 1)) ^ q := by
  calc ∑ k ∈ Iic q, N.choose k ≤ ∑ _k ∈ Iic q, (N + 1) ^ q :=
        Finset.sum_le_sum fun k hk => by
          have hk' : k ≤ q := Finset.mem_Iic.mp hk
          calc N.choose k ≤ N ^ k := Nat.choose_le_pow N k
            _ ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
            _ ≤ (N + 1) ^ q := Nat.pow_le_pow_right (by omega) hk'
    _ = (q + 1) * (N + 1) ^ q := by rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]
    _ ≤ 2 ^ q * (N + 1) ^ q := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = (2 * (N + 1)) ^ q := (mul_pow _ _ _).symm

lemma card_fam_le {q : ℕ} (hX : HasDistPseudoDim X q) (y : X) (s : ℝ) :
    (fam S γ H y s).card ≤ (2 * (S.card * (H + 1) + 1)) ^ q := by
  classical
  set 𝒜 : Finset (Finset (Tst S H)) :=
    (univ : Finset (Finset (Tst S H))).filter fun A => ∃ c, pat S γ H s c = A with h𝒜
  have hvc : 𝒜.vcDim ≤ q := by
    refine Finset.sup_le fun t ht => ?_
    have hsh := Finset.mem_shatterer.mp ht
    let e : Fin t.card ≃ t := t.equivFin.symm
    refine hX t.card (fun i => (e i).1.1.1) (fun i => θ γ s (e i).1.2.val) fun pt => ?_
    set t' : Finset (Tst S H) := t.filter fun a => ∃ ha : a ∈ t, pt (t.equivFin ⟨a, ha⟩) = true
    obtain ⟨u, hu, htu⟩ := hsh (show t' ⊆ t from Finset.filter_subset _ _)
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hu).2
    refine ⟨c, fun i => ?_⟩
    have hmem : ((e i : Tst S H) ∈ pat S γ H s c) ↔ ((e i : Tst S H) ∈ t') := by
      rw [← htu, Finset.mem_inter]
      exact ⟨fun h => ⟨(e i).2, h⟩, fun h => h.2⟩
    have h1 : ((e i : Tst S H) ∈ pat S γ H s c) ↔ dist (e i).1.1.1 c ≤ θ γ s (e i).1.2.val := by
      simp [pat]
    have h2 : ((e i : Tst S H) ∈ t') ↔ pt i = true := by
      simp only [t', Finset.mem_filter]
      constructor
      · rintro ⟨-, ha, h⟩
        have : t.equivFin ⟨(e i : Tst S H), ha⟩ = i := by
          simp only [e, Subtype.coe_eta, Equiv.apply_symm_apply]
        rwa [this] at h
      · intro h
        refine ⟨(e i).2, (e i).2, ?_⟩
        simp only [e, Subtype.coe_eta, Equiv.apply_symm_apply]; exact h
    rw [← h1, hmem, h2]
  have hcard : Fintype.card (Tst S H) = S.card * (H + 1) := by
    simp [Tst, Fintype.card_prod, Fintype.card_coe]
  calc (fam S γ H y s).card ≤ 𝒜.card := Finset.card_image_le
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card (Tst S H)).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic q, (Fintype.card (Tst S H)).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ (2 * (Fintype.card (Tst S H) + 1)) ^ q := sum_choose_le _ _
    _ = _ := by rw [hcard]

lemma mem_pat {s : ℝ} {c : X} {p : Tst S H} :
    p ∈ pat S γ H s c ↔ dist p.1.1 c ≤ θ γ s p.2.val := by
  classical simp [pat]

lemma Φ_near {y c x : X} {s : ℝ} (hx : x ∈ S) (hγ : 0 ≤ γ) (hnear : dist x y ≤ s / γ)
    (hs : s ≤ dist x c) (hH : dist x c ≤ θ γ s H) :
    dist x c ≤ Φ S γ H y s (pat S γ H s c) x ∧
      Φ S γ H y s (pat S γ H s c) x ≤ (1 + γ) * dist x c := by
  classical
  have hF : ∀ h : Fin (H + 1), ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c ↔
      dist x c ≤ θ γ s h.val := fun h => mem_pat S γ H
  have hne : (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c).Nonempty :=
    ⟨Fin.last H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF _).mpr hH⟩⟩
  have hΦ : Φ S γ H y s (pat S γ H s c) x =
      (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c).inf' hne
        fun h => θ γ s h.val := by
    unfold Φ; rw [dif_pos hx, if_pos hnear, dif_pos hne]
  rw [hΦ]
  constructor
  · refine Finset.le_inf' _ _ fun h hh => ?_
    exact (hF h).mp (Finset.mem_filter.mp hh).2
  · set F := univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c
    have h0 := Finset.min'_mem F hne
    refine (Finset.inf'_le _ h0).trans ?_
    set h₀ := F.min' hne
    have hd0 : 0 ≤ dist x c := dist_nonneg
    rcases Nat.eq_zero_or_eq_succ_pred h₀.val with hz | hk
    · rw [hz]; simp only [θ, pow_zero, mul_one]; nlinarith
    · set k := h₀.val.pred
      have hkH : k < H + 1 := by have := h₀.isLt; omega
      have hnot : (⟨k, hkH⟩ : Fin (H + 1)) ∉ F := by
        intro hm
        have := Finset.min'_le F _ hm
        rw [Fin.le_def] at this
        simp only at this
        omega
      have hlt : θ γ s k < dist x c := by
        by_contra hc; push Not at hc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF _).mpr hc⟩)
      rw [hk]
      simp only [θ, pow_succ] at hlt ⊢
      have : 0 ≤ 1 + γ := by linarith
      nlinarith

lemma Φ_far {y c x : X} {s : ℝ} (hx : x ∈ S) (hfar : ¬ dist x y ≤ s / γ) :
    Φ S γ H y s (pat S γ H s c) x = (1 + 2 * γ) * dist x y := by
  classical
  unfold Φ; rw [dif_pos hx, if_neg hfar]

lemma Φ_nonneg {y : X} {s : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (A : Finset (Tst S H)) (x : X) :
    0 ≤ Φ S γ H y s A x := by
  classical
  have hθ : ∀ h : ℕ, 0 ≤ θ γ s h := fun h => by unfold θ; positivity
  unfold Φ
  split_ifs with h1 h2 h3
  · exact Finset.le_inf' _ _ fun h _ => hθ _
  · exact hθ _
  · have : 0 ≤ dist x y := dist_nonneg; positivity
  · exact le_rfl

end PD83

lemma count_bound_83 (m n q H : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hn : (2 : ℝ) ^ n < 16 / ρ) (hH : (H : ℝ) ≤ 192 / ρ ^ 2 + 1) :
    (2 * m + m * m * ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q) : ℝ) ≤
      (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
  set X0 : ℝ := 2 * (m + 1) / ρ with hX0def
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2ρ : 4 < 2 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
  have hρX : 2 / ρ ≤ X0 := by rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
  have hm1 : (m : ℝ) + 1 ≤ X0 := by
    rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
  have hX0 : 4 ≤ X0 := by linarith
  have hX1 : 1 ≤ X0 := by linarith
  have hsq : 16 ≤ X0 ^ 2 := by nlinarith
  have hcube : 64 ≤ X0 ^ 3 := by nlinarith

  have hnn : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hn' : (2 * n + 1 : ℝ) ≤ X0 ^ 4 := by
    have h16 : 16 / ρ = 8 * (2 / ρ) := by ring
    have : (2 * n + 1 : ℝ) ≤ 3 * 2 ^ n := by linarith
    have : (3 : ℝ) * 2 ^ n ≤ 24 * X0 := by nlinarith
    nlinarith

  have hH2 : (H : ℝ) + 1 ≤ 50 * (2 / ρ) ^ 2 := by
    have e : 50 * (2 / ρ) ^ 2 = 200 / ρ ^ 2 := by ring
    have : 8 ≤ 8 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [e]
    have : 192 / ρ ^ 2 + 8 / ρ ^ 2 = 200 / ρ ^ 2 := by ring
    linarith
  have hT : (2 * (m * (H + 1) + 1) : ℝ) ≤ X0 ^ 7 := by
    have h1 : (m * ((H : ℝ) + 1) + 1) ≤ (m + 1) * ((H : ℝ) + 1) := by nlinarith
    have h2 : (2 : ℝ) * ((m + 1) * ((H : ℝ) + 1)) ≤ X0 * (100 * X0 ^ 2) := by
      have : (H : ℝ) + 1 ≤ 50 * X0 ^ 2 := by
        refine hH2.trans ?_
        gcongr
      have : (0 : ℝ) ≤ H + 1 := by positivity
      nlinarith
    have h3 : (100 : ℝ) ≤ X0 ^ 4 := by nlinarith
    calc (2 * (m * (H + 1) + 1) : ℝ) ≤ X0 * (100 * X0 ^ 2) := by linarith
      _ ≤ X0 * (X0 ^ 4 * X0 ^ 2) := by gcongr
      _ = X0 ^ 7 := by ring
  set Pq : ℝ := (2 * (m * (H + 1) + 1)) ^ q
  have hPq1 : 1 ≤ Pq := one_le_pow₀ (by nlinarith)
  have hPq : Pq ≤ X0 ^ (7 * q) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hT q
  set Pn : ℝ := 2 * n + 1
  have hPn1 : 1 ≤ Pn := by simp only [Pn]; linarith
  have hP1 : 1 ≤ Pn * Pq := by nlinarith
  have step1 : (2 * m + m * m * (Pn * Pq) : ℝ) ≤ 3 * (m + 1) ^ 2 * (Pn * Pq) := by
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 2 * (m + 1) ^ 2)]
  have step2 : 3 * ((m : ℝ) + 1) ^ 2 * (Pn * Pq) ≤ X0 * X0 ^ 2 * (X0 ^ 4 * X0 ^ (7 * q)) := by
    have h3 : (3 : ℝ) ≤ X0 := by linarith
    have hsq' : ((m : ℝ) + 1) ^ 2 ≤ X0 ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
    gcongr
  have step3 : X0 * X0 ^ 2 * (X0 ^ 4 * X0 ^ (7 * q)) = X0 ^ (7 * (q + 1)) := by
    rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
  linarith

set_option maxHeartbeats 1000000 in

theorem lemma_8_3 : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [PseudoMetricSpace X] (q : ℕ),
    HasDistPseudoDim X q → ∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 →
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤ C * (q + 1) * Real.log (2 * (S.card + 1) / ρ) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  refine ⟨7, by norm_num, ?_⟩
  intro X _ q hX S ρ hρ0 hρ
  classical
  have hlogpos : 0 ≤ Real.log (2 * (S.card + 1) / ρ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hρ0]
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨{fun _ => 0}, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    · intro c; exact ⟨_, Finset.mem_singleton_self _, 0, le_rfl, by simp [hS]⟩
  set γ : ℝ := ρ / 8 with hγdef
  have hγ0 : 0 < γ := by positivity

  have hex : ∃ n : ℕ, 8 / ρ ≤ 2 ^ n :=
    (pow_unbounded_of_one_lt (8 / ρ) (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  set n := Nat.find hex with hndef
  have hn : 8 / ρ ≤ 2 ^ n := Nat.find_spec hex
  have hn16 : (2 : ℝ) ^ n < 16 / ρ := by
    have h8 : 1 < 8 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := hn; rw [h0, pow_zero] at this; linarith
    have hlt : ¬ 8 / ρ ≤ 2 ^ n' := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hn', pow_succ]
    have : 16 / ρ = 8 / ρ * 2 := by ring
    rw [this]; linarith
  have hγn : 1 ≤ γ * 2 ^ n := by
    have := mul_le_mul_of_nonneg_left hn hγ0.le
    have e : γ * (8 / ρ) = 1 := by rw [hγdef]; field_simp
    linarith

  set H : ℕ := ⌈192 / ρ ^ 2⌉₊ with hHdef
  have hH : (H : ℝ) ≤ 192 / ρ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hHγ : 3 / γ ≤ H * γ := by
    have h1 : 192 / ρ ^ 2 ≤ H := Nat.le_ceil _
    have e : 3 / γ = 192 / ρ ^ 2 * γ := by rw [hγdef]; field_simp; norm_num
    rw [e]; exact mul_le_mul_of_nonneg_right h1 hγ0.le
  set tL : X × X → ℤ := fun p => Int.log 2 (γ * dist p.1 p.2)
  set B₁ : Finset (X → ℝ) := S.image fun y => fun x => dist x y
  set B₂ : Finset (X → ℝ) := S.image fun y => fun x => (1 + γ) * dist x y
  set B₃ : Finset (X → ℝ) := (S ×ˢ S).biUnion fun p => (Finset.range (2 * n + 1)).biUnion
    fun j => PD83.fam S γ H p.1 ((2 : ℝ) ^ (tL p + j))
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, ?_, ?_⟩
  ·
    intro b hb x
    simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
    rcases hb with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨p, -, j, -, hb⟩
    · exact dist_nonneg
    · have : 0 ≤ dist x y := dist_nonneg; positivity
    · unfold PD83.fam at hb
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hb
      exact PD83.Φ_nonneg S γ H (by positivity) hγ0.le A x
  ·
    set m := S.card
    have c1 : B₁.card ≤ m := Finset.card_image_le
    have c2 : B₂.card ≤ m := Finset.card_image_le
    have c3 : B₃.card ≤ m * m * ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q) := by
      refine (Finset.card_biUnion_le_card_mul _ _ ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q)
        fun p _ => ?_).trans ?_
      · refine (Finset.card_biUnion_le_card_mul _ _ ((2 * (m * (H + 1) + 1)) ^ q)
          fun j _ => ?_).trans ?_
        · exact PD83.card_fam_le S γ H hX _ _
        · rw [Finset.card_range]
      · rw [Finset.card_product]
    have hcard : (B₁ ∪ B₂ ∪ B₃).card ≤
        2 * m + m * m * ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q) := by
      calc (B₁ ∪ B₂ ∪ B₃).card ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ _ := by omega
    have hreal : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
      refine le_trans ?_ (count_bound_83 m n q H hρ0 hρ hn16 hH)
      exact_mod_cast hcard
    rcases Nat.eq_zero_or_pos (B₁ ∪ B₂ ∪ B₃).card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · calc Real.log (B₁ ∪ B₂ ∪ B₃).card ≤ Real.log ((2 * (m + 1) / ρ) ^ (7 * (q + 1))) :=
            Real.log_le_log (by exact_mod_cast h0) hreal
        _ = 7 * (q + 1) * Real.log (2 * (m + 1) / ρ) := by
            rw [Real.log_pow]; push_cast; ring
  ·
    intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => dist c y) hS
    set D := dist c y with hDdef
    have hD0 : 0 ≤ D := dist_nonneg
    have hDx : ∀ x ∈ S, D ≤ dist x c := fun x hx => by rw [dist_comm x]; exact hy x hx
    by_cases hDz : D = 0
    · refine ⟨fun x => dist x y, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hyS)), 0, le_rfl, fun x _ => ?_⟩
      have e : dist x c = dist x y := by
        have h1 := dist_triangle x c y
        have h2 := dist_triangle x y c
        rw [dist_comm y c, ← hDdef, hDz] at h2
        rw [← hDdef, hDz] at h1
        linarith
      rw [max_eq_right dist_nonneg, e]
      constructor
      · exact le_rfl
      · have := (dist_nonneg : 0 ≤ dist x y); nlinarith
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    by_cases hmid : ∃ z ∈ S, γ * dist y z ≤ D ∧ γ * D ≤ dist y z
    · obtain ⟨z, hzS, h1, h2⟩ := hmid
      set L := dist y z
      have hL : 0 < L := by nlinarith
      set τ := Int.log 2 D with hτ
      have hτ1 : (2 : ℝ) ^ τ ≤ D := by
        have := Int.zpow_log_le_self (b := 2) (by norm_num) hDpos; simpa using this
      have hτ2 : D < (2 : ℝ) ^ (τ + 1) := by
        have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) D; simpa using this
      have hLpos : 0 < γ * L := by positivity
      have ht0 : tL (y, z) ≤ τ := Int.log_mono_right hLpos h1
      have htn : τ ≤ tL (y, z) + 2 * n := by
        have hA : γ * L < (2 : ℝ) ^ (tL (y, z) + 1) := by
          have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (γ * L); simpa using this
        have hγ2 : 1 ≤ γ ^ 2 * (2 : ℝ) ^ (2 * n) := by
          have : (1 : ℝ) ≤ (γ * 2 ^ n) ^ 2 := one_le_pow₀ hγn
          calc (1 : ℝ) ≤ (γ * 2 ^ n) ^ 2 := this
            _ = γ ^ 2 * (2 : ℝ) ^ (2 * n) := by rw [mul_pow, ← pow_mul, mul_comm n 2]
        have hB : D ≤ γ * L * (2 : ℝ) ^ (2 * n) := by
          have h3 : γ * (γ * D) ≤ γ * L := mul_le_mul_of_nonneg_left h2 hγ0.le
          have h4 : D ≤ D * (γ ^ 2 * (2 : ℝ) ^ (2 * n)) := by nlinarith
          calc D ≤ D * (γ ^ 2 * (2 : ℝ) ^ (2 * n)) := h4
            _ = γ * (γ * D) * (2 : ℝ) ^ (2 * n) := by ring
            _ ≤ γ * L * (2 : ℝ) ^ (2 * n) := by gcongr
        have hC : (2 : ℝ) ^ τ < (2 : ℝ) ^ (tL (y, z) + 1 + 2 * (n : ℤ)) := by
          rw [zpow_add₀ (by norm_num), show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
          calc (2 : ℝ) ^ τ ≤ D := hτ1
            _ ≤ γ * L * (2 : ℝ) ^ (2 * n) := hB
            _ < (2 : ℝ) ^ (tL (y, z) + 1) * (2 : ℝ) ^ (2 * n) := by gcongr
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hC
        omega
      set j : ℕ := (τ - tL (y, z)).toNat
      have hj : tL (y, z) + (j : ℤ) = τ := by
        simp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hjr : j < 2 * n + 1 := by simp only [j]; omega
      set s : ℝ := (2 : ℝ) ^ τ with hs
      have hs0 : 0 < s := by positivity
      have h2s : D < 2 * s := by
        have : (2 : ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by rw [zpow_add_one₀ (by norm_num)]; ring
        linarith
      refine ⟨PD83.Φ S γ H y s (PD83.pat S γ H s c), ?_, 0, le_rfl, fun x hx => ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(y, z),
          Finset.mem_product.mpr ⟨hyS, hzS⟩, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjr,
            ?_⟩⟩)
        simp only [hj]
        exact PD83.Φ_mem_fam S γ H y s c
      · rw [max_eq_right (PD83.Φ_nonneg S γ H hs0.le hγ0.le _ x)]
        have hsx : s ≤ dist x c := hτ1.trans (hDx x hx)
        have t1 : dist x c ≤ dist x y + D := by
          have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
        have t2 : dist x y ≤ dist x c + D := dist_triangle x c y
        by_cases hnear : dist x y ≤ s / γ
        · have hγx : γ * dist x y ≤ s := by rwa [le_div_iff₀ hγ0, mul_comm] at hnear
          have hθ : dist x c ≤ PD83.θ γ s H := by
            have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ γ) H
            unfold PD83.θ
            have h3 : 3 * s ≤ s * (H * γ) * γ := by
              have := mul_le_mul_of_nonneg_left hHγ hs0.le
              rw [mul_div_assoc', div_le_iff₀ hγ0] at this
              linarith
            have : γ * dist x c ≤ 3 * s := by nlinarith
            have : s * (1 + H * γ) ≤ s * (1 + γ) ^ H := mul_le_mul_of_nonneg_left hb hs0.le
            nlinarith
          obtain ⟨b1, b2⟩ := PD83.Φ_near S γ H hx hγ0.le hnear hsx hθ
          refine ⟨b1, b2.trans ?_⟩
          have := (dist_nonneg : 0 ≤ dist x c)
          nlinarith
        · rw [PD83.Φ_far S γ H hx hnear]
          push Not at hnear
          have hγx : s < γ * dist x y := by rwa [div_lt_iff₀ hγ0, mul_comm] at hnear
          have hLx0 : 0 ≤ dist x y := dist_nonneg
          constructor
          · nlinarith
          · nlinarith [mul_nonneg hρ0.le hLx0, mul_nonneg (mul_nonneg hρ0.le hρ0.le) hLx0]
    · push Not at hmid
      refine ⟨fun x => (1 + γ) * dist x y, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyS)), (1 + γ) * D,
        by positivity, fun x hx => ?_⟩
      have hxc := hDx x hx
      set Lx := dist x y with hLx
      have hLx0 : 0 ≤ Lx := dist_nonneg
      have t1 : dist x c ≤ Lx + D := by
        have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
      have t2 : Lx ≤ dist x c + D := dist_triangle x c y
      have hγρ : γ ≤ ρ := by rw [hγdef]; linarith
      have hγ1 : γ ≤ 1 := by linarith
      have hdc0 : 0 ≤ dist x c := dist_nonneg
      have hu : (1 + γ) * D ≤ (1 + ρ) * dist x c := by
        have a1 : γ * D ≤ γ * dist x c := mul_le_mul_of_nonneg_left hxc hγ0.le
        have a2 : γ * dist x c ≤ ρ * dist x c := mul_le_mul_of_nonneg_right hγρ hdc0
        linarith
      by_cases hnear : γ * dist y x ≤ D
      · have hfar := hmid x hx hnear
        rw [dist_comm y x, ← hLx] at hfar
        have hγD : γ * D ≤ D := by
          have := mul_le_mul_of_nonneg_right hγ1 hD0; linarith
        have hbu : (1 + γ) * Lx ≤ (1 + γ) * D :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [max_eq_left hbu]
        exact ⟨by linarith, hu⟩
      · push Not at hnear
        rw [dist_comm y x, ← hLx] at hnear
        constructor
        · refine le_trans ?_ (le_max_right _ _); linarith
        · refine max_le hu ?_
          have a1 : (1 + ρ) * (Lx - D) ≤ (1 + ρ) * dist x c :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have a2 : (1 + ρ) * (Lx - γ * Lx) ≤ (1 + ρ) * (Lx - D) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have a3 : 0 ≤ Lx * ρ * (3 / 4 - ρ / 8) :=
            mul_nonneg (mul_nonneg hLx0 hρ0.le) (by linarith)
          have e : (1 + ρ) * (Lx - γ * Lx) - (1 + γ) * Lx = Lx * ρ * (3 / 4 - ρ / 8) := by
            rw [hγdef]; ring
          linarith only [a1, a2, a3, e]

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

section
namespace CapCoreset
open Finset

namespace T55

end T55

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k 1 P αref)

end RefClustering

namespace T55

lemma log3_gt : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

lemma plog_ge_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ plog T := by
  have : Real.log 3 ≤ plog T := Real.log_le_log (by norm_num) (by linarith)
  linarith [log3_gt]

end T55

namespace T55

end T55

end CapCoreset
end

section
namespace CapCoreset

open Finset

section reduction

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

end reduction

namespace RefC

variable {X : Type*} [MetricSpace X]

end RefC

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace Hd

end Hd

namespace Hd

lemma plog_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ plog u :=
  Real.log_nonneg (by linarith)

end Hd

section Embed

variable {Y : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

end Embed

namespace Hd

lemma plog_pow_y {c x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hx : x ≤ y ^ n) (hy : 2 ≤ y) : plog (c * x) ≤ (Real.log (c + 1) + n) * plog y := by
  have hpl := T55.plog_ge_one (by linarith : (1:ℝ) ≤ y)
  have h0 : c * x ≤ c * (2 + y) ^ n :=
    mul_le_mul_of_nonneg_left (hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)) hc
  have h2 : (2 + y) ≤ (2 + y) ^ n := by
    calc (2 + y) = (2 + y) ^ 1 := (pow_one _).symm
      _ ≤ (2 + y) ^ n := pow_le_pow_right₀ (by linarith) hn
  have h1 : 2 + c * x ≤ (c + 1) * (2 + y) ^ n := by nlinarith only [h0, h2, hy]
  have hlc : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  calc plog (c * x) = Real.log (2 + c * x) := rfl
    _ ≤ Real.log ((c + 1) * (2 + y) ^ n) := Real.log_le_log (by positivity) h1
    _ = Real.log (c + 1) + n * plog y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; rfl
    _ ≤ _ := by nlinarith only [hpl, hlc]

end Hd

end CapCoreset
end

section
namespace CapCoreset

open Finset

lemma clipI_between {A w t : ℝ} (hw : 0 ≤ w) :
    min t A ≤ clipI (A - w) (A + w) t ∧ clipI (A - w) (A + w) t ≤ max t A ∧
      |clipI (A - w) (A + w) t - A| ≤ w := by
  unfold clipI
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total t A with h | h
    · rw [min_eq_left h]
      exact le_max_of_le_right (le_of_eq (min_eq_left (by linarith)).symm)
    · rw [min_eq_right h]
      exact le_max_of_le_right (le_min h (by linarith))
  · refine max_le (le_trans (by linarith : A - w ≤ A) (le_max_right _ _)) ?_
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  · rw [abs_le]; constructor
    · have := le_max_left (A - w) (min t (A + w)); linarith
    · have := max_le (by linarith : A - w ≤ A + w) (min_le_right t (A + w)); linarith

section clipcost

variable {X : Type*} [PseudoMetricSpace X] {z : ℕ} {η : ℝ}

lemma clipCost_between (hη0 : 0 < η) (x a c : X) :
    min (dist x c ^ z) (dist a c ^ z) ≤ clipCost η z x a c ∧
      clipCost η z x a c ≤ max (dist x c ^ z) (dist a c ^ z) ∧
      |clipCost η z x a c - dist a c ^ z| ≤ dist x a ^ z / η ^ (z - 1) :=
  clipI_between (by positivity)

lemma clipCost_nonneg (hη0 : 0 < η) (x a c : X) : 0 ≤ clipCost η z x a c :=
  le_trans (le_min (by positivity) (by positivity)) (clipCost_between hη0 x a c).1

theorem clipCost_rel (hz : 2 ≤ z) (hη0 : 0 < η) (hη : z * η ≤ 1 / 4) (x a c : X) :
    |clipCost η z x a c - dist x c ^ z| ≤ (z : ℝ) ^ 2 * 2 ^ z * η * dist x c ^ z := by
  set r := dist x a with hr
  set d := dist x c with hd
  set D := dist a c with hD
  have hr0 : 0 ≤ r := dist_nonneg
  have hd0 : 0 ≤ d := dist_nonneg
  have hD0 : 0 ≤ D := dist_nonneg
  have hdD : |d - D| ≤ r := by
    rw [abs_le]; constructor
    · have := dist_triangle a x c; rw [dist_comm a x] at this; linarith
    · have := dist_triangle x a c; linarith
  have hz0 : z ≠ 0 := by omega
  have hz1 : z - 1 ≠ 0 := by omega
  have hzr : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hηz : 0 < η ^ (z - 1) := by positivity
  set w : ℝ := r ^ z / η ^ (z - 1) with hw
  have hw0 : 0 ≤ w := by positivity
  have hRHS : 0 ≤ (z : ℝ) ^ 2 * 2 ^ z * η * d ^ z := by positivity
  unfold clipCost clipI
  rw [← hr, ← hd, ← hD, ← hw]
  by_cases hin : D ^ z - w ≤ d ^ z ∧ d ^ z ≤ D ^ z + w
  · rw [min_eq_left hin.2, max_eq_right hin.1, sub_self, abs_zero]; exact hRHS

  have hcl : |max (D ^ z - w) (min (d ^ z) (D ^ z + w)) - d ^ z| ≤ |d ^ z - D ^ z| ∧
      w < |d ^ z - D ^ z| := by
    rcases not_and_or.mp hin with h | h
    · push Not at h
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · push Not at h
      rw [min_eq_right h.le, max_eq_right (by linarith)]
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      constructor <;> linarith
  obtain ⟨hcl1, hcl2⟩ := hcl
  have key := abs_pow_sub_pow_le d D z
  rw [abs_of_nonneg hd0, abs_of_nonneg hD0] at key
  set M := max d D with hM
  have hM0 : 0 ≤ M := le_max_of_le_left hd0
  have hMr : M ≤ d + r := max_le (by linarith) (by have := (abs_le.mp hdD).1; linarith)
  have hbig : |d ^ z - D ^ z| ≤ r * z * M ^ (z - 1) := by
    refine key.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdD (by positivity))
      (by positivity)

  have hrpos : 0 < r := by
    by_contra h0
    have hr' : r = 0 := le_antisymm (not_lt.1 h0) hr0
    have hw' : w = 0 := by rw [hw, hr', zero_pow hz0, zero_div]
    have h5 : |d ^ z - D ^ z| ≤ 0 := by
      have := hbig; rw [hr', zero_mul, zero_mul] at this; exact this
    linarith
  have h1 : r ^ (z - 1) < (z * η * M) ^ (z - 1) := by
    have e : r ^ z = r * r ^ (z - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2 : r ^ z < η ^ (z - 1) * (r * z * M ^ (z - 1)) := by
      have := hcl2.trans_le hbig
      rw [hw, div_lt_iff₀ hηz] at this; linarith
    have h3 : r ^ (z - 1) < z * (η * M) ^ (z - 1) := by
      rw [e] at h2
      have : r * r ^ (z - 1) < r * (z * (η * M) ^ (z - 1)) := by
        calc r * r ^ (z - 1) < η ^ (z - 1) * (r * z * M ^ (z - 1)) := h2
          _ = r * (z * (η * M) ^ (z - 1)) := by rw [mul_pow]; ring
      exact lt_of_mul_lt_mul_left this hr0
    have h4 : (z : ℝ) ≤ (z : ℝ) ^ (z - 1) := by
      calc (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (z : ℝ) ^ (z - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc r ^ (z - 1) < z * (η * M) ^ (z - 1) := h3
      _ ≤ (z : ℝ) ^ (z - 1) * (η * M) ^ (z - 1) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (z * η * M) ^ (z - 1) := by rw [← mul_pow]; ring
  have hrM : r < z * η * M := (pow_lt_pow_iff_left₀ hr0 (by positivity) hz1).mp h1
  have hr43 : r ≤ 4 / 3 * (z * η) * d := by
    have : r < z * η * (d + r) := lt_of_lt_of_le hrM
      (mul_le_mul_of_nonneg_left hMr (by positivity))
    nlinarith only [this, hη, hd0, hr0]
  have hM2 : M ≤ 2 * d := by nlinarith only [hMr, hr43, hη, hd0]
  have hMp : M ^ (z - 1) ≤ (2 * d) ^ (z - 1) := pow_le_pow_left₀ hM0 hM2 _
  calc |max (D ^ z - w) (min (d ^ z) (D ^ z + w)) - d ^ z|
      ≤ r * z * M ^ (z - 1) := hcl1.trans hbig
    _ ≤ (4 / 3 * (z * η) * d) * z * (2 * d) ^ (z - 1) := by gcongr
    _ = 4 / 3 * (z : ℝ) ^ 2 * η * 2 ^ (z - 1) * (d * d ^ (z - 1)) := by rw [mul_pow]; ring
    _ = 4 / 3 * (z : ℝ) ^ 2 * η * 2 ^ (z - 1) * d ^ z := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ (z : ℝ) ^ 2 * 2 ^ z * η * d ^ z := by
        have e : (2:ℝ) ^ z = 2 * 2 ^ (z - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [e]
        have : 0 ≤ (z : ℝ) ^ 2 * η * 2 ^ (z - 1) * d ^ z := by positivity
        nlinarith only [this]

end clipcost

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

theorem lemma_9_3_clip (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T), 1 ≤ T → 0 < η →
      η < 1 / 2 → ∀ v ∈ A.gVecs T η (A.clipMat η) ω ω', ∑ s, v s ^ 2 ≤ Cz := by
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
  set L := A.clipMat η C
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
  have hLnn : ∀ x i, 0 ≤ L x i := fun x i => clipCost_nonneg hη0 _ _ _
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
        have e : L x i = clipCost η z x (A.center s.1) (C i) := by
          simp only [L, RefClustering.clipMat, hr]
        rw [e]
        obtain ⟨b1, b2, b3⟩ := clipCost_between (z := z) hη0 x (A.center s.1) (C i)
        refine ⟨b1, b2, b3.trans ?_⟩
        rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hηp]
        have : dist x (A.center s.1) ^ z / η ^ (z - 1) * η ^ (z - 1) = dist x (A.center s.1) ^ z :=
          by field_simp
        nlinarith [pow_nonneg (dist_nonneg (x := x) (y := A.center s.1)) z])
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

namespace C95

variable {k : ℕ} {ιM : Type*}

abbrev Par (k : ℕ) := Fin k ⊕ Fin k

noncomputable def prj (p : Par k) : (Par k → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Par k => ℝ) p).toAffineMap

end C95

end CapCoreset
end

section
namespace CapCoreset

open Finset

namespace Pw

end Pw

theorem powers_clip (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ) [NeZero k] (P : WSet X),
      IsNonneg P → ∀ Qd : ℝ, 1 ≤ Qd →
      (∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → ∃ 𝓑 : Finset (X → ℝ),
        (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧ Real.log 𝓑.card ≤ Qd * Real.log (2 * (S.card + 1) / ρ) ∧
        ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
          dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ K * (Qd * k * ε⁻¹ ^ z) * plog (Qd * k / ε) ^ (3 : ℝ) := by
  obtain ⟨C93, hC93, h93⟩ := lemma_9_3_clip z hz
  obtain ⟨Cc, hCc, hcov⟩ := clip_cover z hz
  have hzr : (2:ℝ) ≤ z := by exact_mod_cast hz
  have h2z : (1:ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
  set Mz : ℝ := 10 * (z:ℝ) ^ 2 * 2 ^ z with hMz
  have hMz1 : 1 ≤ Mz := by
    have : (4:ℝ) ≤ (z:ℝ) ^ 2 := by nlinarith only [hzr]
    rw [hMz]; nlinarith only [this, h2z]
  set Rz : ℝ := Real.sqrt C93 + 1 with hRz
  have hRz1 : 1 ≤ Rz := by rw [hRz]; linarith [Real.sqrt_nonneg C93]
  have hRz2 : C93 ≤ Rz ^ 2 := by
    rw [hRz, add_sq, Real.sq_sqrt hC93.le]; have := Real.sqrt_nonneg C93; nlinarith only [this]
  obtain ⟨Kf, hKf, hPF⟩ := powers_of_family hDudley z hz 1 Rz Mz zero_le_one hRz1 hMz1
  set c3 : ℝ := Real.log (Cc + 1 + 1) + ((1:ℕ):ℝ) with hc3
  have hc31 : 1 ≤ c3 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ Cc + 1 + 1 by linarith); rw [hc3]; push_cast; linarith
  refine ⟨Kf * (Cc + 1) * c3 ^ (3:ℝ), by positivity, ?_⟩
  intro X _ k _ P hP Qd hQd hprov ε hε hε2
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  set η : ℝ := ε / Mz with hη
  have hη0 : 0 < η := by positivity
  have hηε : η ≤ ε := div_le_self hε.le hMz1
  have hη2 : η < 1 / 2 := by linarith
  have hzη : (z:ℝ) * η ≤ 1 / 4 := by
    rw [hη, hMz, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (z:ℝ) * 1 ≤ (z:ℝ) ^ 2 := by nlinarith only [hzr]
    nlinarith only [this, hε2, h2z, hε, hzr]
  have hδ : (z:ℝ) ^ 2 * 2 ^ z * η = ε / 10 := by rw [hη, hMz]; field_simp
  set B : ℝ := (Cc + 1) * Qd * k with hB
  have hkB : (k:ℝ) ≤ B := by
    rw [hB]
    have : 1 ≤ (Cc + 1) * Qd := one_le_mul_of_one_le_of_one_le (by linarith) hQd
    nlinarith only [this, hk1]
  obtain ⟨Q, hQ, hQs, hQz⟩ := hPF X k P hP B ε hkB hε hε2
    (fun A C => A.clipMat η C) (fun A C x i => clipCost_nonneg hη0 _ _ _)
    (by
      intro A C x i
      have h := clipCost_rel hz hη0 hzη x (A.refc x) (C i)
      rw [hδ, abs_le] at h
      simp only [RefClustering.clipMat, powCost]
      constructor <;> nlinarith only [h])
    (by
      intro A T ω ω' C β hT
      exact (h93 X k P (2 ^ z) A T η ω ω' hT hη0 hη2 _ ⟨C, β, rfl⟩).trans hRz2)
    (by
      intro A T ω ω' α hT hα0 hα1
      obtain ⟨N, hN, hNc⟩ := hcov X k P (2 ^ z) A Qd hQd hprov T η ω ω' α hT hα0 hα1 hη0 hη2
      refine ⟨N, hN, hNc.trans ?_⟩
      rw [Real.rpow_one]
      have hu : 1 ≤ α⁻¹ ^ 2 :=
        one_le_pow₀ (by rw [le_inv_comm₀ (by norm_num) hα0]; simpa using hα1)
      set p := plog ((T + ↑k) * ↑k / (α * η))
      have hp : 0 ≤ p := Hd.plog_nonneg (by positivity)
      rw [show B * p / α ^ 2 = (Cc + 1) * Qd * k * p * α⁻¹ ^ 2 by
        rw [hB, inv_pow, div_eq_mul_inv]]
      have h0 : 0 ≤ Qd * k * p := by positivity
      have h1 : Cc * Qd * k * p ≤ (Cc + 1) * Qd * k * p := by nlinarith only [h0]
      have h2 : (Cc + 1) * Qd * k * p ≤ (Cc + 1) * Qd * k * p * α⁻¹ ^ 2 :=
        le_mul_of_one_le_right (by positivity) hu
      linarith)
  refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
  have hy2 : 2 ≤ Qd * k / ε := by
    rw [div_eq_mul_inv]
    have : 1 ≤ Qd * k := one_le_mul_of_one_le_of_one_le hQd hk1
    nlinarith only [this, hei]
  have hpl := Hd.plog_pow_y (c := Cc + 1) (x := Qd * k / ε) (y := Qd * k / ε) (n := 1) le_rfl
    (by linarith) (by positivity) (by rw [pow_one]) hy2
  rw [← hc3] at hpl
  have e : B / ε = (Cc + 1) * (Qd * k / ε) := by rw [hB]; ring
  rw [e, show (1:ℝ) + 2 = 3 by norm_num]
  have h1 : plog ((Cc + 1) * (Qd * k / ε)) ^ (3:ℝ) ≤ (c3 * plog (Qd * k / ε)) ^ (3:ℝ) :=
    Real.rpow_le_rpow (Hd.plog_nonneg (by positivity)) hpl (by norm_num)
  rw [Real.mul_rpow (by linarith) (Hd.plog_nonneg (by linarith))] at h1
  have h0 : 0 ≤ Kf * (B * ε⁻¹ ^ z) := by positivity
  calc Kf * (B * ε⁻¹ ^ z) * plog ((Cc + 1) * (Qd * k / ε)) ^ (3:ℝ)
      ≤ Kf * (B * ε⁻¹ ^ z) * (c3 ^ (3:ℝ) * plog (Qd * k / ε) ^ (3:ℝ)) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by rw [hB]; ring

lemma final_pow_bound {K Cm Bk ε : ℝ} (z : ℕ) (hK : 0 < K) (hCm : 1 ≤ Cm) (hBk : 1 ≤ Bk)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    K * (Cm * Bk * ε⁻¹ ^ z) * plog (Cm * Bk / ε) ^ (3:ℝ) ≤
      (K * Cm * (Real.log (Cm + 1) + 1) ^ (3:ℝ) + 3) * (Bk * ε⁻¹ ^ z) *
        plog (Bk / ε) ^ (K * Cm * (Real.log (Cm + 1) + 1) ^ (3:ℝ) + 3) := by
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  have hy2 : 2 ≤ Bk / ε := by rw [div_eq_mul_inv]; nlinarith only [hBk, hei]
  set c := Real.log (Cm + 1) + 1 with hc
  have hc1 : 1 ≤ c := by have := Real.log_nonneg (show (1:ℝ) ≤ Cm + 1 by linarith); linarith
  have hpl := Hd.plog_pow_y (c := Cm) (x := Bk / ε) (y := Bk / ε) (n := 1) le_rfl (by linarith)
    (by positivity) (by rw [pow_one]) hy2
  push_cast at hpl
  rw [← hc, mul_div_assoc'] at hpl
  have hpy := T55.plog_ge_one (by linarith : (1:ℝ) ≤ Bk / ε)
  have h1 : plog (Cm * Bk / ε) ^ (3:ℝ) ≤ c ^ (3:ℝ) * plog (Bk / ε) ^ (3:ℝ) := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (Hd.plog_nonneg (by positivity)) hpl (by norm_num)
  have hc3 : 0 ≤ K * Cm * c ^ (3:ℝ) := by positivity
  have h2 : plog (Bk / ε) ^ (3:ℝ) ≤ plog (Bk / ε) ^ (K * Cm * c ^ (3:ℝ) + 3) :=
    Real.rpow_le_rpow_of_exponent_le hpy (by linarith)
  have h0 : 0 ≤ Bk * ε⁻¹ ^ z := by positivity
  have hp3 : 0 ≤ plog (Bk / ε) ^ (3:ℝ) := Real.rpow_nonneg (by linarith) _
  calc K * (Cm * Bk * ε⁻¹ ^ z) * plog (Cm * Bk / ε) ^ (3:ℝ)
      ≤ K * (Cm * Bk * ε⁻¹ ^ z) * (c ^ (3:ℝ) * plog (Bk / ε) ^ (3:ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (K * Cm * c ^ (3:ℝ)) * (Bk * ε⁻¹ ^ z) * plog (Bk / ε) ^ (3:ℝ) := by ring
    _ ≤ (K * Cm * c ^ (3:ℝ) + 3) * (Bk * ε⁻¹ ^ z) * plog (Bk / ε) ^ (3:ℝ) := by
        have := mul_nonneg h0 hp3; nlinarith only [this]
    _ ≤ (K * Cm * c ^ (3:ℝ) + 3) * (Bk * ε⁻¹ ^ z) *
          plog (Bk / ε) ^ (K * Cm * c ^ (3:ℝ) + 3) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

theorem corollary_9_8 (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      (HasDoublingDim X q ∨ HasDistPseudoDim X q) → ∀ P : WSet X, IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ z) * plog (k * (q + 1) / ε) ^ C := by
  obtain ⟨K, hK, h⟩ := powers_clip hDudley z hz
  obtain ⟨C1, hC1, h73⟩ := lemma_7_3
  obtain ⟨C2, hC2, h83⟩ := lemma_8_3
  set Cm : ℝ := max C1 C2 + 1 with hCm
  have hCm1 : 1 ≤ Cm := by rw [hCm]; have := le_max_left C1 C2; linarith
  have hl0 : 0 ≤ (Real.log (Cm + 1) + 1) ^ (3:ℝ) := Real.rpow_nonneg (by
    have := Real.log_nonneg (show (1:ℝ) ≤ Cm + 1 by linarith); linarith) _
  refine ⟨K * Cm * (Real.log (Cm + 1) + 1) ^ (3:ℝ) + 3, by
    have := mul_nonneg (mul_nonneg hK.le (by linarith : (0:ℝ) ≤ Cm)) hl0; linarith, ?_⟩
  intro X _ q k hk hdim P hP ε hε hε2
  haveI : NeZero k := ⟨by omega⟩
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  set Qd : ℝ := Cm * (q + 1) with hQd
  have hQd1 : 1 ≤ Qd := one_le_mul_of_one_le_of_one_le hCm1 (by linarith)
  obtain ⟨Q, hQ, hQs, hQz⟩ := h X k P hP Qd hQd1 (fun S ρ hρ0 hρ => by
    have hlog : 0 ≤ Real.log (2 * (S.card + 1) / ρ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hρ0]
      have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith
    rcases hdim with hd | hd
    · obtain ⟨𝓑, h1, h2, h3⟩ := h73 X q hd S ρ hρ0 hρ
      refine ⟨𝓑, h1, h2.trans ?_, h3⟩
      have : C1 * (q + 1) ≤ Qd := by
        rw [hQd, hCm]; have := le_max_left C1 C2
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right this hlog
    · obtain ⟨𝓑, h1, h2, h3⟩ := h83 X q hd S ρ hρ0 hρ
      refine ⟨𝓑, h1, h2.trans ?_, h3⟩
      have : C2 * (q + 1) ≤ Qd := by
        rw [hQd, hCm]; have := le_max_right C1 C2
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right this hlog) ε hε hε2
  refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
  have hBk : (1:ℝ) ≤ k * (q + 1) := one_le_mul_of_one_le_of_one_le hk1 (by linarith)
  have := final_pow_bound (Cm := Cm) (Bk := k * (q + 1)) z hK hCm1 hBk hε hε2
  have e : Qd * k = Cm * (k * (q + 1)) := by rw [hQd]; ring
  rw [e]
  exact this

end CapCoreset
end

open CapCoreset
theorem solution (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      (HasDoublingDim X q ∨ HasDistPseudoDim X q) → ∀ P : WSet X, IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ z) * plog (k * (q + 1) / ε) ^ C := by
  exact CapCoreset.corollary_9_8 hDudley z hz
