-- Prove2me | solution 1 for SumsDifferences.entropy_add_pushEntropy_mid_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:09.343566+00:00
-- url     : https://prove2.me/submissions/66480c9e-743d-425b-80a6-cb946a0d7b62

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_14.hex_3b.Thm_SumsDifferences_sum_negMulLog_pushWeight
public import Theorems.hex_92.hex_b2.Thm_SumsDifferences_entropy_le_of_gibbs
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {K : Finset (α × β × γ)} {P : α × β × γ → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) (hsum : ∑ z ∈ K, P z = 1) :
    entropy K P + pushEntropy K P (fun z => z.2.1)
      ≤ pushEntropy K P (fun z => (z.1, z.2.1)) + pushEntropy K P (fun z => (z.2.1, z.2.2)) := by
  classical
  set p12 := pushWeight K P (fun z : α × β × γ => (z.1, z.2.1)) with hp12
  set p23 := pushWeight K P (fun z : α × β × γ => (z.2.1, z.2.2)) with hp23
  set p2 := pushWeight K P (fun z : α × β × γ => z.2.1) with hp2
  have hp12n : ∀ a, 0 ≤ p12 a := fun a => pushWeight_nonneg hP a
  have hp23n : ∀ a, 0 ≤ p23 a := fun a => pushWeight_nonneg hP a
  have hp2n : ∀ a, 0 ≤ p2 a := fun a => pushWeight_nonneg hP a
  have hdom12 : ∀ z ∈ K, P z ≤ p12 (z.1, z.2.1) := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hdom23 : ∀ z ∈ K, P z ≤ p23 (z.2.1, z.2.2) := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hdom2 : ∀ z ∈ K, P z ≤ p2 z.2.1 := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  set q : α × β × γ → ℝ := fun z => p12 (z.1, z.2.1) * p23 (z.2.1, z.2.2) / p2 z.2.1 with hq
  have hqn : ∀ z, 0 ≤ q z := by
    intro z; rw [hq]
    exact div_nonneg (mul_nonneg (hp12n _) (hp23n _)) (hp2n _)
  -- the total mass of `q` is at most `1`
  have hqsum : ∑ z ∈ K, q z ≤ ∑ z ∈ K, P z := by
    rw [hsum]
    have hfib : ∑ z ∈ K, q z
        = ∑ y ∈ K.image (fun z : α × β × γ => z.2.1),
            ∑ z ∈ K.filter (fun z : α × β × γ => z.2.1 = y), q z :=
      (Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) q).symm
    have hinner : ∀ y ∈ K.image (fun z : α × β × γ => z.2.1),
        ∑ z ∈ K.filter (fun z : α × β × γ => z.2.1 = y), q z ≤ p2 y := by
      intro y _
      set Ky := K.filter (fun z : α × β × γ => z.2.1 = y) with hKy
      have hp2y : p2 y = ∑ z ∈ Ky, P z := rfl
      rcases eq_or_lt_of_le (hp2n y) with h0 | hpos
      · -- `p2 y = 0`: every term of `q` on the fibre has denominator `0`, hence vanishes
        have : ∀ z ∈ Ky, q z = 0 := by
          intro z hz
          have hz2 : z.2.1 = y := (Finset.mem_filter.mp hz).2
          rw [hq]
          simp only [hz2, ← h0, div_zero]
        rw [Finset.sum_congr rfl this]
        simp [← h0]
      · set X := Ky.image (fun z : α × β × γ => z.1) with hX
        set W := Ky.image (fun z : α × β × γ => z.2.2) with hW
        have hXsum : ∑ x ∈ X, p12 (x, y) = p2 y := by
          have : ∀ x ∈ X, p12 (x, y) = ∑ z ∈ Ky.filter (fun z : α × β × γ => z.1 = x), P z := by
            intro x _
            rw [hp12, pushWeight]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext z
            simp only [hKy, Finset.mem_filter, Prod.mk.injEq]
            tauto
          rw [Finset.sum_congr rfl this, hp2y]
          exact Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) P
        have hWsum : ∑ w ∈ W, p23 (y, w) = p2 y := by
          have : ∀ w ∈ W, p23 (y, w) = ∑ z ∈ Ky.filter (fun z : α × β × γ => z.2.2 = w), P z := by
            intro w _
            rw [hp23, pushWeight]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext z
            simp only [hKy, Finset.mem_filter, Prod.mk.injEq]
            tauto
          rw [Finset.sum_congr rfl this, hp2y]
          exact Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) P
        have hstep : ∑ z ∈ Ky, q z
            = ∑ z ∈ Ky, p12 (z.1, y) * p23 (y, z.2.2) / p2 y := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hz2 : z.2.1 = y := (Finset.mem_filter.mp hz).2
          rw [hq]; simp only [hz2]
        have hinj : ∀ z ∈ Ky, ∀ z' ∈ Ky,
            (z.1, z.2.2) = ((z'.1, z'.2.2) : α × γ) → z = z' := by
          rintro ⟨a, b, c⟩ hz ⟨a', b', c'⟩ hz' heq
          have hb : b = y := (Finset.mem_filter.mp hz).2
          have hb' : b' = y := (Finset.mem_filter.mp hz').2
          simp only [Prod.mk.injEq] at heq ⊢
          exact ⟨heq.1, hb.trans hb'.symm, heq.2⟩
        have himg : ∑ u ∈ Ky.image (fun z : α × β × γ => (z.1, z.2.2)),
              p12 (u.1, y) * p23 (y, u.2) / p2 y
            = ∑ z ∈ Ky, p12 (z.1, y) * p23 (y, z.2.2) / p2 y :=
          Finset.sum_image hinj
        have hsub : Ky.image (fun z : α × β × γ => (z.1, z.2.2)) ⊆ X ×ˢ W := by
          intro u hu
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
        calc ∑ z ∈ Ky, q z
            = ∑ u ∈ Ky.image (fun z : α × β × γ => (z.1, z.2.2)),
                p12 (u.1, y) * p23 (y, u.2) / p2 y := by rw [himg, hstep]
          _ ≤ ∑ u ∈ X ×ˢ W, p12 (u.1, y) * p23 (y, u.2) / p2 y :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun u _ _ => div_nonneg (mul_nonneg (hp12n _) (hp23n _)) (hp2n _))
          _ = (∑ x ∈ X, p12 (x, y)) * (∑ w ∈ W, p23 (y, w)) / p2 y := by
              rw [Finset.sum_mul_sum, Finset.sum_div, Finset.sum_product]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_div]
          _ = p2 y := by rw [hXsum, hWsum]; field_simp
    calc ∑ z ∈ K, q z
        = ∑ y ∈ K.image (fun z : α × β × γ => z.2.1),
            ∑ z ∈ K.filter (fun z : α × β × γ => z.2.1 = y), q z := hfib
      _ ≤ ∑ y ∈ K.image (fun z : α × β × γ => z.2.1), p2 y := Finset.sum_le_sum hinner
      _ = ∑ z ∈ K, P z := by rw [hp2, sum_pushWeight]
      _ = 1 := hsum
  -- Gibbs' inequality against `q`
  have hgibbs := entropy_le_of_gibbs (s := K) (p := P) (q := q) hP (fun z _ => hqn z)
    (fun z hz hpos => by
      rw [hq]
      have h1 : 0 < p12 (z.1, z.2.1) := lt_of_lt_of_le hpos (hdom12 z hz)
      have h2 : 0 < p23 (z.2.1, z.2.2) := lt_of_lt_of_le hpos (hdom23 z hz)
      have h3 : 0 < p2 z.2.1 := lt_of_lt_of_le hpos (hdom2 z hz)
      positivity) hqsum
  -- split the cross entropy
  have hsplit : ∀ z ∈ K, -(P z * Real.log (q z))
      = -(P z * Real.log (p12 (z.1, z.2.1))) + -(P z * Real.log (p23 (z.2.1, z.2.2)))
        + P z * Real.log (p2 z.2.1) := by
    intro z hz
    rcases eq_or_lt_of_le (hP z hz) with h | h
    · simp [← h]
    · have h1 : 0 < p12 (z.1, z.2.1) := lt_of_lt_of_le h (hdom12 z hz)
      have h2 : 0 < p23 (z.2.1, z.2.2) := lt_of_lt_of_le h (hdom23 z hz)
      have h3 : 0 < p2 z.2.1 := lt_of_lt_of_le h (hdom2 z hz)
      rw [hq, Real.log_div (by positivity) (ne_of_gt h3), Real.log_mul (ne_of_gt h1)
        (ne_of_gt h2)]
      ring
  have e1 : ∑ z ∈ K, -(P z * Real.log (p12 (z.1, z.2.1)))
      = pushEntropy K P (fun z : α × β × γ => (z.1, z.2.1)) :=
    sum_negMulLog_pushWeight K P _
  have e2 : ∑ z ∈ K, -(P z * Real.log (p23 (z.2.1, z.2.2)))
      = pushEntropy K P (fun z : α × β × γ => (z.2.1, z.2.2)) :=
    sum_negMulLog_pushWeight K P _
  have e3 : ∑ z ∈ K, P z * Real.log (p2 z.2.1)
      = -pushEntropy K P (fun z : α × β × γ => z.2.1) := by
    have := sum_negMulLog_pushWeight K P (fun z : α × β × γ => z.2.1)
    rw [← this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [Finset.sum_congr rfl hsplit] at hgibbs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3] at hgibbs
  linarith
end SumsDifferences
