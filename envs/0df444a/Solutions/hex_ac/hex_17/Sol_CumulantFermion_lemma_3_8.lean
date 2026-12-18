-- Prove2me | solution 1 for CumulantFermion.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:48:28.270661+00:00
-- url     : https://prove2.me/submissions/1ff57c43-f81d-4992-9107-a0626abf23fe

import Mathlib
import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

open CumulantFermion

namespace L38Aux

/-- ℓ¹ norm of a lattice vector. -/
def l1 {d : ℕ} (w : Fin d → ℤ) : ℕ := ∑ k, (w k).natAbs

/-- The lattice sphere of radius `r`. -/
noncomputable def sph (d r : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ)) r).filter (fun w => l1 w = r)

lemma mem_sph {d r : ℕ} (w : Fin d → ℤ) : w ∈ sph d r ↔ l1 w = r := by
  unfold sph
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun k => ?_, h⟩
    have hk : (w k).natAbs ≤ r := by
      rw [← h]; unfold l1
      exact Finset.single_le_sum (f := fun j => (w j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    rw [Finset.mem_Icc]
    constructor <;> omega

lemma card_sph (n r : ℕ) : (sph (n + 1) r).card ≤ 2 * (2 * r + 1) ^ n := by
  classical
  have hmaps : ∀ w ∈ sph (n + 1) r, (Fin.init w, decide (0 ≤ w (Fin.last n))) ∈
      (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(r : ℤ)) r) ×ˢ (Finset.univ : Finset Bool) := by
    intro w hw
    rw [Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, Finset.mem_univ _⟩
    unfold sph at hw
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hw
    exact hw.1 (Fin.castSucc k)
  have hinj : Set.InjOn (fun w : Fin (n + 1) → ℤ => (Fin.init w, decide (0 ≤ w (Fin.last n))))
      (sph (n + 1) r : Set (Fin (n + 1) → ℤ)) := by
    intro w hw w' hw' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hw1 := (mem_sph w).mp hw
    have hw1' := (mem_sph w').mp hw'
    unfold l1 at hw1 hw1'
    rw [Fin.sum_univ_castSucc] at hw1 hw1'
    have hsame : ∑ i : Fin n, (w (Fin.castSucc i)).natAbs = ∑ i : Fin n, (w' (Fin.castSucc i)).natAbs := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrFun h1 i
      simp only [Fin.init] at this
      rw [this]
    have habs : (w (Fin.last n)).natAbs = (w' (Fin.last n)).natAbs := by omega
    have hlast : w (Fin.last n) = w' (Fin.last n) := by
      have hs := h2
      simp only [decide_eq_decide] at hs
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
      · exact h
      · by_cases h0 : 0 ≤ w (Fin.last n)
        · have : 0 ≤ w' (Fin.last n) := hs.mp h0
          omega
        · have : ¬ 0 ≤ w' (Fin.last n) := fun h' => h0 (hs.mpr h')
          omega
    funext i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact congrFun h1 i
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simp only [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool, Int.card_Icc] at this
  have e : (↑r + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [e] at this
  linarith

lemma geom_bound (ξ : ℝ) (hξ : 0 < ξ) (r0 N : ℕ) :
    ∑ r ∈ Finset.Ico r0 N, Real.exp (-((r : ℝ) - r0) / (2 * ξ)) ≤ 1 + 2 * ξ := by
  set q := Real.exp (-(1 / (2 * ξ))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have hpos : 0 < 1 / (2 * ξ) := by positivity
    have : Real.exp (-(1 / (2 * ξ))) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa [hq] using this
  have hterm : ∀ r ∈ Finset.Ico r0 N, Real.exp (-((r : ℝ) - r0) / (2 * ξ)) = q ^ (r - r0) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [hq, ← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_sub hr.1]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [geom_sum_eq hq1.ne]
  have hden : 0 < 1 - q := by linarith
  have h1 : (q ^ (N - r0) - 1) / (q - 1) ≤ 1 / (1 - q) := by
    rw [show (q ^ (N - r0) - 1) / (q - 1) = (1 - q ^ (N - r0)) / (1 - q) by
      rw [show (1 : ℝ) - q ^ (N - r0) = -(q ^ (N - r0) - 1) by ring,
        show (1 : ℝ) - q = -(q - 1) by ring, neg_div_neg_eq]]
    apply div_le_div_of_nonneg_right _ hden.le
    have : 0 ≤ q ^ (N - r0) := pow_nonneg hq0.le _
    linarith
  have h2 : 1 / (1 - q) ≤ 1 + 2 * ξ := by
    rw [div_le_iff₀ hden]
    have hexp : 1 + 1 / (2 * ξ) ≤ Real.exp (1 / (2 * ξ)) := by
      have := Real.add_one_le_exp (1 / (2 * ξ)); linarith
    have hqinv : q * Real.exp (1 / (2 * ξ)) = 1 := by
      rw [hq, ← Real.exp_add]; simp
    have hqle : q * (1 + 1 / (2 * ξ)) ≤ 1 := by
      calc q * (1 + 1 / (2 * ξ)) ≤ q * Real.exp (1 / (2 * ξ)) :=
            mul_le_mul_of_nonneg_left hexp hq0.le
        _ = 1 := hqinv
    have : q * (1 / (2 * ξ)) * (2 * ξ) = q := by field_simp
    nlinarith
  linarith

/-- `(1 + x)^n e^{-x} ≤ B_n e^{-x/2}`. -/
lemma poly_exp (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) ^ n * Real.exp (-x) ≤ (2 ^ n * (1 + (n.factorial : ℝ) * 2 ^ n)) * Real.exp (-x / 2) := by
  have h1 : (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := by
    rcases le_total x 1 with h | h
    · calc (1 + x) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ ≤ 2 ^ n * (1 + x ^ n) := by
          have : 0 ≤ x ^ n := pow_nonneg hx n
          nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
    · calc (1 + x) ^ n ≤ (2 * x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 2 ^ n * x ^ n := mul_pow _ _ _
        _ ≤ 2 ^ n * (1 + x ^ n) := by nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
  have h2 : x ^ n ≤ (n.factorial : ℝ) * 2 ^ n * Real.exp (x / 2) := by
    have := Real.pow_div_factorial_le_exp (x / 2) (by linarith) n
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have h3 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
  have h4 : (1 + x) ^ n ≤ 2 ^ n * (1 + (n.factorial : ℝ) * 2 ^ n) * Real.exp (x / 2) := by
    calc (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := h1
      _ ≤ 2 ^ n * (Real.exp (x / 2) + (n.factorial : ℝ) * 2 ^ n * Real.exp (x / 2)) := by
          gcongr
      _ = 2 ^ n * (1 + (n.factorial : ℝ) * 2 ^ n) * Real.exp (x / 2) := by ring
  have hsplit : Real.exp (-x) = Real.exp (x / 2) * Real.exp (-x) * Real.exp (-x / 2) /
      Real.exp (-x / 2) / Real.exp (x / 2) := by
    field_simp
  calc (1 + x) ^ n * Real.exp (-x)
      ≤ 2 ^ n * (1 + (n.factorial : ℝ) * 2 ^ n) * Real.exp (x / 2) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 2 ^ n * (1 + (n.factorial : ℝ) * 2 ^ n) * Real.exp (-x / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end L38Aux

namespace L38Aux

/-- The constant `B_n`. -/
noncomputable def Bc (n : ℕ) : ℝ := 2 ^ n * (1 + (n.factorial : ℝ) * 2 ^ n)

lemma Bc_pos (n : ℕ) : 0 < Bc n := by unfold Bc; positivity

lemma tail_sum (n : ℕ) (ξ R : ℝ) (hξ : 0 < ξ) (hR : 0 ≤ R) (S : Finset ℕ)
    (hS : ∀ r ∈ S, R < (r : ℝ)) :
    ∑ r ∈ S, (2 * (r : ℝ) + 1) ^ n * Real.exp (-(r : ℝ) / ξ) ≤
      2 ^ n * Bc n * (1 + 2 * ξ) * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) := by
  set r0 := ⌊R⌋₊ + 1 with hr0
  have hr0R : R < (r0 : ℝ) := by rw [hr0]; push_cast; exact Nat.lt_floor_add_one R
  have hSr0 : ∀ r ∈ S, r0 ≤ r := by
    intro r hr
    have := (Nat.floor_lt hR).mpr (hS r hr)
    omega
  have hterm : ∀ r ∈ S, (2 * (r : ℝ) + 1) ^ n * Real.exp (-(r : ℝ) / ξ) ≤
      2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * Bc n *
        Real.exp (-((r : ℝ) - r0) / (2 * ξ)) := by
    intro r hr
    have hrR := hS r hr
    set x := ((r : ℝ) - R) / ξ with hx
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hξ.le
    have h1 : 2 * (r : ℝ) + 1 ≤ 2 * (R + 1 + ξ) * (1 + x) := by
      have : (R + 1 + ξ) * x = (R + 1) * x + ((r : ℝ) - R) := by
        rw [hx]; field_simp
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ R + 1) hx0]
    have h2 : (2 * (r : ℝ) + 1) ^ n ≤ 2 ^ n * (R + 1 + ξ) ^ n * (1 + x) ^ n := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 n
    have h3 : Real.exp (-(r : ℝ) / ξ) = Real.exp (-R / ξ) * Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; rw [hx]; field_simp; ring
    have h4 := poly_exp n x hx0
    have h5 : Real.exp (-x / 2) ≤ Real.exp (-((r : ℝ) - r0) / (2 * ξ)) := by
      apply Real.exp_le_exp.mpr
      rw [hx, show -(((r : ℝ) - R) / ξ) / 2 = -((r : ℝ) - R) / (2 * ξ) by ring]
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc (2 * (r : ℝ) + 1) ^ n * Real.exp (-(r : ℝ) / ξ)
        ≤ (2 ^ n * (R + 1 + ξ) ^ n * (1 + x) ^ n) * (Real.exp (-R / ξ) * Real.exp (-x)) := by
          rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * ((1 + x) ^ n * Real.exp (-x)) := by ring
      _ ≤ 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * (Bc n * Real.exp (-x / 2)) := by
          apply mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * (Bc n *
            Real.exp (-((r : ℝ) - r0) / (2 * ξ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h5 (Bc_pos n).le
      _ = 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * Bc n *
            Real.exp (-((r : ℝ) - r0) / (2 * ξ)) := by ring
  set N := S.sup id + 1 with hN
  have hsub : S ⊆ Finset.Ico r0 N := by
    intro r hr
    rw [Finset.mem_Ico]
    refine ⟨hSr0 r hr, ?_⟩
    have := Finset.le_sup (f := id) hr
    simp only [id] at this
    omega
  calc ∑ r ∈ S, (2 * (r : ℝ) + 1) ^ n * Real.exp (-(r : ℝ) / ξ)
      ≤ ∑ r ∈ S, 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * Bc n *
          Real.exp (-((r : ℝ) - r0) / (2 * ξ)) := Finset.sum_le_sum hterm
    _ = 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * Bc n *
          ∑ r ∈ S, Real.exp (-((r : ℝ) - r0) / (2 * ξ)) := by rw [Finset.mul_sum]
    _ ≤ 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * Bc n *
          ∑ r ∈ Finset.Ico r0 N, Real.exp (-((r : ℝ) - r0) / (2 * ξ)) := by
        apply mul_le_mul_of_nonneg_left _ (by have := Bc_pos n; positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ 2 ^ n * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) * Bc n * (1 + 2 * ξ) := by
        apply mul_le_mul_of_nonneg_left (geom_bound ξ hξ r0 N) (by have := Bc_pos n; positivity)
    _ = 2 ^ n * Bc n * (1 + 2 * ξ) * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) := by ring

/-- The lattice constant. -/
noncomputable def Dc (d : ℕ) : ℝ := 4 * 2 ^ (d - 1) * Bc (d - 1)

lemma Dc_pos (d : ℕ) : 0 < Dc d := by unfold Dc; have := Bc_pos (d - 1); positivity

lemma lattice_tail (d : ℕ) (Λ : Finset (Fin d → ℤ)) (y₀ : Fin d → ℤ) (ξ R : ℝ) (hξ : 0 < ξ)
    (hR : 0 ≤ R) :
    ∑ z ∈ Λ, (if R < (l1 (z - y₀) : ℝ) then Real.exp (-(l1 (z - y₀) : ℝ) / ξ) else 0) ≤
      Dc d * (1 + ξ) * (R + 1 + ξ) ^ (d - 1) * Real.exp (-R / ξ) := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : ∀ z ∈ Λ, (if R < (l1 (z - y₀) : ℝ) then Real.exp (-(l1 (z - y₀) : ℝ) / ξ) else 0) = 0 := by
      intro z _
      have : l1 (z - y₀) = 0 := by unfold l1; simp
      rw [this, if_neg (by push_cast; linarith)]
    rw [Finset.sum_eq_zero this]
    have := Dc_pos 0
    positivity
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  set F : ℕ → ℝ := fun r => if R < (r : ℝ) then Real.exp (-(r : ℝ) / ξ) else 0 with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => by simp only [hF]; split_ifs <;> positivity
  rw [show (∑ z ∈ Λ, (if R < (l1 (z - y₀) : ℝ) then Real.exp (-(l1 (z - y₀) : ℝ) / ξ) else 0)) =
      ∑ z ∈ Λ, F (l1 (z - y₀)) from rfl]
  rw [Finset.sum_comp]
  have hcount : ∀ r, ((Λ.filter (fun z => l1 (z - y₀) = r)).card : ℝ) ≤ 2 * (2 * (r : ℝ) + 1) ^ n := by
    intro r
    have h1 : (Λ.filter (fun z => l1 (z - y₀) = r)).card ≤ (sph (n + 1) r).card := by
      apply Finset.card_le_card_of_injOn (fun z => z - y₀)
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_filter] at hz ⊢
        exact (mem_sph _).mpr hz.2
      · intro a _ b _ hab
        simpa using hab
    have h2 := card_sph n r
    have : ((Λ.filter (fun z => l1 (z - y₀) = r)).card : ℝ) ≤ ((2 * (2 * r + 1) ^ n : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    push_cast at this
    exact this
  calc ∑ r ∈ Λ.image (fun z => l1 (z - y₀)), (Λ.filter (fun z => l1 (z - y₀) = r)).card • F r
      ≤ ∑ r ∈ Λ.image (fun z => l1 (z - y₀)), 2 * ((2 * (r : ℝ) + 1) ^ n * F r) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [nsmul_eq_mul]
        calc ((Λ.filter (fun z => l1 (z - y₀) = r)).card : ℝ) * F r
            ≤ (2 * (2 * (r : ℝ) + 1) ^ n) * F r := mul_le_mul_of_nonneg_right (hcount r) (hF0 r)
          _ = 2 * ((2 * (r : ℝ) + 1) ^ n * F r) := by ring
    _ = 2 * ∑ r ∈ (Λ.image (fun z => l1 (z - y₀))).filter (fun r : ℕ => R < (r : ℝ)),
          (2 * (r : ℝ) + 1) ^ n * Real.exp (-(r : ℝ) / ξ) := by
        rw [← Finset.mul_sum, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [hF]
        split_ifs <;> ring
    _ ≤ 2 * (2 ^ n * Bc n * (1 + 2 * ξ) * (R + 1 + ξ) ^ n * Real.exp (-R / ξ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply tail_sum n ξ R hξ hR
        intro r hr
        exact (Finset.mem_filter.mp hr).2
    _ ≤ Dc (n + 1) * (1 + ξ) * (R + 1 + ξ) ^ (n + 1 - 1) * Real.exp (-R / ξ) := by
        unfold Dc
        simp only [Nat.add_sub_cancel]
        have hB := Bc_pos n
        have hpow : 0 ≤ (R + 1 + ξ) ^ n := by positivity
        have he : 0 < Real.exp (-R / ξ) := Real.exp_pos _
        have h2n : (0 : ℝ) < 2 ^ n := by positivity
        have : 2 * (2 ^ n * Bc n * (1 + 2 * ξ)) ≤ 4 * 2 ^ n * Bc n * (1 + ξ) := by nlinarith
        calc 2 * (2 ^ n * Bc n * (1 + 2 * ξ) * (R + 1 + ξ) ^ n * Real.exp (-R / ξ))
            = (2 * (2 ^ n * Bc n * (1 + 2 * ξ))) * ((R + 1 + ξ) ^ n * Real.exp (-R / ξ)) := by ring
          _ ≤ (4 * 2 ^ n * Bc n * (1 + ξ)) * ((R + 1 + ξ) ^ n * Real.exp (-R / ξ)) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = 4 * 2 ^ n * Bc n * (1 + ξ) * (R + 1 + ξ) ^ n * Real.exp (-R / ξ) := by ring

end L38Aux

namespace L38Aux

lemma modeDist_eq {d : ℕ} {Λ : Finset (Fin d → ℤ)} (a b : LatMode Λ) :
    modeDist a b = (l1 (a.1.1 - b.1.1) : ℝ) := by
  unfold modeDist l1
  simp [Pi.sub_apply]

lemma modeDist_symm {d : ℕ} {Λ : Finset (Fin d → ℤ)} (a b : LatMode Λ) :
    modeDist a b = modeDist b a := by
  unfold modeDist
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.natAbs_neg]
  congr 1
  ring

/-- Sum of the far-field kernel over all modes. -/
lemma far_kernel_sum {d : ℕ} (Λ : Finset (Fin d → ℤ)) (K ξ R : ℝ) (hK : 0 ≤ K) (hξ : 0 < ξ)
    (hR : 0 ≤ R) (b : LatMode Λ) :
    ∑ a : LatMode Λ, (if R < modeDist a b then K * Real.exp (-modeDist a b / ξ) else 0) ≤
      2 * K * (Dc d * (1 + ξ) * (R + 1 + ξ) ^ (d - 1) * Real.exp (-R / ξ)) := by
  classical
  have hL := lattice_tail d Λ b.1.1 ξ R hξ hR
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have hpt : ∀ (z : ↥Λ) (σ : Fin 2),
      (if R < modeDist (z, σ) b then K * Real.exp (-modeDist (z, σ) b / ξ) else 0) =
      K * (if R < (l1 (z.1 - b.1.1) : ℝ) then Real.exp (-(l1 (z.1 - b.1.1) : ℝ) / ξ) else 0) := by
    intro z σ
    rw [modeDist_eq]
    split_ifs <;> simp
  simp only [hpt, ← two_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hcoe : ∑ z : ↥Λ, (if R < (l1 (z.1 - b.1.1) : ℝ) then
      Real.exp (-(l1 (z.1 - b.1.1) : ℝ) / ξ) else 0) =
      ∑ z ∈ Λ, (if R < (l1 (z - b.1.1) : ℝ) then Real.exp (-(l1 (z - b.1.1) : ℝ) / ξ) else 0) :=
    Finset.sum_coe_sort Λ (fun z => if R < (l1 (z - b.1.1) : ℝ) then
      Real.exp (-(l1 (z - b.1.1) : ℝ) / ξ) else 0)
  rw [hcoe]
  have : 0 ≤ 2 * K := by linarith
  calc 2 * (K * ∑ z ∈ Λ, (if R < (l1 (z - b.1.1) : ℝ) then
        Real.exp (-(l1 (z - b.1.1) : ℝ) / ξ) else 0))
      = 2 * K * ∑ z ∈ Λ, (if R < (l1 (z - b.1.1) : ℝ) then
        Real.exp (-(l1 (z - b.1.1) : ℝ) / ξ) else 0) := by ring
    _ ≤ 2 * K * (Dc d * (1 + ξ) * (R + 1 + ξ) ^ (d - 1) * Real.exp (-R / ξ)) :=
        mul_le_mul_of_nonneg_left hL this

end L38Aux

noncomputable section

open Matrix

open CumulantFermion
open Classical in
theorem solution (d : ℕ) :
    ∃ Cd : ℝ, 0 < Cd ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (h : Matrix (LatMode Λ) (LatMode Λ) ℂ), h.IsHermitian →
      ∀ (β : ℝ), 0 ≤ β →
      ∀ {ι : Type} [Fintype ι] (P : ι → Term (LatMode Λ)) (v : ι → ℂ) (M : ℕ),
        (∀ p, 1 ≤ (P p).m) → (∀ p, (P p).m ≤ M) → (∀ p, (P p).DistinctIdx) →
      ∀ (LV K ξ : ℝ), 0 < ξ → IsLVSummable P v LV → IsDecaying β h modeDist K ξ →
      ∀ (ps : ι) (τ τs : ℝ), τ ∈ Set.Icc 0 β → τs ∈ Set.Icc 0 β → ∀ R : ℝ, 0 ≤ R →
        ∑ p ∈ Finset.univ.filter (fun p => ¬ WithinR modeDist R (P p) (P ps)),
            ‖v p‖ * Mamp β h τ τs (P p) (P ps)
          ≤ Cd * M * LV * K * (1 + ξ) * (R + 1 + ξ) ^ (d - 1) * Real.exp (-R / ξ) := by
  refine ⟨2 * L38Aux.Dc d, by have := L38Aux.Dc_pos d; positivity, ?_⟩
  intro Λ h hh β hβ ι _ P v M hm hM hdist LV K ξ hξ hV hdec ps τ τs hτ hτs R hR
  set L := L38Aux.Dc d * (1 + ξ) * (R + 1 + ξ) ^ (d - 1) * Real.exp (-R / ξ) with hL
  set ψ : LatMode Λ → LatMode Λ → ℝ := fun a b =>
    if R < modeDist a b then K * Real.exp (-modeDist a b / ξ) else 0 with hψ
  have a0 : LatMode Λ := (P ps).plus ⟨0, hm ps⟩
  have hK : 0 ≤ K := by
    have := hdec 0 ⟨by linarith, hβ⟩ a0 a0
    have h1 : 0 ≤ ‖green β h 0 a0 a0‖ := norm_nonneg _
    have h2 := Real.exp_pos (-modeDist a0 a0 / ξ)
    nlinarith
  have hLV : 0 ≤ LV := by
    have := hV.1 a0
    have h0 : (0 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = a0), ‖v p‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hψ0 : ∀ a b, 0 ≤ ψ a b := fun a b => by
    simp only [hψ]; split_ifs
    · exact mul_nonneg hK (Real.exp_pos _).le
    · exact le_rfl
  have hψsum : ∀ b, ∑ a, ψ a b ≤ 2 * K * L := fun b =>
    L38Aux.far_kernel_sum Λ K ξ R hK hξ hR b
  have hψsymm : ∀ a b, ψ a b = ψ b a := fun a b => by
    simp only [hψ, L38Aux.modeDist_symm a b]
  -- the green bound
  have hgψ : ∀ (t : ℝ), t ∈ Set.Icc (-β) β → ∀ a b, R < modeDist a b → ‖green β h t a b‖ ≤ ψ a b := by
    intro t ht a b hab
    simp only [hψ, if_pos hab]
    exact hdec t ht a b
  clear_value ψ
  have ht1 : τ - τs ∈ Set.Icc (-β) β := ⟨by linarith [hτ.1, hτs.2], by linarith [hτ.2, hτs.1]⟩
  have ht2 : τs - τ ∈ Set.Icc (-β) β := ⟨by linarith [hτs.1, hτ.2], by linarith [hτs.2, hτ.1]⟩
  -- per-term bound for far terms
  have hfar : ∀ p, ¬ WithinR modeDist R (P p) (P ps) →
      Mamp β h τ τs (P p) (P ps) ≤ ∑ l : Fin (P ps).m,
        (∑ k : Fin (P p).m, ψ ((P p).minus k) ((P ps).plus l) +
          ∑ k : Fin (P p).m, ψ ((P p).plus k) ((P ps).minus l)) := by
    intro p hp
    unfold Mamp
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hfar' : ∀ a ∈ (P p).sites, ∀ b ∈ (P ps).sites, R < modeDist a b := by
      intro a ha b hb
      by_contra hc
      exact hp ⟨a, ha, b, hb, not_lt.mp hc⟩
    have hm1 : (P p).minus k ∈ (P p).sites :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hp1 : (P p).plus k ∈ (P p).sites :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hm2 : (P ps).minus l ∈ (P ps).sites :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hp2 : (P ps).plus l ∈ (P ps).sites :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    apply add_le_add
    · exact hgψ _ ht1 _ _ (hfar' _ hm1 _ hp2)
    · rw [hψsymm]
      exact hgψ _ ht2 _ _ (by rw [L38Aux.modeDist_symm]; exact hfar' _ hp1 _ hm2)
  -- the summation over terms through a fixed mode
  have hminus : ∀ y, ∑ p, ‖v p‖ * ∑ k : Fin (P p).m, ψ ((P p).minus k) y ≤ LV / 2 * (2 * K * L) := by
    intro y
    have e1 : ∀ p, ∑ k : Fin (P p).m, ψ ((P p).minus k) y =
        ∑ x, (if ∃ k, (P p).minus k = x then ψ x y else 0) := by
      intro p
      rw [← Finset.sum_image (f := fun x => ψ x y) (fun a _ b _ hab => (hdist p).2 hab)]
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ x, ∑ p, ‖v p‖ * (if ∃ k, (P p).minus k = x then ψ x y else 0)
        = ∑ x, ψ x y * ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = x), ‖v p‖ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ x, ψ x y * (LV / 2) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hV.1 x) (hψ0 x y)
      _ = LV / 2 * ∑ x, ψ x y := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ LV / 2 * (2 * K * L) := mul_le_mul_of_nonneg_left (hψsum y) (by linarith)
  have hplus : ∀ y, ∑ p, ‖v p‖ * ∑ k : Fin (P p).m, ψ ((P p).plus k) y ≤ LV / 2 * (2 * K * L) := by
    intro y
    have e1 : ∀ p, ∑ k : Fin (P p).m, ψ ((P p).plus k) y =
        ∑ x, (if ∃ k, (P p).plus k = x then ψ x y else 0) := by
      intro p
      rw [← Finset.sum_image (f := fun x => ψ x y) (fun a _ b _ hab => (hdist p).1 hab)]
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ x, ∑ p, ‖v p‖ * (if ∃ k, (P p).plus k = x then ψ x y else 0)
        = ∑ x, ψ x y * ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).plus k = x), ‖v p‖ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ x, ψ x y * (LV / 2) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hV.2 x) (hψ0 x y)
      _ = LV / 2 * ∑ x, ψ x y := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ LV / 2 * (2 * K * L) := mul_le_mul_of_nonneg_left (hψsum y) (by linarith)
  have hKL : 0 ≤ 2 * K * L := by
    rw [hL]; have := L38Aux.Dc_pos d; have := Real.exp_pos (-R / ξ); positivity
  calc ∑ p ∈ Finset.univ.filter (fun p => ¬ WithinR modeDist R (P p) (P ps)),
        ‖v p‖ * Mamp β h τ τs (P p) (P ps)
      ≤ ∑ p ∈ Finset.univ.filter (fun p => ¬ WithinR modeDist R (P p) (P ps)),
        ‖v p‖ * ∑ l : Fin (P ps).m,
          (∑ k : Fin (P p).m, ψ ((P p).minus k) ((P ps).plus l) +
            ∑ k : Fin (P p).m, ψ ((P p).plus k) ((P ps).minus l)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact mul_le_mul_of_nonneg_left (hfar p (Finset.mem_filter.mp hp).2) (norm_nonneg _)
    _ ≤ ∑ p, ‖v p‖ * ∑ l : Fin (P ps).m,
          (∑ k : Fin (P p).m, ψ ((P p).minus k) ((P ps).plus l) +
            ∑ k : Fin (P p).m, ψ ((P p).plus k) ((P ps).minus l)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro p _ _
        apply mul_nonneg (norm_nonneg _)
        exact Finset.sum_nonneg fun l _ => add_nonneg (Finset.sum_nonneg fun k _ => hψ0 _ _)
          (Finset.sum_nonneg fun k _ => hψ0 _ _)
    _ = ∑ l : Fin (P ps).m, (∑ p, ‖v p‖ * ∑ k : Fin (P p).m, ψ ((P p).minus k) ((P ps).plus l) +
          ∑ p, ‖v p‖ * ∑ k : Fin (P p).m, ψ ((P p).plus k) ((P ps).minus l)) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        congr 1
        rw [Finset.sum_comm]
    _ ≤ ∑ _l : Fin (P ps).m, (LV / 2 * (2 * K * L) + LV / 2 * (2 * K * L)) :=
        Finset.sum_le_sum fun l _ => add_le_add (hminus _) (hplus _)
    _ = ((P ps).m : ℝ) * (2 * LV * K * L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (M : ℝ) * (2 * LV * K * L) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hM ps)
        have := L38Aux.Dc_pos d
        rw [hL]; positivity
    _ = 2 * L38Aux.Dc d * M * LV * K * (1 + ξ) * (R + 1 + ξ) ^ (d - 1) * Real.exp (-R / ξ) := by
        rw [hL]; ring
