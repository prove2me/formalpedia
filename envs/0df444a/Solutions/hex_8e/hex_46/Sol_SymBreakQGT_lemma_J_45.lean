-- Prove2me | solution 1 for SymBreakQGT.lemma_J_45
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:02:10.189597+00:00
-- url     : https://prove2.me/submissions/61b5f887-0dac-4013-86d4-567d01fa28fe

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock
import Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation
import Definitions.hex_85.hex_52.Def_SymBreakQGT_FockTools
import Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff
import Definitions.hex_09.hex_48.Def_SymBreakQGT_Isometry

open Matrix Filter Asymptotics SymBreakQGT
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace TypicalGaps
variable {D : ℕ} {μ : Fin D → ℝ} {α : ℝ} {n : ℕ} {lam : Fin D → ℕ}

lemma deviation (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (ht : lam ∈ typicalSet μ α n) (k : Fin D) :
    |blockAvg μ lam k - n * μ k| ≤ (n : ℝ)^α := by
  by_cases hk : 0 < μ k
  · let S := Finset.univ.filter (fun i => μ i = μ k)
    have hs : 0 < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨k,by simp [S]⟩)
    have hb (i : Fin D) (hi : i ∈ S) : |(lam i : ℝ) - n * μ k| ≤ (n : ℝ)^α := by
      have he := (Finset.mem_filter.mp hi).2
      have hin : Finset.Iic i ⊆ Finset.univ.filter (fun j => 0 < μ j) := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (he.symm ▸ hk : 0 < μ i)
          (hμ (Finset.mem_Iic.mp hj))⟩
      have hr : i.val < rankOf μ := by
        have hc := Finset.card_le_card hin
        rw [Fin.card_Iic] at hc
        exact hc
      rw [← he]
      exact ht.2.2 i hr
    rw [blockAvg, if_pos hk]
    change |(∑ i ∈ S, (lam i : ℝ)) / S.card - _| ≤ _
    rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc
      _ = |∑ i ∈ S, ((lam i : ℝ) - n * μ k)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, |(lam i : ℝ) - n * μ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (n : ℝ)^α := Finset.sum_le_sum hb
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [blockAvg, if_neg hk, le_antisymm (not_lt.mp hk) (hμ0 k)]
    simp only [mul_zero, sub_zero, abs_zero]
    positivity

lemma gap_error (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (ht : lam ∈ typicalSet μ α n) (k l : Fin D) :
    |blockGap μ lam k l - n * (μ k - μ l)| ≤ 2 * (n : ℝ)^α := by
  unfold blockGap
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (deviation hμ hμ0 ht k), abs_le.mp (deviation hμ hμ0 ht l)]

lemma minimal {k l : Fin D} (h : μ l < μ k) :
    0 < deltaStar μ ∧ deltaStar μ ≤ μ k - μ l := by
  unfold deltaStar
  have hmem : (k,l) ∈ (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => μ p.2 < μ p.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  rw [dif_pos ⟨_,hmem⟩]
  exact ⟨(Finset.lt_inf'_iff _).mpr (fun p hp => sub_pos.mpr (Finset.mem_filter.mp hp).2),
    Finset.inf'_le _ hmem⟩

lemma small (ha : α < 1) (hd : 0 < deltaStar μ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 2 * (n : ℝ)^α ≤ deltaStar μ / 2 * n := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^(α-1)) atTop (𝓝 0) := by
    rw [show α - 1 = -(1 - α) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < deltaStar μ / 4 by positivity)),
    eventually_gt_atTop 0] with n he hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_sub_one hp.ne', div_lt_iff₀ hp] at he
  exact ⟨hp, by linarith⟩
end TypicalGaps

open TypicalGaps

namespace Rescaling
variable {D n : ℕ} {μ : Fin D → ℝ} {lam : Fin D → ℕ}

lemma dpLin (lam : Fin D → ℕ) :
    ∃ L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (SlotIdx lam) (SlotIdx lam) ℂ, ∀ X, L X = dpi lam X := by
  refine ⟨{ toFun := dpi lam, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro A B
    ext x y
    simp only [dpi, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  · intro a A
    ext x y
    simp only [dpi, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply]

lemma ket (a b : Fin D) :
    ketbra (stdONB D a).ofLp (stdONB D b).ofLp = Matrix.single a b (1 : ℂ) := by
  ext i j
  simp only [ketbra, Matrix.of_apply, stdONB, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.single_apply]
  split_ifs <;> simp_all

lemma factor {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (hn : 0 < (n : ℝ)) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.sqrt x)⁻¹ =
      Real.sqrt (s / (n * x)) * (Real.sqrt s)⁻¹ := by
  rw [Real.sqrt_div hs.le, Real.sqrt_mul hn.le, Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow]
  field_simp

lemma expand (hn : 0 < (n : ℝ)) (hs : ∀ j : JMode μ, 0 < blockGap μ lam j.1.1 j.1.2)
    (x : JMode μ → ℂ) :
    (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • dpi lam (Kgen μ (stdONB D) x) =
      ∑ j, (Real.sqrt (blockGap μ lam j.1.1 j.1.2 / (n * (μ j.1.1 - μ j.1.2))) : ℂ) •
        (x j • Cj μ lam j - star (x j) • Aj μ lam j) := by
  obtain ⟨L,hL⟩ := dpLin lam
  simp only [Kgen, ← hL, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : Cj μ lam j = (Real.sqrt (blockGap μ lam j.1.1 j.1.2) : ℂ)⁻¹ •
      L (Matrix.single j.1.2 j.1.1 1) := by
    rw [← map_smul]
    simp [Cj, Clam, Lmat, Pi.single_apply, ← hL, ite_mul, ite_smul]
  have ha : Aj μ lam j = (Real.sqrt (blockGap μ lam j.1.1 j.1.2) : ℂ)⁻¹ •
      L (Matrix.single j.1.1 j.1.2 1) := by
    rw [← map_smul]
    simp [Aj, Alam, Alin, Umat, Pi.single_apply, ← hL, ite_mul, ite_smul, apply_ite star]
  have he := congrArg Complex.ofReal (factor (hs j) (sub_pos.mpr j.2) hn)
  simp only [Complex.ofReal_mul, Complex.ofReal_inv] at he
  rw [ket, ket, hc, ha, map_smul, map_sub, map_smul, map_smul, smul_smul, he]
  simp only [smul_sub, smul_smul]
  congr 1 <;> congr 1 <;> ring
end Rescaling
theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (η β α : ℝ) (hsc : ScaleConditions η β α) :
    ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n,
      let γ : JMode μ → ℝ := fun j =>
        Real.sqrt (blockGap μ lam j.1.1 j.1.2 / (n * (μ j.1.1 - μ j.1.2)))
      (∀ x : JMode μ → ℂ, (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • dpi lam (Kgen μ (stdONB D) x) =
        ∑ j, (γ j : ℂ) • (x j • Cj μ lam j - star (x j) • Aj μ lam j)) ∧
      (∀ j, |γ j - 1| ≤ Cγ * (n : ℝ) ^ (α - 1)) ∧ (∀ j, |γ j| ≤ 2) := by
  -- Only spectral differences enter this estimate, so the normalization is unnecessary.
  have _ := hμ1
  have ha : α < 1 := by linarith [hsc.1, hsc.2.2.2.2.2]
  by_cases hex : Nonempty (JMode μ)
  · obtain ⟨j₀⟩ := hex
    have hd := (minimal j₀.2).1
    refine ⟨2 / deltaStar μ, by positivity, ?_⟩
    filter_upwards [small ha hd] with n hn
    intro lam ht γ
    have hn' := hn.1
    have hg (j : JMode μ) : 0 < blockGap μ lam j.1.1 j.1.2 := by
      have h := mul_le_mul_of_nonneg_left (minimal j.2).2 hn'.le
      have hh := (abs_le.mp (gap_error hμ hμ0 ht j.1.1 j.1.2)).1
      linarith [hn.2, mul_pos hd hn']
    have he (j : JMode μ) : |γ j - 1| ≤ 2 / deltaStar μ * (n : ℝ)^(α - 1) := by
      let a := μ j.1.1 - μ j.1.2
      let s := blockGap μ lam j.1.1 j.1.2
      have ha' : 0 < a := sub_pos.mpr j.2
      have hp := mul_pos hn' ha'
      have hs : 0 < s := hg j
      have hb : γ j ^ 2 = s / (n * a) := Real.sq_sqrt (div_pos hs hp).le
      calc
        _ ≤ |γ j ^ 2 - 1| := by
          rw [show γ j ^ 2 - 1 = (γ j - 1) * (γ j + 1) by ring, abs_mul]
          exact le_mul_of_one_le_right (abs_nonneg _) (le_trans (by
            exact le_add_of_nonneg_left (Real.sqrt_nonneg _)) (le_abs_self _))
        _ = |s - n * a| / (n * a) := by
          rw [hb, div_sub_one hp.ne', abs_div, abs_of_pos hp]
        _ ≤ 2 * (n : ℝ)^α / (n * deltaStar μ) :=
          div_le_div₀ (by positivity) (gap_error hμ hμ0 ht j.1.1 j.1.2) (by positivity)
            (mul_le_mul_of_nonneg_left (minimal j.2).2 hn'.le)
        _ = _ := by rw [Real.rpow_sub_one hn'.ne']; field_simp
    refine ⟨Rescaling.expand hn' hg, he, fun j => ?_⟩
    have hh : 2 / deltaStar μ * (n : ℝ)^(α - 1) ≤ 1 := by
      rw [Real.rpow_sub_one hn'.ne', div_mul_div_comm, div_le_iff₀ (by positivity)]
      linarith [hn.2, mul_pos hd hn']
    have := abs_le.mp ((he j).trans hh)
    rw [abs_le]
    constructor <;> linarith
  · have emp (j : JMode μ) : False := hex ⟨j⟩
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro lam _ γ
    exact ⟨Rescaling.expand (by exact_mod_cast hn) (fun j => (emp j).elim),
      fun j => (emp j).elim, fun j => (emp j).elim⟩
