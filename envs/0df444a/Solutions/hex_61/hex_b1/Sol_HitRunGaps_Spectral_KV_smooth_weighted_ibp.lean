-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.smooth_weighted_ibp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:10:13.47171+00:00
-- url     : https://prove2.me/submissions/15892b5d-12b0-46dc-8603-ebdbe08f1d6e

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
open MeasureTheory

namespace KVAux_swi
open HitRunGaps.Spectral

lemma sqpos_hasDerivAt (t : ℝ) : HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max t 0) t := by
  have key : ∀ y : ℝ, y ≠ 0 → HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max y 0) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have hev : (fun s : ℝ => max s 0 ^ 2) =ᶠ[nhds y] fun _ => (0:ℝ) := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp [max_eq_right (le_of_lt (Set.mem_Iio.mp hs))]
      rw [max_eq_right h.le, mul_zero]
      exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun s : ℝ => max s 0 ^ 2) =ᶠ[nhds y] fun s => s ^ 2 := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp [max_eq_left (le_of_lt (Set.mem_Ioi.mp hs))]
      rw [max_eq_left h.le]
      have := hasDerivAt_pow 2 y
      simp at this
      exact this.congr_of_eventuallyEq hev
  by_cases ht : t = 0
  · subst ht
    exact hasDerivAt_of_hasDerivAt_of_ne key (by fun_prop) (by fun_prop)
  · exact key t ht

lemma normsq (n : ℕ) (L : Space n →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i, (L (EuclideanSpace.single i 1)) ^ 2 := by
  set w := (InnerProductSpace.toDual ℝ (Space n)).symm L
  have hw : ‖w‖ = ‖L‖ := by simp [w]
  have hLi : ∀ i, L (EuclideanSpace.single i 1) = w i := by
    intro i
    rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
    simp [w]
  rw [← hw, EuclideanSpace.real_norm_sq_eq]
  simp [hLi]

lemma antisym_zero {n : ℕ} (H G : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (hG : ∀ i j, G i j = -G j i) : ∑ i, ∑ j, H i j * G i j = 0 := by
  have h1 : ∑ i, ∑ j, H i j * G i j = ∑ i, ∑ j, -(H i j * G i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH j i, hG j i]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_neg_distrib (f := fun j => H i j * G i j),
    Finset.sum_neg_distrib] at h1
  linarith

lemma alg {n : ℕ} (u v : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (hG : ∀ i j, G i j = -G j i) :
    (∑ i, ∑ j, u j * v i * G i j) ^ 2 ≤
      (∑ j, u j ^ 2) * (∑ i, v i ^ 2) * ∑ i, ∑ j, if i < j then G i j ^ 2 else 0 := by
  have h2W : 2 * (∑ i, ∑ j, u j * v i * G i j) =
      ∑ i, ∑ j, G i j * (v i * u j - v j * u i) := by
    have hsw : (∑ i, ∑ j, u j * v i * G i j) = ∑ i, ∑ j, -(G i j * (v j * u i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hG j i]; ring
    rw [two_mul]
    nth_rw 2 [hsw]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  set S := ∑ i, ∑ j, if i < j then G i j ^ 2 else 0 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity
  have hGG : ∑ i, ∑ j, G i j ^ 2 = 2 * S := by
    have hpt : ∀ i j, G i j ^ 2 =
        (if i < j then G i j ^ 2 else 0) + (if j < i then G j i ^ 2 else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt]
      · subst h
        have : G i i = 0 := by linarith [hG i i]
        simp [this]
      · simp [h, h.not_gt, hG i j]
    calc ∑ i, ∑ j, G i j ^ 2
        = ∑ i, ∑ j, ((if i < j then G i j ^ 2 else 0) + (if j < i then G j i ^ 2 else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = S + ∑ i, ∑ j, (if j < i then G j i ^ 2 else 0) := by
          simp only [Finset.sum_add_distrib, hS]
      _ = S + S := by
          congr 1
          exact Finset.sum_comm
      _ = 2 * S := by ring
  have hww : ∑ i, ∑ j, (v i * u j - v j * u i) ^ 2 ≤ 2 * (∑ j, u j ^ 2) * (∑ i, v i ^ 2) := by
    have e1 := Finset.sum_mul_sum Finset.univ Finset.univ (fun i => v i ^ 2) (fun j => u j ^ 2)
    have e2 := Finset.sum_mul_sum Finset.univ Finset.univ (fun i => u i ^ 2) (fun j => v j ^ 2)
    have e3 := Finset.sum_mul_sum Finset.univ Finset.univ (fun i => v i * u i) (fun j => v j * u j)
    have hexp : ∑ i, ∑ j, (v i * u j - v j * u i) ^ 2 =
        ∑ i, ∑ j, (v i ^ 2 * u j ^ 2) + ∑ i, ∑ j, (u i ^ 2 * v j ^ 2)
          - 2 * ∑ i, ∑ j, ((v i * u i) * (v j * u j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp, ← e1, ← e2, ← e3]
    nlinarith [sq_nonneg (∑ i, v i * u i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
    (fun p : Fin n × Fin n => G p.1 p.2) (fun p => v p.1 * u p.2 - v p.2 * u p.1)
  simp only [Finset.sum_product] at hcs
  rw [← h2W, hGG] at hcs
  have hu0 : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hv0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have : 2 * S * ∑ i, ∑ j, (v i * u j - v j * u i) ^ 2 ≤
      2 * S * (2 * (∑ j, u j ^ 2) * (∑ i, v i ^ 2)) :=
    mul_le_mul_of_nonneg_left hww (by linarith)
  nlinarith

lemma final_ineq (a W D S Λ : ℝ) (ha : 0 < a) (hS : 0 ≤ S)
    (hW : W ^ 2 ≤ Λ ^ 2 * D ^ 2 * S) :
    -(2 * a * W) ≤ a ^ 2 * D ^ 2 / 2 + 2 * Λ ^ 2 * S := by
  set R := a ^ 2 * D ^ 2 / 2 + 2 * Λ ^ 2 * S
  have hR : 0 ≤ R := by positivity
  have hR2 : (2 * a * W) ^ 2 ≤ R ^ 2 := by
    have : R ^ 2 - 4 * a ^ 2 * (Λ ^ 2 * D ^ 2 * S) = (a ^ 2 * D ^ 2 / 2 - 2 * Λ ^ 2 * S) ^ 2 := by
      simp only [R]; ring
    have h4 : 0 ≤ 4 * a ^ 2 := by positivity
    nlinarith [sq_nonneg (a ^ 2 * D ^ 2 / 2 - 2 * Λ ^ 2 * S), mul_le_mul_of_nonneg_left hW h4]
  have := abs_le_of_sq_le_sq' hR2 hR
  linarith [this.1]


lemma hessian_symm {n : ℕ} (h : Space n → ℝ) (hh : ContDiff ℝ 2 h) (x : Space n) (i j : Fin n) :
    fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) := by
  have hDh : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ h) x := (hDh.differentiable one_ne_zero) x
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  have h0 : ∀ k : Fin n, fderiv ℝ (fun _ : Space n => EuclideanSpace.single k (1:ℝ)) x = 0 :=
    fun k => fderiv_const_apply _
  simp only [h0, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  have hs := (hh.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hs _ _

end KVAux_swi

set_option maxHeartbeats 1000000 in
open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} (h : Space n → ℝ) (G : Fin n → Fin n → Space n → ℝ)
    (hh : ContDiff ℝ 2 h) (hGs : ∀ i j, ContDiff ℝ 1 (G i j)) (hG : ∀ i j, G i j = -G j i)
    (a : Space n → ℝ) (ha : ContDiff ℝ 1 a) {Λ : ℝ} (hΛ : ∀ x, ‖fderiv ℝ a x‖ ≤ Λ)
    (hcpt : IsCompact {x | 0 ≤ a x})
    (heq : ∀ x, 0 < a x → ∀ i, HunterPDE.Shared.partialDeriv h i x =
      ∑ j, HunterPDE.Shared.partialDeriv (G i j) j x) :
    ∫ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2 ≤
      4 * Λ ^ 2 * ∫ x in {x | 0 < a x}, ∑ i, ∑ j, if i < j then (G i j x) ^ 2 else 0 := by
  classical
  set e : Fin n → Space n := fun i => EuclideanSpace.single i 1 with he
  set Q : Space n → ℝ := fun x => max (a x) 0 ^ 2 with hQdef
  set Q' : Space n → (Space n →L[ℝ] ℝ) := fun x => (2 * max (a x) 0) • fderiv ℝ a x with hQ'def
  have ha1 : Differentiable ℝ a := ha.differentiable one_ne_zero
  have hQd : ∀ x, HasFDerivAt Q (Q' x) x := fun x =>
    (KVAux_swi.sqpos_hasDerivAt (a x)).comp_hasFDerivAt x (ha1 x).hasFDerivAt
  have hQ'c : Continuous Q' :=
    (continuous_const.mul (ha.continuous.max continuous_const)).smul
      (ha.continuous_fderiv one_ne_zero)
  have hQc1 : ContDiff ℝ 1 Q := contDiff_one_iff_hasFDerivAt.2 ⟨Q', hQ'c, hQd⟩
  have hQcs : HasCompactSupport Q := by
    refine HasCompactSupport.intro hcpt fun x hx => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hx
    simp [Q, max_eq_right hx.le]
  have hDh : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hph : ∀ i, ContDiff ℝ 1 (fun x => fderiv ℝ h x (e i)) := fun i =>
    hDh.clm_apply contDiff_const
  set f : Fin n → Space n → ℝ := fun i x => Q x * fderiv ℝ h x (e i) with hfdef
  have hf1 : ∀ i, ContDiff ℝ 1 (f i) := fun i => hQc1.mul (hph i)
  have hfcs : ∀ i, HasCompactSupport (f i) := fun i => hQcs.mul_right
  have hf'cs : ∀ i j, HasCompactSupport (fun x => fderiv ℝ (f i) x (e j)) := fun i j =>
    ((hfcs i).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space n →L[ℝ] ℝ => L (e j)) (by simp)
  have hf'c : ∀ i j, Continuous (fun x => fderiv ℝ (f i) x (e j)) := fun i j =>
    ((hf1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGd : ∀ i j, Continuous (fun x => fderiv ℝ (G i j) x (e j)) := fun i j =>
    ((hGs i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- integration by parts
  have hibp : ∀ i j, ∫ x, f i x * fderiv ℝ (G i j) x (e j) =
      - ∫ x, fderiv ℝ (f i) x (e j) * G i j x := by
    intro i j
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact ((hf'c i j).mul (hGs i j).continuous).integrable_of_hasCompactSupport
        (hf'cs i j).mul_right
    · exact ((hf1 i).continuous.mul (hGd i j)).integrable_of_hasCompactSupport (hfcs i).mul_right
    · exact ((hf1 i).continuous.mul (hGs i j).continuous).integrable_of_hasCompactSupport
        (hfcs i).mul_right
    · exact fun x _ => (hf1 i).differentiable one_ne_zero x
    · exact fun x _ => (hGs i j).differentiable one_ne_zero x
  -- product rule
  have hprod : ∀ i j x, fderiv ℝ (f i) x (e j) =
      2 * max (a x) 0 * fderiv ℝ a x (e j) * fderiv ℝ h x (e i) +
        Q x * fderiv ℝ (fun y => fderiv ℝ h y (e i)) x (e j) := by
    intro i j x
    have hd := (hQd x).mul ((hph i).differentiable one_ne_zero x).hasFDerivAt
    rw [show f i = Q * fun y => fderiv ℝ h y (e i) from rfl, hd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Q', Q]
    ring
  -- pointwise rewrite of the left integrand
  have hlhs : ∀ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2 =
      ∑ i, ∑ j, f i x * fderiv ℝ (G i j) x (e j) := by
    intro x
    rw [KVAux_swi.normsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hax : 0 < a x
    · have := heq x hax i
      simp only [HunterPDE.Shared.partialDeriv] at this
      rw [← Finset.mul_sum, ← this]
      simp only [f, Q, e]
      ring
    · push Not at hax
      simp [f, Q, max_eq_right hax]
  -- pointwise expression of the IBP integrand
  set W : Space n → ℝ := fun x => ∑ i, ∑ j, fderiv ℝ a x (e j) * fderiv ℝ h x (e i) * G i j x
    with hWdef
  have hpt : ∀ x, ∑ i, ∑ j, fderiv ℝ (f i) x (e j) * G i j x = 2 * max (a x) 0 * W x := by
    intro x
    have hz : ∑ i, ∑ j, fderiv ℝ (fun y => fderiv ℝ h y (e j)) x (e i) * G i j x = 0 :=
      KVAux_swi.antisym_zero _ (fun i j => G i j x)
        (fun i j => KVAux_swi.hessian_symm h hh x j i) (fun i j => by rw [hG i j]; rfl)
    have : ∑ i, ∑ j, fderiv ℝ (f i) x (e j) * G i j x =
        2 * max (a x) 0 * W x +
          Q x * ∑ i, ∑ j, fderiv ℝ (fun y => fderiv ℝ h y (e j)) x (e i) * G i j x := by
      simp only [hprod, W, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [KVAux_swi.hessian_symm h hh x i j]
      ring
    rw [this, hz, mul_zero, add_zero]
  have hT_int : ∀ i j, Integrable (fun x => fderiv ℝ (f i) x (e j) * G i j x) := fun i j =>
    ((hf'c i j).mul (hGs i j).continuous).integrable_of_hasCompactSupport (hf'cs i j).mul_right
  have hL_int : ∀ i j, Integrable (fun x => f i x * fderiv ℝ (G i j) x (e j)) := fun i j =>
    ((hf1 i).continuous.mul (hGd i j)).integrable_of_hasCompactSupport (hfcs i).mul_right
  have hX : ∫ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2 = -∫ x, 2 * max (a x) 0 * W x := by
    rw [show (fun x => (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2) =
      fun x => ∑ i, ∑ j, f i x * fderiv ℝ (G i j) x (e j) from funext hlhs]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hL_int i j)]
    have h1 : ∀ i, ∫ x, ∑ j, f i x * fderiv ℝ (G i j) x (e j) =
        ∑ j, -∫ x, fderiv ℝ (f i) x (e j) * G i j x := by
      intro i
      rw [integral_finset_sum _ (fun j _ => hL_int i j)]
      exact Finset.sum_congr rfl fun j _ => hibp i j
    simp only [h1]
    rw [show (fun x => 2 * max (a x) 0 * W x) =
      fun x => ∑ i, ∑ j, fderiv ℝ (f i) x (e j) * G i j x from funext fun x => (hpt x).symm]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hT_int i j)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => hT_int i j), Finset.sum_neg_distrib]
  set s : Set (Space n) := {x | 0 < a x} with hsdef
  have hsm : MeasurableSet s := (isOpen_lt continuous_const ha.continuous).measurableSet
  set Sf : Space n → ℝ := fun x => ∑ i, ∑ j, if i < j then (G i j x) ^ 2 else 0 with hSfdef
  have hSc : Continuous Sf := by
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, if_true]
      exact (hGs i j).continuous.pow 2
    · simp only [hij, if_false]
      exact continuous_const
  have hS0 : ∀ x, 0 ≤ Sf x := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hSint : IntegrableOn Sf s :=
    (hSc.continuousOn.integrableOn_compact hcpt).mono_set fun x (hx : 0 < a x) => (le_of_lt hx : 0 ≤ a x)
  have hind_int : Integrable (s.indicator Sf) := hSint.integrable_indicator hsm
  have hQD_int : Integrable (fun x => (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2) :=
    (hQc1.continuous.mul ((hh.continuous_fderiv (by norm_num)).norm.pow 2)).integrable_of_hasCompactSupport
      hQcs.mul_right
  have hY : ∫ x in s, Sf x = ∫ x, s.indicator Sf x := (integral_indicator hsm).symm
  have hb : ∀ x, -(2 * max (a x) 0 * W x) ≤
      (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2 / 2 + 2 * Λ ^ 2 * s.indicator Sf x := by
    intro x
    by_cases hax : 0 < a x
    · rw [max_eq_left hax.le, Set.indicator_of_mem (show x ∈ s from hax)]
      have hW := KVAux_swi.alg (fun j => fderiv ℝ a x (e j)) (fun i => fderiv ℝ h x (e i))
        (fun i j => G i j x) (fun i j => by rw [hG i j]; rfl)
      rw [← KVAux_swi.normsq, ← KVAux_swi.normsq] at hW
      have hΛ2 : ‖fderiv ℝ a x‖ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hΛ x) 2
      have hW' : W x ^ 2 ≤ Λ ^ 2 * ‖fderiv ℝ h x‖ ^ 2 * Sf x := by
        calc W x ^ 2 ≤ ‖fderiv ℝ a x‖ ^ 2 * ‖fderiv ℝ h x‖ ^ 2 * Sf x := hW
          _ ≤ Λ ^ 2 * ‖fderiv ℝ h x‖ ^ 2 * Sf x := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right hΛ2 (mul_nonneg (sq_nonneg _) (hS0 x))
      have := KVAux_swi.final_ineq (a x) (W x) ‖fderiv ℝ h x‖ (Sf x) Λ hax (hS0 x) hW'
      linarith
    · push Not at hax
      rw [max_eq_right hax]
      have : 0 ≤ s.indicator Sf x := Set.indicator_nonneg (fun y _ => hS0 y) x
      nlinarith [sq_nonneg Λ, mul_nonneg (sq_nonneg Λ) this]
  have hTi : Integrable (fun x => 2 * max (a x) 0 * W x) := by
    have := integrable_finset_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      integrable_finset_sum (Finset.univ : Finset (Fin n)) fun j _ => hT_int i j
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    exact hpt x
  have hmain : ∫ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2 ≤
      (∫ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2) / 2 + 2 * Λ ^ 2 * ∫ x in s, Sf x := by
    calc ∫ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2
        = ∫ x, -(2 * max (a x) 0 * W x) := by rw [hX, integral_neg]
      _ ≤ ∫ x, ((max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2 / 2 + 2 * Λ ^ 2 * s.indicator Sf x) :=
          integral_mono hTi.neg ((hQD_int.div_const 2).add (hind_int.const_mul _)) hb
      _ = (∫ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2) / 2 + 2 * Λ ^ 2 * ∫ x in s, Sf x := by
          rw [integral_add (hQD_int.div_const 2) (hind_int.const_mul _), integral_div,
            integral_const_mul, hY]
  linarith
