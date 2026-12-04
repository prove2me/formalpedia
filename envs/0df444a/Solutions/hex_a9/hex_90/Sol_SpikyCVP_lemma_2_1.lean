-- Prove2me | solution 1 for SpikyCVP.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:26:14.950327+00:00
-- url     : https://prove2.me/submissions/75360983-abb7-43e0-ac14-f01be1e43557

import Mathlib
import Definitions.hex_52.hex_5d.Def_PNormReg_Norms
import Definitions.hex_19.hex_2a.Def_SpikyCVP_latt
import Definitions.hex_73.hex_43.Def_DissolveCDF_sigmaMin

open PNormReg

lemma spiky21_l2Norm_eq {m : ℕ} (v : Fin m → ℝ) :
    l2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  rw [EuclideanSpace.norm_eq, l2Norm]
  simp [Real.norm_eq_abs, sq_abs]

lemma spiky21_err {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) (x : Fin k → ℝ) :
    l2Norm (E.mulVec x) ≤ Real.sqrt ((n : ℝ) * k) * ε * l2Norm x := by
  have key : ∑ i, (E.mulVec x) i ^ 2 ≤ ((n : ℝ) * k * ε ^ 2) * ∑ j, x j ^ 2 := by
    have hrow : ∀ i, (E.mulVec x) i ^ 2 ≤ ((k : ℝ) * ε ^ 2) * ∑ j, x j ^ 2 := by
      intro i
      have h1 : (E.mulVec x) i ^ 2 ≤ (∑ j, E i j ^ 2) * ∑ j, x j ^ 2 := by
        have h2 : (E.mulVec x) i = ∑ j, E i j * x j := rfl
        rw [h2]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have h3 : ∑ j, E i j ^ 2 ≤ (k : ℝ) * ε ^ 2 := by
        calc ∑ j, E i j ^ 2 ≤ ∑ _j : Fin k, ε ^ 2 := by
              apply Finset.sum_le_sum; intro j _
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2
          _ = (k : ℝ) * ε ^ 2 := by simp
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun j _ => sq_nonneg _))
    calc ∑ i, (E.mulVec x) i ^ 2 ≤ ∑ _i : Fin n, ((k : ℝ) * ε ^ 2) * ∑ j, x j ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by simp; ring
  rw [l2Norm, l2Norm]
  calc Real.sqrt (∑ i, (E.mulVec x) i ^ 2) ≤ Real.sqrt (((n : ℝ) * k * ε ^ 2) * ∑ j, x j ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε]

lemma spiky21_sigma_le {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin k)) :
    DissolveCDF.sigmaMin T * ‖v‖ ≤ ‖T v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hle : DissolveCDF.sigmaMin T ≤ ‖T (‖v‖⁻¹ • v)‖ := by
    unfold DissolveCDF.sigmaMin
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩ ⟨_, hmem, rfl⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm] at hle
  calc DissolveCDF.sigmaMin T * ‖v‖ ≤ (‖v‖⁻¹ * ‖T v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hle hpos.le
    _ = ‖T v‖ := by field_simp

lemma spiky21_sigma_pos {n k : ℕ} (hk : 0 < k)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : ∀ v, T v = 0 → v = 0) : 0 < DissolveCDF.sigmaMin T := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcomp : IsCompact ((fun ν => ‖T ν‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have hne : ((fun ν => ‖T ν‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1).Nonempty :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
  obtain ⟨ν, hν, heq⟩ := hcomp.sInf_mem hne
  unfold DissolveCDF.sigmaMin
  rw [← heq]
  apply norm_pos_iff.mpr
  intro h0
  have := hT ν h0
  rw [this, mem_sphere_zero_iff_norm, norm_zero] at hν
  exact zero_ne_one hν

lemma spiky21_mulVec_inj {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : LinearIndependent ℝ B.transpose) (g : Fin n → ℝ) (hg : B.mulVec g = 0) : g = 0 := by
  have hB' : LinearIndependent ℝ (fun i : Fin n => fun j : Fin m => B j i) := hB
  rw [Fintype.linearIndependent_iff] at hB'
  funext i
  refine hB' g ?_ i
  rw [← hg]
  funext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem solution {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hB : LinearIndependent ℝ B.transpose)
    (Bh : Matrix (Fin n) (Fin k) ℚ) (b : ℕ)
    (hb : ∀ i j, |B i j - (Bh i j : ℝ)| ≤ (2 : ℝ) ^ (-(b : ℤ))) (z : Fin k → ℤ) :
    l2Norm ((Bh.map fun q : ℚ => (q : ℝ)).mulVec (fun i => (z i : ℝ)) - B.mulVec (fun i => (z i : ℝ))) ≤
      Real.sqrt ((n : ℝ) * k) * (2 : ℝ) ^ (-(b : ℤ)) /
        DissolveCDF.sigmaMin (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) *
        l2Norm (B.mulVec (fun i => (z i : ℝ))) := by
  set x : Fin k → ℝ := fun i => (z i : ℝ)
  set T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)
  set c := Real.sqrt ((n : ℝ) * k) * (2 : ℝ) ^ (-(b : ℤ))
  have herr : l2Norm ((Bh.map fun q : ℚ => (q : ℝ)).mulVec x - B.mulVec x) ≤ c * l2Norm x := by
    rw [← Matrix.sub_mulVec]
    refine spiky21_err _ _ (by positivity) (fun i j => ?_) x
    simp only [Matrix.sub_apply, Matrix.map_apply]
    rw [abs_sub_comm]; exact hb i j
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : c = 0 := by simp [c]
    rw [this] at herr ⊢
    simpa using herr
  have hσ := spiky21_sigma_pos hk T (fun v hv => by
    have h1 : B.mulVec (WithLp.ofLp v) = 0 := by
      have := congrArg WithLp.ofLp hv
      simpa [T] using this
    have := spiky21_mulVec_inj B hB _ h1
    simpa using congrArg (WithLp.toLp 2) this)
  have hle : DissolveCDF.sigmaMin T * l2Norm x ≤ l2Norm (B.mulVec x) := by
    have := spiky21_sigma_le T (WithLp.toLp 2 x)
    rw [spiky21_l2Norm_eq x, spiky21_l2Norm_eq (B.mulVec x)]
    simpa [T] using this
  refine herr.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_assoc, mul_comm (l2Norm x)]
  exact mul_le_mul_of_nonneg_left hle (by positivity)
