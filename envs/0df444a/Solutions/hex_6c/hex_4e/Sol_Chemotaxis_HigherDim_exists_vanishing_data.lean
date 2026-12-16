-- Prove2me | solution 1 for Chemotaxis.HigherDim.exists_vanishing_data
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:48:18.852341+00:00
-- url     : https://prove2.me/submissions/b50f3596-e1d1-4ef7-a6fb-36375bcbed47

import Definitions.hex_6b.hex_a5.Def_Chemotaxis_HigherDim_ConcaveCap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter MeasureTheory
open Laplacian
open scoped Topology BigOperators
namespace Chemotaxis.HigherDim
noncomputable section
/-- A positive-part real power can be expressed using two powers of a square. -/
 lemma vdPosPowFormula (p t : ℝ) (hp : 5 ≤ p) :
    (max t 0) ^ p =
      ((t ^ (2 : ℕ)) ^ (p / 2) +
        t * (t ^ (2 : ℕ)) ^ ((p - 1) / 2)) / 2 := by
  by_cases ht : t = 0
  · subst t
    simp [Real.zero_rpow (show p ≠ 0 by linarith),
      Real.zero_rpow (show p / 2 ≠ 0 by linarith)]
  have ha : 0 < |t| := abs_pos.mpr ht
  have hs : t ^ (2 : ℕ) = |t| ^ (2 : ℕ) := by
    rw [sq_abs]
  have h₁ : (t ^ (2 : ℕ)) ^ (p / 2) = |t| ^ p := by
    rw [hs, ← Real.rpow_two |t|, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have h₂ : (t ^ (2 : ℕ)) ^ ((p - 1) / 2) = |t| ^ (p - 1) := by
    rw [hs, ← Real.rpow_two |t|, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have h₃ : |t| ^ p = |t| ^ (p - 1) * |t| := by
    calc
      |t| ^ p = |t| ^ ((p - 1) + 1) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add ha, Real.rpow_one]
  rw [h₁, h₂]
  by_cases h : 0 < t
  · rw [max_eq_left h.le, abs_of_pos h] at *
    rw [h₃]
    ring
  · have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
    rw [max_eq_right hn.le, Real.zero_rpow (show p ≠ 0 by linarith),
      h₃, abs_of_neg hn]
    ring
/-- Positive-part real powers of exponent at least five are twice smooth. -/
lemma vdPosPowCD {p : ℝ} (hp : 5 ≤ p) :
    ContDiff ℝ 2 (fun t : ℝ => (max t 0) ^ p) := by
  have hs : ContDiff ℝ 2 (fun t : ℝ => t ^ (2 : ℕ)) := by fun_prop
  have h₁ : ContDiff ℝ 2 (fun t : ℝ => (t ^ (2 : ℕ)) ^ (p / 2)) :=
    hs.rpow_const_of_le (by
      norm_num
      linarith only [hp])
  have h₂ : ContDiff ℝ 2
      (fun t : ℝ => (t ^ (2 : ℕ)) ^ ((p - 1) / 2)) :=
    hs.rpow_const_of_le (by
      norm_num
      linarith only [hp])
  have he : (fun t : ℝ => (max t 0) ^ p) =
      (fun t : ℝ => ((t ^ (2 : ℕ)) ^ (p / 2) +
        t * (t ^ (2 : ℕ)) ^ ((p - 1) / 2)) / 2) :=
    funext fun t => vdPosPowFormula p t hp
  rw [he]
  exact (h₁.add (contDiff_id.mul h₂)).div_const 2
/-- The cap weight is twice continuously differentiable. -/
lemma vdWeightCD {a d b : ℝ} {J : ℕ} (hJ : (5 : ℝ) ≤ J) :
    ContDiff ℝ 2 (vdWeight a d b J) := by
  have hs : ContDiff ℝ 2 (fun t : ℝ => t - a) := by fun_prop
  have h₁ : ContDiff ℝ 2 (fun t : ℝ => (max (t - a) 0) ^ J) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (vdPosPowCD (p := (J : ℝ)) hJ).comp hs
  have h₂ : ContDiff ℝ 2 (fun t : ℝ => (b - t) / (b - d)) := by fun_prop
  exact h₁.mul (Real.smoothTransition.contDiff.comp h₂)
/-- The cap weight is nonnegative everywhere. -/
lemma vdWeightNonneg (a d b : ℝ) (J : ℕ) (t : ℝ) :
    0 ≤ vdWeight a d b J t :=
  mul_nonneg (pow_nonneg (le_max_right _ _) _)
    (Real.smoothTransition.nonneg _)
/-- The cap weight vanishes on the left of its support. -/
lemma vdWeightLeft {a d b t : ℝ} {J : ℕ}
    (hJ : J ≠ 0) (ht : t ≤ a) : vdWeight a d b J t = 0 := by
  simp [vdWeight, max_eq_right (sub_nonpos.mpr ht), zero_pow hJ]
/-- The cap weight vanishes on the right of its support. -/
lemma vdWeightRight {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (ht : b ≤ t) : vdWeight a d b J t = 0 := by
  unfold vdWeight
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hdb.le))]
  ring
/-- The cap weight is strictly positive in the open transition interval. -/
lemma vdWeightPos {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (hat : a < t) (htb : t < b) :
    0 < vdWeight a d b J t := by
  unfold vdWeight
  rw [max_eq_left (sub_nonneg.mpr hat.le)]
  exact mul_pos (pow_pos (sub_pos.mpr hat) _)
    (Real.smoothTransition.pos_of_pos
      (div_pos (sub_pos.mpr htb) (sub_pos.mpr hdb)))
/-- Before the second transition starts the weight is exactly a truncated power. -/
lemma vdWeightNear {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (ht : t ≤ d) :
    vdWeight a d b J t = (max (t - a) 0) ^ J := by
  unfold vdWeight
  have hh : 1 ≤ (b - t) / (b - d) :=
    (le_div_iff₀ (sub_pos.mpr hdb)).2 (by linarith)
  rw [Real.smoothTransition.one_of_one_le hh, mul_one]
/-- Fundamental theorem of calculus for a continuous integrand. -/
 lemma vdIntDeriv {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (vdInt a f) (f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (μ := volume) a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
/-- A primitive of a continuously differentiable function is twice smooth. -/
lemma vdIntCD {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    ContDiff ℝ 2 (vdInt a f) := by
  have hd : ∀ t, HasDerivAt (vdInt a f) (f t) t :=
    fun t => vdIntDeriv hf.continuous a t
  have he : deriv (vdInt a f) = f := funext fun t => (hd t).deriv
  have hh : ContDiff ℝ (1 + 1) (vdInt a f) := by
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [he]
    exact hf
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by rw [one_add_one_eq_two]
  rw [h2]
  exact hh
/-- The primitive is zero below its lower endpoint when the integrand is zero there. -/
lemma vdIntLeft {a t : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ≤ a, f s = 0) (ht : t ≤ a) : vdInt a f t = 0 := by
  unfold vdInt
  calc
    (∫ s in a..t, f s) = (∫ _s in a..t, (0 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact hf s hs.2
    _ = 0 := by simp
/-- The primitive is constant after the integrand has become identically zero. -/
lemma vdIntRight {a b t : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hz : ∀ s, b ≤ s → f s = 0) (ht : b ≤ t) :
    vdInt a f t = vdInt a f b := by
  have he : (∫ s in b..t, f s) = 0 := by
    calc
      (∫ s in b..t, f s) = (∫ _s in b..t, (0 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact hz s hs.1
      _ = 0 := by simp
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (μ := volume) a b)
    (hf.intervalIntegrable (μ := volume) b t)
  simpa [vdInt, he] using hh.symm
/-- A continuous integrand positive on an initial open subinterval has positive primitive. -/
lemma vdIntPos {a b t : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hat : a < t) (hf : Continuous f)
    (hn : ∀ s, a ≤ s → 0 ≤ f s)
    (hp : ∀ s, a < s → s < b → 0 < f s) : 0 < vdInt a f t := by
  unfold vdInt
  refine intervalIntegral.integral_pos hat hf.continuousOn
    (fun s hs => hn s hs.1.le) ?_
  let s := (a + min b t) / 2
  have hmin : a < min b t := lt_min hab hat
  have hsa : a < s := by dsimp [s]; linarith
  have hsm : s < min b t := by dsimp [s]; linarith
  exact ⟨s, ⟨hsa.le, (hsm.trans_le (min_le_right _ _)).le⟩,
    hp s hsa (hsm.trans_le (min_le_left _ _))⟩
/-- For a nonnegative supported integrand its primitive never exceeds the total integral. -/
 lemma vdIntLeTotal {a b : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ s, 0 ≤ f s)
    (hl : ∀ s ≤ a, f s = 0) (hr : ∀ s, b ≤ s → f s = 0)
    (hZ : 0 < vdInt a f b) (t : ℝ) : vdInt a f t ≤ vdInt a f b := by
  by_cases hta : t ≤ a
  · rw [vdIntLeft hl hta]
    exact hZ.le
  by_cases htb : t ≤ b
  · have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (μ := volume) a t)
      (hf.intervalIntegrable (μ := volume) t b)
    have hn' := intervalIntegral.integral_nonneg_of_forall (μ := volume) htb hn
    change vdInt a f t + (∫ s in t..b, f s) = vdInt a f b at hh
    linarith
  · rw [vdIntRight (a := a) hf hr (le_of_not_ge htb)]
/-- The derivative of eta is minus the normalized cap weight. -/
lemma vdEtaDeriv {w : ℝ → ℝ} (hw : Continuous w) (a b t : ℝ) :
    HasDerivAt (vdEta a b w) (-w t / vdInt a w b) t := by
  have hh := (hasDerivAt_const t (1 : ℝ)).sub
    ((vdIntDeriv hw a t).div_const (vdInt a w b))
  unfold vdEta
  refine hh.congr_deriv ?_
  ring
/-- Differentiating the cap cancels the two weight terms. -/
lemma vdCapDeriv {w : ℝ → ℝ} (hw : Continuous w) (a b t : ℝ) :
    HasDerivAt (vdCap a b w) (vdEta a b w t) t := by
  have hm : Continuous (fun s : ℝ => s * w s) := continuous_id.mul hw
  have hh := ((hasDerivAt_id' t).mul (vdEtaDeriv hw a b t)).add
    ((vdIntDeriv hm a t).div_const (vdInt a w b))
  unfold vdCap
  refine hh.congr_deriv ?_
  ring
/-- The scalar cap is twice continuously differentiable. -/
lemma vdCapCD {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (a b : ℝ) :
    ContDiff ℝ 2 (vdCap a b w) := by
  have hI := vdIntCD hw a
  have hm : ContDiff ℝ 1 (fun s : ℝ => s * w s) := contDiff_id.mul hw
  have hP := vdIntCD hm a
  have hη : ContDiff ℝ 2 (vdEta a b w) :=
    contDiff_const.sub (hI.div_const (vdInt a w b))
  exact (contDiff_id.mul hη).add (hP.div_const (vdInt a w b))
/-- The cap agrees with its input on the entire left half-line. -/
lemma vdCapLeft {a b t : ℝ} {w : ℝ → ℝ}
    (hl : ∀ s ≤ a, w s = 0) (ht : t ≤ a) : vdCap a b w t = t := by
  have hI := vdIntLeft hl ht
  have hP : vdInt a (fun s => s * w s) t = 0 :=
    vdIntLeft (fun s hs => by rw [hl s hs, mul_zero]) ht
  simp [vdCap, vdEta, hI, hP]
/-- Eta equals one on the left half-line. -/
lemma vdEtaLeft {a b t : ℝ} {w : ℝ → ℝ}
    (hl : ∀ s ≤ a, w s = 0) (ht : t ≤ a) : vdEta a b w t = 1 := by
  simp [vdEta, vdIntLeft hl ht]
/-- The cap is constant after its weight's support ends. -/
lemma vdCapRight {a b t : ℝ} {w : ℝ → ℝ}
    (hw : Continuous w) (hr : ∀ s, b ≤ s → w s = 0)
    (hZ : 0 < vdInt a w b) (ht : b ≤ t) :
    vdCap a b w t = vdInt a (fun s => s * w s) b / vdInt a w b := by
  have hI := vdIntRight (a := a) hw hr ht
  have hm : Continuous (fun s : ℝ => s * w s) := continuous_id.mul hw
  have hP := vdIntRight (a := a) hm (fun s hs => by rw [hr s hs, mul_zero]) ht
  simp [vdCap, vdEta, hI, hP, hZ.ne']
/-- Nonnegativity of eta implies monotonicity of the cap. -/
lemma vdCapMono {a b : ℝ} {w : ℝ → ℝ}
    (hw : Continuous w) (hn : ∀ s, 0 ≤ w s)
    (hl : ∀ s ≤ a, w s = 0) (hr : ∀ s, b ≤ s → w s = 0)
    (hZ : 0 < vdInt a w b) : Monotone (vdCap a b w) := by
  apply monotone_of_deriv_nonneg (fun t => (vdCapDeriv hw a b t).differentiableAt)
  intro t
  rw [(vdCapDeriv hw a b t).deriv, vdEta]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hZ).2
  simpa using vdIntLeTotal hw hn hl hr hZ t
/-- The polynomial primitive of a shifted natural power. -/
 lemma vdPrimPow (j : ℕ) (a s : ℝ) :
    HasDerivAt (fun t : ℝ => (t - a) ^ (j + 1) / ((j : ℝ) + 1))
      ((s - a) ^ j) s := by
  have hz : HasDerivAt (fun t : ℝ => t - a) 1 s := by
    refine ((hasDerivAt_id' s).sub (hasDerivAt_const s a)).congr_deriv ?_
    norm_num
  have hh := (hz.pow (j + 1)).div_const ((j : ℝ) + 1)
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  refine hh.congr_deriv ?_
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_num
  have hexp : j + 1 - 1 = j := by omega
  change (((j + 1 : ℕ) : ℝ) * (s - a) ^ (j + 1 - 1) * 1) /
      ((j : ℝ) + 1) = (s - a) ^ j
  rw [hcast, hexp, mul_one, mul_div_cancel_left₀ _ hj]
/-- The integrated moment has an exact truncated-power factor near the left interface. -/
lemma vdMomentNear {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (hJ : J ≠ 0)
    (hw : Continuous (vdWeight a d b J)) (ht : t ≤ d) :
    vdInt a (fun s => s * vdWeight a d b J s) t =
      (max (t - a) 0) ^ J *
        (a * (t - a) / ((J : ℝ) + 1) +
          (t - a) ^ (2 : ℕ) / (((J + 1 : ℕ) : ℝ) + 1)) := by
  by_cases hta : t ≤ a
  · have hz : vdInt a (fun s => s * vdWeight a d b J s) t = 0 :=
      vdIntLeft (fun s hs => by rw [vdWeightLeft hJ hs, mul_zero]) hta
    rw [hz, max_eq_right (sub_nonpos.mpr hta), zero_pow hJ, zero_mul]
  · have hat : a ≤ t := le_of_lt (lt_of_not_ge hta)
    let B : ℝ → ℝ := fun s =>
      a * ((s - a) ^ (J + 1) / ((J : ℝ) + 1)) +
        (s - a) ^ ((J + 1) + 1) / (((J + 1 : ℕ) : ℝ) + 1)
    have hd : ∀ s ∈ uIcc a t,
        HasDerivAt B (s * vdWeight a d b J s) s := by
      intro s hs
      rw [uIcc_of_le hat] at hs
      have hh := ((vdPrimPow J a s).const_mul a).add (vdPrimPow (J + 1) a s)
      have he : a * (s - a) ^ J + (s - a) ^ (J + 1) =
          s * vdWeight a d b J s := by
        rw [vdWeightNear hdb (hs.2.trans ht), max_eq_left (sub_nonneg.mpr hs.1),
          pow_succ]
        ring
      rw [← he]
      exact hh
    have hm : Continuous (fun s : ℝ => s * vdWeight a d b J s) :=
      continuous_id.mul hw
    have hBa : B a = 0 := by
      simp [B]
    unfold vdInt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hm.intervalIntegrable (μ := volume) a t),
      hBa, sub_zero, max_eq_left (sub_nonneg.mpr hat)]
    dsimp [B]
    simp only [pow_add, pow_one]
    ring
end
end Chemotaxis.HigherDim
end

section
open Set Filter MeasureTheory
open Laplacian
open scoped Topology BigOperators
namespace Chemotaxis.HigherDim
noncomputable section
/-- The coordinate orthonormal basis. -/
 def vdBasis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  EuclideanSpace.basisFun (Fin n) ℝ
/-- A coordinate of the coordinate orthonormal basis. -/
 lemma vdBasisCoord {n : ℕ} (i j : Fin n) :
    (vdBasis n j : EuclideanSpace ℝ (Fin n)) i = if i = j then 1 else 0 := by
  rw [vdBasis, EuclideanSpace.basisFun_apply]
  simp
/-- A scaled, centered coordinate is smooth. -/
 lemma vdCoordCD {n : ℕ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => k * (x i - x₀ i)) := by
  have hi : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => x i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (hi.sub contDiff_const)
/-- The derivative of a scaled, centered coordinate is its coordinate projection. -/
 lemma vdCoordDeriv {n : ℕ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => k * (y i - x₀ i))
      (k • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have hi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  refine ((hi.sub (hasFDerivAt_const (x₀ i) x)).const_mul k).congr_fderiv ?_
  rw [sub_zero]
/-- The normalized finite cosh potential. -/
 def vdH {n : ℕ} (k : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Real.cosh (k * (x i - x₀ i))
/-- A coordinate derivative of the finite cosh potential. -/
 def vdCoeff {n : ℕ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((1 / (n : ℝ)) * k) * Real.sinh (k * (x i - x₀ i))
/-- The cosh potential is twice smooth. -/
 lemma vdHCD {n : ℕ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (vdH k x₀) := by
  unfold vdH
  exact contDiff_const.mul (ContDiff.sum fun i _ =>
    Real.contDiff_cosh.comp (vdCoordCD k x₀ i))
/-- Its coordinate derivatives are themselves twice smooth. -/
 lemma vdCoeffCD {n : ℕ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ContDiff ℝ 2 (vdCoeff k x₀ i) := by
  exact contDiff_const.mul (Real.contDiff_sinh.comp (vdCoordCD k x₀ i))
/-- Evaluate the first Fréchet derivative of the cosh potential on any direction. -/
 lemma vdHDerivApply {n : ℕ} (k : ℝ) (x₀ x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (vdH k x₀) x v =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.sinh (k * (x i - x₀ i)) * (k * v i) := by
  have hd (i : Fin n) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => Real.cosh (k * (y i - x₀ i)))
      (Real.sinh (k * (x i - x₀ i)) •
        (k • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) x :=
    (vdCoordDeriv k x₀ i x).cosh
  have hs : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, Real.cosh (k * (y i - x₀ i)))
      (∑ i : Fin n, Real.sinh (k * (x i - x₀ i)) •
        (k • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) x := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact hd i
  unfold vdH
  rw [(hs.const_mul (1 / (n : ℝ))).fderiv]
  simp [smul_eq_mul]
/-- Evaluation on a basis vector selects precisely the corresponding coefficient. -/
 lemma vdHDerivBasis {n : ℕ} (k : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderiv ℝ (vdH k x₀) x (vdBasis n j) = vdCoeff k x₀ j x := by
  rw [vdHDerivApply]
  simp_rw [vdBasisCoord]
  rw [Finset.sum_eq_single j]
  · simp [vdCoeff]
    ring
  · intro i _ hij
    simp [hij]
  · simp
/-- A twice smooth function has differentiable first Fréchet derivative. -/
 lemma vdDerivDifferentiable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) : Differentiable ℝ (fderiv ℝ f) := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by rw [one_add_one_eq_two]
  have h₂ : ContDiff ℝ (1 + 1) f := by
    rw [← h2]
    exact hf
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp h₂).2.2
  exact h₁.differentiable (by norm_num)
/-- The Laplacian is the sum of second directional derivatives in the coordinate basis. -/
 lemma vdLapDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    Δ f x = ∑ i : Fin n,
      fderiv ℝ (fun y => fderiv ℝ f y (vdBasis n i)) x (vdBasis n i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (vdBasis n)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := vdDerivDifferentiable hf x
  have hv : DifferentiableAt ℝ
      (fun _ : EuclideanSpace ℝ (Fin n) => vdBasis n i) x := by fun_prop
  rw [fderiv_clm_apply hd hv]
  simp
/-- The cosh potential solves the homogeneous Helmholtz equation. -/
 lemma vdHLap {n : ℕ} (k : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (vdH k x₀) x = k ^ (2 : ℕ) * vdH k x₀ x := by
  rw [vdLapDir _ (vdHCD k x₀)]
  have he (i : Fin n) :
      (fun y => fderiv ℝ (vdH k x₀) y (vdBasis n i)) = vdCoeff k x₀ i :=
    funext fun y => vdHDerivBasis k x₀ y i
  simp_rw [he]
  have hd (i : Fin n) : fderiv ℝ (vdCoeff k x₀ i) x (vdBasis n i) =
      ((1 / (n : ℝ)) * k ^ (2 : ℕ)) * Real.cosh (k * (x i - x₀ i)) := by
    unfold vdCoeff
    rw [((vdCoordDeriv k x₀ i x).sinh.const_mul ((1 / (n : ℝ)) * k)).fderiv]
    simp [vdBasis, smul_eq_mul]
    ring
  simp_rw [hd, ← Finset.mul_sum]
  unfold vdH
  ring
/-- The normalized potential equals one at its center. -/
 lemma vdHCenter {n : ℕ} (hn : 0 < n) (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    vdH k x₀ x₀ = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [vdH, hn', nsmul_eq_mul]
/-- The first derivative of the potential vanishes at its center. -/
 lemma vdHCenterDeriv {n : ℕ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (vdH k x₀) x₀ = 0 := by
  ext v
  simp [vdHDerivApply]
/-- The hyperbolic sine grows at least as quickly as its argument in absolute value. -/
 lemma vdSinhMul (t : ℝ) : t ^ (2 : ℕ) ≤ Real.sinh t * t := by
  by_cases ht : 0 ≤ t
  · have h := Real.self_le_sinh_iff.mpr ht
    nlinarith [mul_nonneg (sub_nonneg.mpr h) ht]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have h := Real.sinh_le_self_iff.mpr ht'
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr ht')]
/-- The square of sinh dominates the square of its argument. -/
 lemma vdSinhSq (t : ℝ) : t ^ (2 : ℕ) ≤ Real.sinh t ^ (2 : ℕ) := by
  nlinarith [vdSinhMul t, sq_nonneg (Real.sinh t - t)]
/-- The cosh function has the global quadratic lower bound. -/
 lemma vdCoshLower (t : ℝ) : 1 + t ^ (2 : ℕ) / 2 ≤ Real.cosh t := by
  have he := Real.cosh_two_mul (t / 2)
  have ht : 2 * (t / 2) = t := by ring
  rw [ht, Real.cosh_sq] at he
  nlinarith [vdSinhSq (t / 2)]
/-- The potential has the required global quadratic coercivity estimate. -/
 lemma vdHLower {n : ℕ} (hn : 0 < n) (k : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    1 + ((1 / (n : ℝ)) * k ^ (2 : ℕ)) * ‖x - x₀‖ ^ (2 : ℕ) / 2
      ≤ vdH k x₀ x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : (∑ i : Fin n, (1 + (k * (x i - x₀ i)) ^ (2 : ℕ) / 2)) ≤
      ∑ i : Fin n, Real.cosh (k * (x i - x₀ i)) :=
    Finset.sum_le_sum fun i _ => vdCoshLower (k * (x i - x₀ i))
  have he : (∑ i : Fin n, (1 + (k * (x i - x₀ i)) ^ (2 : ℕ) / 2)) =
      (n : ℝ) + (k ^ (2 : ℕ) / 2) * ‖x - x₀‖ ^ (2 : ℕ) := by
    rw [Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [PiLp.sub_apply]
    ring
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 / (n : ℝ) by positivity)
  rw [he] at hh
  calc
    _ = (1 / (n : ℝ)) * ((n : ℝ) +
        (k ^ (2 : ℕ) / 2) * ‖x - x₀‖ ^ (2 : ℕ)) := by
      rw [mul_add, one_div_mul_cancel hn'.ne']
      ring
    _ ≤ vdH k x₀ x := hh
/-- The radial first derivative has a global quadratic lower bound. -/
 lemma vdHOutward {n : ℕ} (k : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    ((1 / (n : ℝ)) * k ^ (2 : ℕ)) * ‖x - x₀‖ ^ (2 : ℕ) ≤
      inner ℝ (gradient (vdH k x₀) x) (x - x₀) := by
  rw [inner_gradient_left, vdHDerivApply]
  have hs : (∑ i : Fin n, (k * (x i - x₀ i)) ^ (2 : ℕ)) ≤
      ∑ i : Fin n, Real.sinh (k * (x i - x₀ i)) * (k * (x - x₀) i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [PiLp.sub_apply]
    exact vdSinhMul _
  have he : (∑ i : Fin n, (k * (x i - x₀ i)) ^ (2 : ℕ)) =
      k ^ (2 : ℕ) * ‖x - x₀‖ ^ (2 : ℕ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [PiLp.sub_apply]
    ring
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 / (n : ℝ) by positivity)
  rw [he] at hh
  simpa only [mul_assoc] using hh
/-- The squared coordinate derivatives of the cosh potential. -/
 def vdT {n : ℕ} (k : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (vdCoeff k x₀ i x) ^ (2 : ℕ)
/-- The squared coordinate derivative sum is twice smooth. -/
 lemma vdTCD {n : ℕ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (vdT k x₀) := by
  exact ContDiff.sum fun i _ => (vdCoeffCD k x₀ i).pow 2
/-- The squared coordinate derivative sum is nonnegative. -/
 lemma vdTNonneg {n : ℕ} (k : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : 0 ≤ vdT k x₀ x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (vdCoeff k x₀ i x)
/-- Away from the center at least one coordinate derivative is nonzero. -/
 lemma vdTPos {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : 0 < k)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x₀) : 0 < vdT k x₀ x := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : ∃ i : Fin n, x i ≠ x₀ i := by
    by_contra! hh
    apply hx
    ext i
    exact hh i
  obtain ⟨i, hi⟩ := he
  have hz : k * (x i - x₀ i) ≠ 0 := mul_ne_zero hk.ne' (sub_ne_zero.mpr hi)
  have hc : vdCoeff k x₀ i x ≠ 0 := by
    unfold vdCoeff
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero hn'.ne') hk.ne')
      (Real.sinh_ne_zero.mpr hz)
  apply Finset.sum_pos' (fun j _ => sq_nonneg (vdCoeff k x₀ j x))
  exact ⟨i, Finset.mem_univ _, by positivity⟩
/-- First derivative of a scalar composition with its derivative specified. -/
 lemma vdCompDeriv {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ} {C η : ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (hC : ∀ t, HasDerivAt C (η t) t) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => C (H y)) x = η (H x) • fderiv ℝ H x :=
  ((hC (H x)).comp_hasFDerivAt x
    ((hH.differentiable (by norm_num) x).hasFDerivAt)).fderiv
/-- The Laplacian chain rule in a form with the sum of squared coordinate derivatives. -/
 lemma vdCompLap {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ} {C η D : ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (hC : ContDiff ℝ 2 C)
    (hC' : ∀ t, HasDerivAt C (η t) t)
    (hη' : ∀ t, HasDerivAt η (D t) t) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y => C (H y)) x = η (H x) * Δ H x +
      D (H x) * ∑ i : Fin n, (fderiv ℝ H x (vdBasis n i)) ^ (2 : ℕ) := by
  have hCH : ContDiff ℝ 2 (fun y => C (H y)) := hC.comp hH
  rw [vdLapDir (fun y => C (H y)) hCH x, vdLapDir H hH x]
  have he (i : Fin n) : fderiv ℝ
      (fun y => fderiv ℝ (fun z => C (H z)) y (vdBasis n i)) x (vdBasis n i) =
      η (H x) * fderiv ℝ (fun y => fderiv ℝ H y (vdBasis n i)) x (vdBasis n i) +
        D (H x) * (fderiv ℝ H x (vdBasis n i)) ^ (2 : ℕ) := by
    have heq : (fun y => fderiv ℝ (fun z => C (H z)) y (vdBasis n i)) =
        (fun y => η (H y) * fderiv ℝ H y (vdBasis n i)) := by
      funext y
      rw [vdCompDeriv hH hC' y]
      simp [smul_eq_mul]
    rw [heq]
    have hd₁ : HasFDerivAt (fun y => η (H y))
        (D (H x) • fderiv ℝ H x) x :=
      (hη' (H x)).comp_hasFDerivAt x
        ((hH.differentiable (by norm_num) x).hasFDerivAt)
    have hd₂ : DifferentiableAt ℝ (fun y => fderiv ℝ H y (vdBasis n i)) x :=
      (vdDerivDifferentiable hH x).clm_apply (by fun_prop)
    have hprod : fderiv ℝ (fun y => η (H y) * fderiv ℝ H y (vdBasis n i)) x =
        η (H x) • fderiv ℝ (fun y => fderiv ℝ H y (vdBasis n i)) x +
          (fderiv ℝ H x (vdBasis n i)) • (D (H x) • fderiv ℝ H x) :=
      (hd₁.mul hd₂.hasFDerivAt).fderiv
    rw [hprod]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
/-- A nonnegative source with a positive local factor admits sufficiently regular powers. -/
 lemma vdRootCD {n : ℕ} {H F Q : EuclideanSpace ℝ (Fin n) → ℝ} {a d p : ℝ} {J : ℕ}
    (had : a < d) (hp : 0 < p) (hJp : (5 : ℝ) ≤ (J : ℝ) * p)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hQ : ContDiff ℝ 2 Q)
    (hz : ∀ x, H x ≤ a → F x = 0) (hpos : ∀ x, a < H x → 0 < F x)
    (hq : ∀ x, H x = a → 0 < Q x)
    (hfac : ∀ x, H x < d → F x = (max (H x - a) 0) ^ J * Q x) :
    ContDiff ℝ 2 (fun x => F x ^ p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy (H x) a with hlt | he | hgt
  · have hn : {y | H y < a} ∈ 𝓝 x :=
      (isOpen_lt hH.continuous continuous_const).mem_nhds hlt
    have heq : (fun y => F y ^ p) =ᶠ[𝓝 x] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := by
      filter_upwards [hn] with y hy
      change H y < a at hy
      rw [hz y hy.le, Real.zero_rpow hp.ne']
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hxd : H x < d := by
      rw [he]
      exact had
    have hdn : {y | H y < d} ∈ 𝓝 x :=
      (isOpen_lt hH.continuous continuous_const).mem_nhds hxd
    have hqn : {y | 0 < Q y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hQ.continuous).mem_nhds (hq x he)
    have heq : (fun y => F y ^ p) =ᶠ[𝓝 x]
        (fun y => (max (H y - a) 0) ^ ((J : ℝ) * p) * Q y ^ p) := by
      filter_upwards [hdn, hqn] with y hy hqy
      change H y < d at hy
      change 0 < Q y at hqy
      rw [hfac y hy, Real.mul_rpow (pow_nonneg (le_max_right _ _) _) hqy.le,
        ← Real.rpow_natCast (max (H y - a) 0) J,
        ← Real.rpow_mul (le_max_right (H y - a) 0)]
    have hshift : ContDiff ℝ 2 (fun y => H y - a) :=
      hH.sub contDiff_const
    have h₁ : ContDiff ℝ 2 (fun y => (max (H y - a) 0) ^ ((J : ℝ) * p)) :=
      (vdPosPowCD hJp).comp hshift
    have h₂ : ContDiffAt ℝ 2 (fun y => Q y ^ p) x :=
      hQ.contDiffAt.rpow_const_of_ne (hq x he).ne'
    exact (h₁.contDiffAt.mul h₂).congr_of_eventuallyEq heq
  · exact hF.contDiffAt.rpow_const_of_ne (hpos x hgt).ne'
/-- Compact support of the derivative of the power yields the weighted derivative estimate. -/
 lemma vdWeightedBound {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {m g₁ : ℝ} (hm : 0 < m) (hK : IsCompact K) (hne : K.Nonempty)
    (hg : ContDiff ℝ 2 g) (hgm : ContDiff ℝ 1 (fun x => g x ^ m))
    (hgn : ∀ x, 0 ≤ g x) (hconst : ∀ x, x ∉ K → g x = g₁) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - m) := by
  have hc : Continuous (fun x => ‖fderiv ℝ (fun y => g y ^ m) x‖) :=
    (hgm.continuous_fderiv (by norm_num)).norm
  obtain ⟨z, _, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  let M := ‖fderiv ℝ (fun y => g y ^ m) z‖
  have hM : 0 ≤ M := norm_nonneg _
  refine ⟨M / m, div_nonneg hM hm.le, ?_⟩
  intro x
  by_cases hxK : x ∈ K
  · by_cases hx0 : g x = 0
    · have hmin : IsLocalMin g x := by
        change ∀ᶠ y in 𝓝 x, g x ≤ g y
        exact Filter.Eventually.of_forall fun y => by rw [hx0]; exact hgn y
      rw [hmin.fderiv_eq_zero, norm_zero]
      exact mul_nonneg (div_nonneg hM hm.le) (Real.rpow_nonneg (hgn x) _)
    · have hp : 0 < g x := lt_of_le_of_ne (hgn x) (Ne.symm hx0)
      have hd := (((hg.differentiable (by norm_num) x).hasFDerivAt).rpow_const
        (p := m) (Or.inl hx0)).fderiv
      have hb : ‖fderiv ℝ (fun y => g y ^ m) x‖ ≤ M :=
        isMaxOn_iff.mp hmax x hxK
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hm.le (Real.rpow_nonneg hp.le _))] at hb
      have he : g x ^ (m - 1) * g x ^ (1 - m) = 1 := by
        rw [← Real.rpow_add hp, show (m - 1) + (1 - m) = 0 by ring, Real.rpow_zero]
      have hh := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le (1 - m))
      have hle : m * ‖fderiv ℝ g x‖ ≤ M * g x ^ (1 - m) := by
        calc
          m * ‖fderiv ℝ g x‖ =
              (m * g x ^ (m - 1) * ‖fderiv ℝ g x‖) * g x ^ (1 - m) := by
                calc
                  _ = (m * ‖fderiv ℝ g x‖) *
                      (g x ^ (m - 1) * g x ^ (1 - m)) := by rw [he, mul_one]
                  _ = _ := by ring
          _ ≤ _ := hh
      calc
        ‖fderiv ℝ g x‖ ≤ (M * g x ^ (1 - m)) / m :=
          (le_div_iff₀ hm).2 (by simpa only [mul_comm] using hle)
        _ = (M / m) * g x ^ (1 - m) := by ring
  · have hn : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hxK
    have he : g =ᶠ[𝓝 x] (fun _ => g₁) := by
      filter_upwards [hn] with y hy
      exact hconst y hy
    have hzero : fderiv ℝ g x = 0 := by
      calc
        fderiv ℝ g x = fderiv ℝ (fun _ => g₁) x := he.fderiv_eq
        _ = 0 := (hasFDerivAt_const (𝕜 := ℝ) g₁ x).fderiv
    rw [hzero, norm_zero]
    exact mul_nonneg (div_nonneg hM hm.le) (Real.rpow_nonneg (hgn x) _)
end
end Chemotaxis.HigherDim
end

open Set Filter MeasureTheory
open Laplacian
open scoped Topology BigOperators
open Chemotaxis
open Chemotaxis.HigherDim

theorem solution {n : ℕ} (hn : 0 < n) {μ ν γ m : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hγ : 0 < γ)
    (hm : 0 < m) (hm1 : m < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ (V g : EuclideanSpace ℝ (Fin n) → ℝ) (r c A : ℝ)
      (K : Set (EuclideanSpace ℝ (Fin n))) (v₁ g₁ : ℝ),
      0 < r ∧ 0 < c ∧ 0 ≤ A ∧ 0 < g₁ ∧ IsCompact K ∧ K ⊆ Ω ∧
      Metric.closedBall x₀ r ⊆ K ∧
      ContDiff ℝ 2 V ∧ ContDiff ℝ 2 g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, 1 ≤ V x) ∧
      (∀ x, x ∉ K → V x = v₁ ∧ g x = g₁) ∧
      (∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - m)) ∧
      (∀ x ∈ Metric.closedBall x₀ r, g x = 0) ∧
      (∀ x, μ * V x - Δ V x = ν * g x ^ γ) ∧
      V x₀ = 1 ∧ fderiv ℝ V x₀ = 0 ∧
      ∀ x ∈ Metric.closedBall x₀ r,
        c * ‖x - x₀‖ ^ 2 ≤ inner ℝ (gradient V x) (x - x₀) := by
  classical
  obtain ⟨R', hR', hsub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let R := R' / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let K := Metric.closedBall x₀ R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ Ω := (Metric.closedBall_subset_ball (by dsimp [R]; linarith)).trans hsub
  have hKne : K.Nonempty := ⟨x₀, Metric.mem_closedBall_self hR.le⟩
  let k := Real.sqrt μ
  have hk : 0 < k := Real.sqrt_pos.2 hμ
  have hk₂ : k ^ (2 : ℕ) = μ := Real.sq_sqrt hμ.le
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := (1 / (n : ℝ)) * k ^ (2 : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  let H := vdH k x₀
  let T := vdT k x₀
  have hH : ContDiff ℝ 2 H := vdHCD k x₀
  have hT : ContDiff ℝ 2 T := vdTCD k x₀
  have hTn : ∀ x, 0 ≤ T x := vdTNonneg k x₀
  have hH₀ : H x₀ = 1 := vdHCenter hn k x₀
  have hHder₀ : fderiv ℝ H x₀ = 0 := vdHCenterDeriv k x₀
  have hHlap (x : EuclideanSpace ℝ (Fin n)) : Δ H x = μ * H x := by
    change Δ (vdH k x₀) x = μ * vdH k x₀ x
    rw [vdHLap, hk₂]
  have hHlo (x : EuclideanSpace ℝ (Fin n)) : 1 + c * ‖x - x₀‖ ^ (2 : ℕ) / 2 ≤ H x :=
    vdHLower hn k x₀ x
  have hHone (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ H x :=
    le_trans (by have := mul_nonneg hc.le (sq_nonneg ‖x - x₀‖); linarith) (hHlo x)
  let a := 1 + c * R ^ (2 : ℕ) / 4
  let b := 1 + c * R ^ (2 : ℕ) / 3
  let d := (a + b) / 2
  have hcr : 0 < c * R ^ (2 : ℕ) := by positivity
  have ha : 1 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have had : a < d := by dsimp [d]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  have hHout (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ K) : b ≤ H x := by
    have hdist : R ≤ ‖x - x₀‖ := by
      change x ∉ Metric.closedBall x₀ R at hx
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx.le
    have hs : R ^ (2 : ℕ) ≤ ‖x - x₀‖ ^ (2 : ℕ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdist)
        (show 0 ≤ ‖x - x₀‖ + R by positivity)]
    have hh := mul_le_mul_of_nonneg_left hs hc.le
    have hlo := hHlo x
    dsimp [b]
    linarith
  have hOpen : IsOpen {x : EuclideanSpace ℝ (Fin n) | H x < a} :=
    isOpen_lt hH.continuous continuous_const
  obtain ⟨δ, hδ, hδsub⟩ :=
    Metric.isOpen_iff.mp hOpen x₀ (show H x₀ < a by rw [hH₀]; exact ha)
  let r := min (δ / 2) R
  have hr : 0 < r := lt_min (by positivity) hR
  have hrR : r ≤ R := min_le_right _ _
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrH (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall x₀ r) : H x < a :=
    hδsub (Metric.closedBall_subset_ball hrδ hx)
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (5 : ℝ) (max (5 * γ) (5 * γ / m)))
  have hJ5 : (5 : ℝ) < J := (le_max_left _ _).trans_lt hJ
  have hJm : 5 * γ / m < (J : ℝ) :=
    ((le_max_right (5 * γ) (5 * γ / m)).trans (le_max_right _ _)).trans_lt hJ
  have hγm : 5 * γ < 5 * γ / m := by
    apply (lt_div_iff₀ hm).2
    have hmul := mul_lt_mul_of_pos_left hm1 (show 0 < 5 * γ by positivity)
    simpa only [mul_one] using hmul
  have hJγ : 5 * γ < (J : ℝ) := hγm.trans hJm
  have hJn : J ≠ 0 := by
    intro he
    norm_num [he] at hJ5
  have hp : 0 < 1 / γ := by positivity
  have hpm : 0 < (1 / γ) * m := mul_pos hp hm
  have hpJ : (5 : ℝ) ≤ (J : ℝ) * (1 / γ) := by
    have hh := (lt_div_iff₀ hγ).2 hJγ
    rw [mul_one_div]
    exact hh.le
  have hpmJ : (5 : ℝ) ≤ (J : ℝ) * ((1 / γ) * m) := by
    have hh := (lt_div_iff₀ hγ).2 ((div_lt_iff₀ hm).1 hJm)
    calc
      (5 : ℝ) ≤ ((J : ℝ) * m) / γ := hh.le
      _ = (J : ℝ) * ((1 / γ) * m) := by ring
  let w := vdWeight a d b J
  have hw₂ : ContDiff ℝ 2 w := vdWeightCD hJ5.le
  have hw₁ : ContDiff ℝ 1 w := hw₂.of_le (by norm_num)
  have hw := hw₂.continuous
  have hwn : ∀ s, 0 ≤ w s := vdWeightNonneg a d b J
  have hwl : ∀ s ≤ a, w s = 0 := fun s hs => vdWeightLeft hJn hs
  have hwr : ∀ s, b ≤ s → w s = 0 := fun s hs => vdWeightRight hdb hs
  have hwp : ∀ s, a < s → s < b → 0 < w s := fun s hs ht => vdWeightPos hdb hs ht
  let P := vdInt a (fun s => s * w s)
  let Z := vdInt a w b
  have hZ : 0 < Z := vdIntPos hab hab hw (fun s _ => hwn s) hwp
  have hmoment : ContDiff ℝ 1 (fun s : ℝ => s * w s) := contDiff_id.mul hw₁
  have hP : ContDiff ℝ 2 P := vdIntCD hmoment a
  have hPl (t : ℝ) (ht : t ≤ a) : P t = 0 :=
    vdIntLeft (fun s hs => by rw [hwl s hs, mul_zero]) ht
  have hPr (t : ℝ) (ht : b ≤ t) : P t = P b :=
    vdIntRight (a := a) hmoment.continuous (fun s hs => by rw [hwr s hs, mul_zero]) ht
  have hPp (t : ℝ) (ht : a < t) : 0 < P t :=
    vdIntPos hab ht hmoment.continuous
      (fun s hs => mul_nonneg (by linarith) (hwn s))
      (fun s hs hsb => mul_pos (by linarith) (hwp s hs hsb))
  have hPn (t : ℝ) : 0 ≤ P t := by
    rcases le_or_gt t a with ht | ht
    · rw [hPl t ht]
    · exact (hPp t ht).le
  let C := vdCap a b w
  let V := fun x : EuclideanSpace ℝ (Fin n) => C (H x)
  let F := fun x : EuclideanSpace ℝ (Fin n) => (μ * P (H x) + w (H x) * T x) / (ν * Z)
  let Q := fun x : EuclideanSpace ℝ (Fin n) =>
    (μ * (a * (H x - a) / ((J : ℝ) + 1) +
      (H x - a) ^ (2 : ℕ) / (((J + 1 : ℕ) : ℝ) + 1)) + T x) / (ν * Z)
  have hC : ContDiff ℝ 2 C := vdCapCD hw₁ a b
  have hV : ContDiff ℝ 2 V := hC.comp hH
  have hF : ContDiff ℝ 2 F := by
    have hPH : ContDiff ℝ 2 (fun x => P (H x)) := hP.comp hH
    have hwH : ContDiff ℝ 2 (fun x => w (H x)) := hw₂.comp hH
    exact ((contDiff_const.mul hPH).add (hwH.mul hT)).div_const (ν * Z)
  have hQ : ContDiff ℝ 2 Q := by
    have hshift : ContDiff ℝ 2 (fun x => H x - a) := hH.sub contDiff_const
    have hlin : ContDiff ℝ 2 (fun x => a * (H x - a) / ((J : ℝ) + 1)) :=
      (contDiff_const.mul hshift).div_const ((J : ℝ) + 1)
    have hquad : ContDiff ℝ 2
        (fun x => (H x - a) ^ (2 : ℕ) / (((J + 1 : ℕ) : ℝ) + 1)) :=
      (hshift.pow 2).div_const (((J + 1 : ℕ) : ℝ) + 1)
    exact ((contDiff_const.mul (hlin.add hquad)).add hT).div_const (ν * Z)
  have hFn (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ F x := by
    exact div_nonneg (add_nonneg (mul_nonneg hμ.le (hPn (H x)))
      (mul_nonneg (hwn (H x)) (hTn x))) (mul_nonneg hν.le hZ.le)
  have hFl (x : EuclideanSpace ℝ (Fin n)) (hx : H x ≤ a) : F x = 0 := by
    simp [F, hPl _ hx, hwl _ hx]
  have hFp (x : EuclideanSpace ℝ (Fin n)) (hx : a < H x) : 0 < F x := by
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hμ (hPp _ hx))
      (mul_nonneg (hwn _) (hTn x))) (mul_pos hν hZ)
  have hQp (x : EuclideanSpace ℝ (Fin n)) (hx : H x = a) : 0 < Q x := by
    have hne : x ≠ x₀ := by
      intro he
      subst x
      rw [hH₀] at hx
      linarith
    have ht : 0 < T x := vdTPos hn hk hne
    simpa [Q, hx] using div_pos ht (mul_pos hν hZ)
  have hfac (x : EuclideanSpace ℝ (Fin n)) (hx : H x < d) :
      F x = (max (H x - a) 0) ^ J * Q x := by
    have h₁ : P (H x) = (max (H x - a) 0) ^ J *
        (a * (H x - a) / ((J : ℝ) + 1) +
          (H x - a) ^ (2 : ℕ) / (((J + 1 : ℕ) : ℝ) + 1)) :=
      vdMomentNear hdb hJn hw hx.le
    have h₂ : w (H x) = (max (H x - a) 0) ^ J :=
      vdWeightNear hdb hx.le
    dsimp only [F, Q]
    rw [h₁, h₂]
    ring
  let g := fun x => F x ^ (1 / γ)
  have hg : ContDiff ℝ 2 g :=
    vdRootCD had hp hpJ hH hF hQ hFl hFp hQp hfac
  have hgm₂ : ContDiff ℝ 2 (fun x => F x ^ ((1 / γ) * m)) :=
    vdRootCD had hpm hpmJ hH hF hQ hFl hFp hQp hfac
  have hgm : ContDiff ℝ 1 (fun x => g x ^ m) := by
    have he : (fun x => g x ^ m) = (fun x => F x ^ ((1 / γ) * m)) :=
      funext fun x => (Real.rpow_mul (hFn x) (1 / γ) m).symm
    rw [he]
    exact hgm₂.of_le (by norm_num)
  have hgn (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ g x := Real.rpow_nonneg (hFn x) _
  let v₁ := P b / Z
  let g₁ := (μ * P b / (ν * Z)) ^ (1 / γ)
  have hg₁ : 0 < g₁ :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hμ (hPp b hab)) (mul_pos hν hZ)) _
  have hconst (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ K) : V x = v₁ ∧ g x = g₁ := by
    have hx' := hHout x hx
    constructor
    · exact vdCapRight (a := a) hw hwr hZ hx'
    · have he : F x = μ * P b / (ν * Z) := by
        simp [F, hPr _ hx', hwr _ hx']
      change F x ^ (1 / γ) = g₁
      rw [he]
  obtain ⟨A, hA, hbound⟩ := vdWeightedBound hm hK hKne hg hgm hgn
    (fun x hx => (hconst x hx).2)
  have hmono : Monotone C := vdCapMono hw hwn hwl hwr hZ
  have hC₁ : C 1 = 1 := vdCapLeft hwl ha.le
  have hVone (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ V x := by
    calc
      1 = C 1 := hC₁.symm
      _ ≤ C (H x) := hmono (hHone x)
  have hVan (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall x₀ r) : g x = 0 := by
    change F x ^ (1 / γ) = 0
    rw [hFl x (hrH x hx).le, Real.zero_rpow hp.ne']
  have hPDE (x : EuclideanSpace ℝ (Fin n)) : μ * V x - Δ V x = ν * g x ^ γ := by
    have hlap : Δ V x = vdEta a b w (H x) * (μ * H x) +
        (-w (H x) / Z) * T x := by
      have hh := vdCompLap hH hC (vdCapDeriv hw a b) (vdEtaDeriv hw a b) x
      rw [hHlap] at hh
      have ht : (∑ i : Fin n, (fderiv ℝ H x (vdBasis n i)) ^ (2 : ℕ)) = T x := by
        dsimp only [H, T, vdT]
        simp_rw [vdHDerivBasis]
      rw [ht] at hh
      exact hh
    have hgpow : g x ^ γ = F x := by
      change (F x ^ (1 / γ)) ^ γ = F x
      rw [← Real.rpow_mul (hFn x), one_div_mul_cancel hγ.ne', Real.rpow_one]
    rw [hlap, hgpow]
    change μ * (H x * vdEta a b w (H x) + P (H x) / Z) -
      (vdEta a b w (H x) * (μ * H x) + (-w (H x) / Z) * T x) =
        ν * ((μ * P (H x) + w (H x) * T x) / (ν * Z))
    have hcancel : ν * ((μ * P (H x) + w (H x) * T x) / (ν * Z)) =
        (μ * P (H x) + w (H x) * T x) / Z := by
      calc
        ν * ((μ * P (H x) + w (H x) * T x) / (ν * Z)) =
            (ν * (μ * P (H x) + w (H x) * T x)) / (ν * Z) := by ring
        _ = _ := mul_div_mul_left _ _ hν.ne'
    rw [hcancel]
    ring
  have hV₀ : V x₀ = 1 := by
    change C (H x₀) = 1
    rw [hH₀, hC₁]
  have hVder (x : EuclideanSpace ℝ (Fin n)) (hx : H x ≤ a) :
      fderiv ℝ V x = fderiv ℝ H x := by
    have hd : fderiv ℝ V x = vdEta a b w (H x) • fderiv ℝ H x :=
      vdCompDeriv hH (vdCapDeriv hw a b) x
    rw [hd, vdEtaLeft (b := b) hwl hx, one_smul]
  have hVder₀ : fderiv ℝ V x₀ = 0 := by
    rw [hVder x₀ (by rw [hH₀]; exact ha.le), hHder₀]
  have hout (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall x₀ r) :
      c * ‖x - x₀‖ ^ (2 : ℕ) ≤ inner ℝ (gradient V x) (x - x₀) := by
    rw [inner_gradient_left, hVder x (hrH x hx).le,
      ← inner_gradient_left]
    exact vdHOutward k x₀ x
  exact ⟨V, g, r, c, A, K, v₁, g₁, hr, hc, hA, hg₁, hK, hKΩ,
    Metric.closedBall_subset_closedBall hrR, hV, hg, hgn, hVone, hconst,
    hbound, hVan, hPDE, hV₀, hVder₀, hout⟩
