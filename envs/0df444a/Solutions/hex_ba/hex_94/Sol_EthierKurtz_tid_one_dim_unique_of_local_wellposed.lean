-- Prove2me | solution 1 for EthierKurtz.tid_one_dim_unique_of_local_wellposed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:50:52.09948+00:00
-- url     : https://prove2.me/submissions/850dd0e5-b56e-461b-b6ee-f5759ef1cc3b

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

-- ===== C1Calc =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ}

/-- The carré du champ `Σ_{ij} a_ij ∂_i f ∂_j f` in coordinates. -/
noncomputable def carre
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (a x (EuclideanSpace.single j 1)) i *
    (fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single j 1))

lemma deriv_contDiff_one {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (deriv ψ) :=
  (contDiff_succ_iff_deriv.mp hψ).2.2

lemma fderiv_comp_apply {ψ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Differentiable ℝ ψ) (hf : Differentiable ℝ f) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => ψ (f z)) y v = deriv ψ (f y) * fderiv ℝ f y v := by
  have : (fun z => ψ (f z)) = ψ ∘ f := rfl
  rw [this, fderiv_comp y (hψ (f y)) (hf y)]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  exact fderiv_eq_deriv_mul

lemma sum_identity {n : ℕ} (A P Q R S : Fin n → Fin n → ℝ) (p1 p2 c : ℝ)
    (hP : ∀ i j, P i j = p2 * S i j) (hQ : ∀ i j, Q i j = p1 * R i j) :
    (1 / 2) * (∑ i, ∑ j, A i j * (P i j + Q i j)) + p1 * c =
      p1 * ((1 / 2) * (∑ i, ∑ j, A i j * R i j) + c) +
        (1 / 2) * p2 * ∑ i, ∑ j, A i j * S i j := by
  have e1 : ∑ i, ∑ j, A i j * (P i j + Q i j) =
      p2 * (∑ i, ∑ j, A i j * S i j) + p1 * ∑ i, ∑ j, A i j * R i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hP, hQ]; ring
  rw [e1]; ring

/-- Chain rule for the diffusion operator. -/
lemma diffusionOperator_comp
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b (fun z => ψ (f z)) x =
      deriv ψ (f x) * diffusionOperator a b f x +
        (1 / 2) * deriv (deriv ψ) (f x) * carre a f x := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdψ : Differentiable ℝ (deriv ψ) := (deriv_contDiff_one hψ).differentiable one_ne_zero
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDfd : ∀ v, Differentiable ℝ (fun y => fderiv ℝ f y v) := fun v =>
    fun y => (hDf.differentiable one_ne_zero y).clm_apply (differentiableAt_const v)
  -- first derivative in direction `e_j`
  have h1 : ∀ v, (fun y => fderiv ℝ (fun z => ψ (f z)) y v) =
      fun y => deriv ψ (f y) * fderiv ℝ f y v := by
    intro v; funext y; exact fderiv_comp_apply hψd hfd y v
  -- second derivative
  have h2 : ∀ v w, fderiv ℝ (fun y => deriv ψ (f y) * fderiv ℝ f y v) x w =
      deriv (deriv ψ) (f x) * fderiv ℝ f x w * fderiv ℝ f x v +
        deriv ψ (f x) * fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
    intro v w
    have hA : DifferentiableAt ℝ (fun y => deriv ψ (f y)) x := (hdψ (f x)).comp x (hfd x)
    rw [fderiv_fun_mul hA (hDfd v x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_comp_apply hdψ hfd x w]
    ring
  unfold diffusionOperator
  simp only [h1, h2]
  rw [fderiv_comp_apply hψd hfd x (b x)]
  unfold carre
  exact sum_identity (fun i j => (a x (EuclideanSpace.single j 1)) i)
    (fun i j => deriv (deriv ψ) (f x) * fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ f x (EuclideanSpace.single j 1))
    (fun i j => deriv ψ (f x) *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))
    (fun i j => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1))
    (fun i j => fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single j 1))
    (deriv ψ (f x)) (deriv (deriv ψ) (f x)) (fderiv ℝ f x (b x))
    (fun i j => by ring) (fun i j => rfl)


lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

lemma fderiv_apply_smooth {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Uniform bounds for `G_u f` and `Γ_u f` over a bounded time interval. -/
lemma exists_gen_bound
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ≥0, u ≤ T → ∀ x,
      |diffusionOperator (fun y => a (u, y)) (fun y => b (u, y)) f x| ≤ M ∧
      |carre (fun y => a (u, y)) f x| ≤ M := by
  obtain ⟨Mab, hMab⟩ := hlocal (Set.Icc 0 T ×ˢ tsupport f) (isCompact_Icc.prod hfc)
  obtain ⟨B1, hB1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hB2 : ∀ j : Fin d, ∃ B, ∀ y,
      ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) y‖ ≤ B := fun j =>
    ((hfc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((fderiv_apply_smooth hf _).continuous_fderiv (by simp))
  choose B2 hB2 using hB2
  set A := max Mab 0
  set M := (1 / 2) * (∑ _i : Fin d, ∑ j : Fin d, A * max (B2 j) 0) + max B1 0 * A +
    ∑ _i : Fin d, ∑ _j : Fin d, A * (max B1 0 * max B1 0) with hM
  have hA : 0 ≤ A := le_max_right _ _
  have hM0 : 0 ≤ M := by
    have : ∀ j : Fin d, 0 ≤ max (B2 j) 0 := fun j => le_max_right _ _
    positivity
  refine ⟨M, hM0, fun u hu x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hab := hMab (u, x) ⟨⟨zero_le, hu⟩, hx⟩
    have ha : ‖a (u, x)‖ ≤ A := hab.1.trans (le_max_left _ _)
    have hb : ‖b (u, x)‖ ≤ A := hab.2.trans (le_max_left _ _)
    have hcoord : ∀ i j, |(a (u, x) (EuclideanSpace.single j 1)) i| ≤ A :=
      fun i j => (coord_le _ i j).trans ha
    have hD1 : ∀ v, |fderiv ℝ f x v| ≤ max B1 0 * ‖v‖ := fun v => by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ f x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hB1 x).trans (le_max_left _ _)) (norm_nonneg _))
    have hD1' : ∀ i : Fin d, |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ max B1 0 := by
      intro i; have := hD1 (EuclideanSpace.single i 1)
      rwa [PiLp.norm_single, norm_one, mul_one] at this
    have hD2 : ∀ i j : Fin d, |fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)| ≤ max (B2 j) 0 := by
      intro i j
      rw [← Real.norm_eq_abs]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [PiLp.norm_single, norm_one, mul_one]
      exact (hB2 j x).trans (le_max_left _ _)
    constructor
    · unfold diffusionOperator
      refine (abs_add_le _ _).trans ?_
      rw [hM, add_assoc]
      refine add_le_add ?_ (le_add_of_le_of_nonneg ?_ (by positivity))
      · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hcoord i j) (hD2 i j) (abs_nonneg _) hA
      · refine (hD1 _).trans ?_
        exact mul_le_mul_of_nonneg_left hb (le_max_right _ _)
    · unfold carre
      have : ∑ _i : Fin d, ∑ _j : Fin d, A * (max B1 0 * max B1 0) ≤ M := by
        rw [hM]
        have : ∀ j : Fin d, 0 ≤ max (B2 j) 0 := fun j => le_max_right _ _
        have : 0 ≤ max B1 0 := le_max_right _ _
        have : 0 ≤ (1 / 2) * (∑ _i : Fin d, ∑ j : Fin d, A * max (B2 j) 0) + max B1 0 * A := by
          positivity
        linarith
      refine le_trans ?_ this
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hcoord i j) (mul_le_mul (hD1' i) (hD1' j) (abs_nonneg _)
        (le_max_right _ _)) (by positivity) hA
  · have h0 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hx
    have h0' : ∀ j : Fin d, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x = 0 :=
      fun j => fderiv_of_notMem_tsupport ℝ
        (fun h => hx (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1) h))
    unfold diffusionOperator carre
    simp only [h0, h0', ContinuousLinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, abs_zero, and_self]
    exact hM0


lemma measurable_gen
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      diffusionOperator (fun y => a (z.1, y)) (fun y => b (z.1, y)) f z.2) ∧
    Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => carre (fun y => a (z.1, y)) f z.2) := by
  have hcoord : ∀ i j : Fin d, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (a z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp ha
  have hD1 : ∀ v, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 v) :=
    fun v => ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
      measurable_snd
  have hD2 : ∀ v w, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) :=
    fun v w => (((fderiv_apply_smooth hf v).continuous_fderiv (by simp)).clm_apply
      continuous_const).measurable.comp measurable_snd
  have hDb : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 (b z)) := by
    have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        p.1 p.2) := by fun_prop
    exact hc.measurable.comp
      (((hf.continuous_fderiv (by simp)).measurable.comp measurable_snd).prodMk hb)
  constructor
  · unfold diffusionOperator
    refine (measurable_const.mul ?_).add hDb
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (hcoord i j).mul (hD2 _ _)
  · unfold carre
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (hcoord i j).mul ((hD1 _).mul (hD1 _))

end EthierKurtz.C1


-- ===== C1Ident =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Path integral of a space-time function along `X` over `[s,t]`. -/
noncomputable def PI (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ u in (s : ℝ)..(t : ℝ), φ (u.toNNReal, X u.toNNReal w)

lemma measurable_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => φ (p.1.toNNReal, X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact hφ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (hXm.comp h1))

lemma measurable_PI {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) (s t : ℝ≥0) :
    Measurable (PI φ X s t) := by
  have hm := measurable_path hXm hφ
  have hsm : StronglyMeasurable (Function.uncurry
      (fun (u : ℝ) (w : Ω) => φ (u.toNNReal, X u.toNNReal w))) := hm.stronglyMeasurable
  unfold PI
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (s : ℝ) t))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (t : ℝ) s))).measurable)

lemma abs_PI_le (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {T : ℝ≥0} {M : ℝ}
    (hb : ∀ u : ℝ≥0, u ≤ T → ∀ x, |φ (u, x)| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (w : Ω) : |PI φ X s t w| ≤ M * (t - s) := by
  unfold PI
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
    (C := M) (f := fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) (fun u hu => by
      rw [Set.uIoc_of_le (by exact_mod_cast hst)] at hu
      rw [Real.norm_eq_abs]
      apply hb
      have : u ≤ (T : ℝ) := le_trans hu.2 (by exact_mod_cast htT)
      exact Real.toNNReal_le_iff_le_coe.mpr this)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at h
  exact h

/-- The generator as a space-time function. -/
noncomputable def Gf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffusionOperator (fun y => a (z.1, y)) (fun y => b (z.1, y)) f z.2

/-- The carré du champ as a space-time function. -/
noncomputable def Cf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  carre (fun y => a (z.1, y)) f z.2

lemma PI_Gf_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (w : Ω) :
    PI (Gf a b f) X s t w = ∫ u in (s : ℝ)..(t : ℝ),
      diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
        (X u.toNNReal w) := rfl

/-- The martingale identity with one extra history factor at time `s`. -/
lemma mart_one
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (X t w) - f (X s w) - PI (Gf a b f) X s t w) * g (X s w) ∂P = 0 := by
  have := hX.2.2 f hf hfc s t hst 1 (fun _ => s) (fun _ => le_rfl) (fun _ => g)
  simpa [PI_Gf_eq] using this


lemma measurable_eval' {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)

/-- Split form of the martingale identity, with one history factor at time `s`. -/
lemma mart_split
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    {s t : ℝ≥0} (hst : s ≤ t) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (F (X t w) - F (X s w)) * g (X s w) ∂P =
      ∫ w, PI (Gf a b F) X s t w * g (X s w) ∂P := by
  have h0 := mart_one a b μ P X hX hF hFc hst g
  obtain ⟨M, -, hM⟩ := exists_gen_bound a b hlocal hF hFc t
  have hXs := measurable_eval' hX.1 s
  have hXt := measurable_eval' hX.1 t
  have hFb : ∃ B, ∀ x, |F x| ≤ B := by
    obtain ⟨B, hB⟩ := hFc.exists_bound_of_continuous hF.continuous
    exact ⟨B, fun x => (Real.norm_eq_abs _) ▸ hB x⟩
  obtain ⟨B, hB⟩ := hFb
  have hgm : Measurable (fun w => g (X s w)) := g.continuous.measurable.comp hXs
  have hPI : Measurable (PI (Gf a b F) X s t) :=
    measurable_PI hX.1 (measurable_gen a b ha hb hF).1 s t
  have i1 : Integrable (fun w => (F (X t w) - F (X s w)) * g (X s w)) P := by
    refine Integrable.of_bound (C := (B + B) * ‖g‖) ?_ (ae_of_all _ fun w => ?_)
    · exact (((hF.continuous.measurable.comp hXt).sub (hF.continuous.measurable.comp hXs)).mul
        hgm).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hB _) (hB _))) (g.norm_coe_le_norm _)
        (norm_nonneg _) (by linarith [le_trans (abs_nonneg _) (hB (X t w))])
  have i2 : Integrable (fun w => PI (Gf a b F) X s t w * g (X s w)) P := by
    refine Integrable.of_bound (C := (M * (t - s)) * ‖g‖) ?_ (ae_of_all _ fun w => ?_)
    · exact (hPI.mul hgm).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w)
        (g.norm_coe_le_norm _) (norm_nonneg _) (le_trans (abs_nonneg _)
          (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w))
  have : ∫ w, (F (X t w) - F (X s w) - PI (Gf a b F) X s t w) * g (X s w) ∂P =
      ∫ w, (F (X t w) - F (X s w)) * g (X s w) ∂P -
        ∫ w, PI (Gf a b F) X s t w * g (X s w) ∂P := by
    rw [← integral_sub i1 i2]; congr 1; funext w; ring
  linarith

lemma hasCompactSupport_pow {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : HasCompactSupport f)
    {m : ℕ} (hm : 1 ≤ m) : HasCompactSupport (fun x => f x ^ m) := by
  apply hfc.mono'
  intro x hx
  apply subset_tsupport
  intro h0
  apply hx
  show f x ^ m = 0
  rw [h0]
  exact zero_pow (by omega)

lemma deriv_pow_fun (m : ℕ) : deriv (fun v : ℝ => v ^ m) = fun v => (m : ℝ) * v ^ (m - 1) := by
  funext v; exact (hasDerivAt_pow m v).deriv

lemma deriv_deriv_pow_fun (m : ℕ) :
    deriv (deriv (fun v : ℝ => v ^ m)) = fun v => (m : ℝ) * ((m - 1 : ℕ) * v ^ (m - 1 - 1)) := by
  rw [deriv_pow_fun]
  funext v; exact ((hasDerivAt_pow (m - 1) v).const_mul (m : ℝ)).deriv

lemma Gf_pow
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Gf a b (fun x => f x ^ m) z =
      (m : ℝ) * f z.2 ^ (m - 1) * Gf a b f z +
        (1 / 2) * ((m : ℝ) * ((m - 1 : ℕ) * f z.2 ^ (m - 1 - 1))) * Cf a f z := by
  unfold Gf Cf
  rw [diffusionOperator_comp (ψ := fun v : ℝ => v ^ m) _ _ (hf.of_le ENat.LEInfty.out)
    (contDiff_id.pow m), deriv_pow_fun,
    ((hasDerivAt_pow (m - 1) (f z.2)).const_mul (m : ℝ)).deriv]

end EthierKurtz.C1


-- ===== OPENAPPROX =====
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ}

/-- Increasing continuous approximation of the indicator of an open set. -/
lemma open_approx {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    ∃ g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (U.indicator 1 x)) := by
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  let g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => 1 - (hF.apprSeq n x : ℝ), by fun_prop⟩ 1 (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1 := HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        have h2 := HasOuterApproxClosed.apprSeq_apply_le_one hF n y
        have h1' : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
        have h2' : ((hF.apprSeq n y : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
        have h3 := (hF.apprSeq n x).2
        have h4 := (hF.apprSeq n y).2
        rw [abs_le]; constructor <;> linarith)
  refine ⟨g, fun n x => ?_, fun x => ?_⟩
  · have h1 : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
    have h3 := (hF.apprSeq n x).2
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    constructor <;> linarith
  · have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) x
    have ht' := (NNReal.continuous_coe.tendsto _).comp ht
    have := ht'.const_sub (1 : ℝ)
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    have heq : U.indicator 1 x = 1 - ((Uᶜ.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by
      by_cases hx : x ∈ U <;> simp [hx, Set.indicator]
    rw [heq]
    exact this



end EthierKurtz.C1


-- ===== LOCF =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.LOCF

variable {d : ℕ}

lemma measurable_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)

lemma measurable_prod_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) :
    Measurable (fun w => ∏ τ ∈ s, H τ (X τ w)) := by
  apply Finset.measurable_prod
  intro τ _
  exact (H τ).continuous.measurable.comp (measurable_eval hX τ)

lemma abs_prod_le {Ω : Type*} (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (w : Ω) :
    |∏ τ ∈ s, H τ (X τ w)| ≤ ∏ τ ∈ s, ‖H τ‖ := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro τ _
  exact (Real.norm_eq_abs _).symm ▸ (H τ).norm_coe_le_norm _

lemma integrable_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) :
    Integrable (fun w => ∏ τ ∈ s, H τ (X τ w)) P := by
  refine Integrable.of_bound (C := ∏ τ ∈ s, ‖H τ‖)
    (measurable_prod_eval hX s H).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]; exact abs_prod_le X s H w


lemma shift_inner {Ω : Type*}
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r s0 t0 : ℝ≥0) (hst : s0 ≤ t0) (w : Ω) :
    (∫ u in (s0 : ℝ)..(t0 : ℝ),
      diffusionOperator (fun x => (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => a (r + z.1, z.2))
          (u.toNNReal, x))
        (fun x => (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => b (r + z.1, z.2)) (u.toNNReal, x))
        f ((fun u w => X (r + u) w) u.toNNReal w)) =
    ∫ u in ((r + s0 : ℝ≥0) : ℝ)..((r + t0 : ℝ≥0) : ℝ),
      diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
        (X u.toNNReal w) := by
  rw [NNReal.coe_add, NNReal.coe_add, ← intervalIntegral.integral_comp_add_left]
  apply intervalIntegral.integral_congr
  intro u hu
  have hs0t0 : (s0 : ℝ) ≤ t0 := by exact_mod_cast hst
  rw [Set.uIcc_of_le hs0t0] at hu
  have hu0 : 0 ≤ u := le_trans s0.coe_nonneg hu.1
  have : ((r : ℝ) + u).toNNReal = r + u.toNNReal := by
    rw [Real.toNNReal_add r.coe_nonneg hu0, Real.toNNReal_coe]
  simp only [this]

lemma shift_solves {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    (r : ℝ≥0) (s : Finset ℝ≥0) (hs : ∀ τ ∈ s, τ ≤ r)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (hH : ∀ τ x, 0 ≤ H τ x)
    (c : ℝ) (hc : 0 ≤ c) :
    SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2)) (fun z => b (r + z.1, z.2))
      (Measure.map (X r)
        (P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w)))))
      (P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))))
      (fun u w => X (r + u) w) := by
  obtain ⟨hmeas, -, hmart⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · have : (fun z : ℝ≥0 × Ω => X (r + z.1) z.2) =
        (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun z => (r + z.1, z.2)) := rfl
    rw [this]
    exact hmeas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  · simp only [add_zero]
  · intro f hf hfc s0 t0 hst n rr hrr h
    have hdens : Measurable (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_prod_eval hmeas s H))
    rw [integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hk : ∀ w, 0 ≤ c⁻¹ * ∏ τ ∈ s, H τ (X τ w) := fun w =>
      mul_nonneg (inv_nonneg.mpr hc) (Finset.prod_nonneg fun τ _ => hH τ _)
    simp_rw [ENNReal.toReal_ofReal (hk _), smul_eq_mul]
    let e : Fin s.card ≃ s := s.equivFin.symm
    have key := hmart f hf hfc (r + s0) (r + t0) (add_le_add_right hst r) (n + s.card)
      (Fin.append (fun i => r + rr i) (fun j => (e j : ℝ≥0)))
      (by
        intro i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [Fin.append_left]; exact add_le_add_right (hrr i) r
        · simp only [Fin.append_right]
          exact le_trans (hs _ (e j).2) (le_add_of_nonneg_right s0.2))
      (Fin.append h (fun j => H (e j)))
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] at key
    have hprod : ∀ w, ∏ j : Fin s.card, H (e j) (X (e j) w) = ∏ τ ∈ s, H τ (X τ w) := by
      intro w
      rw [← Finset.prod_coe_sort s (fun τ => H τ (X τ w))]
      exact Equiv.prod_comp e (fun τ : s => H τ (X τ w))
    simp only [hprod] at key
    calc _ = ∫ w, c⁻¹ * ((f (X (r + t0) w) - f (X (r + s0) w) -
          ∫ u in ((r + s0 : ℝ≥0) : ℝ)..((r + t0 : ℝ≥0) : ℝ),
            diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
              (X u.toNNReal w)) *
          ((∏ i, h i (X (r + rr i) w)) * ∏ τ ∈ s, H τ (X τ w))) ∂P := by
          apply integral_congr_ae
          refine ae_of_all _ fun w => ?_
          simp only
          rw [shift_inner a b X f r s0 t0 hst w]
          ring
      _ = 0 := by rw [integral_const_mul, key, mul_zero]


/-- The integral of `ψ (X r) * k` where `k` is a nonnegative bounded product with zero mean. -/
lemma integral_mul_eq_zero_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (hH : ∀ τ x, 0 ≤ H τ x)
    (h0 : ∫ w, ∏ τ ∈ s, H τ (X τ w) ∂P = 0) (g : Ω → ℝ) :
    ∫ w, g w * ∏ τ ∈ s, H τ (X τ w) ∂P = 0 := by
  have hae : (fun w => ∏ τ ∈ s, H τ (X τ w)) =ᵐ[P] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg (fun w => Finset.prod_nonneg fun τ _ => hH τ _)
      (integrable_prod P hX s H)]
    exact h0
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with w hw
  simp only [Pi.zero_apply] at hw ⊢
  rw [hw, mul_zero]

lemma prob_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (k : Ω → ℝ) (hk : Measurable k) (hk0 : ∀ w, 0 ≤ k w)
    (hki : Integrable k P) (hc : 0 < ∫ w, k w ∂P) :
    IsProbabilityMeasure
      (P.withDensity (fun w => ENNReal.ofReal ((∫ w, k w ∂P)⁻¹ * k w))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hki.const_mul _)
      (ae_of_all _ fun w => mul_nonneg (inv_nonneg.mpr hc.le) (hk0 w)),
    integral_const_mul, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]

lemma integral_withDensity_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (hH : ∀ τ x, 0 ≤ H τ x)
    (c : ℝ) (hc : 0 ≤ c) (g : Ω → ℝ) :
    ∫ w, g w ∂(P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w)))) =
      c⁻¹ * ∫ w, g w * ∏ τ ∈ s, H τ (X τ w) ∂P := by
  have hdens : Measurable (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_prod_eval hX s H))
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  congr 1; funext w
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc)
    (Finset.prod_nonneg fun τ _ => hH τ _)), smul_eq_mul]
  ring


lemma lin_aux (ψ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (s : Finset ℝ≥0) {r : ℝ≥0}
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ρ : Measure Ω₀) [IsFiniteMeasure ρ]
    (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hZ : Measurable (fun z : ℝ≥0 × Ω₀ => Z z.1 z.2)) :
    ∫ w, (ψ + BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin d)) ‖ψ‖) (Z r w) * ∏ τ ∈ s, H τ (Z τ w) ∂ρ =
      ∫ w, ψ (Z r w) * ∏ τ ∈ s, H τ (Z τ w) ∂ρ +
        ‖ψ‖ * ∫ w, ∏ τ ∈ s, H τ (Z τ w) ∂ρ := by
  rw [← integral_const_mul, ← integral_add]
  · congr 1; funext w
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    ring
  · refine Integrable.of_bound (C := ‖ψ‖ * ∏ τ ∈ s, ‖H τ‖) ?_ (ae_of_all _ fun w => ?_)
    · exact ((ψ.continuous.measurable.comp (measurable_eval hZ r)).mul
        (measurable_prod_eval hZ s H)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (ψ.norm_coe_le_norm _)
        ((Real.norm_eq_abs _).symm ▸ abs_prod_le Z s H w) (norm_nonneg _)
        (norm_nonneg _)
  · exact (integrable_prod ρ hZ s H).const_mul _

/-- One-dimensional uniqueness for every time-shifted problem. -/
def ShiftedOneDimUnique
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (r : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) →
            SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
              (fun z => b (r + z.1, z.2)) ν P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => Y t w)) →
                SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
                  (fun z => b (r + z.1, z.2)) ν Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q

lemma core
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 : ShiftedOneDimUnique a b)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hYc : ∀ w, Continuous (fun t => Y t w))
    (hY : SolvesTimeInhomogeneousDiffusion a b μ Q Y)
    (T : Finset ℝ≥0) :
    ∀ H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ τ x, 0 ≤ H τ x) →
      ∫ w, ∏ τ ∈ T, H τ (X τ w) ∂P = ∫ w, ∏ τ ∈ T, H τ (Y τ w) ∂Q := by
  induction T using Finset.induction_on_max with
  | empty => intro H _; simp
  | insert A s hlt ih =>
    intro H hH
    have hAs : A ∉ s := fun h => lt_irrefl A (hlt A h)
    simp_rw [Finset.prod_insert hAs]
    -- the last time before `A`
    set r : ℝ≥0 := if hs : s.Nonempty then s.max' hs else 0 with hr_def
    have hrs : ∀ τ ∈ s, τ ≤ r := by
      intro τ hτ
      have hs : s.Nonempty := ⟨τ, hτ⟩
      simp only [hr_def, dif_pos hs]
      exact s.le_max' τ hτ
    have hrA : r ≤ A := by
      by_cases hs : s.Nonempty
      · simp only [hr_def, dif_pos hs]; exact (hlt _ (s.max'_mem hs)).le
      · simp only [hr_def, dif_neg hs]; exact zero_le
    have hXm := hX.1
    have hYm := hY.1
    set c := ∫ w, ∏ τ ∈ s, H τ (X τ w) ∂P with hc_def
    have hcQ : c = ∫ w, ∏ τ ∈ s, H τ (Y τ w) ∂Q := ih H hH
    have hc0 : 0 ≤ c := integral_nonneg fun w => Finset.prod_nonneg fun τ _ => hH τ _
    rcases hc0.lt_or_eq with hcpos | hczero
    swap
    · rw [integral_mul_eq_zero_of_integral_eq_zero P hXm s H hH hczero.symm,
        integral_mul_eq_zero_of_integral_eq_zero Q hYm s H hH (hcQ ▸ hczero.symm)]
    -- the weighted measures
    set P' := P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))) with hP'
    set Q' := Q.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (Y τ w))) with hQ'
    have hP'prob : IsProbabilityMeasure P' :=
      prob_withDensity P _ (measurable_prod_eval hXm s H)
        (fun w => Finset.prod_nonneg fun τ _ => hH τ _) (integrable_prod P hXm s H) hcpos
    have hQ'prob : IsProbabilityMeasure Q' := by
      have := prob_withDensity Q _ (measurable_prod_eval hYm s H)
        (fun w => Finset.prod_nonneg fun τ _ => hH τ _) (integrable_prod Q hYm s H)
        (hcQ ▸ hcpos)
      rw [← hcQ] at this; exact this
    have hXP := shift_solves a b μ P X hX r s hrs H hH c hc0
    have hYQ := shift_solves a b μ Q Y hY r s hrs H hH c hc0
    rw [← hP'] at hXP
    rw [← hQ'] at hYQ
    -- equality of the initial laws of the shifted processes
    have hXr := measurable_eval hXm r
    have hYr := measurable_eval hYm r
    have hmix : ∀ ψ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
        ∫ w, ψ (X r w) * ∏ τ ∈ s, H τ (X τ w) ∂P =
          ∫ w, ψ (Y r w) * ∏ τ ∈ s, H τ (Y τ w) ∂Q := by
      intro ψ
      by_cases hs : s.Nonempty
      · have hrmem : r ∈ s := by simp only [hr_def, dif_pos hs]; exact s.max'_mem hs
        set ψ' : EuclideanSpace ℝ (Fin d) →ᵇ ℝ := ψ + BoundedContinuousFunction.const _ ‖ψ‖
        have hψ' : ∀ x, 0 ≤ ψ' x := by
          intro x
          simp only [ψ', BoundedContinuousFunction.coe_add, Pi.add_apply,
            BoundedContinuousFunction.const_apply]
          have := (Real.norm_eq_abs _).symm ▸ ψ.norm_coe_le_norm x
          linarith [neg_abs_le (ψ x)]
        set H' := Function.update H r (H r * ψ')
        have hH' : ∀ τ x, 0 ≤ H' τ x := by
          intro τ x
          by_cases hτ : τ = r
          · subst hτ; simp only [H', Function.update_self, BoundedContinuousFunction.coe_mul,
              Pi.mul_apply]
            exact mul_nonneg (hH _ x) (hψ' x)
          · simp only [H', Function.update_of_ne hτ]; exact hH τ x
        have hsplit : ∀ {Ω₀ : Type} (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) (w : Ω₀),
            ∏ τ ∈ s, H' τ (Z τ w) = ψ' (Z r w) * ∏ τ ∈ s, H τ (Z τ w) := by
          intro Ω₀ Z w
          rw [← Finset.mul_prod_erase s _ hrmem, ← Finset.mul_prod_erase s _ hrmem]
          have : ∏ x ∈ s.erase r, H' x (Z x w) = ∏ x ∈ s.erase r, H x (Z x w) := by
            apply Finset.prod_congr rfl
            intro x hx
            simp only [H', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [this]
          simp only [H', Function.update_self, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
          ring
        have key := ih H' hH'
        simp only [hsplit] at key
        rw [lin_aux ψ s H P X hXm, lin_aux ψ s H Q Y hYm, ← hc_def, ← hcQ] at key
        linarith
      · have hsemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have hr0 : r = 0 := by simp only [hr_def, dif_neg hs]
        simp only [hsemp, Finset.prod_empty, mul_one, hr0]
        rw [← integral_map (measurable_eval hXm 0).aemeasurable
            ψ.continuous.aestronglyMeasurable,
          ← integral_map (measurable_eval hYm 0).aemeasurable
            ψ.continuous.aestronglyMeasurable, hX.2.1, hY.2.1]
    have hν : Measure.map (X r) P' = Measure.map (Y r) Q' := by
      haveI : IsProbabilityMeasure (Measure.map (X r) P') :=
        Measure.isProbabilityMeasure_map hXr.aemeasurable
      haveI : IsProbabilityMeasure (Measure.map (Y r) Q') :=
        Measure.isProbabilityMeasure_map hYr.aemeasurable
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro ψ
      rw [integral_map hXr.aemeasurable ψ.continuous.aestronglyMeasurable,
        integral_map hYr.aemeasurable ψ.continuous.aestronglyMeasurable, hP', hQ',
        integral_withDensity_prod P hXm s H hH c hc0,
        integral_withDensity_prod Q hYm s H hH c hc0, hmix ψ]
    rw [← hν] at hYQ
    have hlaw := h1 r (Measure.map (X r) P') (Measure.isProbabilityMeasure_map hXr.aemeasurable)
      Ω _ P' hP'prob (fun u w => X (r + u) w)
      (fun w => (hXc w).comp (continuous_const.add continuous_id)) hXP
      Ω' _ Q' hQ'prob (fun u w => Y (r + u) w)
      (fun w => (hYc w).comp (continuous_const.add continuous_id)) hYQ (A - r)
    have hXA := measurable_eval hXm A
    have hYA := measurable_eval hYm A
    have hint : ∫ w, H A (X A w) ∂P' = ∫ w, H A (Y A w) ∂Q' := by
      rw [← integral_map hXA.aemeasurable (H A).continuous.aestronglyMeasurable,
        ← integral_map hYA.aemeasurable (H A).continuous.aestronglyMeasurable]
      have e1 : (fun w => X (r + (A - r)) w) = X A := by
        rw [add_tsub_cancel_of_le hrA]
      have e2 : (fun w => Y (r + (A - r)) w) = Y A := by
        rw [add_tsub_cancel_of_le hrA]
      rw [← e1, ← e2]
      rw [hlaw]
    rw [hP', hQ', integral_withDensity_prod P hXm s H hH c hc0,
      integral_withDensity_prod Q hYm s H hH c hc0] at hint
    have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hcpos.ne'
    exact mul_left_cancel₀ hcinv hint


lemma fdd_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 : ShiftedOneDimUnique a b)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hYc : ∀ w, Continuous (fun t => Y t w))
    (hY : SolvesTimeInhomogeneousDiffusion a b μ Q Y)
    (n : ℕ) (t : Fin n → ℝ≥0) :
    Measure.map (fun w i => X (t i) w) P = Measure.map (fun w i => Y (t i) w) Q := by
  have hXm : Measurable (fun w i => X (t i) w) :=
    measurable_pi_lambda _ fun i => measurable_eval hX.1 (t i)
  have hYm : Measurable (fun w i => Y (t i) w) :=
    measurable_pi_lambda _ fun i => measurable_eval hY.1 (t i)
  -- products of nonnegative bounded continuous functions
  have key : ∀ f : Fin n → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ≥0),
      ∫⁻ w, ∏ i, ((f i (X (t i) w) : ℝ≥0) : ℝ≥0∞) ∂P =
        ∫⁻ w, ∏ i, ((f i (Y (t i) w) : ℝ≥0) : ℝ≥0∞) ∂Q := by
    intro f
    let F : Fin n → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun i =>
      ⟨⟨fun x => (f i x : ℝ), Continuous.comp' NNReal.continuous_coe (f i).continuous⟩,
        (f i).map_bounded'⟩
    have hF : ∀ i x, F i x = (f i x : ℝ) := fun _ _ => rfl
    let H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun τ =>
      ∏ i ∈ Finset.univ.filter (fun i => t i = τ), F i
    have hH : ∀ τ x, 0 ≤ H τ x := by
      intro τ x
      simp only [H, BoundedContinuousFunction.coe_prod, Finset.prod_apply]
      exact Finset.prod_nonneg fun i _ => (f i x).2
    have hgroup : ∀ {Ω₀ : Type} (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) (w : Ω₀),
        ∏ i, (f i (Z (t i) w) : ℝ) = ∏ τ ∈ Finset.univ.image t, H τ (Z τ w) := by
      intro Ω₀ Z w
      rw [← Finset.prod_fiberwise_of_maps_to (g := t) (t := Finset.univ.image t)
        (fun i _ => Finset.mem_image_of_mem t (Finset.mem_univ i))]
      apply Finset.prod_congr rfl
      intro τ _
      simp only [H, BoundedContinuousFunction.coe_prod, Finset.prod_apply]
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, hF]
    have hcore := core a b h1 μ P X hXc hX Q Y hYc hY (Finset.univ.image t) H hH
    simp only [← hgroup] at hcore
    have hint : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] (ρ : Measure Ω₀) [IsFiniteMeasure ρ]
        (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)),
        Measurable (fun z : ℝ≥0 × Ω₀ => Z z.1 z.2) →
        ∫⁻ w, ∏ i, ((f i (Z (t i) w) : ℝ≥0) : ℝ≥0∞) ∂ρ =
          ENNReal.ofReal (∫ w, ∏ i, (f i (Z (t i) w) : ℝ) ∂ρ) := by
      intro Ω₀ _ ρ _ Z hZ
      simp_rw [← ENNReal.coe_finset_prod]
      rw [lintegral_coe_eq_integral]
      · simp only [NNReal.coe_prod]
      · simp only [NNReal.coe_prod]
        have := integrable_prod ρ hZ (Finset.univ.image t) H
        simp only [← hgroup] at this
        exact this
    rw [hint P X hX.1, hint Q Y hY.1, hcore]
  -- conclude with the product-measure extensionality lemma
  set μ1 := Measure.map (fun w i => X (t i) w) P
  set μ2 := Measure.map (fun w i => Y (t i) w) Q
  haveI : IsProbabilityMeasure μ1 := Measure.isProbabilityMeasure_map hXm.aemeasurable
  haveI : IsProbabilityMeasure μ2 := Measure.isProbabilityMeasure_map hYm.aemeasurable
  let pair : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin 0 → EuclideanSpace ℝ (Fin d)) :=
    fun x => (x, fun _ => 0)
  have hpair : Measurable pair := measurable_id.prodMk measurable_const
  have h12 : μ1.map pair = μ2.map pair := by
    apply Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction
    intro f g
    have hmf : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) =>
        ((∏ i, f i (x i) : ℝ≥0) : ℝ≥0∞)) := by
      apply Measurable.coe_nnreal_ennreal
      exact Finset.measurable_prod _ fun i _ =>
        (f i).continuous.measurable.comp (measurable_pi_apply i)
    have hmfg : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
        (Fin 0 → EuclideanSpace ℝ (Fin d)) =>
        ((∏ i, f i (p.1 i) : ℝ≥0) : ℝ≥0∞) * ((∏ j, g j (p.2 j) : ℝ≥0) : ℝ≥0∞)) := by
      have hg : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
          (Fin 0 → EuclideanSpace ℝ (Fin d)) => ((∏ j, g j (p.2 j) : ℝ≥0) : ℝ≥0∞)) := by
        apply Measurable.coe_nnreal_ennreal
        exact Finset.measurable_prod _ fun j _ =>
          (g j).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
      exact Measurable.mul (hmf.comp measurable_fst) hg
    rw [lintegral_map hmfg hpair, lintegral_map hmfg hpair]
    simp only [pair, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.coe_one, mul_one]
    rw [lintegral_map hmf hXm, lintegral_map hmf hYm]
    simp only [ENNReal.coe_finset_prod]
    exact key f
  have hfst : ∀ ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)),
      (ν.map pair).map Prod.fst = ν := by
    intro ν
    rw [Measure.map_map measurable_fst hpair]
    exact Measure.map_id
  rw [← hfst μ1, ← hfst μ2, h12]

end EthierKurtz.LOCF


-- ===== LOCA =====

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.LOC
open EthierKurtz.C1

instance instMeasurableSpaceNNRat : MeasurableSpace ℚ≥0 := ⊤
instance : DiscreteMeasurableSpace ℚ≥0 := ⟨fun _ => trivial⟩

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The natural filtration of a process. -/
def Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : ℝ≥0, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance

lemma Fil_mono (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℝ≥0} (h : s ≤ t) :
    Fil X s ≤ Fil X t :=
  iSup_mono fun _ => iSup_mono' fun hr => ⟨hr.trans h, le_rfl⟩

lemma Fil_le {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : ℝ≥0) : Fil X s ≤ mΩ :=
  iSup_le fun r => iSup_le fun _ => (measurable_eval' hX r).comap_le

lemma comap_le_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s) :
    MeasurableSpace.comap (X r) inferInstance ≤ Fil X s :=
  le_iSup₂ (f := fun r (_ : r ≤ s) => MeasurableSpace.comap (X r) inferInstance) r h

lemma measurableSet_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    MeasurableSet[Fil X s] (X r ⁻¹' A) :=
  comap_le_Fil X h _ ⟨A, hA, rfl⟩

/-- The increment of the martingale-problem functional over `[s,t]`. -/
noncomputable def mpInc
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (w : Ω) : ℝ :=
  f (X t w) - f (X s w) - PI (Gf a b f) X s t w

/-- Generator bounds on bounded time intervals for compactly supported smooth tests. -/
def GB (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ T : ℝ≥0, ∃ M : ℝ, ∀ u : ℝ≥0, u ≤ T → ∀ x, |Gf a b f (u, x)| ≤ M

lemma GB_of_local
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) : GB a b := by
  intro f hf hfc T
  obtain ⟨M, -, hM⟩ := exists_gen_bound a b hlocal hf hfc T
  exact ⟨M, fun u hu x => (hM u hu x).1⟩

lemma exists_bound_smooth {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  exact ⟨max B 0, le_max_right _ _, fun x => ((Real.norm_eq_abs _) ▸ hB x).trans (le_max_left _ _)⟩

section mp

variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

lemma mpInc_bound (hgb : GB a b) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (T : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0), s ≤ t → t ≤ T →
      ∀ w, |mpInc a b f X s t w| ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_smooth hf hfc
  obtain ⟨M, hM⟩ := hgb f hf hfc T
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by simp) 0)
  refine ⟨B + B + M * T, by positivity, fun X s t hst htT w => ?_⟩
  have h1 := abs_PI_le (Gf a b f) X (T := T) (M := M) (fun u hu x => hM u hu x) hst htT w
  have h2 : M * ((t : ℝ) - s) ≤ M * T := by
    apply mul_le_mul_of_nonneg_left _ hM0
    have : (0 : ℝ) ≤ s := s.2
    have : (t : ℝ) ≤ T := by exact_mod_cast htT
    linarith
  unfold mpInc
  calc |f (X t w) - f (X s w) - PI (Gf a b f) X s t w|
      ≤ |f (X t w)| + |f (X s w)| + |PI (Gf a b f) X s t w| := by
        have := abs_sub (f (X t w) - f (X s w)) (PI (Gf a b f) X s t w)
        have := abs_sub (f (X t w)) (f (X s w))
        linarith
    _ ≤ B + B + M * T := by linarith [hB (X t w), hB (X s w)]

lemma measurable_mpInc (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ≥0) :
    Measurable (mpInc a b f X s t) := by
  unfold mpInc
  exact ((hf.continuous.measurable.comp (measurable_eval' hX t)).sub
    (hf.continuous.measurable.comp (measurable_eval' hX s))).sub
    (measurable_PI hX (measurable_gen a b ha hb hf).1 s t)

lemma integrable_of_bound {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g P) {C : ℝ} (hC : ∀ w, |g w| ≤ C) : Integrable g P :=
  Integrable.of_bound hg C (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ hC w)

/-- The martingale identity against indicator products of open cylinder sets. -/
lemma hist_cyl (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hU : ∀ i, IsOpen (U i)) :
    ∫ w, mpInc a b f X s t w * ∏ i, (U i).indicator 1 (X (r i) w) ∂P = 0 := by
  choose g hg01 hgt using fun i => open_approx (hU i)
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hmp := measurable_mpInc ha hb hX.1 hf s t
  have hk : ∀ k : ℕ, ∫ w, mpInc a b f X s t w * ∏ i, g i k (X (r i) w) ∂P = 0 := by
    intro k
    have := hX.2.2 f hf hfc s t hst n r hr (fun i => g i k)
    simpa [mpInc, PI_Gf_eq] using this
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => mpInc a b f X s t w * ∏ i, g i k (X (r i) w))
    (f := fun w => mpInc a b f X s t w * ∏ i, (U i).indicator 1 (X (r i) w))
    (fun _ => C) (fun k => ?_) (integrable_const C) (fun k => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
  · simp only [hk] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  · exact (hmp.mul (Finset.measurable_prod _ fun i _ =>
      (g i k).continuous.measurable.comp (measurable_eval' hX.1 (r i)))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs]
    have : ‖∏ i, g i k (X (r i) w)‖ ≤ 1 := by
      rw [norm_prod]
      apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
      intro i _
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 i k _).1]; exact (hg01 i k _).2
    calc |mpInc a b f X s t w| * ‖∏ i, g i k (X (r i) w)‖ ≤ C * 1 :=
          mul_le_mul (hC X s t hst le_rfl w) this (norm_nonneg _) hC0
      _ = C := mul_one C
  · exact (tendsto_finsetProd _ fun i _ => hgt i (X (r i) w)).const_mul _

/-- Cylinder sets of the natural filtration (open sets at finitely many times `≤ s`). -/
def cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : Set (Set Ω) :=
  {A | ∃ (n : ℕ) (r : Fin n → ℝ≥0) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, r i ≤ s) ∧ (∀ i, IsOpen (U i)) ∧ A = {w | ∀ i, X (r i) w ∈ U i}}

lemma isPiSystem_cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    IsPiSystem (cyl X s) := by
  rintro A ⟨n, r, U, hr, hU, rfl⟩ B ⟨m, r', U', hr', hU', rfl⟩ -
  refine ⟨n + m, Fin.append r r', Fin.append U U', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hr, hr']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hU, hU']
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [h1, h2]
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd m i),
        fun i => by simpa using h (Fin.natAdd n i)⟩

lemma Fil_eq_generateFrom (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    Fil X s = MeasurableSpace.generateFrom (cyl X s) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin d)), borel,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨1, fun _ => r, fun _ => U, fun _ => hr, fun _ => hU, ?_⟩
    ext w; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, r, U, hr, hU, rfl⟩
    have : {w | ∀ i, X (r i) w ∈ U i} = ⋂ i, X (r i) ⁻¹' U i := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Fil X (hr i) (hU i).measurableSet

/-- Set-integral form of the martingale identity on the natural filtration. -/
lemma setIntegral_mpInc (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ A, MeasurableSet[Fil X s] A → ∫ w in A, mpInc a b f X s t w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hmp := measurable_mpInc ha hb hX.1 hf s t
  have hint : Integrable (mpInc a b f X s t) P :=
    integrable_of_bound hmp.aestronglyMeasurable (fun w => hC X s t hst le_rfl w)
  have hle := Fil_le hX.1 s
  have htot : ∫ w, mpInc a b f X s t w ∂P = 0 := by
    have := hist_cyl ha hb hgb hX hf hfc hst (n := 0) Fin.elim0 (fun i => i.elim0)
      Fin.elim0 (fun i => i.elim0)
    simpa using this
  intro A hA
  refine MeasurableSpace.induction_on_inter (C := fun A _ => ∫ w in A, mpInc a b f X s t w ∂P = 0)
    (Fil_eq_generateFrom X s) (isPiSystem_cyl X s) (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨n, r, U, hr, hU, rfl⟩
    rw [← integral_indicator (hle _ ((Fil_eq_generateFrom X s) ▸
      MeasurableSpace.measurableSet_generateFrom ⟨n, r, U, hr, hU, rfl⟩))]
    rw [← hist_cyl ha hb hgb hX hf hfc hst r hr U hU]
    congr 1; funext w
    by_cases hw : ∀ i, X (r i) w ∈ U i
    · rw [Set.indicator_of_mem (by exact hw), Finset.prod_eq_one (fun i _ => by
        simp [Set.indicator_of_mem (hw i)]), mul_one]
    · rw [Set.indicator_of_notMem (by exact hw)]
      push_neg at hw
      obtain ⟨i, hi⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi]),
        mul_zero]
  · intro B hB hB0
    rw [setIntegral_compl (hle _ hB) hint, htot, hB0, sub_zero]
  · intro F hdisj hFm hF0
    rw [integral_iUnion (fun i => hle _ (hFm i)) hdisj hint.integrableOn]
    simp [hF0]

/-- **General histories.** The martingale identity holds against every bounded function
measurable for the natural filtration at time `s`. -/
lemma hist_general (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Ω → ℝ} (hG : StronglyMeasurable[Fil X s] G)
    {K : ℝ} (hK : ∀ w, |G w| ≤ K) :
    ∫ w, G w * mpInc a b f X s t w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hmp := measurable_mpInc ha hb hX.1 hf s t
  have hint : Integrable (mpInc a b f X s t) P :=
    integrable_of_bound hmp.aestronglyMeasurable (fun w => hC X s t hst le_rfl w)
  have hle := Fil_le hX.1 s
  have : SigmaFinite (P.trim hle) := inferInstance
  have h0 : (0 : Ω → ℝ) =ᵐ[P] P[mpInc a b f X s t | Fil X s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hint (fun _ _ _ => integrableOn_zero)
      (fun A hA _ => ?_) aestronglyMeasurable_zero
    rw [setIntegral_mpInc ha hb hgb hX hf hfc hst A hA]; simp
  have hGm : Measurable G := (hG.mono hle).measurable
  have hGi : Integrable (G * mpInc a b f X s t) P := by
    refine integrable_of_bound (C := K * C) (hGm.mul hmp).aestronglyMeasurable fun w => ?_
    simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hK w) (hC X s t hst le_rfl w) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hK w))
  have h1 := condExp_mul_of_stronglyMeasurable_left hG hGi hint
  calc ∫ w, G w * mpInc a b f X s t w ∂P
      = ∫ w, (P[G * mpInc a b f X s t | Fil X s]) w ∂P := (integral_condExp hle).symm
    _ = ∫ w, (G * P[mpInc a b f X s t | Fil X s]) w ∂P := integral_congr_ae h1
    _ = 0 := by
        rw [integral_eq_zero_of_ae]
        filter_upwards [h0] with w hw
        simp [← hw]


/-! ### Additivity and variable endpoints -/

lemma ii_path (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (w : Ω) (s t : ℝ) :
    IntervalIntegrable (fun u : ℝ => Gf a b f (u.toNNReal, X u.toNNReal w)) volume s t := by
  obtain ⟨M, hM⟩ := hgb f hf hfc (max s t).toNNReal
  have hG : Measurable (Gf a b f) := (measurable_gen a b ha hb hf).1
  have h1 := measurable_path hX hG
  have h2 : Measurable (fun u : ℝ => (u, w)) := measurable_id.prodMk measurable_const
  have hm : Measurable (fun u : ℝ => Gf a b f (u.toNNReal, X u.toNNReal w)) := by
    have := h1.comp h2
    simpa only [Function.comp_def] using this
  rw [intervalIntegrable_iff]
  have hvol : volume (Set.uIoc s t) ≠ ⊤ := by
    rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  refine Measure.integrableOn_of_bounded (M := M) hvol hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun u hu => ?_)
  rw [Real.norm_eq_abs]
  refine hM _ ?_ _
  exact Real.toNNReal_le_toNNReal hu.2

lemma PI_add (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t u : ℝ≥0) (w : Ω) :
    PI (Gf a b f) X s t w + PI (Gf a b f) X t u w = PI (Gf a b f) X s u w := by
  unfold PI
  exact intervalIntegral.integral_add_adjacent_intervals
    (ii_path hgb ha hb hX hf hfc w _ _) (ii_path hgb ha hb hX hf hfc w _ _)

lemma mpInc_add (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t u : ℝ≥0) (w : Ω) :
    mpInc a b f X s t w + mpInc a b f X t u w = mpInc a b f X s u w := by
  unfold mpInc
  rw [← PI_add hgb ha hb hX hf hfc s t u w]; ring

lemma mpInc_self (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (w : Ω) : mpInc a b f X s s w = 0 := by
  simp [mpInc, PI]

lemma measurable_mpInc_var (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {α β : Ω → ℝ≥0} (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun w => mpInc a b f X (α w) (β w) w) := by
  have hF : Measurable (Function.uncurry fun (t : ℝ≥0) (w : Ω) => PI (Gf a b f) X 0 t w) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun w => ?_)
      (fun t => measurable_PI hX (measurable_gen a b ha hb hf).1 0 t)
    unfold PI
    exact (intervalIntegral.continuous_primitive (ii_path hgb ha hb hX hf hfc w) _).comp
      NNReal.continuous_coe
  have e : (fun w => mpInc a b f X (α w) (β w) w) = fun w =>
      f (X (β w) w) - f (X (α w) w) -
        (PI (Gf a b f) X 0 (β w) w - PI (Gf a b f) X 0 (α w) w) := by
    funext w
    unfold mpInc
    rw [← PI_add hgb ha hb hX hf hfc 0 (α w) (β w) w]; ring
  rw [e]
  have hXβ : Measurable (fun w => X (β w) w) := hX.comp (hβ.prodMk measurable_id)
  have hXα : Measurable (fun w => X (α w) w) := hX.comp (hα.prodMk measurable_id)
  exact ((hf.continuous.measurable.comp hXβ).sub (hf.continuous.measurable.comp hXα)).sub
    ((hF.comp (hβ.prodMk measurable_id)).sub (hF.comp (hα.prodMk measurable_id)))

/-! ### Optional stopping for countably valued stopping times -/

lemma os_fin (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Ω → ℝ} (hG : StronglyMeasurable[Fil X s] G)
    {K : ℝ} (hK : ∀ w, |G w| ≤ K) (V : Finset ℝ≥0) :
    ∀ τ : Ω → ℝ≥0, Measurable τ → (∀ w, τ w ∈ V ∨ t ≤ τ w) →
      (∀ v ∈ V, v < t → MeasurableSet[Fil X v] {w | τ w = v}) →
      ∫ w, G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hle := Fil_le hX.1
  have hGm : Measurable G := (hG.mono (hle s)).measurable
  have hK0 : ∀ w, 0 ≤ K := fun w => le_trans (abs_nonneg _) (hK w)
  induction V using Finset.induction_on_max with
  | empty =>
    intro τ _ hτ _
    have : ∀ w, τ w ≥ t := fun w => by simpa using hτ w
    have e : ∀ w, mpInc a b f X (min s (τ w)) (min t (τ w)) w = mpInc a b f X s t w := by
      intro w; rw [min_eq_left (hst.trans (this w)), min_eq_left (this w)]
    simp_rw [e]
    exact hist_general ha hb hgb hX hf hfc hst hG hK
  | insert v V hlt ih =>
    intro τ hτm hτ hmeas
    by_cases hvt : t ≤ v
    · refine ih τ hτm (fun w => ?_) (fun u hu hut => hmeas u (Finset.mem_insert_of_mem hu) hut)
      rcases hτ w with h | h
      · rcases Finset.mem_insert.1 h with h | h
        · exact Or.inr (h ▸ hvt)
        · exact Or.inl h
      · exact Or.inr h
    push_neg at hvt
    set τ' : Ω → ℝ≥0 := fun w => if τ w = v then t else τ w with hτ'
    have hv_meas : MeasurableSet[Fil X v] {w | τ w = v} := hmeas v (Finset.mem_insert_self _ _) hvt
    have hτ'm : Measurable τ' := by
      refine Measurable.ite ?_ measurable_const hτm
      exact hle v _ hv_meas
    have h1 := ih τ' hτ'm (fun w => by
      simp only [τ']
      split_ifs with h
      · exact Or.inr le_rfl
      · rcases hτ w with h' | h'
        · rcases Finset.mem_insert.1 h' with h' | h'
          · exact absurd h' h
          · exact Or.inl h'
        · exact Or.inr h') (fun u hu hut => by
      have hne : u ≠ v := fun h => lt_irrefl _ (h ▸ hlt u hu)
      have : {w | τ' w = u} = {w | τ w = u} := by
        ext w; simp only [τ', Set.mem_setOf_eq]
        split_ifs with h
        · constructor
          · intro h'; exact absurd h' (ne_of_gt hut)
          · intro h'; exact absurd (h'.symm.trans h) hne
        · rfl
      rw [this]; exact hmeas u (Finset.mem_insert_of_mem hu) hut)
    -- the pointwise identity
    have hid : ∀ w, mpInc a b f X (min s (τ w)) (min t (τ w)) w =
        mpInc a b f X (min s (τ' w)) (min t (τ' w)) w -
          ({w | τ w = v}.indicator 1 w) * mpInc a b f X (max s v) t w := by
      intro w
      simp only [τ']
      by_cases h : τ w = v
      · simp only [h, if_true, Set.indicator_of_mem (show w ∈ {w | τ w = v} from h),
          Pi.one_apply, one_mul, min_self, min_eq_left hst, min_eq_right hvt.le]
        rcases le_total v s with hvs | hvs
        · rw [min_eq_right hvs, max_eq_left hvs, mpInc_self]; ring
        · rw [min_eq_left hvs, max_eq_right hvs,
            ← mpInc_add hgb ha hb hX.1 hf hfc s v t w]; ring
      · simp only [h, if_false, Set.indicator_of_notMem (show w ∉ {w | τ w = v} from h),
          zero_mul, sub_zero]
    simp_rw [hid, mul_sub]
    have hbd : ∀ (α β : Ω → ℝ≥0), Measurable α → Measurable β → (∀ w, α w ≤ β w) →
        (∀ w, β w ≤ t) → Integrable (fun w => G w * mpInc a b f X (α w) (β w) w) P := by
      intro α β hα hβ hαβ hβt
      refine integrable_of_bound (C := K * C)
        (hGm.mul (measurable_mpInc_var hgb ha hb hX.1 hf hfc hα hβ)).aestronglyMeasurable
        fun w => ?_
      rw [abs_mul]
      exact mul_le_mul (hK w) (hC X _ _ (hαβ w) (hβt w) w) (abs_nonneg _) (hK0 w)
    rw [integral_sub]
    · rw [h1, zero_sub, neg_eq_zero]
      have hGv : StronglyMeasurable[Fil X (max s v)]
          (fun w => G w * {w | τ w = v}.indicator 1 w) := by
        refine (hG.mono (Fil_mono X (le_max_left _ _))).mul ?_
        refine (Measurable.indicator measurable_const ?_).stronglyMeasurable
        exact (Fil_mono X (le_max_right s v)) _ hv_meas
      have := hist_general ha hb hgb hX hf hfc (max_le hst hvt.le) hGv (K := K) (fun w => by
        rw [abs_mul]
        by_cases h : τ w = v
        · simp [Set.indicator_of_mem (show w ∈ {w | τ w = v} from h), hK w]
        · simp [Set.indicator_of_notMem (show w ∉ {w | τ w = v} from h), hK0 w])
      rw [← this]; congr 1; funext w; ring
    · exact hbd _ _ (measurable_const.min hτ'm) (measurable_const.min hτ'm)
        (fun w => min_le_min_right _ hst) (fun w => min_le_left _ _)
    · refine integrable_of_bound (C := K * (1 * C)) ?_ fun w => ?_
      · exact (hGm.mul ((Measurable.indicator measurable_const (hle v _ hv_meas)).mul
          (measurable_mpInc ha hb hX.1 hf _ _))).aestronglyMeasurable
      · rw [abs_mul, abs_mul]
        refine mul_le_mul (hK w) (mul_le_mul ?_ (hC X _ _ (max_le hst hvt.le) le_rfl w)
          (abs_nonneg _) zero_le_one) (by positivity) (hK0 w)
        by_cases h : τ w = v
        · simp [Set.indicator_of_mem (show w ∈ {w | τ w = v} from h)]
        · simp [Set.indicator_of_notMem (show w ∉ {w | τ w = v} from h)]

/-- **Optional stopping** for a stopping time with values in `ℚ≥0`. -/
lemma optional_stopping (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Ω → ℝ} (hG : StronglyMeasurable[Fil X s] G)
    {K : ℝ} (hK : ∀ w, |G w| ≤ K) (τ : Ω → ℚ≥0)
    (hτ : ∀ v : ℚ≥0, MeasurableSet[Fil X v] {w | τ w = v}) :
    ∫ w, G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hle := Fil_le hX.1
  have hGm : Measurable G := (hG.mono (hle s)).measurable
  have hK0 : ∀ w, 0 ≤ K := fun w => le_trans (abs_nonneg _) (hK w)
  have hτm : Measurable τ := measurable_to_countable' fun v => hle (v : ℝ≥0) _ (hτ v)
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ≥0
  set F : ℕ → Finset ℚ≥0 := fun n => (Finset.range n).image e
  set τn : ℕ → Ω → ℝ≥0 := fun n w => if τ w ∈ F n then (τ w : ℝ≥0) else t
  have hτnm : ∀ n, Measurable (τn n) := by
    intro n
    refine Measurable.ite ?_ ((measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτm) measurable_const
    exact hτm (Set.toFinite _).measurableSet
  have h0 : ∀ n, ∫ w, G w * mpInc a b f X (min s (τn n w)) (min t (τn n w)) w ∂P = 0 := by
    intro n
    refine os_fin ha hb hgb hX hf hfc hst hG hK ((F n).image (fun q : ℚ≥0 => (q : ℝ≥0)))
      (τn n) (hτnm n) (fun w => ?_) (fun v hv hvt => ?_)
    · simp only [τn]
      split_ifs with h
      · exact Or.inl (Finset.mem_image_of_mem _ h)
      · exact Or.inr le_rfl
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
      have : {w | τn n w = (q : ℝ≥0)} = {w | τ w = q} := by
        ext w; simp only [τn, Set.mem_setOf_eq]
        split_ifs with h
        · exact ⟨fun h' => by exact_mod_cast h', fun h' => by rw [h']⟩
        · constructor
          · intro h'; exact absurd h' (ne_of_gt hvt)
          · intro h'; exact absurd (h' ▸ hq) h
      rw [this]
      exact hτ q
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n w => G w * mpInc a b f X (min s (τn n w)) (min t (τn n w)) w)
    (f := fun w => G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w)
    (fun _ => K * C)
    (fun n => (hGm.mul (measurable_mpInc_var hgb ha hb hX.1 hf hfc
      (measurable_const.min (hτnm n)) (measurable_const.min (hτnm n)))).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK w) (hC X _ _ (min_le_min_right _ hst) (min_le_left _ _) w)
        (abs_nonneg _) (hK0 w))
    (ae_of_all _ fun w => by
      obtain ⟨k, hk⟩ := he (τ w)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      have : τ w ∈ F n := Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩
      simp only [τn, if_pos this])
  simp only [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Reweighting by a nonnegative history -/

lemma solves_reweight (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    (c : ℝ≥0) {G : Ω → ℝ} (hG : StronglyMeasurable[Fil X c] G) {K : ℝ}
    (hK : ∀ w, |G w| ≤ K) (hG0 : ∀ w, 0 ≤ G w) (κ : ℝ) (hκ : 0 ≤ κ) :
    EthierKurtz.SolvesTimeInhomogeneousDiffusion (fun z => a (c + z.1, z.2))
      (fun z => b (c + z.1, z.2))
      (Measure.map (X c) (P.withDensity (fun w => ENNReal.ofReal (κ * G w))))
      (P.withDensity (fun w => ENNReal.ofReal (κ * G w))) (fun u w => X (c + u) w) := by
  have hle := Fil_le hX.1
  have hGm : Measurable G := (hG.mono (hle c)).measurable
  refine ⟨?_, by simp, ?_⟩
  · have : (fun z : ℝ≥0 × Ω => X (c + z.1) z.2) =
        (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun z => (c + z.1, z.2)) := rfl
    rw [this]
    exact hX.1.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  · intro f hf hfc s0 t0 hst n rr hrr h
    have hdens : Measurable (fun w => ENNReal.ofReal (κ * G w)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hGm)
    rw [integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (mul_nonneg hκ (hG0 _)), smul_eq_mul]
    -- the history at time `c + s0`
    set H : Ω → ℝ := fun w => (∏ i, h i (X (c + rr i) w)) * G w
    have hH : StronglyMeasurable[Fil X (c + s0)] H := by
      refine Measurable.stronglyMeasurable ?_
      refine Measurable.mul ?_ ((hG.mono (Fil_mono X le_self_add)).measurable)
      refine Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp ?_
      exact fun A hA => measurableSet_Fil X (add_le_add le_rfl (hrr i)) hA
    have hKH : ∀ w, |H w| ≤ (∏ i, ‖h i‖) * K := by
      intro w
      simp only [H, abs_mul]
      refine mul_le_mul ?_ (hK w) (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        fun i _ => (Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _
    have key := hist_general ha hb hgb hX hf hfc (add_le_add le_rfl hst) hH hKH
    calc _ = ∫ w, κ * (H w * mpInc a b f X (c + s0) (c + t0) w) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [H, mpInc, PI_Gf_eq]
          rw [EthierKurtz.LOCF.shift_inner a b X f c s0 t0 hst w]
          ring
      _ = 0 := by rw [integral_const_mul, key, mul_zero]

end mp

end EthierKurtz.LOC


-- ===== LOCX =====

/-! Continuous extension of rational paths. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

attribute [local instance] Classical.propDecidable

/-- rational approximations from below -/
noncomputable def qs (t : ℝ≥0) (n : ℕ) : ℚ≥0 := (⌊(t : ℝ) * (n + 1)⌋₊ : ℚ≥0) / (n + 1)

lemma qs_coe (t : ℝ≥0) (n : ℕ) :
    (((qs t n : ℚ≥0) : ℝ≥0) : ℝ) = (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) / (n + 1) := by
  simp [qs]

lemma qs_le (t : ℝ≥0) (n : ℕ) : ((qs t n : ℚ≥0) : ℝ≥0) ≤ t := by
  rw [← NNReal.coe_le_coe, qs_coe, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma qs_ge (t : ℝ≥0) (n : ℕ) :
    (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (((qs t n : ℚ≥0) : ℝ≥0) : ℝ) := by
  rw [qs_coe, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  have := Nat.lt_floor_add_one ((t : ℝ) * (n + 1))
  linarith

lemma dist_qs (t : ℝ≥0) (n : ℕ) :
    dist ((qs t n : ℚ≥0) : ℝ≥0) t ≤ 1 / ((n : ℝ) + 1) := by
  rw [NNReal.dist_eq, abs_le]
  have h1 := qs_ge t n
  have h2 : (((qs t n : ℚ≥0) : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast qs_le t n
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  constructor <;> linarith

lemma qs_tendsto (t : ℝ≥0) :
    Tendsto (fun n => ((qs t n : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => dist_qs t n) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- locally uniformly continuous rational paths -/
def UCset : Set (ℚ≥0 → E d) :=
  {ζ | ∀ N k : ℕ, ∃ m : ℕ, ∀ q q' : ℚ≥0, (q : ℝ≥0) ≤ N → (q' : ℝ≥0) ≤ N →
    dist (q : ℝ≥0) (q' : ℝ≥0) < 1 / ((m : ℝ) + 1) → dist (ζ q) (ζ q') ≤ 1 / ((k : ℝ) + 1)}

lemma measurableSet_UCset : MeasurableSet (UCset (d := d)) := by
  have : (UCset (d := d)) = ⋂ N : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q : ℚ≥0, ⋂ q' : ℚ≥0,
      ⋂ (_ : (q : ℝ≥0) ≤ N ∧ (q' : ℝ≥0) ≤ N ∧
        dist (q : ℝ≥0) (q' : ℝ≥0) < 1 / ((m : ℝ) + 1)),
      {ζ : ℚ≥0 → E d | dist (ζ q) (ζ q') ≤ 1 / ((k : ℝ) + 1)} := by
    ext ζ
    simp only [UCset, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h N k
      obtain ⟨m, hm⟩ := h N k
      exact ⟨m, fun q q' hq => hm q q' hq.1 hq.2.1 hq.2.2⟩
    · intro h N k
      obtain ⟨m, hm⟩ := h N k
      exact ⟨m, fun q q' h1 h2 h3 => hm q q' ⟨h1, h2, h3⟩⟩
  rw [this]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((measurable_pi_apply q).dist (measurable_pi_apply q'))
    measurable_const

lemma exists_k (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < ε :=
  exists_nat_one_div_lt hε

/-- the limit along the rational approximations -/
noncomputable def Lext (ζ : ℚ≥0 → E d) (u : ℝ≥0) : E d :=
  limUnder atTop (fun n => ζ (qs u n))

lemma tendsto_Lext {ζ : ℚ≥0 → E d} (hζ : ζ ∈ UCset) (u : ℝ≥0) :
    Tendsto (fun n => ζ (qs u n)) atTop (𝓝 (Lext ζ u)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_k ε hε
  obtain ⟨m, hm⟩ := hζ (⌈(u : ℝ)⌉₊) k
  refine ⟨2 * (m + 1), fun n hn => ?_⟩
  have hu : (u : ℝ≥0) ≤ (⌈(u : ℝ)⌉₊ : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; push_cast; exact Nat.le_ceil _
  refine lt_of_le_of_lt (hm _ _ ((qs_le u n).trans hu) ((qs_le u _).trans hu) ?_) hk
  have h1 := dist_qs u n
  have h2 := dist_qs u (2 * (m + 1))
  have hn' : ((2 * (m + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : 1 / ((n : ℝ) + 1) ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast at hn'; linarith
  have e2 : 1 / (((2 * (m + 1) : ℕ) : ℝ) + 1) ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  have e3 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
    field_simp; ring
  calc dist ((qs u n : ℚ≥0) : ℝ≥0) ((qs u (2 * (m + 1)) : ℚ≥0) : ℝ≥0)
      ≤ dist ((qs u n : ℚ≥0) : ℝ≥0) u + dist u ((qs u (2 * (m + 1)) : ℚ≥0) : ℝ≥0) :=
        dist_triangle _ _ _
    _ < 1 / ((m : ℝ) + 1) := by
        rw [dist_comm u]
        have : 1 / ((n : ℝ) + 1) + 1 / (((2 * (m + 1) : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
          have : 1 / ((n : ℝ) + 1) < 1 / (2 * ((m : ℝ) + 1)) := by
            apply one_div_lt_one_div_of_lt (by positivity)
            push_cast at hn'; linarith
          linarith
        linarith

lemma Lext_continuous {ζ : ℚ≥0 → E d} (hζ : ζ ∈ UCset) : Continuous (Lext ζ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨k, hk⟩ := exists_k ε hε
  obtain ⟨m, hm⟩ := hζ (⌈(u : ℝ)⌉₊ + 1) k
  refine ⟨min 1 (1 / (2 * ((m : ℝ) + 1))), by positivity, fun u' hu' => ?_⟩
  have hu'1 : dist u' u < 1 := lt_of_lt_of_le hu' (min_le_left _ _)
  have hu'2 : dist u' u < 1 / (2 * ((m : ℝ) + 1)) := lt_of_lt_of_le hu' (min_le_right _ _)
  have hN : ∀ v : ℝ≥0, dist v u < 1 ∨ v = u → (v : ℝ≥0) ≤ ((⌈(u : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) := by
    intro v hv
    rw [← NNReal.coe_le_coe]; push_cast
    have := Nat.le_ceil (u : ℝ)
    rcases hv with hv | rfl
    · rw [NNReal.dist_eq, abs_lt] at hv; linarith
    · linarith
  have hlim := (tendsto_Lext hζ u').dist (tendsto_Lext hζ u)
  have hev : ∀ᶠ n in atTop, dist (ζ (qs u' n)) (ζ (qs u n)) ≤ 1 / ((k : ℝ) + 1) := by
    have hδ : 0 < 1 / (2 * ((m : ℝ) + 1)) - dist u' u := by linarith
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt (half_pos hδ)
    filter_upwards [eventually_ge_atTop n0] with n hn
    refine hm _ _ ((qs_le u' n).trans (hN u' (Or.inl hu'1)))
      ((qs_le u n).trans (hN u (Or.inr rfl))) ?_
    have h1 := dist_qs u' n
    have h2 := dist_qs u n
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by linarith : n0 + 1 ≤ n + 1))
    have e3 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp; ring
    calc dist ((qs u' n : ℚ≥0) : ℝ≥0) ((qs u n : ℚ≥0) : ℝ≥0)
        ≤ dist ((qs u' n : ℚ≥0) : ℝ≥0) u' + dist u' u + dist u ((qs u n : ℚ≥0) : ℝ≥0) :=
          dist_triangle4 _ _ _ _
      _ < 1 / ((m : ℝ) + 1) := by
          have : 0 < 1 / (2 * ((m : ℝ) + 1)) := by positivity
          rw [dist_comm u]; linarith
  have := le_of_tendsto hlim hev
  exact lt_of_le_of_lt this hk

lemma Lext_rat {ζ : ℚ≥0 → E d} (hζ : ζ ∈ UCset) (q : ℚ≥0) : Lext ζ q = ζ q := by
  refine tendsto_nhds_unique (tendsto_Lext hζ q) ?_
  rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_k ε hε
  obtain ⟨m, hm⟩ := hζ (⌈((q : ℝ≥0) : ℝ)⌉₊) k
  refine ⟨m + 1, fun n hn => ?_⟩
  have hq : ((q : ℝ≥0) : ℝ≥0) ≤ (⌈((q : ℝ≥0) : ℝ)⌉₊ : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; push_cast; exact Nat.le_ceil _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hm _ _ ((qs_le _ n).trans hq) hq ?_) hk
  refine lt_of_le_of_lt (dist_qs _ n) ?_
  apply one_div_lt_one_div_of_lt (by positivity)
  have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

/-- the continuous extension (constant if the path is not locally uniformly continuous) -/
noncomputable def ext (ζ : ℚ≥0 → E d) : ℝ≥0 → E d :=
  if ζ ∈ UCset then Lext ζ else fun _ => ζ 0

lemma ext_continuous (ζ : ℚ≥0 → E d) : Continuous (ext ζ) := by
  unfold ext; split_ifs with h
  · exact Lext_continuous h
  · exact continuous_const

lemma ext_rat {ζ : ℚ≥0 → E d} (hζ : ζ ∈ UCset) (q : ℚ≥0) : ext ζ q = ζ q := by
  unfold ext; rw [if_pos hζ]; exact Lext_rat hζ q

lemma UCset_of_continuous {Y : ℝ≥0 → E d} (hY : Continuous Y) :
    (fun q : ℚ≥0 => Y q) ∈ UCset := by
  intro N k
  have hc : IsCompact (Set.Icc (0 : ℝ≥0) N) := isCompact_Icc
  have huc := hc.uniformContinuousOn_of_continuous hY.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, fun q q' hq hq' hqq => (hδ' _ ⟨bot_le, hq⟩ _ ⟨bot_le, hq'⟩
    (lt_trans hqq hm)).le⟩

lemma ext_of_continuous {Y : ℝ≥0 → E d} (hY : Continuous Y) :
    ext (fun q : ℚ≥0 => Y q) = Y := by
  funext u
  unfold ext; rw [if_pos (UCset_of_continuous hY)]
  exact tendsto_nhds_unique (tendsto_Lext (UCset_of_continuous hY) u)
    ((hY.tendsto u).comp (qs_tendsto u))

lemma measurable_ext_apply (u : ℝ≥0) : Measurable (fun ζ : ℚ≥0 → E d => ext ζ u) := by
  have h1 : Measurable (fun ζ : ℚ≥0 → E d => Lext ζ u) := by
    have := StronglyMeasurable.limUnder (l := atTop)
      (f := fun (n : ℕ) (ζ : ℚ≥0 → E d) => ζ (qs u n))
      (fun n => (measurable_pi_apply _).stronglyMeasurable)
    exact this.measurable
  have : (fun ζ : ℚ≥0 → E d => ext ζ u) =
      (UCset (d := d)).piecewise (fun ζ => Lext ζ u) (fun ζ => ζ 0) := by
    funext ζ; unfold ext; by_cases h : ζ ∈ UCset
    · rw [if_pos h, Set.piecewise_eq_of_mem _ _ _ h]
    · rw [if_neg h, Set.piecewise_eq_of_notMem _ _ _ h]
  rw [this]
  exact Measurable.piecewise measurableSet_UCset h1 (measurable_pi_apply _)

lemma measurable_ext :
    Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => ext p.2 p.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun u ζ => ext ζ u)
    (fun ζ => ext_continuous ζ) (fun u => measurable_ext_apply u)

end EthierKurtz.LOC


-- ===== LOCS =====

/-! Rational path space, stopping rules, stopped paths. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC

local notation "E" d => EuclideanSpace ℝ (Fin d)

open EthierKurtz.C1

variable {d : ℕ}

/-- the rational path of a process -/
def RP {Ω : Type*} (X : ℝ≥0 → Ω → E d) (w : Ω) : ℚ≥0 → E d := fun q => X q w

lemma measurable_RP {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : Measurable (RP X) :=
  measurable_pi_lambda _ fun q => measurable_eval' hX q

/-- two paths agree up to time `q` -/
def AgreeOn (q : ℚ≥0) (π π' : ℚ≥0 → E d) : Prop := ∀ q' ≤ q, π q' = π' q'

lemma AgreeOn.symm {q : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') : AgreeOn q π' π :=
  fun q' hq' => (h q' hq').symm

lemma AgreeOn.mono {q q₁ : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') (hq : q₁ ≤ q) :
    AgreeOn q₁ π π' := fun q' hq' => h q' (hq'.trans hq)

/-- a stopping rule on rational paths (Galmarino form) -/
def IsRule (σ : (ℚ≥0 → E d) → ℚ≥0) : Prop :=
  ∀ q π π', AgreeOn q π π' → (σ π ≤ q ↔ σ π' ≤ q)

lemma IsRule.eq_of_agree_le {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ) {q : ℚ≥0}
    {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') (hq : σ π ≤ q) : σ π' = σ π := by
  have h1 : σ π' ≤ σ π := (hσ (σ π) π π' (h.mono hq)).1 le_rfl
  have h2 : σ π ≤ σ π' := (hσ (σ π') π π' (h.mono (h1.trans hq))).2 le_rfl
  exact le_antisymm h1 h2

lemma IsRule.eq_of_agree {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ)
    {π π' : ℚ≥0 → E d} (h : AgreeOn (σ π) π π') : σ π' = σ π :=
  hσ.eq_of_agree_le h le_rfl

/-- the path stopped at a rule -/
def Stop (σ : (ℚ≥0 → E d) → ℚ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := fun q => π (min q (σ π))

/-- the path stopped at a deterministic time -/
def StopAt (v : ℚ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := fun q => π (min q v)

lemma agree_Stop (σ : (ℚ≥0 → E d) → ℚ≥0) (π : ℚ≥0 → E d) : AgreeOn (σ π) π (Stop σ π) :=
  fun q' hq' => by simp [Stop, min_eq_left hq']

lemma agree_StopAt (v : ℚ≥0) (π : ℚ≥0 → E d) : AgreeOn v π (StopAt v π) :=
  fun q' hq' => by simp [StopAt, min_eq_left hq']

lemma IsRule.Stop_eq {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ) (π : ℚ≥0 → E d) :
    σ (Stop σ π) = σ π := hσ.eq_of_agree (agree_Stop σ π)

lemma measurable_StopAt (v : ℚ≥0) : Measurable (StopAt (d := d) v) :=
  measurable_pi_lambda _ fun q => measurable_pi_apply _

lemma measurable_of_le_sets {α : Type*} [MeasurableSpace α] {τ : α → ℚ≥0}
    (h : ∀ q, MeasurableSet {x | τ x ≤ q}) : Measurable τ := by
  refine measurable_to_countable' fun v => ?_
  have : τ ⁻¹' {v} = {x | τ x ≤ v} \ ⋃ q ∈ {q : ℚ≥0 | q < v}, {x | τ x ≤ q} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, Set.mem_setOf_eq,
      Set.mem_iUnion, exists_prop, not_exists, not_and, not_le]
    constructor
    · rintro rfl; exact ⟨le_rfl, fun q hq => hq⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 (by
        by_contra hc; push_neg at hc
        exact lt_irrefl _ (h2 _ hc))
  rw [this]
  exact (h v).diff (MeasurableSet.biUnion (Set.to_countable _) fun q _ => h q)

lemma measurable_Stop {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : Measurable σ) :
    Measurable (Stop σ) := by
  refine measurable_pi_lambda _ fun q => ?_
  have : (fun π : ℚ≥0 → E d => Stop σ π q) =
      (fun p : (ℚ≥0 → E d) × ℚ≥0 => p.1 (min q p.2)) ∘ (fun π => (π, σ π)) := rfl
  rw [this]
  exact (measurable_from_prod_countable_left fun v => measurable_pi_apply (min q v)).comp
    (measurable_id.prodMk hσ)

/-- the level sets of a rule are measurable for the natural filtration -/
lemma IsRule.measurableSet_Fil {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ) (hσm : Measurable σ)
    {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d) (v : ℚ≥0) :
    MeasurableSet[Fil X v] {w | σ (RP X w) = v} := by
  have e : {w | σ (RP X w) = v} = (fun w => StopAt v (RP X w)) ⁻¹' {π | σ π = v} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro h
      have := hσ.eq_of_agree_le (agree_StopAt v (RP X w)) h.le
      rw [this, h]
    · intro h
      have := hσ.eq_of_agree_le (agree_StopAt v (RP X w)).symm h.le
      rw [this, h]
  rw [e]
  have hm : Measurable[Fil X v] (fun w => StopAt v (RP X w)) := by
    letI : MeasurableSpace Ω := Fil X v
    refine measurable_pi_lambda _ fun q => ?_
    intro A hA
    exact EthierKurtz.LOC.measurableSet_Fil X (by exact_mod_cast min_le_right q v) hA
  exact hm (hσm (measurableSet_singleton v))

lemma IsRule.measurableSet_le_Fil {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ)
    (hσm : Measurable σ) {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d) (s : ℝ≥0) :
    MeasurableSet[Fil X s] {w | ((σ (RP X w) : ℚ≥0) : ℝ≥0) ≤ s} := by
  have e : {w | ((σ (RP X w) : ℚ≥0) : ℝ≥0) ≤ s} =
      ⋃ v ∈ {v : ℚ≥0 | (v : ℝ≥0) ≤ s}, {w | σ (RP X w) = v} := by
    ext w; simp
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun v hv =>
    Fil_mono X hv _ (hσ.measurableSet_Fil hσm X v)

end EthierKurtz.LOC

namespace EthierKurtz.LOC

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Uniqueness of the rational path law among continuous solutions. -/
lemma pathlaw_unique
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 : EthierKurtz.LOCF.ShiftedOneDimUnique a b) (μ : Measure (E d))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E d) (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → E d) (hYc : ∀ w, Continuous (fun t => Y t w))
    (hY : SolvesTimeInhomogeneousDiffusion a b μ Q Y) :
    P.map (RP X) = Q.map (RP Y) := by
  have hXm := measurable_RP hX.1
  have hYm := measurable_RP hY.1
  have hPX := ProbabilityTheory.isProjectiveLimit_map (P := P)
    (X := fun (q : ℚ≥0) w => X q w) hXm.aemeasurable
  have hQY := ProbabilityTheory.isProjectiveLimit_map (P := Q)
    (X := fun (q : ℚ≥0) w => Y q w) hYm.aemeasurable
  have hfam : (fun I : Finset ℚ≥0 => P.map (fun w => I.restrict (fun q => X q w))) =
      (fun I : Finset ℚ≥0 => Q.map (fun w => I.restrict (fun q => Y q w))) := by
    funext I
    set n := I.card
    let t : Fin n → ℝ≥0 := fun i => ((I.equivFin.symm i : ℚ≥0) : ℝ≥0)
    have hfdd := EthierKurtz.LOCF.fdd_eq a b h1 μ P X hXc hX Q Y hYc hY n t
    let φ : (Fin n → E d) → (I → E d) := fun x j => x (I.equivFin j)
    have hφ : Measurable φ := measurable_pi_lambda _ fun j => measurable_pi_apply _
    have eX : (fun w => I.restrict (fun q => X q w)) = φ ∘ (fun w i => X (t i) w) := by
      funext w j; simp [φ, t, Finset.restrict]
    have eY : (fun w => I.restrict (fun q => Y q w)) = φ ∘ (fun w i => Y (t i) w) := by
      funext w j; simp [φ, t, Finset.restrict]
    have mX : Measurable (fun w i => X (t i) w) :=
      measurable_pi_lambda _ fun i => EthierKurtz.C1.measurable_eval' hX.1 _
    have mY : Measurable (fun w i => Y (t i) w) :=
      measurable_pi_lambda _ fun i => EthierKurtz.C1.measurable_eval' hY.1 _
    rw [eX, eY, ← Measure.map_map hφ mX, ← Measure.map_map hφ mY, hfdd]
  rw [hfam] at hPX
  have : ∀ I : Finset ℚ≥0, IsFiniteMeasure (Q.map (fun w => I.restrict (fun q => Y q w))) :=
    fun I => inferInstance
  exact hPX.unique hQY

end EthierKurtz.LOC


-- ===== LOCR =====

/-! The one-step stopping rule. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

attribute [local instance] Classical.propDecidable

/-- the increasing radii `rho i ↑ r/2` -/
noncomputable def rho (r : ℝ) (i : ℕ) : ℝ := r / 2 * (1 - (1 / 2 : ℝ) ^ (i + 2))

lemma rho_succ_sub (r : ℝ) (i : ℕ) : rho r (i + 1) - rho r i = r / 2 * (1 / 2) ^ (i + 3) := by
  unfold rho; ring

lemma rho_mono {r : ℝ} (hr : 0 ≤ r) {i j : ℕ} (hij : i ≤ j) : rho r i ≤ rho r j := by
  unfold rho
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ (i + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

lemma rho_zero (r : ℝ) : rho r 0 = 3 * r / 8 := by unfold rho; ring

lemma rho_le {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : rho r i ≤ r / 2 := by
  unfold rho
  have : 0 ≤ (1 / 2 : ℝ) ^ (i + 2) := by positivity
  nlinarith

/-- the path has left the ball of radius `rho i` by time `q` -/
def cross (x0 : E d) (r : ℝ) (i : ℕ) (q : ℚ≥0) (π : ℚ≥0 → E d) : Prop :=
  ∃ q' ≤ q, rho r i < dist (π q') x0

/-- grid points -/
def gp (m k : ℕ) : ℚ≥0 := (k : ℚ≥0) / (m + 1)

lemma gp_mono (m : ℕ) {k l : ℕ} (h : k ≤ l) : gp m k ≤ gp m l := by
  unfold gp; gcongr

/-- the first grid point of level `m i` at which the path has crossed radius `rho i`, capped -/
noncomputable def gi (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ) (i : ℕ) (π : ℚ≥0 → E d) : ℚ≥0 :=
  if h : ∃ k, cross x0 r i (gp (m i) k) π then min K (gp (m i) (Nat.find h)) else K

/-- the candidate `i` is good if the path stays within radius `rho (i+1)` up to `gi i` -/
def good (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ) (i : ℕ) (π : ℚ≥0 → E d) : Prop :=
  ¬ ∃ q' ≤ gi x0 r K m i π, rho r (i + 1) < dist (π q') x0

/-- the one-step rule -/
noncomputable def rule (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ) (π : ℚ≥0 → E d) : ℚ≥0 :=
  if h : ∃ i, good x0 r K m i π then gi x0 r K m (Nat.find h) π else K

section
variable (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ)

lemma gi_le (i : ℕ) (π : ℚ≥0 → E d) : gi x0 r K m i π ≤ K := by
  unfold gi; split_ifs <;> simp

lemma rule_le (π : ℚ≥0 → E d) : rule x0 r K m π ≤ K := by
  unfold rule; split_ifs
  · exact gi_le x0 r K m _ π
  · exact le_rfl

lemma gi_le_iff (i : ℕ) (π : ℚ≥0 → E d) (q : ℚ≥0) :
    gi x0 r K m i π ≤ q ↔ K ≤ q ∨ ∃ k, gp (m i) k ≤ q ∧ cross x0 r i (gp (m i) k) π := by
  unfold gi
  split_ifs with h
  · constructor
    · intro hq
      rcases min_le_iff.1 hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr ⟨_, hq, Nat.find_spec h⟩
    · rintro (hq | ⟨k, hk, hc⟩)
      · exact (min_le_left _ _).trans hq
      · exact (min_le_right _ _).trans ((gp_mono _ (Nat.find_min' h hc)).trans hk)
  · constructor
    · exact Or.inl
    · rintro (hq | ⟨k, -, hc⟩)
      · exact hq
      · exact absurd ⟨k, hc⟩ h

lemma cross_congr {i : ℕ} {q q1 : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') (hq : q1 ≤ q) :
    cross x0 r i q1 π ↔ cross x0 r i q1 π' := by
  unfold cross
  constructor
  · rintro ⟨q', hq', hd⟩; exact ⟨q', hq', by rwa [← h q' (hq'.trans hq)]⟩
  · rintro ⟨q', hq', hd⟩; exact ⟨q', hq', by rwa [h q' (hq'.trans hq)]⟩

lemma gi_isRule (i : ℕ) : IsRule (gi x0 r K m i) := by
  intro q π π' h
  rw [gi_le_iff, gi_le_iff]
  constructor
  · rintro (hq | ⟨k, hk, hc⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨k, hk, (cross_congr x0 r h hk).1 hc⟩
  · rintro (hq | ⟨k, hk, hc⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨k, hk, (cross_congr x0 r h hk).2 hc⟩

lemma good_congr {i : ℕ} {q : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π')
    (hq : gi x0 r K m i π ≤ q) : good x0 r K m i π ↔ good x0 r K m i π' := by
  have he := (gi_isRule x0 r K m i).eq_of_agree_le h hq
  unfold good
  rw [he]
  constructor
  · rintro hn ⟨q', hq', hd⟩; exact hn ⟨q', hq', by rwa [h q' (hq'.trans hq)]⟩
  · rintro hn ⟨q', hq', hd⟩; exact hn ⟨q', hq', by rwa [← h q' (hq'.trans hq)]⟩

lemma gi_mono_good {r : ℝ} (hr : 0 ≤ r) {i j : ℕ} {π : ℚ≥0 → E d}
    (hg : good x0 r K m i π) (hij : i ≤ j) : gi x0 r K m i π ≤ gi x0 r K m j π := by
  by_contra hlt
  push_neg at hlt
  have hjK : gi x0 r K m j π < K := lt_of_lt_of_le hlt (gi_le x0 r K m i π)
  have hc : cross x0 r j (gi x0 r K m j π) π := by
    unfold gi at hjK ⊢
    split_ifs at hjK ⊢ with h
    · rw [min_eq_right (le_of_not_ge fun h' => by rw [min_eq_left h'] at hjK; exact lt_irrefl _ hjK)]
      exact Nat.find_spec h
    · exact absurd hjK (lt_irrefl _)
  obtain ⟨q', hq', hd⟩ := hc
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact lt_irrefl _ hlt
  exact hg ⟨q', hq'.trans hlt.le, lt_of_le_of_lt (rho_mono hr (by omega)) hd⟩

lemma rule_le_iff {r : ℝ} (hr : 0 ≤ r) (π : ℚ≥0 → E d) (q : ℚ≥0) :
    rule x0 r K m π ≤ q ↔ K ≤ q ∨ ∃ i, good x0 r K m i π ∧ gi x0 r K m i π ≤ q := by
  unfold rule
  split_ifs with h
  · constructor
    · intro hq; exact Or.inr ⟨_, Nat.find_spec h, hq⟩
    · rintro (hq | ⟨i, hi, hq⟩)
      · exact (gi_le x0 r K m _ π).trans hq
      · exact (gi_mono_good x0 K m hr (Nat.find_spec h) (Nat.find_min' h hi)).trans hq
  · constructor
    · exact Or.inl
    · rintro (hq | ⟨i, hi, -⟩)
      · exact hq
      · exact absurd ⟨i, hi⟩ h

lemma rule_isRule {r : ℝ} (hr : 0 ≤ r) : IsRule (rule x0 r K m) := by
  intro q π π' h
  rw [rule_le_iff x0 K m hr, rule_le_iff x0 K m hr]
  constructor
  · rintro (hq | ⟨i, hi, hq⟩)
    · exact Or.inl hq
    · refine Or.inr ⟨i, (good_congr x0 r K m h hq).1 hi, ?_⟩
      rwa [(gi_isRule x0 r K m i).eq_of_agree_le h hq]
  · rintro (hq | ⟨i, hi, hq⟩)
    · exact Or.inl hq
    · refine Or.inr ⟨i, (good_congr x0 r K m h.symm hq).1 hi, ?_⟩
      rwa [(gi_isRule x0 r K m i).eq_of_agree_le h.symm hq]

lemma measurableSet_cross (i : ℕ) (q : ℚ≥0) :
    MeasurableSet {π : ℚ≥0 → E d | cross x0 r i q π} := by
  have : {π : ℚ≥0 → E d | cross x0 r i q π} =
      ⋃ q' ∈ {q' : ℚ≥0 | q' ≤ q}, {π | rho r i < dist (π q') x0} := by
    ext π; simp [cross]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun q' _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply q').dist measurable_const)

lemma measurable_gi (i : ℕ) : Measurable (gi (d := d) x0 r K m i) := by
  refine measurable_of_le_sets fun q => ?_
  have : {π : ℚ≥0 → E d | gi x0 r K m i π ≤ q} =
      {_π | K ≤ q} ∪ ⋃ k, ({_π | gp (m i) k ≤ q} ∩ {π | cross x0 r i (gp (m i) k) π}) := by
    ext π; simp [gi_le_iff]
  rw [this]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (measurableSet_cross x0 r i _))

lemma measurableSet_good (i : ℕ) : MeasurableSet {π : ℚ≥0 → E d | good x0 r K m i π} := by
  have : {π : ℚ≥0 → E d | good x0 r K m i π} =
      ⋂ v : ℚ≥0, ({π | gi x0 r K m i π = v}ᶜ ∪
        ⋂ q' ∈ {q' : ℚ≥0 | q' ≤ v}, {π | dist (π q') x0 ≤ rho r (i + 1)}) := by
    ext π
    simp only [good, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro hg v
      by_cases hv : gi x0 r K m i π = v
      · right; intro q' hq'; push_neg at hg; exact hg q' (hv ▸ hq')
      · left; exact hv
    · intro h ⟨q', hq', hd⟩
      rcases h _ with h | h
      · exact h rfl
      · exact absurd (h q' hq') (not_le.2 hd)
  rw [this]
  refine MeasurableSet.iInter fun v => (((measurable_gi x0 r K m i)
    (measurableSet_singleton v)).compl).union ?_
  exact MeasurableSet.biInter (Set.to_countable _) fun q' _ =>
    measurableSet_le ((measurable_pi_apply q').dist measurable_const) measurable_const

lemma measurable_rule {r : ℝ} (hr : 0 ≤ r) : Measurable (rule (d := d) x0 r K m) := by
  refine measurable_of_le_sets fun q => ?_
  have : {π : ℚ≥0 → E d | rule x0 r K m π ≤ q} =
      {_π | K ≤ q} ∪ ⋃ i, ({π | good x0 r K m i π} ∩ {π | gi x0 r K m i π ≤ q}) := by
    ext π; simp [rule_le_iff x0 K m hr]
  rw [this]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun i =>
    (measurableSet_good x0 r K m i).inter (measurable_gi x0 r K m i (MeasurableSet.of_discrete : MeasurableSet (Set.Iic q))))

/-- on success the path stays within radius `r/2` up to the rule -/
lemma rule_inball {r : ℝ} (hr : 0 ≤ r) {π : ℚ≥0 → E d} (h : ∃ i, good x0 r K m i π)
    {q : ℚ≥0} (hq : q ≤ rule x0 r K m π) : dist (π q) x0 ≤ r / 2 := by
  unfold rule at hq
  rw [dif_pos h] at hq
  obtain ⟨i, hi⟩ : ∃ i, Nat.find h = i := ⟨_, rfl⟩
  have hg : good x0 r K m i π := hi ▸ Nat.find_spec h
  rw [hi] at hq
  unfold good at hg
  push_neg at hg
  exact (hg q hq).trans (rho_le hr _)

/-- if the rule stops before the cap, the path has moved beyond radius `3r/8` -/
lemma rule_displace {r : ℝ} (hr : 0 ≤ r) {π : ℚ≥0 → E d} (h : rule x0 r K m π < K) :
    ∃ q' ≤ rule x0 r K m π, 3 * r / 8 < dist (π q') x0 := by
  unfold rule at h ⊢
  split_ifs at h ⊢ with hg
  · set i := Nat.find hg
    unfold gi at h ⊢
    split_ifs at h ⊢ with hk
    · have hmin : min K (gp (m i) (Nat.find hk)) = gp (m i) (Nat.find hk) :=
        min_eq_right (le_of_not_ge fun h' => by rw [min_eq_left h'] at h; exact lt_irrefl _ h)
      rw [hmin]
      obtain ⟨q', hq', hd⟩ := Nat.find_spec hk
      exact ⟨q', hq', lt_of_le_of_lt (by rw [← rho_zero]; exact rho_mono hr (Nat.zero_le _)) hd⟩
    · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

/-- a bad candidate forces a large oscillation over a short time -/
lemma bad_osc {r : ℝ} (hr : 0 < r) {π : ℚ≥0 → E d} (h0 : dist (π 0) x0 < r / 8) {i : ℕ}
    (hb : ¬ good x0 r K m i π) :
    ∃ q1 q2 : ℚ≥0, q1 < q2 ∧ q2 ≤ K ∧ ((q2 : ℚ) - q1 ≤ 1 / ((m i : ℚ) + 1)) ∧
      r / 2 * (1 / 2) ^ (i + 3) < dist (π q2) (π q1) := by
  unfold good at hb
  push_neg at hb
  obtain ⟨q', hq', hd⟩ := hb
  have hq'K : q' ≤ K := hq'.trans (gi_le x0 r K m i π)
  set k0 := ⌈q' * ((m i : ℚ≥0) + 1)⌉₊ with hk0
  have hk0pos : k0 ≠ 0 := by
    intro h0'
    rw [hk0, Nat.ceil_eq_zero] at h0'
    have hq0 : q' = 0 := by
      have : q' * ((m i : ℚ≥0) + 1) = 0 := le_antisymm h0' (by positivity)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    subst hq0
    have := rho_mono hr.le (Nat.zero_le (i + 1))
    rw [rho_zero] at this
    linarith
  set q3 := gp (m i) (k0 - 1) with hq3
  have hgp : ∀ k : ℕ, ((gp (m i) k : ℚ≥0) : ℚ) = k / ((m i : ℚ) + 1) := by
    intro k; simp [gp]
  have hq3lt : q3 < q' := by
    rw [← NNRat.coe_lt_coe, hq3, hgp, div_lt_iff₀ (by positivity)]
    have := Nat.ceil_lt_add_one (show (0:ℚ≥0) ≤ q' * ((m i : ℚ≥0) + 1) by positivity)
    rw [← hk0] at this
    have h1 : ((k0 - 1 : ℕ) : ℚ) = (k0 : ℚ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk0pos)]; simp
    rw [h1]
    have : ((k0 : ℚ≥0) : ℚ) < ((q' * ((m i : ℚ≥0) + 1) + 1 : ℚ≥0) : ℚ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hq'le : (q' : ℚ) ≤ k0 / ((m i : ℚ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have := Nat.le_ceil (q' * ((m i : ℚ≥0) + 1))
    rw [← hk0] at this
    have : ((q' * ((m i : ℚ≥0) + 1) : ℚ≥0) : ℚ) ≤ ((k0 : ℚ≥0) : ℚ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hnc : ¬ cross x0 r i q3 π := by
    intro hc
    have hex : ∃ k, cross x0 r i (gp (m i) k) π := ⟨_, hc⟩
    have : gi x0 r K m i π ≤ q3 := by
      rw [gi_le_iff]; exact Or.inr ⟨_, le_rfl, hc⟩
    exact lt_irrefl _ (lt_of_lt_of_le hq3lt (hq'.trans this))
  have hd3 : dist (π q3) x0 ≤ rho r i := by
    by_contra hc; push_neg at hc; exact hnc ⟨q3, le_rfl, hc⟩
  refine ⟨q3, q', hq3lt, hq'K, ?_, ?_⟩
  · have h1 : ((k0 - 1 : ℕ) : ℚ) = (k0 : ℚ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk0pos)]; simp
    rw [hq3, hgp, h1]
    have : (k0 : ℚ) / ((m i : ℚ) + 1) - ((k0 : ℚ) - 1) / ((m i : ℚ) + 1) =
        1 / ((m i : ℚ) + 1) := by field_simp; ring
    linarith
  · have := dist_triangle (π q') (π q3) x0
    have e := rho_succ_sub r i
    linarith

end

end EthierKurtz.LOC


-- ===== LOCI =====

/-! The iterated stopping rules and the finiteness of the number of steps. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- the path restarted at time `c` -/
def shiftP (c : ℚ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := fun q => π (c + q)

lemma measurable_shiftP (c : ℚ≥0) : Measurable (shiftP (d := d) c) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma AgreeOn.shiftP {q c : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') (hc : c ≤ q) :
    AgreeOn (q - c) (shiftP c π) (shiftP c π') := fun q' hq' =>
  h _ (by
    have := add_le_add_left hq' c
    rw [add_comm (q - c) c, add_tsub_cancel_of_le hc, add_comm] at this
    exact this)

section iter
variable (cen : ℕ → E d) (R : ℕ → ℝ) (J : (E d) → ℕ) (m : ℕ → ℕ → ℕ) (N : ℚ≥0)

/-- the rule of a stage started at time `c`, with the ball chosen from the starting point -/
noncomputable def srule (c : ℚ≥0) (π : ℚ≥0 → E d) : ℚ≥0 :=
  rule (cen (J (π 0))) (R (J (π 0))) (N - c) (m (J (π 0))) π

/-- the iterated stopping times -/
noncomputable def sig : ℕ → (ℚ≥0 → E d) → ℚ≥0
  | 0 => fun _ => 0
  | k + 1 => fun π => sig k π + srule cen R J m N (sig k π) (shiftP (sig k π) π)

lemma sig_succ (k : ℕ) (π : ℚ≥0 → E d) :
    sig cen R J m N (k + 1) π =
      sig cen R J m N k π + srule cen R J m N (sig cen R J m N k π)
        (shiftP (sig cen R J m N k π) π) := rfl

variable (hR : ∀ j, 0 < R j) (hJm : Measurable J)
include hR

lemma srule_isRule (c : ℚ≥0) : IsRule (srule (d := d) cen R J m N c) := by
  intro q π π' h
  have h0 : π 0 = π' 0 := h 0 bot_le
  unfold srule
  rw [h0]
  exact rule_isRule _ _ _ (hR _).le q π π' h

include hJm in
lemma measurable_srule (c : ℚ≥0) : Measurable (srule (d := d) cen R J m N c) := by
  have hF : Measurable (fun p : (ℚ≥0 → E d) × ℕ =>
      rule (cen p.2) (R p.2) (N - c) (m p.2) p.1) :=
    measurable_from_prod_countable_left fun j => by
      dsimp only
      exact measurable_rule (d := d) (cen j) (N - c) (m j) (hR j).le
  have e : srule (d := d) cen R J m N c = (fun p : (ℚ≥0 → E d) × ℕ =>
      rule (cen p.2) (R p.2) (N - c) (m p.2) p.1) ∘ (fun π => (π, J (π 0))) := rfl
  rw [e]
  exact hF.comp (measurable_id.prodMk (hJm.comp (measurable_pi_apply (0 : ℚ≥0))))

omit hR in
lemma srule_le (c : ℚ≥0) (π : ℚ≥0 → E d) : srule cen R J m N c π ≤ N - c :=
  rule_le _ _ _ _ π

omit hR in
lemma sig_le (k : ℕ) (π : ℚ≥0 → E d) : sig cen R J m N k π ≤ N := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rw [sig_succ]
    have := add_le_add (le_refl (sig cen R J m N k π))
      (srule_le cen R J m N (sig cen R J m N k π) (shiftP (sig cen R J m N k π) π))
    rwa [add_tsub_cancel_of_le ih] at this

omit hR in
lemma sig_mono_succ (k : ℕ) (π : ℚ≥0 → E d) :
    sig cen R J m N k π ≤ sig cen R J m N (k + 1) π := by
  rw [sig_succ]; exact le_self_add

omit hR in
lemma sig_mono {k l : ℕ} (hkl : k ≤ l) (π : ℚ≥0 → E d) :
    sig cen R J m N k π ≤ sig cen R J m N l π := by
  induction hkl with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (sig_mono_succ cen R J m N _ π)

lemma sig_isRule (k : ℕ) : IsRule (sig (d := d) cen R J m N k) := by
  induction k with
  | zero => intro q π π' _; simp [sig]
  | succ k ih =>
    intro q π π' h
    rw [sig_succ, sig_succ]
    by_cases hc : sig cen R J m N k π ≤ q
    · have he := ih.eq_of_agree_le h hc
      rw [he]
      set c := sig cen R J m N k π
      have hs := srule_isRule cen R J m N hR c (q - c) _ _ (h.shiftP hc)
      constructor
      · intro hq
        have : srule cen R J m N c (shiftP c π) ≤ q - c := le_tsub_of_add_le_left hq
        have := hs.1 this
        calc c + srule cen R J m N c (shiftP c π') ≤ c + (q - c) := add_le_add (le_refl c) this
          _ = q := add_tsub_cancel_of_le hc
      · intro hq
        have : srule cen R J m N c (shiftP c π') ≤ q - c := le_tsub_of_add_le_left hq
        have := hs.2 this
        calc c + srule cen R J m N c (shiftP c π) ≤ c + (q - c) := add_le_add (le_refl c) this
          _ = q := add_tsub_cancel_of_le hc
    · push_neg at hc
      have hc' : q < sig cen R J m N k π' := by
        by_contra hh; push_neg at hh
        exact absurd ((ih q π π' h).2 hh) (not_le.2 hc)
      constructor
      · intro hq; exact absurd (le_self_add.trans hq) (not_le.2 hc)
      · intro hq; exact absurd (le_self_add.trans hq) (not_le.2 hc')

include hJm in
lemma measurable_sig (k : ℕ) : Measurable (sig (d := d) cen R J m N k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hF : Measurable (fun p : (ℚ≥0 → E d) × ℚ≥0 =>
        p.2 + srule cen R J m N p.2 (shiftP p.2 p.1)) :=
      measurable_from_prod_countable_left fun c =>
        measurable_const.add ((measurable_srule cen R J m N hR hJm c).comp (measurable_shiftP c))
    have e : sig (d := d) cen R J m N (k + 1) = (fun p : (ℚ≥0 → E d) × ℚ≥0 =>
        p.2 + srule cen R J m N p.2 (shiftP p.2 p.1)) ∘ (fun π => (π, sig cen R J m N k π)) := rfl
    rw [e]
    exact hF.comp (measurable_id.prodMk ih)

/-- **Finitely many steps.** Along a continuous path the iterated rules reach the cap. -/
lemma sig_reaches (hJ : ∀ x, dist x (cen (J x)) < R (J x) / 8)
    (hJmin : ∀ x j, dist x (cen j) < R j / 8 → J x ≤ j)
    {Y : ℝ≥0 → E d} (hY : Continuous Y) :
    ∃ k, sig cen R J m N k (fun q => Y q) = N := by
  set π : ℚ≥0 → E d := fun q => Y q with hπ
  by_contra hne
  push_neg at hne
  have hlt : ∀ k, sig cen R J m N k π < N := fun k =>
    lt_of_le_of_ne (sig_le cen R J m N k π) (hne k)
  set c : ℕ → ℝ≥0 := fun k => ((sig cen R J m N k π : ℚ≥0) : ℝ≥0) with hcdef
  have hcmono : Monotone c := fun k l hkl => by
    simp only [hcdef]; exact_mod_cast sig_mono cen R J m N hkl π
  have hcbdd : BddAbove (Set.range c) := ⟨(N : ℝ≥0), by
    rintro _ ⟨k, rfl⟩; simp only [hcdef]; exact_mod_cast sig_le cen R J m N k π⟩
  set cinf := ⨆ k, c k with hcinf
  have hct : Tendsto c atTop (𝓝 cinf) := tendsto_atTop_ciSup hcmono hcbdd
  have hcle : ∀ k, c k ≤ cinf := fun k => le_ciSup hcbdd k
  -- displacement at every step
  have hstep : ∀ k, ∃ u : ℝ≥0, c k ≤ u ∧ u ≤ c (k + 1) ∧
      R (J (Y (c k))) / 4 < dist (Y u) (Y (c k)) := by
    intro k
    set s := sig cen R J m N k π
    have hsucc := hlt (k + 1)
    rw [sig_succ] at hsucc
    have hK : srule cen R J m N s (shiftP s π) < N - s := by
      have := hsucc
      exact lt_tsub_iff_left.2 this
    have h0 : shiftP s π 0 = Y (c k) := by simp [shiftP, hπ, hcdef, s]
    unfold srule at hK
    rw [h0] at hK
    obtain ⟨q', hq', hd⟩ := rule_displace _ _ _ (hR _).le hK
    refine ⟨((s + q' : ℚ≥0) : ℝ≥0), ?_, ?_, ?_⟩
    · simp only [hcdef, s]; exact_mod_cast le_self_add
    · simp only [hcdef, sig_succ]
      have : s + q' ≤ s + srule cen R J m N s (shiftP s π) := by
        unfold srule; rw [h0]; exact add_le_add (le_refl s) hq'
      exact_mod_cast this
    · have hstart := hJ (Y (c k))
      have e : shiftP s π q' = Y ((s + q' : ℚ≥0) : ℝ≥0) := rfl
      rw [e] at hd
      have := dist_triangle (Y ((s + q' : ℚ≥0) : ℝ≥0)) (Y (c k)) (cen (J (Y (c k))))
      linarith
  -- the limit point
  set p := Y cinf
  set j0 := J p
  have hp := hJ p
  set ε := R j0 / 8 - dist p (cen j0) with hε
  have hεpos : 0 < ε := by simp only [hε]; linarith
  set ρ := (Finset.range (j0 + 1)).inf' ⟨0, by simp⟩ R with hρ
  have hρpos : 0 < ρ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (j0 + 1)) ⟨0, by simp⟩ R
    rw [hρ, hj]; exact hR j
  have hρle : ∀ j ≤ j0, ρ ≤ R j := fun j hj =>
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hY cinf (min ε (ρ / 8)) (by positivity)
  have hev : ∀ᶠ k in atTop, dist (c k) cinf < δ := (Metric.tendsto_nhds.1 hct) δ hδ
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨u, hu1, hu2, hu3⟩ := hstep k
  have hdu : dist u cinf < δ := by
    have h1 := hcle (k + 1)
    rw [NNReal.dist_eq] at hk ⊢
    have : (u : ℝ) ≤ cinf := by exact_mod_cast hu2.trans h1
    have : (c k : ℝ) ≤ u := by exact_mod_cast hu1
    rw [abs_sub_lt_iff] at hk ⊢
    constructor <;> linarith [hk.1, hk.2]
  have hYu := hcont u hdu
  have hYk := hcont (c k) hk
  have hJk : J (Y (c k)) ≤ j0 := by
    apply hJmin
    have := dist_triangle (Y (c k)) p (cen j0)
    have : dist (Y (c k)) p < ε := lt_of_lt_of_le hYk (min_le_left _ _)
    linarith
  have hRk := hρle _ hJk
  have : dist (Y u) (Y (c k)) < ρ / 4 := by
    have := dist_triangle (Y u) p (Y (c k))
    have h1 : dist (Y u) p < ρ / 8 := lt_of_lt_of_le hYu (min_le_right _ _)
    have h2 : dist p (Y (c k)) < ρ / 8 := by
      rw [dist_comm]; exact lt_of_lt_of_le hYk (min_le_right _ _)
    linarith
  linarith

end iter

end EthierKurtz.LOC


-- ===== LOCP =====

/-! The patching lemma. -/

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.LOC
open EthierKurtz.C1

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

attribute [local instance] Classical.propDecidable

lemma diffusionOperator_congr_pt {a a' : (E d) → ((E d) →L[ℝ] (E d))} {b b' : (E d) → (E d)}
    {f : (E d) → ℝ} {x : E d} (ha : a x = a' x) (hb : b x = b' x) :
    diffusionOperator a b f x = diffusionOperator a' b' f x := by
  unfold diffusionOperator; rw [ha, hb]

section split
variable {Ω : Type*} [MeasurableSpace Ω]
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

lemma mpInc_split (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → E d} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ≥0) (w : Ω) :
    mpInc a b f X s t w = mpInc a b f X (min s c) (min t c) w +
      mpInc a b f X (max s c) (max t c) w := by
  rcases le_total c s with hcs | hsc
  · rw [min_eq_right hcs, min_eq_right (hcs.trans hst), max_eq_left hcs,
      max_eq_left (hcs.trans hst), mpInc_self, zero_add]
  rcases le_total c t with hct | htc
  · rw [min_eq_left hsc, min_eq_right hct, max_eq_right hsc, max_eq_left hct,
      mpInc_add hgb ha hb hX hf hfc]
  · rw [min_eq_left hsc, min_eq_left htc, max_eq_right hsc, max_eq_right htc, mpInc_self,
      add_zero]

/-- `mpInc` only depends on the path of the given sample on `[s,t]`. -/
lemma mpInc_congr {Ω' : Type*} {X : ℝ≥0 → Ω → E d} {Y : ℝ≥0 → Ω' → E d}
    {a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : (E d) → ℝ} {s t : ℝ≥0} (hst : s ≤ t) {w : Ω} {w' : Ω'}
    (hXY : ∀ u, s ≤ u → u ≤ t → X u w = Y u w')
    (hab : ∀ u, s ≤ u → u ≤ t → a (u, X u w) = a' (u, X u w) ∧ b (u, X u w) = b' (u, X u w)) :
    mpInc a b f X s t w = mpInc a' b' f Y s t w' := by
  have hint : PI (Gf a b f) X s t w = PI (Gf a' b' f) Y s t w' := by
    unfold PI
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by exact_mod_cast hst)] at hu
    have hu1 : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans s.2 hu.1)]; exact hu.1
    have hu2 : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have e := hXY _ hu1 hu2
    have h2 := hab _ hu1 hu2
    show diffusionOperator (fun y => a (u.toNNReal, y)) (fun y => b (u.toNNReal, y)) f
        (X u.toNNReal w) = diffusionOperator (fun y => a' (u.toNNReal, y))
          (fun y => b' (u.toNNReal, y)) f (Y u.toNNReal w')
    rw [← e]
    exact diffusionOperator_congr_pt (a := fun y => a (u.toNNReal, y))
      (a' := fun y => a' (u.toNNReal, y)) (b := fun y => b (u.toNNReal, y))
      (b' := fun y => b' (u.toNNReal, y)) h2.1 h2.2
  have e1 := hXY t hst le_rfl
  have e2 := hXY s le_rfl hst
  simp only [mpInc]
  rw [e1, e2, hint]

end split

/-- the continuation process attached to a restart value, a restart point and a rational path -/
noncomputable def Wc (v : ℚ≥0) (x : E d) (ζ : ℚ≥0 → E d) (u : ℝ≥0) : E d :=
  x + (ext ζ (u - v) - ext ζ 0)

lemma measurable_Wc (v : ℚ≥0) :
    Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => Wc v z.2.1 z.2.2 z.1) := by
  have he := measurable_ext (d := d)
  have h1 : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => ext z.2.2 (z.1 - (v : ℝ≥0))) := by
    have hp : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => (z.1 - (v : ℝ≥0), z.2.2)) :=
      (measurable_fst.sub_const _).prodMk (measurable_snd.comp measurable_snd)
    have := he.comp hp
    simpa only [Function.comp_def] using this
  have h2 : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => ext z.2.2 0) := by
    have hp : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => ((0 : ℝ≥0), z.2.2)) :=
      measurable_const.prodMk (measurable_snd.comp measurable_snd)
    have := he.comp hp
    simpa only [Function.comp_def] using this
  have h0 : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => z.2.1) :=
    measurable_fst.comp measurable_snd
  exact h0.add (h1.sub h2)

lemma Wc_of_continuous {v : ℚ≥0} {Z : ℝ≥0 → E d} (hZ : Continuous Z) (u : ℝ≥0) :
    Wc v (Z 0) (fun q => Z q) u = Z (u - v) := by
  unfold Wc
  rw [ext_of_continuous hZ]; abel

/-- the kernel property: `κ` is the conditional law of the path of a continuous local solution
given its initial point -/
def GK (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : ℚ≥0) (ν : Measure (E d)) (κ : Kernel (E d) (ℚ≥0 → E d)) : Prop :=
  IsMarkovKernel κ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
    letI : MeasurableSpace Ω' := m'
    ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ Z : ℝ≥0 → Ω' → E d,
      (∀ w, Continuous (fun t => Z t w)) ∧
      SolvesTimeInhomogeneousDiffusion (fun z => a' ((v : ℝ≥0) + z.1, z.2))
        (fun z => b' ((v : ℝ≥0) + z.1, z.2)) ν P' Z ∧
      ν ⊗ₘ κ = P'.map (fun w => (Z 0 w, RP Z w))

lemma exists_GK
    {a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (v : ℚ≥0) (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (hex : ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ Z : ℝ≥0 → Ω' → E d,
        (∀ w, Continuous (fun t => Z t w)) ∧
        SolvesTimeInhomogeneousDiffusion (fun z => a' ((v : ℝ≥0) + z.1, z.2))
          (fun z => b' ((v : ℝ≥0) + z.1, z.2)) ν P' Z) :
    ∃ κ, GK a' b' v ν κ := by
  obtain ⟨Ω', m', P', hP', Z, hZc, hZ⟩ := hex
  let _ := m'
  refine ⟨condDistrib (RP Z) (Z 0) P', inferInstance, Ω', m', P', hP', Z, hZc, hZ, ?_⟩
  rw [← hZ.2.1]
  exact compProd_map_condDistrib (measurable_RP hZ.1).aemeasurable

lemma mpInc_shift {Ω' : Type*}
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : (E d) → ℝ) (Z : ℝ≥0 → Ω' → E d) (v : ℝ≥0) {s0 t0 : ℝ≥0} (hvs : v ≤ s0)
    (hst : s0 ≤ t0) (w : Ω') :
    mpInc a b f (fun u w => Z (u - v) w) s0 t0 w =
      mpInc (fun z => a (v + z.1, z.2)) (fun z => b (v + z.1, z.2)) f Z (s0 - v) (t0 - v) w := by
  have h := EthierKurtz.LOCF.shift_inner a b (fun u w => Z (u - v) w) f v (s0 - v) (t0 - v)
    (tsub_le_tsub_right hst v) w
  simp only [add_tsub_cancel_left] at h
  rw [add_tsub_cancel_of_le hvs, add_tsub_cancel_of_le (hvs.trans hst)] at h
  simp only [mpInc, PI_Gf_eq]
  rw [h]

lemma abs_prod_ite_le {n : ℕ} (h : Fin n → (E d) →ᵇ ℝ) (c : Fin n → Prop) (x : Fin n → E d) :
    |∏ i, (if c i then h i (x i) else 1)| ≤ ∏ i, max ‖h i‖ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · exact ((Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _).trans (le_max_left _ _)
  · simp

lemma measurable_prod_ite {α : Type*} [MeasurableSpace α] {n : ℕ} (h : Fin n → (E d) →ᵇ ℝ)
    (c : Fin n → Prop) {x : Fin n → α → E d} (hx : ∀ i, Measurable (x i)) :
    Measurable (fun p => ∏ i, (if c i then h i (x i p) else 1)) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  by_cases hc : c i
  · simp only [hc, if_true]; exact (h i).continuous.measurable.comp (hx i)
  · simp only [hc, if_false]; exact measurable_const

/-- The continuation identity: integrated against the conditional path law of a local solution,
the martingale increment after the restart time vanishes for almost every restart point. -/
lemma cont_ae_zero
    {a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha' : Measurable a') (hb' : Measurable b') (hgb' : GB a' b') (v : ℚ≥0)
    (hgbv : GB (fun z => a' ((v : ℝ≥0) + z.1, z.2)) (fun z => b' ((v : ℝ≥0) + z.1, z.2)))
    {ν : Measure (E d)} [IsProbabilityMeasure ν] {κ : Kernel (E d) (ℚ≥0 → E d)}
    (hκ : GK a' b' v ν κ)
    {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (hvt : (v : ℝ≥0) ≤ t) {n : ℕ} (rr : Fin n → ℝ≥0)
    (hrr : ∀ i, rr i ≤ s) (h : Fin n → (E d) →ᵇ ℝ) :
    ∀ᵐ x ∂ν, ∫ ζ, mpInc a' b' f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
        (max s v) t (x, ζ) *
        ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v x ζ (rr i)) else 1) ∂(κ x) = 0 := by
  obtain ⟨hκM, Ω', m', P', hP', Z, hZc, hZ, hjoint⟩ := hκ
  let _ := m'
  set Y : ℝ≥0 → (E d) × (ℚ≥0 → E d) → E d := fun u p => Wc v p.1 p.2 u with hY
  have hYm : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => Y z.1 z.2) := measurable_Wc v
  set Φ : (E d) × (ℚ≥0 → E d) → ℝ := fun p => mpInc a' b' f Y (max s v) t p *
    ∏ i, (if (v : ℝ≥0) < rr i then h i (Y (rr i) p) else 1) with hΦ
  have hΦm : Measurable Φ := (measurable_mpInc ha' hb' hYm hf _ _).mul
    (measurable_prod_ite h _ fun i => measurable_eval' hYm _)
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := (E d) × (ℚ≥0 → E d)) hgb' hf hfc t
  set B := C * ∏ i, max ‖h i‖ 1 with hB
  have hB0 : 0 ≤ B := mul_nonneg hC0 (Finset.prod_nonneg fun _ _ => by positivity)
  have hΦb : ∀ p, |Φ p| ≤ B := by
    intro p
    simp only [hΦ, abs_mul]
    exact mul_le_mul (hC Y _ _ (max_le hst hvt) le_rfl p) (abs_prod_ite_le h _ _)
      (abs_nonneg _) hC0
  set φ : (E d) → ℝ := fun x => ∫ ζ, Φ (x, ζ) ∂(κ x) with hφ
  have hφm : Measurable φ :=
    (hΦm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hφb : ∀ x, |φ x| ≤ B := by
    intro x
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun ζ => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hΦb _
    · simp
  have hzero : φ =ᵐ[ν] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ _ =>
      (integrable_of_bound hφm.aestronglyMeasurable hφb).integrableOn) fun S hS _ => ?_
    have hInd : Measurable (fun x : E d => S.indicator (1 : (E d) → ℝ) x) :=
      measurable_const.indicator hS
    have hint : Integrable (fun p : (E d) × (ℚ≥0 → E d) => S.indicator 1 p.1 * Φ p) (ν ⊗ₘ κ) := by
      refine integrable_of_bound ((hInd.comp measurable_fst).mul hΦm).aestronglyMeasurable
        (C := 1 * B) fun p => ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (hΦb p) (abs_nonneg _) zero_le_one
      by_cases hp : p.1 ∈ S <;> simp [Set.indicator, hp]
    calc ∫ x in S, φ x ∂ν = ∫ x, S.indicator 1 x * φ x ∂ν := by
          rw [← integral_indicator hS]; congr 1; funext x
          by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
      _ = ∫ x, ∫ ζ, S.indicator 1 (x, ζ).1 * Φ (x, ζ) ∂(κ x) ∂ν := by
          congr 1; funext x; simp only [hφ]; rw [integral_const_mul]
      _ = ∫ p, S.indicator 1 p.1 * Φ p ∂(ν ⊗ₘ κ) := (Measure.integral_compProd hint).symm
      _ = ∫ w, S.indicator 1 (Z 0 w) * Φ (Z 0 w, RP Z w) ∂P' := by
          have hm2 : Measurable (fun p : (E d) × (ℚ≥0 → E d) => S.indicator 1 p.1 * Φ p) :=
            (hInd.comp measurable_fst).mul hΦm
          rw [hjoint, integral_map ((measurable_eval' hZ.1 0).prodMk
            (measurable_RP hZ.1)).aemeasurable hm2.aestronglyMeasurable]
      _ = ∫ w, (S.indicator 1 (Z 0 w) *
            ∏ i, (if (v : ℝ≥0) < rr i then h i (Z (rr i - v) w) else 1)) *
            mpInc (fun z => a' ((v : ℝ≥0) + z.1, z.2)) (fun z => b' ((v : ℝ≥0) + z.1, z.2))
              f Z (max s v - v) (t - v) w ∂P' := by
          congr 1; funext w
          have hYZ : ∀ u, Y u (Z 0 w, RP Z w) = Z (u - v) w := fun u =>
            Wc_of_continuous (hZc w) u
          have e1 : mpInc a' b' f Y (max s v) t (Z 0 w, RP Z w) =
              mpInc a' b' f (fun u w => Z (u - v) w) (max s v) t w :=
            mpInc_congr (max_le hst hvt) (fun u _ _ => hYZ u) (fun _ _ _ => ⟨rfl, rfl⟩)
          rw [mpInc_shift a' b' f Z v (le_max_right _ _) (max_le hst hvt)] at e1
          simp only [hΦ, e1, hYZ]
          ring
      _ = 0 := by
          refine hist_general (ha'.comp (measurable_const.add measurable_fst |>.prodMk
              measurable_snd)) (hb'.comp (measurable_const.add measurable_fst |>.prodMk
              measurable_snd)) hgbv hZ hf hfc (tsub_le_tsub_right (max_le hst hvt) _) ?_
            (K := 1 * ∏ i, max ‖h i‖ 1) fun w => ?_
          · refine Measurable.stronglyMeasurable ?_
            letI : MeasurableSpace Ω' := Fil Z (max s v - v)
            refine Measurable.mul ?_ (measurable_prod_ite h _ fun i => ?_)
            · refine hInd.comp ?_
              intro A hA
              exact measurableSet_Fil Z bot_le hA
            · intro A hA
              exact measurableSet_Fil Z (tsub_le_tsub_right ((hrr i).trans (le_max_left _ _)) _) hA
          · rw [abs_mul]
            refine mul_le_mul ?_ (abs_prod_ite_le h _ _) (abs_nonneg _) zero_le_one
            by_cases hp : Z 0 w ∈ S <;> simp [Set.indicator, hp]
  filter_upwards [hzero] with x hx
  exact hx

section rlaw
variable {Ω : Type*} [MeasurableSpace Ω]

/-- the normalised law of `X v` on the event `{τ = v}` -/
noncomputable def rlaw (P : Measure Ω) (X : ℝ≥0 → Ω → E d) (τ : Ω → ℚ≥0) (v : ℚ≥0) :
    Measure (E d) :=
  if P {w | τ w = v} = 0 then Measure.dirac 0
  else (P {w | τ w = v})⁻¹ • (P.restrict {w | τ w = v}).map (X v)

lemma rlaw_prob (P : Measure Ω) [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E d} {v : ℚ≥0} (hXv : Measurable (X v))
    {τ : Ω → ℚ≥0} (hτ : Measurable τ) : IsProbabilityMeasure (rlaw P X τ v) := by
  unfold rlaw
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, Measure.map_apply hXv MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

lemma ae_of_ae_rlaw (P : Measure Ω) [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E d} {v : ℚ≥0} (hXv : Measurable (X v))
    {τ : Ω → ℚ≥0} (hτ : Measurable τ) {p : (E d) → Prop} (h : ∀ᵐ x ∂(rlaw P X τ v), p x) :
    ∀ᵐ w ∂P, τ w = v → p (X v w) := by
  have hS : MeasurableSet {w | τ w = v} := hτ (measurableSet_singleton v)
  unfold rlaw at h
  split_ifs at h with h0
  · rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) h0
    simp only [Set.mem_setOf_eq, _root_.not_imp] at hw
    exact hw.1
  · have h1 : (P {w | τ w = v})⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    rw [Measure.ae_ennreal_smul_measure_iff h1] at h
    exact (ae_restrict_iff' hS).1 (ae_of_ae_map hXv.aemeasurable h)

end rlaw

lemma integral_fst_compProd {Ω : Type*} [MeasurableSpace Ω] {β : Type*} [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel Ω β) [IsMarkovKernel K]
    {g : Ω → ℝ} (hg : Measurable g) :
    ∫ p, g p.1 ∂(P ⊗ₘ K) = ∫ w, g w ∂P := by
  rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  congr 1
  exact Measure.fst_compProd P K

section glue
variable {Ω : Type*} [MeasurableSpace Ω]

/-- the process glued at the restart time `τ`: `X` up to `τ`, then the continuation -/
noncomputable def glue (τ : Ω → ℚ≥0) (X : ℝ≥0 → Ω → E d) (u : ℝ≥0)
    (p : Ω × (ℚ≥0 → E d)) : E d :=
  if u ≤ ((τ p.1 : ℚ≥0) : ℝ≥0) then X u p.1 else Wc (τ p.1) (X (τ p.1) p.1) p.2 u

lemma glue_of_le (τ : Ω → ℚ≥0) (X : ℝ≥0 → Ω → E d) {u : ℝ≥0} {p : Ω × (ℚ≥0 → E d)}
    (hu : u ≤ τ p.1) : glue τ X u p = X u p.1 := by
  unfold glue; rw [if_pos hu]

lemma Wc_self (v : ℚ≥0) (x : E d) (ζ : ℚ≥0 → E d) : Wc v x ζ v = x := by
  unfold Wc; simp

lemma glue_of_ge (τ : Ω → ℚ≥0) (X : ℝ≥0 → Ω → E d) {u : ℝ≥0} {p : Ω × (ℚ≥0 → E d)}
    (hu : (τ p.1 : ℝ≥0) ≤ u) : glue τ X u p = Wc (τ p.1) (X (τ p.1) p.1) p.2 u := by
  unfold glue
  split_ifs with h
  · have : u = τ p.1 := le_antisymm h hu
    rw [this, Wc_self]
  · rfl

lemma Wc_continuous (v : ℚ≥0) (x : E d) (ζ : ℚ≥0 → E d) : Continuous (Wc v x ζ) := by
  unfold Wc
  exact continuous_const.add (((ext_continuous _).comp
    (continuous_id.sub continuous_const)).sub continuous_const)

lemma glue_continuous (τ : Ω → ℚ≥0) {X : ℝ≥0 → Ω → E d} (hXc : ∀ w, Continuous (fun t => X t w))
    (p : Ω × (ℚ≥0 → E d)) : Continuous (fun u => glue τ X u p) := by
  unfold glue
  refine Continuous.if_le (hXc p.1) (Wc_continuous _ _ _) continuous_id continuous_const ?_
  intro u hu
  rw [hu, Wc_self]

lemma measurable_glue {τ : Ω → ℚ≥0} (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) :
    Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) => glue τ X z.1 z.2) := by
  have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) :=
    (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτ
  have hS : MeasurableSet {z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) | z.1 ≤ ((τ z.2.1 : ℚ≥0) : ℝ≥0)} :=
    measurableSet_le measurable_fst (hτr.comp (measurable_fst.comp measurable_snd))
  have h1 : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) => X z.1 z.2.1) :=
    hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) =>
      Wc (τ z.2.1) (X (τ z.2.1) z.2.1) z.2.2 z.1) := by
    have hF : Measurable (fun y : (ℝ≥0 × (Ω × (ℚ≥0 → E d))) × ℚ≥0 =>
        Wc y.2 (X y.2 y.1.2.1) y.1.2.2 y.1.1) := by
      refine measurable_from_prod_countable_left fun v => ?_
      have hp : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) =>
          (z.1, (X v z.2.1, z.2.2))) :=
        measurable_fst.prodMk (((measurable_eval' hX v).comp (measurable_fst.comp
          measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
      have := (measurable_Wc (d := d) v).comp hp
      simpa only [Function.comp_def] using this
    have := hF.comp (measurable_id.prodMk (hτ.comp (measurable_fst.comp measurable_snd)))
    simpa only [Function.comp_def, id] using this
  unfold glue
  exact Measurable.ite hS h1 h2

/-- the kernel choosing the continuation kernel at the restart value and point -/
noncomputable def gkernel (κ : ℚ≥0 → Kernel (E d) (ℚ≥0 → E d)) {τ : Ω → ℚ≥0}
    (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : Kernel Ω (ℚ≥0 → E d) where
  toFun w := κ (τ w) (X (τ w) w)
  measurable' := by
    have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) :=
      (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτ
    have hXτ : Measurable (fun w => X (τ w) w) := hX.comp (hτr.prodMk measurable_id)
    have hF : Measurable (fun p : (E d) × ℚ≥0 => κ p.2 p.1) :=
      measurable_from_prod_countable_left fun v => (κ v).measurable
    exact hF.comp (hXτ.prodMk hτ)

lemma gkernel_apply (κ : ℚ≥0 → Kernel (E d) (ℚ≥0 → E d)) {τ : Ω → ℚ≥0}
    (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (w : Ω) :
    gkernel κ hτ hX w = κ (τ w) (X (τ w) w) := rfl

instance gkernel_markov (κ : ℚ≥0 → Kernel (E d) (ℚ≥0 → E d)) [∀ v, IsMarkovKernel (κ v)]
    {τ : Ω → ℚ≥0} (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : IsMarkovKernel (gkernel κ hτ hX) :=
  ⟨fun w => by rw [gkernel_apply]; infer_instance⟩

end glue

/-- **Patching lemma.** A continuous solution of the global problem, stopped at a rule before
leaving the region where the local coefficients agree with the global ones, can be continued
by conditional laws of local solutions to a continuous solution of the local problem with the
same stopped path law. -/
theorem patching
    {a a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b) (ha' : Measurable a') (hb' : Measurable b')
    (hgb : GB a b) (hgb' : GB a' b')
    (hgbv : ∀ v : ℚ≥0, GB (fun z => a' ((v : ℝ≥0) + z.1, z.2)) (fun z => b' ((v : ℝ≥0) + z.1, z.2)))
    (x0 : E d) (r : ℝ) (K : ℚ≥0)
    (hagree : ∀ u : ℝ≥0, u ≤ K → ∀ x, dist x x0 < r → a' (u, x) = a (u, x) ∧ b' (u, x) = b (u, x))
    (hexist : ∀ (v : ℚ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
        letI : MeasurableSpace Ω' := m'
        ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ Z : ℝ≥0 → Ω' → E d,
          (∀ w, Continuous (fun t => Z t w)) ∧
          SolvesTimeInhomogeneousDiffusion (fun z => a' ((v : ℝ≥0) + z.1, z.2))
            (fun z => b' ((v : ℝ≥0) + z.1, z.2)) ν P' Z)
    (σ : (ℚ≥0 → E d) → ℚ≥0) (hσm : Measurable σ) (hσ : IsRule σ) (hσK : ∀ π, σ π ≤ K)
    {ρ : Measure (E d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E d) (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b ρ P X)
    (hreg : ∀ᵐ w ∂P, ∀ u : ℝ≥0, u ≤ σ (RP X w) → dist (X u w) x0 < r) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ W : ℝ≥0 → Ω' → E d,
        (∀ w, Continuous (fun t => W t w)) ∧ SolvesTimeInhomogeneousDiffusion a' b' ρ P' W ∧
        P'.map (fun w => Stop σ (RP W w)) = P.map (fun w => Stop σ (RP X w)) := by
  obtain ⟨τ, hτdef⟩ : ∃ τ : Ω → ℚ≥0, τ = fun w => σ (RP X w) := ⟨_, rfl⟩
  have hτw : ∀ w, σ (RP X w) = τ w := fun w => by rw [hτdef]
  have hXm := hX.1
  have hτm : Measurable τ := by rw [hτdef]; exact hσm.comp (measurable_RP hXm)
  have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) :=
    (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτm
  have hτF : ∀ v : ℚ≥0, MeasurableSet[Fil X v] {w | τ w = v} := by
    intro v; rw [hτdef]; exact hσ.measurableSet_Fil hσm X v
  have hτK : ∀ w, τ w ≤ K := fun w => by rw [← hτw]; exact hσK _
  have hν : ∀ v, IsProbabilityMeasure (rlaw P X τ v) := fun v =>
    rlaw_prob P (measurable_eval' hXm _) hτm
  choose κ hκ using fun v => @exists_GK d a' b' v (rlaw P X τ v) (hν v) (hexist v _ (hν v))
  have hκM : ∀ v, IsMarkovKernel (κ v) := fun v => (hκ v).1
  obtain ⟨Kg, hKg⟩ : ∃ Kg : Kernel Ω (ℚ≥0 → E d), Kg = gkernel κ hτm hXm := ⟨_, rfl⟩
  have hKgM : IsMarkovKernel Kg := by rw [hKg]; exact gkernel_markov κ hτm hXm
  have hKw : ∀ w, Kg w = κ (τ w) (X (τ w) w) := by intro w; rw [hKg]; rfl
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ≥0 → Ω × (ℚ≥0 → E d) → E d, W = glue τ X := ⟨_, rfl⟩
  have hWm : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) => W z.1 z.2) := by
    rw [hWdef]; exact measurable_glue hτm hXm
  have hWX : ∀ p : Ω × (ℚ≥0 → E d), ∀ u : ℝ≥0, u ≤ τ p.1 → W u p = X u p.1 := by
    intro p u hu; rw [hWdef]; exact glue_of_le τ X hu
  have hWc : ∀ p : Ω × (ℚ≥0 → E d), ∀ u : ℝ≥0, (τ p.1 : ℝ≥0) ≤ u →
      W u p = Wc (τ p.1) (X (τ p.1) p.1) p.2 u := by
    intro p u hu; rw [hWdef]; exact glue_of_ge τ X hu
  have hWcont : ∀ p, Continuous (fun u => W u p) := by
    intro p; rw [hWdef]; exact glue_continuous τ hXc p
  have hσW : ∀ p : Ω × (ℚ≥0 → E d), σ (RP W p) = τ p.1 := by
    intro p
    rw [← hτw]
    apply hσ.eq_of_agree
    intro q hq
    exact (hWX p q (by rw [← hτw]; exact_mod_cast hq)).symm
  have hstop : ∀ p : Ω × (ℚ≥0 → E d), Stop σ (RP W p) = Stop σ (RP X p.1) := by
    intro p; funext q
    simp only [Stop, RP]
    rw [hσW p, hτw]
    exact hWX p _ (by exact_mod_cast min_le_right _ _)
  have hfst : (P ⊗ₘ Kg).map Prod.fst = P := Measure.fst_compProd P Kg
  refine ⟨Ω × (ℚ≥0 → E d), inferInstance, P ⊗ₘ Kg, inferInstance, W, hWcont,
    ⟨hWm, ?_, ?_⟩, ?_⟩
  · have : W 0 = (X 0) ∘ Prod.fst := funext fun p => hWX p 0 bot_le
    rw [this, ← Measure.map_map (measurable_eval' hXm 0) measurable_fst, hfst]
    exact hX.2.1
  swap
  · have : (fun p => Stop σ (RP W p)) = (fun w => Stop σ (RP X w)) ∘ Prod.fst := funext hstop
    have hm : Measurable (fun w => Stop σ (RP X w)) := (measurable_Stop hσm).comp (measurable_RP hXm)
    rw [this, ← Measure.map_map hm measurable_fst, hfst]
  intro f hf hfc s t hst n rr hrr h
  show ∫ p, mpInc a' b' f W s t p * ∏ i, h i (W (rr i) p) ∂(P ⊗ₘ Kg) = 0
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω × (ℚ≥0 → E d)) hgb' hf hfc (max t (K : ℝ≥0))
  set Bh : ℝ := ∏ i, ‖h i‖ with hBh
  have hBh0 : 0 ≤ Bh := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hHb : ∀ {α : Type} (Y : ℝ≥0 → α → E d) (p : α), |∏ i, h i (Y (rr i) p)| ≤ Bh := by
    intro α Y p
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      fun i _ => (Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _
  have hHm : Measurable (fun p : Ω × (ℚ≥0 → E d) => ∏ i, h i (W (rr i) p)) :=
    Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (measurable_eval' hWm _)
  have hτ1 : Measurable (fun p : Ω × (ℚ≥0 → E d) => ((τ p.1 : ℚ≥0) : ℝ≥0)) :=
    hτr.comp measurable_fst
  have hsplit : ∀ p : Ω × (ℚ≥0 → E d), mpInc a' b' f W s t p =
      mpInc a' b' f W (min s (τ p.1)) (min t (τ p.1)) p +
        mpInc a' b' f W (max s (τ p.1)) (max t (τ p.1)) p :=
    fun p => mpInc_split hgb' ha' hb' hWm hf hfc hst _ p
  have hint : ∀ (α β : Ω × (ℚ≥0 → E d) → ℝ≥0), Measurable α → Measurable β →
      (∀ p, α p ≤ β p) → (∀ p, β p ≤ max t (K : ℝ≥0)) →
      Integrable (fun p => mpInc a' b' f W (α p) (β p) p * ∏ i, h i (W (rr i) p)) (P ⊗ₘ Kg) := by
    intro α β hα hβ hαβ hβt
    refine integrable_of_bound (C := C * Bh)
      ((measurable_mpInc_var hgb' ha' hb' hWm hf hfc hα hβ).mul hHm).aestronglyMeasurable
      fun p => ?_
    rw [abs_mul]
    exact mul_le_mul (hC W _ _ (hαβ p) (hβt p) p) (hHb W p) (abs_nonneg _) hC0
  have hτK' : ∀ p : Ω × (ℚ≥0 → E d), ((τ p.1 : ℚ≥0) : ℝ≥0) ≤ K := fun p => by
    exact_mod_cast hτK p.1
  simp_rw [hsplit, add_mul]
  rw [integral_add (hint _ _ (measurable_const.min hτ1) (measurable_const.min hτ1)
      (fun p => min_le_min_right _ hst) (fun p => (min_le_left _ _).trans (le_max_left _ _)))
    (hint _ _ (measurable_const.max hτ1) (measurable_const.max hτ1)
      (fun p => max_le_max_right _ hst) (fun p => max_le (le_max_left _ _)
        ((hτK' p).trans (le_max_right _ _))))]
  -- part 1: before the restart time
  have part1 : ∫ p, mpInc a' b' f W (min s (τ p.1)) (min t (τ p.1)) p *
      ∏ i, h i (W (rr i) p) ∂(P ⊗ₘ Kg) = 0 := by
    set G : Ω → ℝ := fun w => {w | s < ((τ w : ℚ≥0) : ℝ≥0)}.indicator 1 w *
      ∏ i, h i (X (rr i) w) with hG
    set F1 : Ω → ℝ := fun w => mpInc a' b' f X (min s (τ w)) (min t (τ w)) w * G w with hF1
    have hSm : MeasurableSet[Fil X s] {w | s < ((τ w : ℚ≥0) : ℝ≥0)} := by
      have := (hσ.measurableSet_le_Fil hσm X s).compl
      simp only [hτw] at this
      convert this using 1
      ext w; simp
    have hGF : StronglyMeasurable[Fil X s] G := by
      refine Measurable.stronglyMeasurable ?_
      letI : MeasurableSpace Ω := Fil X s
      refine Measurable.mul (measurable_const.indicator hSm) ?_
      refine Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp ?_
      intro A hA
      exact measurableSet_Fil X (hrr i) hA
    have hGb : ∀ w, |G w| ≤ 1 * Bh := by
      intro w
      simp only [hG, abs_mul]
      refine mul_le_mul ?_ (hHb X w) (abs_nonneg _) zero_le_one
      by_cases hw : s < ((τ w : ℚ≥0) : ℝ≥0) <;> simp [Set.indicator, hw]
    have hGm : Measurable G := (hGF.mono (Fil_le hXm s)).measurable
    have hF1m : Measurable F1 :=
      (measurable_mpInc_var hgb' ha' hb' hXm hf hfc (measurable_const.min hτr)
        (measurable_const.min hτr)).mul hGm
    have hpt : ∀ p : Ω × (ℚ≥0 → E d),
        mpInc a' b' f W (min s (τ p.1)) (min t (τ p.1)) p * ∏ i, h i (W (rr i) p) = F1 p.1 := by
      intro p
      simp only [hF1, hG]
      by_cases hs : ((τ p.1 : ℚ≥0) : ℝ≥0) ≤ s
      · rw [min_eq_right hs, min_eq_right (hs.trans hst), mpInc_self, mpInc_self]; ring
      · push_neg at hs
        rw [Set.indicator_of_mem (show p.1 ∈ {w | s < ((τ w : ℚ≥0) : ℝ≥0)} from hs),
          Pi.one_apply, one_mul]
        have hH : ∏ i, h i (W (rr i) p) = ∏ i, h i (X (rr i) p.1) :=
          Finset.prod_congr rfl fun i _ => by rw [hWX p _ ((hrr i).trans hs.le)]
        rw [hH]
        congr 1
        exact mpInc_congr (min_le_min_right _ hst) (fun u _ hu => hWX p u (hu.trans
          (min_le_right _ _))) (fun _ _ _ => ⟨rfl, rfl⟩)
    have hae : F1 =ᵐ[P] fun w => G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w := by
      filter_upwards [hreg] with w hw
      simp only [hF1]
      rw [mul_comm]
      congr 1
      by_cases hs : ((τ w : ℚ≥0) : ℝ≥0) ≤ min t (τ w)
      · refine mpInc_congr (min_le_min_right _ hst) (fun u _ _ => rfl) fun u _ hu => ?_
        have hut : u ≤ τ w := hu.trans (min_le_right _ _)
        have hd : dist (X u w) x0 < r := hw u (by rw [hτw]; exact hut)
        exact hagree u (hut.trans (by exact_mod_cast hτK w)) _ hd
      · refine mpInc_congr (min_le_min_right _ hst) (fun u _ _ => rfl) fun u _ hu => ?_
        have hut : u ≤ τ w := hu.trans (min_le_right _ _)
        have hd : dist (X u w) x0 < r := hw u (by rw [hτw]; exact hut)
        exact hagree u (hut.trans (by exact_mod_cast hτK w)) _ hd
    calc _ = ∫ p, F1 p.1 ∂(P ⊗ₘ Kg) := integral_congr_ae (ae_of_all _ hpt)
      _ = ∫ w, F1 w ∂P := integral_fst_compProd P Kg hF1m
      _ = ∫ w, G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w ∂P := integral_congr_ae hae
      _ = 0 := optional_stopping ha hb hgb hX hf hfc hst hGF hGb τ hτF
  -- part 2: after the restart time
  have part2 : ∫ p, mpInc a' b' f W (max s (τ p.1)) (max t (τ p.1)) p *
      ∏ i, h i (W (rr i) p) ∂(P ⊗ₘ Kg) = 0 := by
    rw [Measure.integral_compProd (hint _ _ (measurable_const.max hτ1) (measurable_const.max hτ1)
      (fun p => max_le_max_right _ hst) (fun p => max_le (le_max_left _ _)
        ((hτK' p).trans (le_max_right _ _))))]
    refine integral_eq_zero_of_ae ?_
    have key : ∀ v : ℚ≥0, ∀ᵐ w ∂P, τ w = v → ∫ ζ, mpInc a' b' f W (max s (τ (w, ζ).1))
        (max t (τ (w, ζ).1)) (w, ζ) * ∏ i, h i (W (rr i) (w, ζ)) ∂(Kg w) = 0 := by
      intro v
      by_cases hvt : t ≤ (v : ℝ≥0)
      · refine ae_of_all _ fun w hτv => ?_
        refine integral_eq_zero_of_ae (ae_of_all _ fun ζ => ?_)
        simp only [hτv, max_eq_right hvt, max_eq_right (hst.trans hvt), mpInc_self, zero_mul,
          Pi.zero_apply]
      push_neg at hvt
      have hca := cont_ae_zero ha' hb' hgb' v (hgbv v) (hκ v) hf hfc hst hvt.le rr hrr h
      have hca' := ae_of_ae_rlaw P (measurable_eval' hXm (v : ℝ≥0)) hτm hca
      filter_upwards [hca'] with w hw hτv
      specialize hw hτv
      rw [hKw w]
      have hpt : ∀ ζ, mpInc a' b' f W (max s (τ (w, ζ).1)) (max t (τ (w, ζ).1)) (w, ζ) *
          ∏ i, h i (W (rr i) (w, ζ)) =
          (∏ i, (if (v : ℝ≥0) < rr i then 1 else h i (X (rr i) w))) *
          (mpInc a' b' f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
            (max s v) t (X v w, ζ) *
            ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v (X v w) ζ (rr i)) else 1)) := by
        intro ζ
        have hWv : ∀ u : ℝ≥0, (v : ℝ≥0) ≤ u → W u (w, ζ) = Wc v (X v w) ζ u := by
          intro u hu
          have := hWc (w, ζ) u (by simpa [hτv] using hu)
          simpa [hτv] using this
        have e1 : mpInc a' b' f W (max s (τ (w, ζ).1)) (max t (τ (w, ζ).1)) (w, ζ) =
            mpInc a' b' f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
              (max s v) t (X v w, ζ) := by
          simp only [hτv, max_eq_left hvt.le]
          exact mpInc_congr (max_le hst hvt.le)
            (fun u hu _ => hWv u ((le_max_right _ _).trans hu)) (fun _ _ _ => ⟨rfl, rfl⟩)
        have e2 : ∏ i, h i (W (rr i) (w, ζ)) =
            (∏ i, (if (v : ℝ≥0) < rr i then 1 else h i (X (rr i) w))) *
            ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v (X v w) ζ (rr i)) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : (v : ℝ≥0) < rr i
          · simp only [hi, if_true, one_mul]; rw [hWv _ hi.le]
          · simp only [hi, if_false, mul_one]
            push_neg at hi
            rw [hWX (w, ζ) _ (by simpa [hτv] using hi)]
        rw [e1, e2]; ring
      rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul, hτv, hw, mul_zero]
    filter_upwards [ae_all_iff.2 key] with w hw
    exact hw (τ w) rfl
  rw [part1, part2, add_zero]

end EthierKurtz.LOC


-- ===== LOCC =====

/-! Claim S: uniqueness of the stopped path law for one stage. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace EthierKurtz.LOC
open EthierKurtz.C1

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

lemma GB_of_bound
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) : GB a b := by
  obtain ⟨M, hM⟩ := h
  exact GB_of_local fun C _ => ⟨M, fun z _ => hM z⟩

lemma hlocal_shift
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) (c : ℝ≥0) :
    ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a (c + z.1, z.2)‖ ≤ M ∧ ‖b (c + z.1, z.2)‖ ≤ M := by
  intro C hC
  have hc : Continuous (fun z : ℝ≥0 × (E d) => (c + z.1, z.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  obtain ⟨M, hM⟩ := hlocal _ (hC.image hc)
  exact ⟨M, fun z hz => hM _ ⟨z, hz, rfl⟩⟩

lemma measurable_shift_coef {β : Type*} [MeasurableSpace β]
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → β} (ha : Measurable a) (c : ℝ≥0) :
    Measurable (fun z : ℝ≥0 × (E d) => a (c + z.1, z.2)) :=
  ha.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

lemma shift_shift {β : Type*} (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → β) (c w : ℝ≥0) :
    (fun z : ℝ≥0 × (E d) => (fun z : ℝ≥0 × (E d) => a (c + z.1, z.2)) (w + z.1, z.2)) =
      fun z => a (c + w + z.1, z.2) := by
  funext z; simp [add_assoc]

/-- on success, the continuous path stays in the ball of radius `r/2` up to the rule -/
lemma inball_real {x0 : E d} {r : ℝ} (hr : 0 ≤ r) {K : ℚ≥0} {m : ℕ → ℕ} {Y : ℝ≥0 → E d}
    (hY : Continuous Y) (h : ∃ i, good x0 r K m i (fun q => Y q)) {u : ℝ≥0}
    (hu : u ≤ rule x0 r K m (fun q => Y q)) : dist (Y u) x0 ≤ r / 2 := by
  have hlim : Tendsto (fun n => Y ((qs u n : ℚ≥0) : ℝ≥0)) atTop (𝓝 (Y u)) :=
    (hY.tendsto u).comp (qs_tendsto u)
  refine le_of_tendsto (hlim.dist tendsto_const_nhds) (Eventually.of_forall fun n => ?_)
  apply rule_inball x0 K m hr h
  have : ((qs u n : ℚ≥0) : ℝ≥0) ≤ ((rule x0 r K m (fun q => Y q) : ℚ≥0) : ℝ≥0) :=
    (qs_le u n).trans hu
  exact_mod_cast this

/-- **Claim S.** For one stage (ball `B(x0,r)` with local coefficients `a', b'`, restart time
`v ≤ N`), the law of the path stopped at the rule is the same for any two continuous solutions
of the shifted global problem with the same initial law, provided the rule succeeds a.s. -/
theorem claimS
    {a a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (x0 : E d) (r : ℝ) (hr : 0 < r) (N : ℚ≥0)
    (ha' : Measurable a') (hb' : Measurable b')
    (hbd : ∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M)
    (hagree : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ (N : ℝ≥0) → ‖x - x0‖ < r →
      a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x))
    (hex : ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
              (fun z => b' (s + z.1, z.2)) ν P X)
    (huniq : ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) →
            SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
              (fun z => b' (s + z.1, z.2)) ν P X →
            ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
              letI : MeasurableSpace Ω' := m'
              ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                  (∀ w, Continuous (fun t => Y t w)) →
                  SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                    (fun z => b' (s + z.1, z.2)) ν Q Y →
                  ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (m : ℕ → ℕ) (v : ℚ≥0) (hvN : v ≤ N) {ρ : Measure (E d)} [IsProbabilityMeasure ρ]
    {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (X₁ : ℝ≥0 → Ω₁ → E d) (hX₁c : ∀ w, Continuous (fun t => X₁ t w))
    (hX₁ : SolvesTimeInhomogeneousDiffusion (fun z => a ((v : ℝ≥0) + z.1, z.2))
      (fun z => b ((v : ℝ≥0) + z.1, z.2)) ρ P₁ X₁)
    (hs₁ : ∀ᵐ w ∂P₁, ∃ i, good x0 r (N - v) m i (RP X₁ w))
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X₂ : ℝ≥0 → Ω₂ → E d) (hX₂c : ∀ w, Continuous (fun t => X₂ t w))
    (hX₂ : SolvesTimeInhomogeneousDiffusion (fun z => a ((v : ℝ≥0) + z.1, z.2))
      (fun z => b ((v : ℝ≥0) + z.1, z.2)) ρ P₂ X₂)
    (hs₂ : ∀ᵐ w ∂P₂, ∃ i, good x0 r (N - v) m i (RP X₂ w)) :
    P₁.map (fun w => Stop (rule x0 r (N - v) m) (RP X₁ w)) =
      P₂.map (fun w => Stop (rule x0 r (N - v) m) (RP X₂ w)) := by
  set σ := rule x0 r (N - v) m with hσdef
  have hσm : Measurable σ := measurable_rule x0 (N - v) m hr.le
  have hσ : IsRule σ := rule_isRule x0 (N - v) m hr.le
  have hσK : ∀ π, σ π ≤ N - v := rule_le x0 r (N - v) m
  have hsa : Measurable (fun z : ℝ≥0 × (E d) => a ((v : ℝ≥0) + z.1, z.2)) :=
    measurable_shift_coef ha _
  have hsb : Measurable (fun z : ℝ≥0 × (E d) => b ((v : ℝ≥0) + z.1, z.2)) :=
    measurable_shift_coef hb _
  have hsa' : Measurable (fun z : ℝ≥0 × (E d) => a' ((v : ℝ≥0) + z.1, z.2)) :=
    measurable_shift_coef ha' _
  have hsb' : Measurable (fun z : ℝ≥0 × (E d) => b' ((v : ℝ≥0) + z.1, z.2)) :=
    measurable_shift_coef hb' _
  have hgb : GB (fun z : ℝ≥0 × (E d) => a ((v : ℝ≥0) + z.1, z.2))
      (fun z => b ((v : ℝ≥0) + z.1, z.2)) := GB_of_local (hlocal_shift hlocal _)
  obtain ⟨M, hM⟩ := hbd
  have hgb' : ∀ c : ℝ≥0, GB (fun z : ℝ≥0 × (E d) => a' (c + z.1, z.2))
      (fun z => b' (c + z.1, z.2)) := fun c => GB_of_bound ⟨M, fun z => hM _⟩
  have hgbv : ∀ w : ℚ≥0, GB (fun z : ℝ≥0 × (E d) =>
      (fun z : ℝ≥0 × (E d) => a' ((v : ℝ≥0) + z.1, z.2)) ((w : ℝ≥0) + z.1, z.2))
      (fun z => (fun z : ℝ≥0 × (E d) => b' ((v : ℝ≥0) + z.1, z.2)) ((w : ℝ≥0) + z.1, z.2)) := by
    intro w; rw [shift_shift, shift_shift]; exact hgb' _
  have hagree' : ∀ u : ℝ≥0, u ≤ ((N - v : ℚ≥0) : ℝ≥0) → ∀ x, dist x x0 < r →
      a' ((v : ℝ≥0) + u, x) = a ((v : ℝ≥0) + u, x) ∧
        b' ((v : ℝ≥0) + u, x) = b ((v : ℝ≥0) + u, x) := by
    intro u hu x hx
    refine hagree _ x ?_ (by rwa [← dist_eq_norm])
    have e : (((v + (N - v) : ℚ≥0)) : ℝ≥0) = (N : ℝ≥0) := by
      rw [add_tsub_cancel_of_le hvN]
    calc (v : ℝ≥0) + u ≤ (v : ℝ≥0) + (((N - v : ℚ≥0)) : ℝ≥0) := add_le_add (le_refl _) hu
      _ = N := by rw [← e, NNRat.cast_add]
  have hexist : ∀ (w : ℚ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
        letI : MeasurableSpace Ω' := m'
        ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ Z : ℝ≥0 → Ω' → E d,
          (∀ w, Continuous (fun t => Z t w)) ∧
          SolvesTimeInhomogeneousDiffusion
            (fun z => (fun z : ℝ≥0 × (E d) => a' ((v : ℝ≥0) + z.1, z.2)) ((w : ℝ≥0) + z.1, z.2))
            (fun z => (fun z : ℝ≥0 × (E d) => b' ((v : ℝ≥0) + z.1, z.2)) ((w : ℝ≥0) + z.1, z.2))
            ν P' Z := by
    intro w ν hν
    rw [shift_shift, shift_shift]
    exact hex _ ν hν
  have hreg : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → E d),
      (∀ w, Continuous (fun t => X t w)) → (∀ᵐ w ∂P, ∃ i, good x0 r (N - v) m i (RP X w)) →
      ∀ᵐ w ∂P, ∀ u : ℝ≥0, u ≤ σ (RP X w) → dist (X u w) x0 < r := by
    intro Ω _ P X hXc hs
    filter_upwards [hs] with w hw u hu
    have := inball_real hr.le (hXc w) hw hu
    linarith
  obtain ⟨Ω₁', m₁', P₁', hP₁', W₁, hW₁c, hW₁, hlaw₁⟩ := patching hsa hsb hsa' hsb' hgb (hgb' _)
    hgbv x0 r (N - v) hagree' hexist σ hσm hσ hσK P₁ X₁ hX₁c hX₁ (hreg P₁ X₁ hX₁c hs₁)
  obtain ⟨Ω₂', m₂', P₂', hP₂', W₂, hW₂c, hW₂, hlaw₂⟩ := patching hsa hsb hsa' hsb' hgb (hgb' _)
    hgbv x0 r (N - v) hagree' hexist σ hσm hσ hσK P₂ X₂ hX₂c hX₂ (hreg P₂ X₂ hX₂c hs₂)
  have h1 : EthierKurtz.LOCF.ShiftedOneDimUnique
      (fun z : ℝ≥0 × (E d) => a' ((v : ℝ≥0) + z.1, z.2))
      (fun z => b' ((v : ℝ≥0) + z.1, z.2)) := by
    intro s ν hν Ω mΩ P hP X hXc hX Ω' mΩ' Q hQ Y hYc hY t
    rw [shift_shift, shift_shift] at hX hY
    exact huniq _ ν hν Ω mΩ P hP X hXc hX Ω' mΩ' Q hQ Y hYc hY t
  let _ := m₁'
  let _ := m₂'
  have hpath := pathlaw_unique _ _ h1 ρ P₁' W₁ hW₁c hW₁ P₂' W₂ hW₂c hW₂
  rw [← hlaw₁, ← hlaw₂]
  have hS := measurable_Stop hσm
  have e1 : (fun w => Stop σ (RP W₁ w)) = Stop σ ∘ RP W₁ := rfl
  have e2 : (fun w => Stop σ (RP W₂ w)) = Stop σ ∘ RP W₂ := rfl
  rw [e1, e2, ← Measure.map_map hS (measurable_RP hW₁.1), ← Measure.map_map hS (measurable_RP hW₂.1),
    hpath]

end EthierKurtz.LOC


-- ===== LOCO =====

/-! Oscillation events, the cover by balls, and almost sure success of the stages. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC
open EthierKurtz.C1

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- the event that a rational path oscillates by more than `δ` within time `1/(m+1)` on `[0,N]` -/
def Osc (N : ℚ≥0) (m : ℕ) (δ : ℝ) : Set (ℚ≥0 → E d) :=
  ⋃ q1 : ℚ≥0, ⋃ q2 : ℚ≥0, ⋃ (_ : q1 < q2 ∧ q2 ≤ N ∧ (q2 : ℚ) - q1 ≤ 1 / ((m : ℚ) + 1)),
    {π | δ < dist (π q2) (π q1)}

lemma measurableSet_Osc (N : ℚ≥0) (m : ℕ) (δ : ℝ) : MeasurableSet (Osc (d := d) N m δ) :=
  MeasurableSet.iUnion fun q1 => MeasurableSet.iUnion fun q2 => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply q2).dist (measurable_pi_apply q1))

lemma Osc_anti (N : ℚ≥0) (δ : ℝ) : Antitone (fun m => Osc (d := d) N m δ) := by
  intro m m' hmm π hπ
  simp only [Osc, mem_iUnion, mem_ofPred_eq] at hπ ⊢
  obtain ⟨q1, q2, ⟨h1, h2, h3⟩, h4⟩ := hπ
  refine ⟨q1, q2, ⟨h1, h2, h3.trans ?_⟩, h4⟩
  have : (m : ℚ) ≤ m' := by exact_mod_cast hmm
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma nnrat_cast_real (q : ℚ≥0) : (((q : ℝ≥0)) : ℝ) = ((q : ℚ) : ℝ) := by
  rfl

lemma not_mem_Osc_of_continuous {Y : ℝ≥0 → E d} (hY : Continuous Y) (N : ℚ≥0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ m, (fun q : ℚ≥0 => Y q) ∉ Osc N m δ := by
  have hU : UniformContinuousOn Y (Icc 0 (N : ℝ≥0)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hY.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨η, hη, hU⟩ := hU δ hδ
  obtain ⟨k, hk⟩ := exists_k η hη
  refine ⟨k, fun hπ => ?_⟩
  simp only [Osc, mem_iUnion, mem_ofPred_eq] at hπ
  obtain ⟨q1, q2, ⟨h1, h2, h3⟩, h4⟩ := hπ
  have hq2 : ((q2 : ℝ≥0)) ∈ Icc 0 (N : ℝ≥0) := ⟨bot_le, by exact_mod_cast h2⟩
  have hq1 : ((q1 : ℝ≥0)) ∈ Icc 0 (N : ℝ≥0) := ⟨bot_le, by exact_mod_cast (h1.le.trans h2)⟩
  have hd : dist (q2 : ℝ≥0) (q1 : ℝ≥0) < η := by
    rw [NNReal.dist_eq, nnrat_cast_real, nnrat_cast_real]
    have h12 : ((q1 : ℚ) : ℝ) ≤ ((q2 : ℚ) : ℝ) := by exact_mod_cast h1.le
    rw [abs_of_nonneg (by linarith)]
    have h3' : ((q2 : ℚ) : ℝ) - ((q1 : ℚ) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      exact this
    linarith
  have := hU _ hq2 _ hq1 hd
  linarith

lemma exists_m_osc {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure Ω') [IsFiniteMeasure Q]
    {X : ℝ≥0 → Ω → E d} {Y : ℝ≥0 → Ω' → E d}
    (hXm : Measurable (RP X)) (hYm : Measurable (RP Y))
    (hXc : ∀ w, Continuous (fun t => X t w)) (hYc : ∀ w, Continuous (fun t => Y t w))
    (N : ℚ≥0) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m, P.map (RP X) (Osc N m δ) < ε ∧ Q.map (RP Y) (Osc N m δ) < ε := by
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      (X : ℝ≥0 → Ω → E d), Measurable (RP X) → (∀ w, Continuous (fun t => X t w)) →
      Tendsto (fun m => P.map (RP X) (Osc N m δ)) atTop (𝓝 0) := by
    intro Ω _ P _ X hXm hXc
    have h := tendsto_measure_iInter_atTop (μ := P.map (RP X))
      (fun m => (measurableSet_Osc (d := d) N m δ).nullMeasurableSet) (Osc_anti N δ)
      ⟨0, measure_ne_top _ _⟩
    have h0 : P.map (RP X) (⋂ m, Osc N m δ) = 0 := by
      rw [Measure.map_apply hXm (MeasurableSet.iInter fun m => measurableSet_Osc N m δ)]
      have : RP X ⁻¹' (⋂ m, Osc N m δ) = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
        obtain ⟨m, hm⟩ := not_mem_Osc_of_continuous (hXc w) N hδ
        exact hm (mem_iInter.1 hw m)
      rw [this, measure_empty]
    rw [h0] at h
    exact h
  have hP := (key P X hXm hXc).eventually (gt_mem_nhds hε)
  have hQ := (key Q Y hYm hYc).eventually (gt_mem_nhds hε)
  exact (hP.and hQ).exists

/-- a countable cover of the space by balls `B(cen j, r(cen j)/8)` -/
lemma exists_cover (rr : (E d) → ℝ) (hrr : ∀ x, 0 < rr x) :
    ∃ cen : ℕ → E d, ∀ x, ∃ j, dist x (cen j) < rr (cen j) / 8 := by
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : E d => Metric.ball x (rr x / 8))
    (fun x => Metric.ball_mem_nhds x (by have := hrr x; positivity))
  have hne : s.Nonempty := by
    have : (0 : E d) ∈ ⋃ x ∈ s, Metric.ball x (rr x / 8) := by rw [hcov]; trivial
    simp only [mem_iUnion] at this
    obtain ⟨x, hx, _⟩ := this
    exact ⟨x, hx⟩
  obtain ⟨cen, rfl⟩ := hs.exists_eq_range hne
  refine ⟨cen, fun x => ?_⟩
  have : x ∈ ⋃ y ∈ range cen, Metric.ball y (rr y / 8) := by rw [hcov]; trivial
  simp only [mem_iUnion, mem_range, exists_prop] at this
  obtain ⟨y, ⟨j, rfl⟩, hx⟩ := this
  exact ⟨j, hx⟩

section cover
attribute [local instance] Classical.propDecidable

/-- the index of the first ball of the cover containing a point -/
noncomputable def Jof (cen : ℕ → E d) (R : ℕ → ℝ) (hcov : ∀ x, ∃ j, dist x (cen j) < R j / 8)
    (x : E d) : ℕ := Nat.find (hcov x)

variable (cen : ℕ → E d) (R : ℕ → ℝ) (hcov : ∀ x, ∃ j, dist x (cen j) < R j / 8)

lemma Jof_spec (x : E d) : dist x (cen (Jof cen R hcov x)) < R (Jof cen R hcov x) / 8 :=
  Nat.find_spec (hcov x)

lemma Jof_min (x : E d) (j : ℕ) (h : dist x (cen j) < R j / 8) : Jof cen R hcov x ≤ j :=
  Nat.find_min' (hcov x) h

lemma measurable_Jof : Measurable (Jof cen R hcov) := by
  refine measurable_to_countable' fun j => ?_
  have : Jof cen R hcov ⁻¹' {j} = Metric.ball (cen j) (R j / 8) ∩
      ⋂ i, ⋂ (_ : i < j), (Metric.ball (cen i) (R i / 8))ᶜ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Jof, Nat.find_eq_iff, mem_inter_iff,
      Metric.mem_ball, mem_iInter, mem_compl_iff, not_lt]
  rw [this]
  exact Metric.isOpen_ball.measurableSet.inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => Metric.isOpen_ball.measurableSet.compl)

end cover

/-- the exceptional set of paths for which some stage fails -/
def Bad (cen : ℕ → E d) (R : ℕ → ℝ) (m : ℕ → ℕ → ℕ) (N : ℚ≥0) : Set (ℚ≥0 → E d) :=
  ⋃ j, ⋂ i, Osc N (m j i) (R j / 2 * (1 / 2) ^ (i + 3))

lemma measurableSet_Bad (cen : ℕ → E d) (R : ℕ → ℝ) (m : ℕ → ℕ → ℕ) (N : ℚ≥0) :
    MeasurableSet (Bad cen R m N) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => measurableSet_Osc _ _ _

lemma measure_Bad (cen : ℕ → E d) (R : ℕ → ℝ) (m : ℕ → ℕ → ℕ) (N : ℚ≥0)
    (μ : Measure (ℚ≥0 → E d))
    (hm : ∀ j i, μ (Osc N (m j i) (R j / 2 * (1 / 2) ^ (i + 3))) < (i : ℝ≥0∞)⁻¹) :
    μ (Bad cen R m N) = 0 := by
  refine measure_iUnion_null fun j => le_antisymm ?_ bot_le
  exact ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun i =>
    (measure_mono (iInter_subset _ i)).trans (hm j i).le

lemma success_of_not_bad (cen : ℕ → E d) (R : ℕ → ℝ) (J : (E d) → ℕ) (m : ℕ → ℕ → ℕ)
    (N : ℚ≥0) (hR : ∀ j, 0 < R j) (hJ : ∀ x, dist x (cen (J x)) < R (J x) / 8)
    {π : ℚ≥0 → E d} (hπ : π ∉ Bad cen R m N) {c : ℚ≥0} (hc : c ≤ N) :
    ∃ i, good (cen (J (π c))) (R (J (π c))) (N - c) (m (J (π c))) i (shiftP c π) := by
  by_contra h
  push_neg at h
  apply hπ
  simp only [Bad, mem_iUnion, mem_iInter]
  refine ⟨J (π c), fun i => ?_⟩
  have h0 : dist (shiftP c π 0) (cen (J (π c))) < R (J (π c)) / 8 := by
    simpa [shiftP] using hJ (π c)
  obtain ⟨q1, q2, h1, h2, h3, h4⟩ := bad_osc (cen (J (π c))) (N - c) (m (J (π c)))
    (hR _) h0 (h i)
  simp only [Osc, mem_iUnion, mem_ofPred_eq]
  refine ⟨c + q1, c + q2, ⟨by simpa using h1, ?_, ?_⟩, by simpa [shiftP] using h4⟩
  · calc c + q2 ≤ c + (N - c) := add_le_add (le_refl _) h2
      _ = N := add_tsub_cancel_of_le hc
  · push_cast
    linarith

end EthierKurtz.LOC


-- ===== LOCD =====

/-! Decomposition of the law of the path stopped at the next stage. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC
open EthierKurtz.C1

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

lemma Stop_eq_StopAt {σ : (ℚ≥0 → E d) → ℚ≥0} {π : ℚ≥0 → E d} {v : ℚ≥0} (h : σ π = v) :
    Stop σ π = StopAt v π := by
  funext q; simp [Stop, StopAt, h]

/-- concatenation of a path up to `v` with a path started at `v` -/
def Psi (v : ℚ≥0) (p : (ℚ≥0 → E d) × (ℚ≥0 → E d)) : ℚ≥0 → E d :=
  fun q => if q ≤ v then p.1 q else p.2 (q - v)

lemma measurable_Psi (v : ℚ≥0) : Measurable (Psi (d := d) v) := by
  refine measurable_pi_lambda _ fun q => ?_
  by_cases hq : q ≤ v
  · have : (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => Psi v p q) = fun p => p.1 q := by
      funext p; simp [Psi, hq]
    rw [this]; exact (measurable_pi_apply q).comp measurable_fst
  · have : (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => Psi v p q) = fun p => p.2 (q - v) := by
      funext p; simp [Psi, hq]
    rw [this]; exact (measurable_pi_apply _).comp measurable_snd

section decomp
variable (cen : ℕ → E d) (R : ℕ → ℝ) (J : (E d) → ℕ) (m : ℕ → ℕ → ℕ) (N : ℚ≥0)

/-- paths whose `k`-th stage ends at `v` in the ball of index `j` -/
def Tset (k : ℕ) (v : ℚ≥0) (j : ℕ) : Set (ℚ≥0 → E d) :=
  {π | sig cen R J m N k π = v ∧ J (π v) = j}

/-- the pair (path stopped at stage `k`, restarted path stopped at the rule of ball `j`) -/
noncomputable def Phi (k : ℕ) (v : ℚ≥0) (j : ℕ) (π : ℚ≥0 → E d) :
    (ℚ≥0 → E d) × (ℚ≥0 → E d) :=
  (Stop (sig cen R J m N k) π, Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π))

variable (hR : ∀ j, 0 < R j) (hJm : Measurable J)
include hR hJm

lemma measurableSet_Tset (k : ℕ) (v : ℚ≥0) (j : ℕ) :
    MeasurableSet (Tset (d := d) cen R J m N k v j) :=
  ((measurable_sig cen R J m N hR hJm k) (measurableSet_singleton v)).inter
    ((hJm.comp (measurable_pi_apply v)) (measurableSet_singleton j))

lemma measurable_Phi (k : ℕ) (v : ℚ≥0) (j : ℕ) :
    Measurable (Phi (d := d) cen R J m N k v j) :=
  (measurable_Stop (measurable_sig cen R J m N hR hJm k)).prodMk
    ((measurable_Stop (measurable_rule (cen j) (N - v) (m j) (hR j).le)).comp
      (measurable_shiftP v))

lemma mem_Tset_Stop {k : ℕ} {v : ℚ≥0} {j : ℕ} {π : ℚ≥0 → E d} :
    Stop (sig cen R J m N k) π ∈ Tset cen R J m N k v j ↔ π ∈ Tset cen R J m N k v j := by
  have hS := (sig_isRule cen R J m N hR k).Stop_eq π
  simp only [Tset, mem_ofPred_eq, hS]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : Stop (sig cen R J m N k) π v = π v := by simp [Stop, h1]
    rwa [this] at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : Stop (sig cen R J m N k) π v = π v := by simp [Stop, h1]
    rwa [this]

omit hR hJm in
lemma Stop_succ_eq {k : ℕ} {v : ℚ≥0} {j : ℕ} {π : ℚ≥0 → E d}
    (h : π ∈ Tset cen R J m N k v j) :
    Stop (sig cen R J m N (k + 1)) π = Psi v (Phi cen R J m N k v j π) := by
  obtain ⟨h1, h2⟩ := h
  have hs : sig cen R J m N (k + 1) π = v + rule (cen j) (R j) (N - v) (m j) (shiftP v π) := by
    rw [sig_succ, h1]
    simp [srule, shiftP, h2]
  funext q
  simp only [Stop, Psi, Phi, hs]
  split_ifs with hq
  · rw [min_eq_left (hq.trans le_self_add), h1, min_eq_left hq]
  · push_neg at hq
    simp only [shiftP]
    congr 1
    rw [← min_add_add_left, add_tsub_cancel_of_le hq.le]

/-- **Decomposition.** The law of the path stopped at stage `k+1` is a sum over the
end point `v` and ball index `j` of stage `k`. -/
lemma map_Stop_succ (μ : Measure (ℚ≥0 → E d)) (k : ℕ) {S : Set (ℚ≥0 → E d)}
    (hS : MeasurableSet S) :
    μ.map (Stop (sig cen R J m N (k + 1))) S = ∑' p : ℚ≥0 × ℕ,
      ((μ.map (Phi cen R J m N k p.1 p.2)).restrict (Tset cen R J m N k p.1 p.2 ×ˢ univ))
        (Psi p.1 ⁻¹' S) := by
  have hSt := measurable_Stop (measurable_sig cen R J m N hR hJm (k + 1))
  rw [Measure.map_apply hSt hS]
  have hterm : ∀ p : ℚ≥0 × ℕ,
      ((μ.map (Phi cen R J m N k p.1 p.2)).restrict (Tset cen R J m N k p.1 p.2 ×ˢ univ))
        (Psi p.1 ⁻¹' S) =
      μ (Stop (sig cen R J m N (k + 1)) ⁻¹' S ∩ Tset cen R J m N k p.1 p.2) := by
    intro p
    rw [Measure.restrict_apply ((measurable_Psi p.1) hS),
      Measure.map_apply (measurable_Phi cen R J m N hR hJm k p.1 p.2)
        (((measurable_Psi p.1) hS).inter
          ((measurableSet_Tset cen R J m N hR hJm k p.1 p.2).prod MeasurableSet.univ))]
    congr 1
    ext π
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      have hT : π ∈ Tset cen R J m N k p.1 p.2 :=
        (mem_Tset_Stop cen R J m N hR hJm).1 h2
      exact ⟨by rw [Stop_succ_eq cen R J m N hT]; exact h1, hT⟩
    · rintro ⟨h1, hT⟩
      exact ⟨by rw [← Stop_succ_eq cen R J m N hT]; exact h1,
        (mem_Tset_Stop cen R J m N hR hJm).2 hT⟩
  simp_rw [hterm]
  rw [← measure_iUnion]
  · congr 1
    ext π
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨(sig cen R J m N k π, J (π (sig cen R J m N k π))), h, rfl, rfl⟩
    · rintro ⟨_, h, _⟩; exact h
  · intro p p' hpp'
    refine Set.disjoint_left.2 fun π h1 h2 => hpp' ?_
    obtain ⟨_, ⟨a1, a2⟩⟩ := h1
    obtain ⟨_, ⟨b1, b2⟩⟩ := h2
    have hv : p.1 = p'.1 := a1.symm.trans b1
    have hj : p.2 = p'.2 := by rw [← a2, ← b2, hv]
    exact Prod.ext hv hj
  · intro p
    exact (hSt hS).inter (measurableSet_Tset cen R J m N hR hJm k p.1 p.2)

/-- two path measures whose pieces agree on rectangles give the same law at stage `k+1` -/
lemma map_Stop_succ_eq (μ ν : Measure (ℚ≥0 → E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : ℕ)
    (hrect : ∀ (v : ℚ≥0) (j : ℕ) (A B : Set (ℚ≥0 → E d)), MeasurableSet A → MeasurableSet B →
      μ {π | Stop (sig cen R J m N k) π ∈ A ∩ Tset cen R J m N k v j ∧
        Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B} =
      ν {π | Stop (sig cen R J m N k) π ∈ A ∩ Tset cen R J m N k v j ∧
        Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B}) :
    μ.map (Stop (sig cen R J m N (k + 1))) = ν.map (Stop (sig cen R J m N (k + 1))) := by
  have hpiece : ∀ (v : ℚ≥0) (j : ℕ),
      (μ.map (Phi cen R J m N k v j)).restrict (Tset cen R J m N k v j ×ˢ univ) =
      (ν.map (Phi cen R J m N k v j)).restrict (Tset cen R J m N k v j ×ˢ univ) := by
    intro v j
    have hΦ := measurable_Phi cen R J m N hR hJm k v j
    have hT := measurableSet_Tset cen R J m N hR hJm k v j
    have hrect' : ∀ A B : Set (ℚ≥0 → E d), MeasurableSet A → MeasurableSet B →
        (μ.map (Phi cen R J m N k v j)).restrict (Tset cen R J m N k v j ×ˢ univ) (A ×ˢ B) =
        (ν.map (Phi cen R J m N k v j)).restrict (Tset cen R J m N k v j ×ˢ univ)
          (A ×ˢ B) := by
      intro A B hA hB
      rw [Measure.restrict_apply (hA.prod hB), Measure.restrict_apply (hA.prod hB),
        prod_inter_prod, inter_univ,
        Measure.map_apply hΦ ((hA.inter hT).prod hB),
        Measure.map_apply hΦ ((hA.inter hT).prod hB)]
      exact hrect v j A B hA hB
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect' A B hA hB
    · rw [← univ_prod_univ]
      exact hrect' univ univ MeasurableSet.univ MeasurableSet.univ
  ext S hS
  rw [map_Stop_succ cen R J m N hR hJm μ k hS, map_Stop_succ cen R J m N hR hJm ν k hS]
  simp_rw [hpiece]

end decomp

end EthierKurtz.LOC


-- ===== LOCE =====

/-! One stage: equality of the rectangle probabilities, via reweighting and Claim S. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC
open EthierKurtz.C1

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

lemma measurable_StopAt_Fil {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d) (v : ℚ≥0) :
    Measurable[Fil X v] (fun w => StopAt v (RP X w)) := by
  letI : MeasurableSpace Ω := Fil X v
  refine measurable_pi_lambda _ fun q => ?_
  intro A hA
  exact EthierKurtz.LOC.measurableSet_Fil X (by exact_mod_cast min_le_right q v) hA

lemma wd_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {F : Set Ω}
    (hF : MeasurableSet F) (κ : ℝ) {S : Set Ω} (hS : MeasurableSet S) :
    P.withDensity (fun w => ENNReal.ofReal (κ * F.indicator (fun _ => (1 : ℝ)) w)) S =
      ENNReal.ofReal κ * P (S ∩ F) := by
  have : (fun w => ENNReal.ofReal (κ * F.indicator (fun _ => (1 : ℝ)) w)) =
      F.indicator (fun _ => ENNReal.ofReal κ) := by
    funext w; by_cases h : w ∈ F <;> simp [h]
  rw [this, withDensity_apply _ hS, lintegral_indicator_const hF, Measure.restrict_apply hF,
    inter_comm]

lemma RP_shift {Ω : Type*} (X : ℝ≥0 → Ω → E d) (v : ℚ≥0) (w : Ω) :
    RP (fun u w => X ((v : ℝ≥0) + u) w) w = shiftP v (RP X w) := by
  funext q; simp [RP, shiftP, NNRat.cast_add]

/-- the reweighted law of a stage: probability, solution property, a.s. statements -/
lemma reweight_stage
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ0 : Measure (E d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E d) (hX : SolvesTimeInhomogeneousDiffusion a b μ0 P X)
    (v : ℚ≥0) {F : Set Ω} (hFF : MeasurableSet[Fil X v] F) (hF0 : P F ≠ 0) :
    let PX := P.withDensity (fun w => ENNReal.ofReal ((P F).toReal⁻¹ *
      F.indicator (fun _ => (1 : ℝ)) w))
    IsProbabilityMeasure PX ∧
    SolvesTimeInhomogeneousDiffusion (fun z => a ((v : ℝ≥0) + z.1, z.2))
      (fun z => b ((v : ℝ≥0) + z.1, z.2)) (PX.map (X v)) PX (fun u w => X ((v : ℝ≥0) + u) w) ∧
    (∀ S, MeasurableSet S → PX S = ENNReal.ofReal (P F).toReal⁻¹ * P (S ∩ F)) ∧
    (∀ᵐ w ∂PX, w ∈ F) ∧ PX ≪ P := by
  intro PX
  have hFm : MeasurableSet F := Fil_le hX.1 v F hFF
  have hG : StronglyMeasurable[Fil X v] (F.indicator (fun _ => (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hFF
  have hκ : 0 ≤ (P F).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have happ : ∀ S, MeasurableSet S → PX S = ENNReal.ofReal (P F).toReal⁻¹ * P (S ∩ F) :=
    fun S hS => wd_apply P hFm _ hS
  have hprob : IsProbabilityMeasure PX := by
    constructor
    rw [happ univ MeasurableSet.univ, univ_inter,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hF0 (measure_ne_top _ _)),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.inv_mul_cancel hF0 (measure_ne_top _ _)
  refine ⟨hprob, ?_, happ, ?_, withDensity_absolutelyContinuous _ _⟩
  · exact solves_reweight ha hb hgb hX (v : ℝ≥0) hG (K := 1)
      (fun w => by by_cases h : w ∈ F <;> simp [h]) (fun w => by by_cases h : w ∈ F <;> simp [h])
      _ hκ
  · rw [ae_iff]
    have : {w | ¬ w ∈ F} = Fᶜ := rfl
    rw [this, happ _ hFm.compl, compl_inter_self, measure_empty, mul_zero]

/-- **One stage.** Under the induction hypothesis (equal laws of the paths stopped at stage `k`),
the rectangle probabilities of the pair (stopped path, restarted path stopped at the rule of the
ball `j`) agree for the two solutions. -/
lemma stage_rect
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (cen : ℕ → E d) (R : ℕ → ℝ) (J : (E d) → ℕ) (m : ℕ → ℕ → ℕ) (N : ℚ≥0)
    (hR : ∀ j, 0 < R j) (hJm : Measurable J) (hJ : ∀ x, dist x (cen (J x)) < R (J x) / 8)
    (j : ℕ)
    {a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha' : Measurable a') (hb' : Measurable b')
    (hbd : ∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M)
    (hagree : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ (N : ℝ≥0) → ‖x - cen j‖ < R j →
      a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x))
    (hex : ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
              (fun z => b' (s + z.1, z.2)) ν P X)
    (huniq : ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) →
            SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
              (fun z => b' (s + z.1, z.2)) ν P X →
            ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
              letI : MeasurableSpace Ω' := m'
              ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                  (∀ w, Continuous (fun t => Y t w)) →
                  SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                    (fun z => b' (s + z.1, z.2)) ν Q Y →
                  ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    {μ0 : Measure (E d)}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E d) (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ0 P X)
    (hsX : ∀ᵐ w ∂P, RP X w ∉ Bad cen R m N)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → E d) (hYc : ∀ w, Continuous (fun t => Y t w))
    (hY : SolvesTimeInhomogeneousDiffusion a b μ0 Q Y)
    (hsY : ∀ᵐ w ∂Q, RP Y w ∉ Bad cen R m N)
    (k : ℕ)
    (hIH : (P.map (RP X)).map (Stop (sig cen R J m N k)) =
      (Q.map (RP Y)).map (Stop (sig cen R J m N k)))
    (v : ℚ≥0) (A B : Set (ℚ≥0 → E d)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.map (RP X) {π | Stop (sig cen R J m N k) π ∈ A ∩ Tset cen R J m N k v j ∧
        Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B} =
      Q.map (RP Y) {π | Stop (sig cen R J m N k) π ∈ A ∩ Tset cen R J m N k v j ∧
        Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B} := by
  have hσm := measurable_sig cen R J m N hR hJm k
  have hσ := sig_isRule cen R J m N hR k
  have hT := measurableSet_Tset cen R J m N hR hJm k v j
  have hXm := measurable_RP hX.1
  have hYm := measurable_RP hY.1
  have hStm := measurable_Stop hσm
  have hrule := measurable_rule (d := d) (cen j) (N - v) (m j) (hR j).le
  have hrjm : Measurable (fun π : ℚ≥0 → E d =>
      Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π)) :=
    (measurable_Stop hrule).comp (measurable_shiftP v)
  have hset : MeasurableSet {π : ℚ≥0 → E d | Stop (sig cen R J m N k) π ∈ A ∩
      Tset cen R J m N k v j ∧ Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B} :=
    (hStm (hA.inter hT)).inter (hrjm hB)
  rw [Measure.map_apply hXm hset, Measure.map_apply hYm hset]
  have hlaw : ∀ C, MeasurableSet C → P (RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹' C)) =
      Q (RP Y ⁻¹' (Stop (sig cen R J m N k) ⁻¹' C)) := by
    intro C hC
    have : ((P.map (RP X)).map (Stop (sig cen R J m N k))) C =
        ((Q.map (RP Y)).map (Stop (sig cen R J m N k))) C := by rw [hIH]
    rwa [Measure.map_apply hStm hC, Measure.map_apply hXm (hStm hC), Measure.map_apply hStm hC,
      Measure.map_apply hYm (hStm hC)] at this
  obtain ⟨FX, hFX⟩ : ∃ F, F = RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹' (A ∩ Tset cen R J m N k v j))
    := ⟨_, rfl⟩
  obtain ⟨FY, hFY⟩ : ∃ F, F = RP Y ⁻¹' (Stop (sig cen R J m N k) ⁻¹' (A ∩ Tset cen R J m N k v j))
    := ⟨_, rfl⟩
  have hpe : P FX = Q FY := by rw [hFX, hFY]; exact hlaw _ (hA.inter hT)
  have hsubX : RP X ⁻¹' {π | Stop (sig cen R J m N k) π ∈ A ∩ Tset cen R J m N k v j ∧
      Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B} ⊆ FX := by
    rw [hFX]; intro w hw; exact hw.1
  have hsubY : RP Y ⁻¹' {π | Stop (sig cen R J m N k) π ∈ A ∩ Tset cen R J m N k v j ∧
      Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B} ⊆ FY := by
    rw [hFY]; intro w hw; exact hw.1
  by_cases h0 : P FX = 0
  · rw [measure_mono_null hsubX h0, measure_mono_null hsubY (hpe ▸ h0)]
  have h0' : Q FY ≠ 0 := hpe ▸ h0
  -- the stage starts at `v ≤ N`
  have hvN : v ≤ N := by
    obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero h0
    rw [hFX] at hw
    have := ((mem_Tset_Stop cen R J m N hR hJm).1 hw.2).1
    rw [← this]; exact sig_le cen R J m N k _
  -- the events are in the history at time `v`
  have hFil : ∀ {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d),
      MeasurableSet[Fil X v]
        (RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹' (A ∩ Tset cen R J m N k v j))) := by
    intro Ω _ X
    have e : RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹' (A ∩ Tset cen R J m N k v j)) =
        {w | sig cen R J m N k (RP X w) = v} ∩
          (fun w => StopAt v (RP X w)) ⁻¹' (A ∩ Tset cen R J m N k v j) := by
      ext w
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have hv := ((mem_Tset_Stop cen R J m N hR hJm).1 h2).1
        rw [Stop_eq_StopAt hv] at h1 h2
        exact ⟨hv, h1, h2⟩
      · rintro ⟨hv, h1, h2⟩
        rw [Stop_eq_StopAt hv]
        exact ⟨h1, h2⟩
    rw [e]
    exact (hσ.measurableSet_Fil hσm X v).inter
      (measurable_StopAt_Fil X v (hA.inter hT))
  have hgb : GB a b := GB_of_local hlocal
  obtain ⟨hPX, hX', happX, hFXae, hacX⟩ :=
    reweight_stage ha hb hgb P X hX v (hFX ▸ hFil X) h0
  obtain ⟨hQY, hY', happY, hFYae, hacY⟩ :=
    reweight_stage ha hb hgb Q Y hY v (hFY ▸ hFil Y) h0'
  set κ := (P FX).toReal⁻¹ with hκ
  have hκY : (Q FY).toReal⁻¹ = κ := by rw [hκ, hpe]
  set PX := P.withDensity (fun w => ENNReal.ofReal ((P FX).toReal⁻¹ *
      FX.indicator (fun _ => (1 : ℝ)) w)) with hPXdef
  set QY := Q.withDensity (fun w => ENNReal.ofReal ((Q FY).toReal⁻¹ *
      FY.indicator (fun _ => (1 : ℝ)) w)) with hQYdef
  -- equal initial laws of the restarted processes
  have hXv : Measurable (X v) := measurable_eval' hX.1 _
  have hYv : Measurable (Y v) := measurable_eval' hY.1 _
  have hρ : PX.map (X v) = QY.map (Y v) := by
    ext C hC
    rw [Measure.map_apply hXv hC, Measure.map_apply hYv hC, happX _ (hXv hC), happY _ (hYv hC), hκY]
    congr 1
    have key : ∀ {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d),
        X v ⁻¹' C ∩ RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹' (A ∩ Tset cen R J m N k v j)) =
        RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹'
          (A ∩ Tset cen R J m N k v j ∩ {π | π v ∈ C})) := by
      intro Ω _ X
      ext w
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
      have hval : ∀ (hv : sig cen R J m N k (RP X w) = v),
          Stop (sig cen R J m N k) (RP X w) v = X v w := by
        intro hv; rw [Stop_eq_StopAt hv]; simp [StopAt, RP]
      constructor
      · rintro ⟨hC', h1, h2⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        rw [hval ((mem_Tset_Stop cen R J m N hR hJm).1 h2).1]; exact hC'
      · rintro ⟨⟨h1, h2⟩, hC'⟩
        refine ⟨?_, h1, h2⟩
        rwa [hval ((mem_Tset_Stop cen R J m N hR hJm).1 h2).1] at hC'
    rw [hFX, hFY, key X, key Y]
    exact hlaw _ ((hA.inter hT).inter (measurable_pi_apply v hC))
  -- success along the restarted paths
  have hsucc : ∀ {Ω : Type} [MeasurableSpace Ω] (P PX : Measure Ω) (X : ℝ≥0 → Ω → E d)
      (F : Set Ω), F = RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹' (A ∩ Tset cen R J m N k v j)) →
      (∀ᵐ w ∂P, RP X w ∉ Bad cen R m N) → (∀ᵐ w ∂PX, w ∈ F) → PX ≪ P →
      ∀ᵐ w ∂PX, ∃ i, good (cen j) (R j) (N - v) (m j) i
        (RP (fun u w => X ((v : ℝ≥0) + u) w) w) := by
    intro Ω _ P PX X F hF hs hFae hac
    filter_upwards [hac.ae_le hs, hFae] with w hw hwF
    rw [hF] at hwF
    have hT' := (mem_Tset_Stop cen R J m N hR hJm).1 hwF.2
    have := success_of_not_bad cen R J m N hR hJ hw hvN
    rw [hT'.2] at this
    rwa [RP_shift]
  have hXvc : ∀ w, Continuous (fun t => X ((v : ℝ≥0) + t) w) :=
    fun w => (hXc w).comp (continuous_const.add continuous_id)
  have hYvc : ∀ w, Continuous (fun t => Y ((v : ℝ≥0) + t) w) :=
    fun w => (hYc w).comp (continuous_const.add continuous_id)
  haveI : IsProbabilityMeasure (PX.map (X v)) := Measure.isProbabilityMeasure_map hXv.aemeasurable
  rw [← hρ] at hY'
  have hcl := claimS ha hb hlocal (cen j) (R j) (hR j) N ha' hb' hbd hagree hex huniq (m j) v hvN
    PX (fun u w => X ((v : ℝ≥0) + u) w) hXvc hX' (hsucc P PX X FX hFX hsX hFXae hacX)
    QY (fun u w => Y ((v : ℝ≥0) + u) w) hYvc hY' (hsucc Q QY Y FY hFY hsY hFYae hacY)
  have hmX : Measurable (fun w => Stop (rule (cen j) (R j) (N - v) (m j))
      (RP (fun u w => X ((v : ℝ≥0) + u) w) w)) := (measurable_Stop hrule).comp (measurable_RP hX'.1)
  have hmY : Measurable (fun w => Stop (rule (cen j) (R j) (N - v) (m j))
      (RP (fun u w => Y ((v : ℝ≥0) + u) w) w)) := (measurable_Stop hrule).comp (measurable_RP hY'.1)
  have hB' : (PX.map (fun w => Stop (rule (cen j) (R j) (N - v) (m j))
      (RP (fun u w => X ((v : ℝ≥0) + u) w) w))) B = (QY.map (fun w => Stop (rule (cen j) (R j)
      (N - v) (m j)) (RP (fun u w => Y ((v : ℝ≥0) + u) w) w))) B := by rw [hcl]
  rw [Measure.map_apply hmX hB, Measure.map_apply hmY hB, happX _ (hmX hB), happY _ (hmY hB),
    hκY] at hB'
  have key2 : ∀ {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d) (F : Set Ω),
      F = RP X ⁻¹' (Stop (sig cen R J m N k) ⁻¹' (A ∩ Tset cen R J m N k v j)) →
      (fun w => Stop (rule (cen j) (R j) (N - v) (m j))
        (RP (fun u w => X ((v : ℝ≥0) + u) w) w)) ⁻¹' B ∩ F =
      RP X ⁻¹' {π | Stop (sig cen R J m N k) π ∈ A ∩ Tset cen R J m N k v j ∧
        Stop (rule (cen j) (R j) (N - v) (m j)) (shiftP v π) ∈ B} := by
    intro Ω _ X F hF
    rw [hF]
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, RP_shift]
    tauto
  rw [key2 X FX hFX, key2 Y FY hFY] at hB'
  have hκpos : 0 < κ := inv_pos.2 (ENNReal.toReal_pos h0 (measure_ne_top _ _))
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hκpos).ne' ENNReal.ofReal_ne_top).1 hB'

end EthierKurtz.LOC


-- ===== LOCU =====

/-! Assembly: equal laws of the stopped paths at every stage, at the horizon, and the
one-dimensional distributions. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EthierKurtz.LOC
open EthierKurtz.C1

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

lemma StopAt_StopAt (N : ℚ≥0) (π : ℚ≥0 → E d) : StopAt N (StopAt N π) = StopAt N π := by
  funext q; simp [StopAt]

/-- **Equal laws up to a rational horizon.** -/
theorem stopN_law
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hloc : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Measurable a' ∧ Measurable b' ∧ (∀ z u, 0 ≤ inner ℝ u (a' z u)) ∧
        (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ T → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x)) ∧
        (∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) ∧
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X) ∧
        ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∀ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∀ P : Measure Ω, IsProbabilityMeasure P →
              ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) →
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X →
                ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
                  letI : MeasurableSpace Ω' := m'
                  ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                    ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                      (∀ w, Continuous (fun t => Y t w)) →
                      SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                        (fun z => b' (s + z.1, z.2)) ν Q Y →
                      ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    {μ0 : Measure (E d)}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E d) (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ0 P X)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → E d) (hYc : ∀ w, Continuous (fun t => Y t w))
    (hY : SolvesTimeInhomogeneousDiffusion a b μ0 Q Y) (N : ℚ≥0) :
    (P.map (RP X)).map (StopAt N) = (Q.map (RP Y)).map (StopAt N) := by
  choose rr hrr a' b' ha' hb' _hnn hbd hag hex hun using fun x : E d => hloc x (N : ℝ≥0)
  obtain ⟨cen, hcov⟩ := exists_cover rr hrr
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℝ, R = fun j => rr (cen j) := ⟨_, rfl⟩
  have hcov' : ∀ x, ∃ j, dist x (cen j) < R j / 8 := by rw [hRdef]; exact hcov
  have hR : ∀ j, 0 < R j := fun j => by rw [hRdef]; exact hrr _
  obtain ⟨J, hJdef⟩ : ∃ J : (E d) → ℕ, J = Jof cen R hcov' := ⟨_, rfl⟩
  have hJm : Measurable J := hJdef ▸ measurable_Jof cen R hcov'
  have hJ : ∀ x, dist x (cen (J x)) < R (J x) / 8 := hJdef ▸ Jof_spec cen R hcov'
  have hJmin : ∀ x j, dist x (cen j) < R j / 8 → J x ≤ j := hJdef ▸ Jof_min cen R hcov'
  have hXm := measurable_RP hX.1
  have hYm := measurable_RP hY.1
  have hmex : ∀ j i : ℕ, ∃ mm, P.map (RP X) (Osc N mm (R j / 2 * (1 / 2) ^ (i + 3))) <
      (i : ℝ≥0∞)⁻¹ ∧ Q.map (RP Y) (Osc N mm (R j / 2 * (1 / 2) ^ (i + 3))) < (i : ℝ≥0∞)⁻¹ :=
    fun j i => exists_m_osc P Q hXm hYm hXc hYc N (by have := hR j; positivity)
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top i))
  choose m hm using hmex
  have hsX : ∀ᵐ w ∂P, RP X w ∉ Bad cen R m N := by
    have h0 := measure_Bad cen R m N (P.map (RP X)) (fun j i => (hm j i).1)
    rw [Measure.map_apply hXm (measurableSet_Bad cen R m N)] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have hsY : ∀ᵐ w ∂Q, RP Y w ∉ Bad cen R m N := by
    have h0 := measure_Bad cen R m N (Q.map (RP Y)) (fun j i => (hm j i).2)
    rw [Measure.map_apply hYm (measurableSet_Bad cen R m N)] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have hIH : ∀ k, (P.map (RP X)).map (Stop (sig cen R J m N k)) =
      (Q.map (RP Y)).map (Stop (sig cen R J m N k)) := by
    intro k
    induction k with
    | zero =>
      have e : Stop (d := d) (sig cen R J m N 0) = (fun x _ => x) ∘ (fun π => π 0) := by
        funext π q
        simp only [Stop, sig, Function.comp_apply]
        rw [min_eq_right (by positivity)]
      have hconst : Measurable (fun (x : E d) (_ : ℚ≥0) => x) :=
        measurable_pi_lambda _ fun _ => measurable_id
      have h0 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → E d),
          Measurable (RP X) → (P.map (RP X)).map (fun π => π 0) = P.map (X 0) := by
        intro Ω _ P X hXm
        rw [Measure.map_map (measurable_pi_apply 0) hXm]
        congr 1
        funext w; simp [RP]
      rw [e, ← Measure.map_map hconst (measurable_pi_apply 0),
        ← Measure.map_map hconst (measurable_pi_apply 0), h0 P X hXm, h0 Q Y hYm, hX.2.1,
        hY.2.1]
    | succ k ih =>
      exact map_Stop_succ_eq cen R J m N hR hJm _ _ k fun v j A B hA hB =>
        stage_rect ha hb hlocal cen R J m N hR hJm hJ j (ha' _) (hb' _) (hbd _)
          (by rw [hRdef]; exact hag _) (hex _) (hun _) P X hXc hX hsX Q Y hYc hY hsY k ih
          v A B hA hB
  ext S hS
  have hSt := measurable_StopAt (d := d) N
  rw [Measure.map_apply hSt hS, Measure.map_apply hSt hS, Measure.map_apply hXm (hSt hS),
    Measure.map_apply hYm (hSt hS)]
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → E d),
      Measurable (RP X) → (∀ w, Continuous (fun t => X t w)) →
      Tendsto (fun k => (P.map (RP X)).map (Stop (sig cen R J m N k))
        {π | StopAt N π ∈ S ∧ sig cen R J m N k π = N}) atTop
        (𝓝 (P (RP X ⁻¹' (StopAt N ⁻¹' S)))) := by
    intro Ω _ P X hXm hXc
    have hmk : ∀ k, MeasurableSet {π : ℚ≥0 → E d | StopAt N π ∈ S ∧ sig cen R J m N k π = N} :=
      fun k => (hSt hS).inter (measurable_sig cen R J m N hR hJm k (measurableSet_singleton N))
    have hval : ∀ k, (P.map (RP X)).map (Stop (sig cen R J m N k))
        {π | StopAt N π ∈ S ∧ sig cen R J m N k π = N} =
        P (RP X ⁻¹' (StopAt N ⁻¹' S) ∩ {w | sig cen R J m N k (RP X w) = N}) := by
      intro k
      rw [Measure.map_apply (measurable_Stop (measurable_sig cen R J m N hR hJm k)) (hmk k),
        Measure.map_apply hXm ((measurable_Stop (measurable_sig cen R J m N hR hJm k)) (hmk k))]
      congr 1
      ext w
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq,
        (sig_isRule cen R J m N hR k).Stop_eq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [Stop_eq_StopAt h2, StopAt_StopAt] at h1
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [Stop_eq_StopAt h2, StopAt_StopAt]
        exact ⟨h1, h2⟩
    simp_rw [hval]
    have hmono : Monotone (fun k => RP X ⁻¹' (StopAt N ⁻¹' S) ∩
        {w | sig cen R J m N k (RP X w) = N}) := by
      intro k l hkl w hw
      refine ⟨hw.1, ?_⟩
      have h1 := sig_mono cen R J m N hkl (RP X w)
      have h2 := sig_le cen R J m N l (RP X w)
      simp only [mem_ofPred_eq] at hw ⊢
      rw [hw.2] at h1
      exact le_antisymm h2 h1
    have hU : (⋃ k, RP X ⁻¹' (StopAt N ⁻¹' S) ∩ {w | sig cen R J m N k (RP X w) = N}) =
        RP X ⁻¹' (StopAt N ⁻¹' S) := by
      ext w
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro h
        obtain ⟨k, hk⟩ := sig_reaches cen R J m N hR hJ hJmin (hXc w)
        exact ⟨k, h, hk⟩
    have := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hU] at this
    exact this
  have hX' := key P X hXm hXc
  have hY' := key Q Y hYm hYc
  simp_rw [hIH] at hX'
  exact tendsto_nhds_unique hX' hY'

theorem L_main (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (hloc : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Measurable a' ∧ Measurable b' ∧ (∀ z u, 0 ≤ inner ℝ u (a' z u)) ∧
        (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ T → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x)) ∧
        (∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) ∧
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X) ∧
        ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∀ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∀ P : Measure Ω, IsProbabilityMeasure P →
              ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) →
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X →
                ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
                  letI : MeasurableSpace Ω' := m'
                  ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                    ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                      (∀ w, Continuous (fun t => Y t w)) →
                      SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                        (fun z => b' (s + z.1, z.2)) ν Q Y →
                      ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          (∀ w, Continuous (fun t => X t w)) →
          SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => Y t w)) →
                SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by
  intro Ω mΩ P hP X hXc hX Ω' mΩ' Q hQ Y hYc hY t
  have hXm := measurable_RP hX.1
  have hYm := measurable_RP hY.1
  have hpath : P.map (RP X) = Q.map (RP Y) := by
    have hPX := ProbabilityTheory.isProjectiveLimit_map (P := P)
      (X := fun (q : ℚ≥0) w => X q w) hXm.aemeasurable
    have hQY := ProbabilityTheory.isProjectiveLimit_map (P := Q)
      (X := fun (q : ℚ≥0) w => Y q w) hYm.aemeasurable
    have hfam : (fun I : Finset ℚ≥0 => P.map (fun w => I.restrict (fun q => X q w))) =
        (fun I : Finset ℚ≥0 => Q.map (fun w => I.restrict (fun q => Y q w))) := by
      funext I
      have hres : ∀ {Ω : Type} (X : ℝ≥0 → Ω → E d),
          (fun w => I.restrict (fun q => X q w)) = I.restrict ∘ StopAt (I.sup id) ∘ RP X := by
        intro Ω X
        funext w q
        simp only [Finset.restrict, Function.comp_apply, StopAt, RP]
        have hq : (q : ℚ≥0) ≤ I.sup id := Finset.le_sup (f := id) q.2
        rw [min_eq_left hq]
      have hU := stopN_law ha hb hlocal hloc P X hXc hX Q Y hYc hY (I.sup id)
      have hr : Measurable (I.restrict (π := fun _ : ℚ≥0 => E d)) :=
        Finset.measurable_restrict _
      rw [hres X, hres Y, ← Measure.map_map hr ((measurable_StopAt _).comp hXm),
        ← Measure.map_map hr ((measurable_StopAt _).comp hYm),
        ← Measure.map_map (measurable_StopAt _) hXm, ← Measure.map_map (measurable_StopAt _) hYm,
        hU]
    rw [hfam] at hPX
    have : ∀ I : Finset ℚ≥0, IsFiniteMeasure (Q.map (fun w => I.restrict (fun q => Y q w))) :=
      fun I => inferInstance
    exact hPX.unique hQY
  have e : ∀ {Ω : Type} (X : ℝ≥0 → Ω → E d), (∀ w, Continuous (fun t => X t w)) →
      X t = (fun ζ => ext ζ t) ∘ RP X := by
    intro Ω X hXc
    funext w
    show X t w = ext (fun q : ℚ≥0 => X q w) t
    rw [ext_of_continuous (hXc w)]
  rw [e X hXc, e Y hYc, ← Measure.map_map (measurable_ext_apply t) hXm,
    ← Measure.map_map (measurable_ext_apply t) hYm, hpath]

end EthierKurtz.LOC

-- ===== solution =====

open MeasureTheory Filter EthierKurtz
open scoped NNReal Topology ContDiff

theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (hloc : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Measurable a' ∧ Measurable b' ∧ (∀ z u, 0 ≤ inner ℝ u (a' z u)) ∧
        (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ T → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x)) ∧
        (∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) ∧
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X) ∧
        ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∀ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∀ P : Measure Ω, IsProbabilityMeasure P →
              ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) →
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X →
                ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
                  letI : MeasurableSpace Ω' := m'
                  ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                    ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                      (∀ w, Continuous (fun t => Y t w)) →
                      SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                        (fun z => b' (s + z.1, z.2)) ν Q Y →
                      ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          (∀ w, Continuous (fun t => X t w)) →
          SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => Y t w)) →
                SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by
  exact EthierKurtz.LOC.L_main d a b ha hb hnonneg hlocal hgrowth hloc μ
