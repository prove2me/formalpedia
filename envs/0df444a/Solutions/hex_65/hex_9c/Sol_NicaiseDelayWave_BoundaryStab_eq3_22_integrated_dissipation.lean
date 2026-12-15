-- Prove2me | solution 1 for NicaiseDelayWave.BoundaryStab.eq3_22_integrated_dissipation
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:37:17.786819+00:00
-- url     : https://prove2.me/submissions/a185e65a-1a6b-440e-bb37-bffc403bf613

import Mathlib
import Definitions.hex_29.hex_b2.Def_NicaiseDelayWave_Shared_MixedDomain
import Definitions.hex_ae.hex_7c.Def_NicaiseDelayWave_BoundaryStab_DelayProblem

open MeasureTheory Set

namespace P2MCounter

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def pt (a : ℝ) : E1 := EuclideanSpace.single 0 a

@[simp] lemma pt_apply (a : ℝ) : pt a 0 = a := by simp [pt]

lemma eq_pt (x : E1) : x = pt (x 0) := by
  ext i; fin_cases i; simp [pt]

lemma pt_eq_smul (a : ℝ) : pt a = a • pt 1 := by
  ext i; fin_cases i; simp [pt]

lemma pt_cont : Continuous pt := by
  have : pt = fun a => a • pt 1 := funext pt_eq_smul
  rw [this]; fun_prop

noncomputable def coordH : E1 ≃ₜ ℝ where
  toFun x := x 0
  invFun := pt
  left_inv x := (eq_pt x).symm
  right_inv a := pt_apply a
  continuous_toFun := by fun_prop
  continuous_invFun := pt_cont

noncomputable def coordM : E1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma coordM_apply (x : E1) : coordM x = x 0 := rfl

lemma coordM_mp : MeasurePreserving coordM volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

noncomputable def ψL (L : ℝ) (x : E1) : ℝ := x 0 * (x 0 - L)

lemma hasFDerivAt_ψ (L : ℝ) (x : E1) :
    HasFDerivAt (ψL L) ((2 * x 0 - L) • EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) x := by
  have hp : HasFDerivAt (fun y : E1 => y 0) (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).hasFDerivAt
  have := hp.mul (hp.sub_const L)
  unfold ψL
  refine this.congr_fderiv ?_
  ext v; simp; ring

lemma gradient_ψ (L : ℝ) (x : E1) : gradient (ψL L) x = (2 * x 0 - L) • pt 1 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_ψ L x).congr_fderiv ?_
  ext v
  simp [pt, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]


lemma Ω_eq' {L : ℝ} (hL : 0 < L) : {x : E1 | ψL L x < 0} = coordM ⁻¹' Ioo 0 L := by
  ext x
  simp only [mem_setOf_eq, mem_preimage, coordM_apply, mem_Ioo, ψL]
  constructor
  · intro h
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact absurd h2 (by nlinarith)
  · rintro ⟨h1, h2⟩; nlinarith

lemma Ω_eqH {L : ℝ} (hL : 0 < L) : {x : E1 | ψL L x < 0} = coordH ⁻¹' Ioo 0 L := Ω_eq' hL

lemma frontier_eq' {L : ℝ} (hL : 0 < L) : frontier {x : E1 | ψL L x < 0} = {x | ψL L x = 0} := by
  rw [Ω_eqH hL, ← Homeomorph.preimage_frontier, frontier_Ioo hL]
  ext x
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_setOf_eq, ψL]
  change x 0 = 0 ∨ x 0 = L ↔ _
  constructor
  · rintro (h | h) <;> simp [h]
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

lemma inner_nu (L : ℝ) (hL : 0 < L) (a : ℝ) (ha : a = 0 ∨ a = L) (v : E1) :
    inner ℝ v (‖gradient (ψL L) (pt a)‖⁻¹ • gradient (ψL L) (pt a)) = (if a = 0 then -1 else 1) * v 0 := by
  rw [gradient_ψ, pt_apply]
  rcases ha with h | h <;> rw [h]
  · have : ‖(2 * 0 - L) • pt 1‖ = L := by
      rw [norm_smul]; simp [pt, abs_of_pos hL]
    rw [this]
    simp [pt, inner_smul_right, EuclideanSpace.inner_single_right]
    field_simp
  · have : ‖(2 * L - L) • pt 1‖ = L := by
      rw [norm_smul]; simp [pt]; ring_nf; exact abs_of_pos hL
    rw [this]
    simp [pt, inner_smul_right, EuclideanSpace.inner_single_right, hL.ne']
    field_simp; ring


lemma hasDerivAt_pt (r : ℝ) : HasDerivAt pt (pt 1) r := by
  have : pt = fun a => a • pt 1 := funext pt_eq_smul
  rw [this]; simpa using (hasDerivAt_id r).smul_const (pt 1)

lemma gaussGreen' {L : ℝ} (hL : 0 < L) (F : E1 → E1) (hF : ContDiff ℝ 1 F) :
    ∫ x in {x : E1 | ψL L x < 0}, NicaiseDelayWave.Shared.divergence F x =
      ∫ x, inner ℝ (F x) (‖gradient (ψL L) x‖⁻¹ • gradient (ψL L) x)
        ∂(Measure.dirac (pt 0) + Measure.dirac (pt L)) := by
  set g : ℝ → ℝ := fun r => (fderiv ℝ F (pt r) (pt 1)) 0 with hg
  have hdiv : ∀ x, NicaiseDelayWave.Shared.divergence F x = g (coordM x) := by
    intro x
    simp only [NicaiseDelayWave.Shared.divergence, Fin.sum_univ_one, hg, coordM_apply]
    rw [← eq_pt x]; rfl
  simp_rw [hdiv]
  rw [Ω_eq' hL, coordM_mp.setIntegral_preimage_emb coordM.measurableEmbedding g (Ioo 0 L),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hderiv : ∀ r, HasDerivAt (fun r => F (pt r) 0) (g r) r := by
    intro r
    have h1 := (hFd (pt r)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pt r)
    have h2 := (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h1
    have e1 : (fun r => F (pt r) 0) = (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ∘ (F ∘ pt) := by
      funext r; simp
    rw [e1]
    refine h2.congr_deriv ?_
    simp [hg]
  have hgc : Continuous g := by
    have := hF.continuous_fderiv one_ne_zero
    have h3 : Continuous fun r => (fderiv ℝ F (pt r)) (pt 1) :=
      (this.comp pt_cont).clm_apply continuous_const
    exact (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.comp h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
    (hgc.intervalIntegrable _ _)]
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, inner_nu L hL 0 (Or.inl rfl), inner_nu L hL L (Or.inr rfl)]
  simp [hL.ne']
  ring


lemma isClosed_coord (a : ℝ) : IsClosed {x : E1 | x 0 = a} :=
  isClosed_eq (by fun_prop) continuous_const

noncomputable def DL (L : ℝ) (hL : 0 < L) : NicaiseDelayWave.Shared.MixedDomain 1 where
  Ω := {x | ψL L x < 0}
  ΓD := {x | x 0 = 0}
  ΓN := {x | x 0 = L}
  ψ := ψL L
  σ := Measure.dirac (pt 0) + Measure.dirac (pt L)
  isOpen_Ω := isOpen_lt (by unfold ψL; fun_prop) continuous_const
  isBounded_Ω := by
    refine ((isCompact_Icc (a := 0) (b := L)).image pt_cont).isBounded.subset ?_
    intro x hx
    rw [Ω_eq' hL] at hx
    exact ⟨x 0, Ioo_subset_Icc_self hx, (eq_pt x).symm⟩
  contDiff_ψ := by unfold ψL; fun_prop
  Ω_eq := rfl
  frontier_eq := frontier_eq' hL
  gradient_ne_zero := by
    intro x hx
    rw [frontier_eq' hL] at hx
    simp only [mem_setOf_eq, ψL] at hx
    rw [gradient_ψ]
    intro h
    have h0 := congrArg (fun v : E1 => v 0) h
    simp [pt] at h0
    rcases mul_eq_zero.mp hx with h1 | h1
    · rw [h1] at h0; linarith
    · have : x 0 = L := by linarith
      rw [this] at h0; linarith
  union_eq := by
    rw [frontier_eq' hL]
    ext x
    simp only [mem_union, mem_setOf_eq, ψL]
    constructor
    · rintro (h | h) <;> simp [h]
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  disjoint_closure := by
    rw [(isClosed_coord 0).closure_eq, (isClosed_coord L).closure_eq]
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [mem_setOf_eq] at h1 h2
    linarith
  ΓD_nonempty := ⟨pt 0, by simp⟩
  isFiniteMeasure_σ := inferInstance
  σ_compl_frontier := by
    have hm : MeasurableSet (frontier {x : E1 | ψL L x < 0})ᶜ :=
      isClosed_frontier.isOpen_compl.measurableSet
    rw [Measure.add_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, frontier_eq' hL]
    simp [ψL]
  gaussGreen := gaussGreen' hL


open NicaiseDelayWave.BoundaryStab

noncomputable def uS : E1 → ℝ → ℝ := fun x t => Real.exp (-t) * Real.sinh (x 0)

lemma hasDerivAt_uS_time (x : E1) (s : ℝ) :
    HasDerivAt (fun s => uS x s) (-(Real.exp (-s) * Real.sinh (x 0))) s := by
  have := ((hasDerivAt_neg s).exp).mul_const (Real.sinh (x 0))
  unfold uS
  refine this.congr_deriv ?_
  ring

lemma ut_uS (x : E1) (s : ℝ) : ut uS x s = -(Real.exp (-s) * Real.sinh (x 0)) :=
  (hasDerivAt_uS_time x s).deriv

lemma utt_uS (x : E1) (s : ℝ) : utt uS x s = Real.exp (-s) * Real.sinh (x 0) := by
  unfold utt
  have : ut uS x = fun s => -(Real.exp (-s) * Real.sinh (x 0)) := funext (ut_uS x)
  rw [this]
  have := (((hasDerivAt_neg s).exp).mul_const (Real.sinh (x 0))).neg
  refine this.deriv.trans ?_
  ring

noncomputable abbrev P0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

lemma hasFDerivAt_uS_space (s : ℝ) (y : E1) :
    HasFDerivAt (fun y => uS y s) ((Real.exp (-s) * Real.cosh (y 0)) • P0) y := by
  have hp : HasFDerivAt (fun y : E1 => y 0) P0 y := P0.hasFDerivAt
  have := (hp.sinh).const_mul (Real.exp (-s))
  unfold uS
  refine this.congr_fderiv ?_
  ext v; simp; ring

lemma fderiv_uS_space (s : ℝ) :
    fderiv ℝ (fun y => uS y s) = fun y => (Real.exp (-s) * Real.cosh (y 0)) • P0 :=
  funext fun y => (hasFDerivAt_uS_space s y).fderiv

lemma hasFDerivAt_uS_space2 (s : ℝ) (x : E1) :
    HasFDerivAt (fderiv ℝ (fun y => uS y s))
      (((Real.exp (-s) * Real.sinh (x 0)) • P0).smulRight P0) x := by
  rw [fderiv_uS_space]
  have hp : HasFDerivAt (fun y : E1 => y 0) P0 x := P0.hasFDerivAt
  have := ((hp.cosh).const_mul (Real.exp (-s))).smul_const P0
  refine this.congr_fderiv ?_
  ext v w
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma laplacian_uS (x : E1) (s : ℝ) : laplacianX uS x s = Real.exp (-s) * Real.sinh (x 0) := by
  unfold laplacianX
  rw [Fin.sum_univ_one, iteratedFDeriv_two_apply, (hasFDerivAt_uS_space2 s x).fderiv]
  simp

lemma uS_contDiff : ContDiff ℝ 2 (fun p : E1 × ℝ => uS p.1 p.2) := by
  unfold uS; fun_prop

lemma uS_solution {L : ℝ} (hL : 0 < L) (μ1 μ2 τ : ℝ)
    (hrel : Real.cosh L = Real.sinh L * (μ1 + μ2 * Real.exp τ)) :
    IsRegularSolution (DL L hL) μ1 μ2 τ uS where
  contDiff := uS_contDiff
  wave := by
    intro x _ t _
    rw [utt_uS, laplacian_uS]; ring
  dirichlet := by
    intro x hx t _
    change x 0 = 0 at hx
    simp [uS, hx]
  feedback := by
    intro x hx t _
    change x 0 = L at hx
    unfold normalDeriv
    rw [(hasFDerivAt_uS_space t x).fderiv, ut_uS, ut_uS, hx]
    have hxpt : x = pt L := by rw [eq_pt x, hx]
    have hν : P0 ((DL L hL).ν x) = 1 := by
      have := inner_nu L hL L (Or.inr rfl) (pt 1)
      rw [if_neg hL.ne'] at this
      rw [hxpt]
      simp only [pt, EuclideanSpace.inner_single_left] at this
      simpa [NicaiseDelayWave.Shared.MixedDomain.ν, DL, pt] using this
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hν]
    have he : Real.exp (-(t - τ)) = Real.exp (-t) * Real.exp τ := by
      rw [← Real.exp_add]; ring_nf
    rw [he, hrel]; ring


lemma integral_ΓN {L : ℝ} (hL : 0 < L) (f : E1 → ℝ) :
    ∫ x in (DL L hL).ΓN, f x ∂(DL L hL).σ = f (pt L) := by
  change ∫ x in {x : E1 | x 0 = L}, f x ∂(Measure.dirac (pt 0) + Measure.dirac (pt L)) = f (pt L)
  classical
  rw [Measure.restrict_add, restrict_dirac, restrict_dirac]
  have h1 : pt 0 ∉ {x : E1 | x 0 = L} := by simp [hL.ne]
  have h2 : pt L ∈ {x : E1 | x 0 = L} := by simp
  rw [if_neg h1, if_pos h2, zero_add, integral_dirac]

lemma integral_Ω {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    ∫ x in (DL L hL).Ω, f (x 0) = ∫ r in (0:ℝ)..L, f r := by
  change ∫ x in {x : E1 | ψL L x < 0}, f (coordM x) = _
  rw [Ω_eq' hL, coordM_mp.setIntegral_preimage_emb coordM.measurableEmbedding f (Ioo 0 L),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]

lemma gradient_uS (s : ℝ) (x : E1) :
    gradient (fun y => uS y s) x = (Real.exp (-s) * Real.cosh (x 0)) • pt 1 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_uS_space s x).congr_fderiv ?_
  ext v
  simp [pt, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

lemma energy_uS {L : ℝ} (hL : 0 < L) (ξ τ s : ℝ) :
    energy (DL L hL) ξ τ uS s = Real.exp (-2 * s) *
      ((1 / 2) * ∫ r in (0:ℝ)..L, (Real.sinh r ^ 2 + Real.cosh r ^ 2
        + (ξ / 2) * (Real.sinh L ^ 2 * ∫ ρ in (0:ℝ)..1, Real.exp (2 * τ * ρ)))) := by
  unfold energy
  have hC : ∫ x in (DL L hL).ΓN, (∫ ρ in (0 : ℝ)..1, ut uS x (s - τ * ρ) ^ 2) ∂(DL L hL).σ
      = Real.exp (-2 * s) * (Real.sinh L ^ 2 * ∫ ρ in (0:ℝ)..1, Real.exp (2 * τ * ρ)) := by
    rw [integral_ΓN]
    simp only [ut_uS, pt_apply]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext ρ
    have : Real.exp (-(s - τ * ρ)) ^ 2 = Real.exp (-2 * s) * Real.exp (2 * τ * ρ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [neg_sq, mul_pow, this]; ring
  rw [hC]
  have hI : ∀ x : E1, ut uS x s ^ 2 + ‖gradient (fun y => uS y s) x‖ ^ 2 +
      ξ / 2 * (Real.exp (-2 * s) * (Real.sinh L ^ 2 * ∫ ρ in (0:ℝ)..1, Real.exp (2 * τ * ρ)))
      = Real.exp (-2 * s) * ((fun r => Real.sinh r ^ 2 + Real.cosh r ^ 2
        + (ξ / 2) * (Real.sinh L ^ 2 * ∫ ρ in (0:ℝ)..1, Real.exp (2 * τ * ρ))) (x 0)) := by
    intro x
    rw [ut_uS, gradient_uS, norm_smul]
    simp only [pt, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    rw [sq_abs, neg_sq, mul_pow, mul_pow]
    have : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; ring
  simp_rw [hI]
  have hΩ := integral_Ω hL (fun r => Real.sinh r ^ 2 + Real.cosh r ^ 2
        + (ξ / 2) * (Real.sinh L ^ 2 * ∫ ρ in (0:ℝ)..1, Real.exp (2 * τ * ρ)))
  simp only at hΩ
  rw [integral_const_mul, hΩ]
  ring


lemma K_eval (L A : ℝ) :
    ∫ r in (0:ℝ)..L, (Real.sinh r ^ 2 + Real.cosh r ^ 2 + A) = Real.sinh L * Real.cosh L + L * A := by
  have hderiv : ∀ r ∈ uIcc (0:ℝ) L, HasDerivAt (fun r => Real.sinh r * Real.cosh r + A * r)
      (Real.sinh r ^ 2 + Real.cosh r ^ 2 + A) r := by
    intro r _
    have := ((Real.hasDerivAt_sinh r).mul (Real.hasDerivAt_cosh r)).add
      ((hasDerivAt_id r).const_mul A)
    refine this.congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

lemma c_eval (τ : ℝ) (hτ : τ ≠ 0) :
    ∫ ρ in (0:ℝ)..1, Real.exp (2 * τ * ρ) = (Real.exp (2 * τ) - 1) / (2 * τ) := by
  have hderiv : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r => Real.exp (2 * τ * r) / (2 * τ))
      (Real.exp (2 * τ * r)) r := by
    intro r _
    have := (((hasDerivAt_id r).const_mul (2 * τ)).exp).div_const (2 * τ)
    refine this.congr_deriv ?_
    field_simp
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

end P2MCounter

open MeasureTheory P2MCounter

lemma diss_uS (t : ℝ) :
    NicaiseDelayWave.BoundaryStab.boundaryDissipation (DL 1 one_pos) 1 uS t
      = Real.sinh 1 ^ 2 * (1 + Real.exp 1 ^ 2) * Real.exp (-2 * t) := by
  unfold NicaiseDelayWave.BoundaryStab.boundaryDissipation
  rw [integral_ΓN]
  simp only [ut_uS, pt_apply]
  have a1 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have a2 : Real.exp (-(t - 1)) ^ 2 = Real.exp 1 ^ 2 * Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [neg_sq, neg_sq, mul_pow, mul_pow, a1, a2]; ring

lemma int_exp2 :
    ∫ t in (0:ℝ)..1, Real.exp (-2 * t) = (1 - Real.exp (-2)) / 2 := by
  have hderiv : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r => -Real.exp (-2 * r) / 2)
      (Real.exp (-2 * r)) r := by
    intro r _
    have := ((((hasDerivAt_id r).const_mul (-2)).exp).neg).div_const 2
    refine this.congr_deriv ?_
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

theorem solution : ¬ (∀ {n : ℕ} (hn : 1 ≤ n) (D : NicaiseDelayWave.Shared.MixedDomain n)
    (μ1 μ2 τ ξ : ℝ) (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hτ : 0 < τ) (h18 : μ2 < μ1)
    (h110 : τ * μ2 < ξ ∧ ξ < τ * (2 * μ1 - μ2))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hu : NicaiseDelayWave.BoundaryStab.IsRegularSolution D μ1 μ2 τ u)
    (T : ℝ) (hT : 0 ≤ T),
    NicaiseDelayWave.BoundaryStab.energy D ξ τ u T - NicaiseDelayWave.BoundaryStab.energy D ξ τ u 0 ≤
      -(min (μ1 - μ2 / 2 - ξ / (2 * τ)) (-μ2 / 2 + ξ / (2 * τ)))
        * ∫ t in (0 : ℝ)..T, NicaiseDelayWave.BoundaryStab.boundaryDissipation D τ u t) := by
  intro h
  have hL : (0:ℝ) < 1 := one_pos
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hc : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have hE27 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  set μ1 : ℝ := 2 * Real.cosh 1 / (3 * Real.sinh 1) with hμ1
  set μ2 : ℝ := μ1 / (2 * Real.exp 1) with hμ2
  have hμ1pos : 0 < μ1 := by positivity
  have hμ2pos : 0 < μ2 := by positivity
  have h18 : μ2 < μ1 := by
    rw [hμ2, div_lt_iff₀ (by positivity)]; nlinarith
  have hrel : Real.cosh 1 = Real.sinh 1 * (μ1 + μ2 * Real.exp 1) := by
    rw [hμ2, hμ1]; field_simp; ring
  have hmin : min (μ1 - μ2 / 2 - μ1 / (2 * 1)) (-μ2 / 2 + μ1 / (2 * 1)) = (μ1 - μ2) / 2 := by
    rw [min_eq_left (le_of_eq (by ring))]; ring
  have hle := h (n := 1) le_rfl (DL 1 hL) μ1 μ2 1 μ1 hμ1pos hμ2pos one_pos h18
    ⟨by linarith, by linarith⟩ uS (uS_solution hL μ1 μ2 1 hrel) 1 zero_le_one
  rw [hmin, energy_uS, energy_uS, K_eval, c_eval 1 one_ne_zero] at hle
  simp_rw [diss_uS] at hle
  rw [intervalIntegral.integral_const_mul, int_exp2] at hle
  have e2 : Real.exp (-2) = ((Real.exp 1)^2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have e3 : Real.exp 2 = (Real.exp 1)^2 := by
    rw [← Real.exp_nat_mul]; norm_num
  simp only [mul_zero, Real.exp_zero, mul_one, one_mul] at hle
  norm_num only [e2, e3] at hle
  have hch : Real.cosh 1 = 3 / 2 * μ1 * Real.sinh 1 := by
    rw [hμ1]; field_simp
  rw [hch, hμ2] at hle
  have hE1 : 1 < Real.exp 1 := by linarith
  field_simp at hle
  have k1 : 0 < Real.exp 1 ^ 2 - 1 := by nlinarith
  have k2 : 0 < Real.exp 1 ^ 3 - Real.exp 1 ^ 2 - 3 * Real.exp 1 - 1 := by nlinarith
  nlinarith [mul_pos k1 k2]
