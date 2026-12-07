-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_finite_band_proposal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T15:51:36.374438+00:00
-- url     : https://prove2.me/submissions/661a29aa-2bba-4a51-843f-132e547affbd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6e.hex_97.Thm_QuantumLTF_Membership_Supplement_qht_clean_continuous_proposal
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Mathlib
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq
import Theorems.hex_07.hex_ff.Thm_PrivateAgnosticHalfspace_Gaussian_lemma_B_8
import Theorems.hex_37.hex_ed.Thm_QuantumLTF_Membership_Supplement_midpoint_chain_second_derivative
import Theorems.hex_7a.hex_72.Thm_QuantumLTF_Membership_Supplement_qht_wave_hasDerivAt
import Theorems.hex_fe.hex_f8.Thm_section5_wave_sum_product_integral

open MeasureTheory ProbabilityTheory Aux_w_53_hermite
open scoped ENNReal
set_option autoImplicit false

open scoped InnerProductSpace
open PrivateAgnosticHalfspace.Gaussian
set_option maxHeartbeats 850000

private def coord (v : Vec 1) : ℝ := v 0

private theorem coord_measurable : Measurable coord := by unfold coord; fun_prop

private theorem coord_gaussian_map : (gaussian 1).map coord = gaussianReal 0 1 := by
  unfold gaussian
  rw [← map_pi_eq_stdGaussian,Measure.map_map coord_measurable (by fun_prop)]
  change (Measure.pi (fun _ : Fin 1 => gaussianReal 0 1)).map (fun x => x 0) = _
  simpa using Measure.pi_map_eval (fun _ : Fin 1 => gaussianReal 0 1) (0 : Fin 1)

private theorem coord_integral (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ x : Vec 1, g (coord x) ∂gaussian 1) = ∫ y, g y ∂gaussianReal 0 1 := by
  rw [← coord_gaussian_map, integral_map coord_measurable.aemeasurable hg.aestronglyMeasurable]

private theorem coord_memLp (g : ℝ → ℝ) (hg : MemLp g 2 (gaussianReal 0 1)) :
    MemLp (fun x : Vec 1 => g (coord x)) 2 (gaussian 1) := by
  have H : MemLp g 2 ((gaussian 1).map coord) := by rwa [coord_gaussian_map]
  exact H.comp_of_map coord_measurable.aemeasurable

private theorem h1D_eq_hermNorm (k : ℕ) (u : ℝ) :
    h1D k u = AMPLowDeg.RankOne.hermNorm k u := by
  unfold h1D Hpoly AMPLowDeg.RankOne.hermNorm
  rw [Polynomial.aeval_def,Polynomial.eval_map]
  have E : algebraMap ℤ ℝ = Int.castRingHom ℝ := by ext; simp
  rw [E,div_eq_mul_inv,mul_comm]

private theorem weighted_memLp (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => f x^2)) :
    MemLp (fun x => f x/Real.sqrt (phi x)) 2 (gaussianReal 0 1) := by
  have hm : Measurable (fun x => f x/Real.sqrt (phi x)) := hf.div continuous_phi.sqrt.measurable
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  apply (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mpr
  have H (x : ℝ) : (gaussianPDF 0 1 x).toReal • (f x/Real.sqrt (phi x))^2 = f x^2 := by
    have H := phi_pos x
    change (ENNReal.ofReal (phi x)).toReal*(f x/Real.sqrt (phi x))^2 = f x^2
    rw [ENNReal.toReal_ofReal H.le,div_pow,Real.sq_sqrt H.le]
    field_simp [H.ne']
  simpa only [H] using hi

private noncomputable def lifted (f : ℝ → ℝ) : Vec 1 → ℝ :=
  fun x => f (coord x)/Real.sqrt (phi (coord x))

private theorem lifted_memLp (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => f x^2)) : MemLp (lifted f) 2 (gaussian 1) :=
  coord_memLp _ (weighted_memLp f hf hi)

private theorem lifted_norm_sq (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => f x^2)) :
    ‖(lifted_memLp f hf hi).toLp (lifted f)‖^2 = ∫ x, f x^2 := by
  let v : Lp ℝ 2 (gaussian 1) := (lifted_memLp f hf hi).toLp (lifted f)
  have Hv : (fun x : Vec 1 => v x) =ᵐ[gaussian 1] lifted f := MemLp.coeFn_toLp _
  have E : (∫ x : Vec 1, v x * v x ∂gaussian 1) =
      ∫ x : Vec 1, (lifted f x)^2 ∂gaussian 1 := by
    apply integral_congr_ae
    filter_upwards [Hv] with x hx
    rw [hx,pow_two]
  change ‖v‖^2 = _
  calc
    ‖v‖^2 = ⟪v,v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      rw [L2.inner_def]
      simp_rw [RCLike.inner_apply,conj_trivial]
      rw [E]
      unfold lifted
      have HH := coord_integral (fun x => (f x/Real.sqrt (phi x))^2)
        ((hf.div continuous_phi.sqrt.measurable).pow_const _)
      rw [HH,integral_gaussianReal_eq_integral_smul one_ne_zero]
      · apply integral_congr_ae
        filter_upwards [] with x
        have hφ := phi_pos x
        change phi x * (f x/Real.sqrt (phi x))^2 = f x^2
        rw [div_pow,Real.sq_sqrt hφ.le]
        field_simp [hφ.ne']

private def multiIndex (k : ℕ) : Fin 1 → ℕ := fun _ => k

theorem oscillator_complete_weighted_basis :
    ∃ b : HilbertBasis (Fin 1 → ℕ) ℝ (Lp ℝ 2 (gaussian 1)),
      ∀ κ, (fun v => (b κ) v) =ᵐ[gaussian 1] (fun v => h1D (κ 0) (coord v)) := by
  obtain ⟨b,hb⟩ := (lemma_B_8 1).2.2.1
  refine ⟨b,?_⟩
  intro κ
  apply (hb κ).trans
  filter_upwards [] with x
  simp [hermite,coord,h1D_eq_hermNorm]

private theorem lifted_coeff (b : HilbertBasis (Fin 1 → ℕ) ℝ (Lp ℝ 2 (gaussian 1)))
    (hb : ∀ κ, (fun v => (b κ) v) =ᵐ[gaussian 1] (fun v => h1D (κ 0) (coord v)))
    (k : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable (fun x => f x^2)) :
    ⟪b (multiIndex k), (lifted_memLp f hf hi).toLp (lifted f)⟫_ℝ = ∫ x, section5_hermite_wave k x * f x := by
  let v : Lp ℝ 2 (gaussian 1) := (lifted_memLp f hf hi).toLp (lifted f)
  have hv : (fun x : Vec 1 => v x) =ᵐ[gaussian 1] lifted f := MemLp.coeFn_toLp _
  change ⟪b (multiIndex k),v⟫_ℝ = _
  rw [L2.inner_def]
  simp_rw [RCLike.inner_apply,conj_trivial]
  have H : (∫ x : Vec 1, v x*(b (multiIndex k)) x ∂gaussian 1) =
      ∫ x : Vec 1, (f (coord x)/Real.sqrt (phi (coord x)))*h1D k (coord x) ∂gaussian 1 := by
    apply integral_congr_ae
    filter_upwards [hv,hb (multiIndex k)] with x hx hxb
    rw [hx,hxb]
    rfl
  rw [H]
  have HH := coord_integral (fun x => (f x/Real.sqrt (phi x))*h1D k x)
    ((hf.div continuous_phi.sqrt.measurable).mul (continuous_h1D k).measurable)
  rw [HH,integral_gaussianReal_eq_integral_smul one_ne_zero]
  · apply integral_congr_ae
    filter_upwards [] with x
    have hφ := phi_pos x
    have he := Real.sq_sqrt hφ.le
    change phi x * (f x/Real.sqrt (phi x)*h1D k x) = section5_hermite_wave k x * f x
    rw [section5_hermite_wave]
    let c := Real.sqrt (phi x)
    change phi x * (f x/c*h1D k x) = c*h1D k x*f x
    have hc : c^2 = phi x := he
    rw [← hc]
    field_simp [show c ≠ 0 from (Real.sqrt_pos.mpr hφ).ne']
    all_goals ring

open QuantumLTF.Membership.Supplement Aux_w_53_hermite
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem hermite_position_recurrence (k : ℕ) (x : ℝ) :
    x*section5_hermite_wave k x = Real.sqrt ((k:ℝ)+1)*section5_hermite_wave (k+1) x +
      Real.sqrt (k:ℝ)*section5_hermite_wave (k-1) x := by
  have H := x_mul_h1D_eq k x
  have h (y : ℝ) : (if k = 0 then 0 else Real.sqrt (k:ℝ)*y) = Real.sqrt (k:ℝ)*y := by
    by_cases hk : k = 0 <;> simp [hk]
  rw [h] at H
  unfold section5_hermite_wave
  linear_combination Real.sqrt (phi x)*H

private theorem hermite_wave_lower (k : ℕ) (x : ℝ) :
    HasDerivAt (section5_hermite_wave k) (Real.sqrt (k:ℝ)*section5_hermite_wave (k-1) x -
      x/2*section5_hermite_wave k x) x := by
  have H := qht_wave_hasDerivAt k x
  convert H using 1
  linear_combination -(1/2)*hermite_position_recurrence k x

theorem oscillator_hermite_ODE (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (section5_hermite_wave k))
      ((x^2/4-((k:ℝ)+1/2))*section5_hermite_wave k x) x := by
  have H (y : ℝ) := (hermite_wave_lower k y).deriv
  rw [funext H]
  let f := section5_hermite_wave
  have hx : HasDerivAt (fun t : ℝ => t/2) (1/2) x := (hasDerivAt_id x).div_const 2
  have H := ((hermite_wave_lower (k-1) x).const_mul (Real.sqrt (k:ℝ))).sub
    (hx.mul (hermite_wave_lower k x))
  have H' : HasDerivAt (fun t => Real.sqrt (k:ℝ)*f (k-1) t-t/2*f k t)
      (Real.sqrt (k:ℝ)*(Real.sqrt ((k-1:ℕ):ℝ)*f (k-1-1) x-x/2*f (k-1) x)-
        ((1/2)*f k x+x/2*(Real.sqrt (k:ℝ)*f (k-1) x-x/2*f k x))) x := H
  have E : (Real.sqrt (k:ℝ)*(Real.sqrt ((k-1:ℕ):ℝ)*f (k-1-1) x-x/2*f (k-1) x)-
        ((1/2)*f k x+x/2*(Real.sqrt (k:ℝ)*f (k-1) x-x/2*f k x))) =
      (x^2/4-((k:ℝ)+1/2))*f k x := by
    cases k with
    | zero => norm_num <;> ring
    | succ k =>
      have h := hermite_position_recurrence k x
      have Hs : (Real.sqrt ((k:ℝ)+1))^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
      push_cast
      try simp only [Nat.succ_sub_one]
      rw [show (Real.sqrt ((k:ℝ)+1) *
          (Real.sqrt (k:ℝ)*f (k-1) x-x/2*f k x)) =
          Real.sqrt ((k:ℝ)+1)*(x/2*f k x-Real.sqrt ((k:ℝ)+1)*f (k+1) x) by
        unfold f
        linear_combination -(Real.sqrt ((k:ℝ)+1))*h]
      nlinarith [congrArg (fun y : ℝ => y*f (k+1) x) Hs]
  exact E ▸ H'

open MeasureTheory

private theorem wave_twice_continuous (k : ℕ) : Continuous (deriv (deriv (section5_hermite_wave k))) := by
  have E (x : ℝ) := (oscillator_hermite_ODE k x).deriv
  rw [funext E]
  have h := section5_hermite_wave_continuous k
  fun_prop

theorem oscillator_energy_coeff (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (k : ℕ) :
    (∫ x, section5_hermite_wave k x * (-(deriv (deriv f) x)+(x^2/4-1/2)*f x)) =
      (k:ℝ)*(∫ x, section5_hermite_wave k x*f x) := by
  let ψ := section5_hermite_wave k
  have hp (x : ℝ) : HasDerivAt ψ (deriv ψ x) x := (hermite_wave_lower k x).differentiableAt.hasDerivAt
  have hpp (x : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x :=
    (oscillator_hermite_ODE k x).differentiableAt.hasDerivAt
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := by
    have HH : ContDiff ℝ ((1:WithTop ℕ∞)+1) f := by norm_num; exact hf
    exact ContDiff.deriv' HH
  have hdd : Differentiable ℝ (deriv f) := hf'.differentiable (by norm_num)
  have hf₁ := hf.continuous
  have hf₁' := hf.continuous_deriv (by norm_num)
  have hf₂ := hf'.continuous_deriv (by norm_num)
  have hp₁ : Continuous ψ := section5_hermite_wave_continuous k
  have hp₂ : Continuous (deriv ψ) := (show Differentiable ℝ (deriv ψ) from fun x => (hpp x).differentiableAt).continuous
  have hp₃ : Continuous (deriv (deriv ψ)) := wave_twice_continuous k
  have P₁ : (∫ x, ψ x*deriv (deriv f) x) = -(∫ x, deriv ψ x*deriv f x) := by
    apply integral_mul_deriv_eq_deriv_mul_of_integrable
    · exact fun x _ => hp x
    · exact fun x _ => (hdd x).hasDerivAt
    · exact (hp₁.mul hf₂).integrable_of_hasCompactSupport hfc.deriv.deriv.mul_left
    · exact (hp₂.mul hf₁').integrable_of_hasCompactSupport hfc.deriv.mul_left
    · exact (hp₁.mul hf₁').integrable_of_hasCompactSupport hfc.deriv.mul_left
  have P₂ : (∫ x, deriv ψ x*deriv f x) = -(∫ x, deriv (deriv ψ) x*f x) := by
    apply integral_mul_deriv_eq_deriv_mul_of_integrable
    · exact fun x _ => hpp x
    · exact fun x _ => (hfd x).hasDerivAt
    · exact (hp₂.mul hf₁').integrable_of_hasCompactSupport hfc.deriv.mul_left
    · exact (hp₃.mul hf₁).integrable_of_hasCompactSupport hfc.mul_left
    · exact (hp₂.mul hf₁).integrable_of_hasCompactSupport hfc.mul_left
  have E (x : ℝ) : deriv (deriv ψ) x = (x^2/4-((k:ℝ)+1/2))*ψ x :=
    (oscillator_hermite_ODE k x).deriv
  have P := P₁.trans (congrArg Neg.neg P₂) 
  rw [neg_neg] at P
  change (∫ x, ψ x * (-(deriv (deriv f) x)+(x^2/4-1/2)*f x)) = _
  have J : Integrable (fun x : ℝ => ψ x*((x^2/4-1/2)*f x)) :=
    (hp₁.mul ((by fun_prop : Continuous (fun x : ℝ => x^2/4-1/2)).mul hf₁)).integrable_of_hasCompactSupport
      hfc.mul_left.mul_left
  simp_rw [mul_add,mul_neg]
  have I : Integrable (fun x : ℝ => -(ψ x*deriv (deriv f) x)) :=
    ((hp₁.mul hf₂).integrable_of_hasCompactSupport hfc.deriv.deriv.mul_left).neg
  have I' : Integrable (fun x : ℝ => -(deriv (deriv ψ) x*f x)) :=
    ((hp₃.mul hf₁).integrable_of_hasCompactSupport hfc.mul_left).neg
  rw [integral_add I J,integral_neg,P,← integral_neg,← integral_add I' J]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [E]
  ring
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem oscillator_spectral_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ℕ ℝ E) (x y : E) (L : ℕ) (hL : 0 < L)
    (hy : ∀ k : ℕ, ⟪b k, y⟫_ℝ = (k:ℝ)*⟪b k, x⟫_ℝ) :
    ‖x - ∑ k ∈ Finset.range L, ⟪b k, x⟫_ℝ • b k‖ ≤ ‖y‖/(L:ℝ) := by
  let z := x - ∑ k ∈ Finset.range L, ⟪b k, x⟫_ℝ • b k
  have hz (k : ℕ) : ⟪b k,z⟫_ℝ = if k < L then 0 else ⟪b k,x⟫_ℝ := by
    unfold z
    rw [inner_sub_right,inner_sum]
    simp_rw [inner_smul_right]
    have H (j : ℕ) : ⟪b k,b j⟫_ℝ = if j = k then 1 else 0 := by
      by_cases he : j = k
      · subst j
        simpa only [if_pos rfl] using (orthonormal_iff_ite.mp b.orthonormal) k k
      · simp [(orthonormal_iff_ite.mp b.orthonormal) k j,he,Ne.symm he]
    simp_rw [H,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> simp
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have H (k : ℕ) : (⟪b k,z⟫_ℝ)^2 ≤ (⟪b k,y⟫_ℝ)^2/(L:ℝ)^2 := by
    rw [hz,hy]
    by_cases h : k < L
    · simp [h]
      positivity
    · rw [if_neg h]
      have h' : (L:ℝ) ≤ k := by exact_mod_cast (le_of_not_gt h)
      have hh := pow_le_pow_left₀ hL'.le h' 2
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ⟪b k,x⟫_ℝ)]
  have sum_sq (v : E) : HasSum (fun k : ℕ => ⟪b k,v⟫_ℝ^2) (‖v‖^2) := by
    have H := b.hasSum_inner_mul_inner v v
    simpa [sq,real_inner_comm] using H
  have Z := sum_sq z
  have Y := (sum_sq y).div_const ((L:ℝ)^2)
  have hsum : ‖z‖^2 ≤ ‖y‖^2/(L:ℝ)^2 := by
    rw [← Z.tsum_eq,← Y.tsum_eq]
    exact Summable.tsum_le_tsum H Z.summable Y.summable
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖y‖/(L:ℝ))).mp
  rw [div_pow]
  exact hsum
private theorem basis_one_nat (b : HilbertBasis (Fin 1 → ℕ) ℝ (Lp ℝ 2 (gaussian 1))) :
    ∃ B : HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussian 1)), ∀ k, B k = b (multiIndex k) := by
  let e : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := multiIndex
      invFun := fun κ => κ 0
      left_inv := fun _ => rfl
      right_inv := by
        intro κ
        funext j
        have h : j = 0 := Subsingleton.elim _ _
        exact congrArg κ h.symm }
  let F : ℕ → Lp ℝ 2 (gaussian 1) := b ∘ e
  have hF : Orthonormal ℝ F := b.orthonormal.comp e e.injective
  have hR : Set.range F = Set.range b := by
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨e k,rfl⟩
    · rintro ⟨κ,rfl⟩
      exact ⟨e.symm κ,by change b (e (e.symm κ)) = _; rw [e.apply_symm_apply]⟩
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range F)).topologicalClosure := by
    rw [hR,b.dense_span]
  refine ⟨HilbertBasis.mk hF hsp,?_⟩
  intro k
  rw [show (HilbertBasis.mk hF hsp) k = F k from congrFun (HilbertBasis.coe_mk hF hsp) k]
  rfl

private theorem lifted_combination (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussian 1)))
    (hb : ∀ k, (fun v => (b k) v) =ᵐ[gaussian 1] (fun v => h1D k (coord v)))
    (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable (fun x => f x^2))
    (c : ℕ → ℝ) (s : Finset ℕ) (g : ℝ → ℝ)
    (hg : g = fun x => f x - ∑ k ∈ s, c k*section5_hermite_wave k x)
    (hgm : Measurable g) (hgi : Integrable (fun x => g x^2)) :
    (lifted_memLp g hgm hgi).toLp (lifted g) =
      (lifted_memLp f hf hi).toLp (lifted f) - ∑ k ∈ s, c k • b k := by
  let F := (lifted_memLp f hf hi).toLp (lifted f)
  let G := (lifted_memLp g hgm hgi).toLp (lifted g)
  let Q := ∑ k ∈ s, c k • b k
  have HB : ∀ k, (fun v => (c k • b k : Lp ℝ 2 (gaussian 1)) v) =ᵐ[gaussian 1] (fun v => c k*h1D k (coord v)) := by
    intro k
    filter_upwards [Lp.coeFn_smul (c k) (b k), hb k] with v h₁ h₂
    change (c k • b k : Lp ℝ 2 (gaussian 1)) v = c k*h1D k (coord v)
    exact h₁.trans (by change c k*(b k) v = _; rw [h₂])
  have H := ae_all_iff.mpr HB
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (lifted_memLp f hf hi),MemLp.coeFn_toLp (lifted_memLp g hgm hgi),
    Lp.coeFn_sub F Q,Lp.coeFn_finsetSum s (fun k => c k • b k),H] with v hF hG hsub hsum hv
  change G v = (F-Q) v
  rw [hG,hsub]
  change lifted g v = F v-Q v
  rw [hF,hsum]
  simp only [Finset.sum_apply,hv]
  unfold lifted
  rw [hg]
  change (f (coord v) - ∑ k ∈ s, c k*section5_hermite_wave k (coord v)) / Real.sqrt (phi (coord v)) =
    f (coord v)/Real.sqrt (phi (coord v))-∑ k ∈ s, c k*h1D k (coord v)
  rw [sub_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold section5_hermite_wave
  field_simp [Real.sqrt_ne_zero'.mpr (phi_pos (coord v))]

theorem oscillator_continuous_spectral_tail (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (L : ℕ) (hL : 0 < L) :
    let a (j : ℕ) := ∫ x, section5_hermite_wave j x*f x
    let H (x : ℝ) := -deriv (deriv f) x+(x^2/4-1/2)*f x
    let g (x : ℝ) := f x-∑ j ∈ Finset.range L, a j*section5_hermite_wave j x
    Real.sqrt (∫ x, g x^2) ≤ Real.sqrt (∫ x, H x^2)/(L:ℝ) ∧
      ∑ j ∈ Finset.range L, (a j)^2 ≤ ∫ x, f x^2 := by
  intro a H g
  have f₂ : Integrable (fun x => f x^2) := (hf.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hfc.mul_left (f' := f))
  have hhf : ContDiff ℝ 1 (deriv f) := by
    have H' : ContDiff ℝ ((1:WithTop ℕ∞)+1) f := by norm_num <;> exact hf
    exact ContDiff.deriv' H'
  have Hc : Continuous H :=
    (hhf.continuous_deriv (by norm_num)).neg.add (((by fun_prop : Continuous (fun x : ℝ => x^2/4-1/2))).mul hf.continuous)
  have Hsupp : HasCompactSupport H := hfc.deriv.deriv.neg.add hfc.mul_left
  have H₂ : Integrable (fun x => H x^2) := (Hc.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using Hsupp.mul_left (f' := H))
  have hgm : Measurable g := by
    apply hf.continuous.measurable.sub
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (section5_hermite_wave_continuous k).measurable
  have hmLp (k : ℕ) : MemLp (section5_hermite_wave k) 2 := by
    apply (memLp_two_iff_integrable_sq (section5_hermite_wave_continuous k).aestronglyMeasurable).mpr
    simpa [pow_two] using (section5_hermite_wave_integrable_product k k)
  have Hf := (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr f₂
  have Hg : MemLp g 2 := by
    apply Hf.sub
    have E : (fun x => ∑ j ∈ Finset.range L, a j * section5_hermite_wave j x) =
        ∑ j ∈ Finset.range L, a j • section5_hermite_wave j := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [E]
    exact memLp_finsetSum' (Finset.range L) (fun k _ => (hmLp k).const_smul (a k))
  have g₂ := (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mp Hg
  obtain ⟨b,hb⟩ := oscillator_complete_weighted_basis
  obtain ⟨B,hB⟩ := basis_one_nat b
  let X := (lifted_memLp f hf.continuous.measurable f₂).toLp (lifted f)
  let Y := (lifted_memLp H Hc.measurable H₂).toLp (lifted H)
  let Z := (lifted_memLp g hgm g₂).toLp (lifted g)
  have hx (k : ℕ) : ⟪B k,X⟫_ℝ = a k := by rw [hB]; exact lifted_coeff b hb k f hf.continuous.measurable f₂
  have hy (k : ℕ) : ⟪B k,Y⟫_ℝ = (k:ℝ)*⟪B k,X⟫_ℝ := by
    rw [hx,hB,lifted_coeff b hb k H Hc.measurable H₂]
    exact oscillator_energy_coeff f hf hfc k
  have Hba (k : ℕ) :
      (fun v => (B k) v) =ᵐ[gaussian 1] (fun v => h1D k (coord v)) := by
    rw [hB]
    exact hb (multiIndex k)
  have hz : Z = X - ∑ k ∈ Finset.range L, a k • B k :=
    lifted_combination B Hba f hf.continuous.measurable f₂ a _ g rfl hgm g₂
  have T := oscillator_spectral_tail B X Y L hL hy
  simp_rw [hx] at T
  rw [← hz] at T
  have Hz : ‖Z‖ = Real.sqrt (∫ x, g x^2) := by
    rw [← lifted_norm_sq g hgm g₂,Real.sqrt_sq (norm_nonneg Z)]
  have Hy : ‖Y‖ = Real.sqrt (∫ x, H x^2) := by
    rw [← lifted_norm_sq H Hc.measurable H₂,Real.sqrt_sq (norm_nonneg Y)]
  rw [Hz,Hy] at T
  refine ⟨T,?_⟩
  have S := B.hasSum_inner_mul_inner X X
  have hh (j : ℕ) : ⟪X,B j⟫_ℝ = a j := (real_inner_comm X (B j)).symm.trans (hx j)
  have E : HasSum (fun k : ℕ => (a k)^2) (‖X‖^2) := by
    simpa only [hh,hx,real_inner_self_eq_norm_sq,pow_two] using S
  rw [← lifted_norm_sq f hf.continuous.measurable f₂,← E.tsum_eq]
  exact E.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership.Supplement
open MeasureTheory Aux_w_53_hermite
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def oscillator_sample (q : ℕ) (g : ℝ → ℝ) : EuclideanSpace ℂ (Qubits q) :=
  WithLp.toLp 2 fun z => ((Real.sqrt (gridSpacing (2^q))*g (scalarGrid z) : ℝ) : ℂ)

theorem oscillator_sample_upper (q : ℕ) (g df ddf : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt (fun y => (g y)^2) (df x) x)
    (hd : ∀ x, HasDerivAt df (ddf x) x)
    (hdd : Continuous ddf)
    (hi : Integrable (fun x => |ddf x|))
    (hfi : Integrable (fun x => (g x)^2)) :
    ‖oscillator_sample q g‖^2 ≤ (∫ x, (g x)^2) +
      (4*Real.pi/(2:ℝ)^q)*(∫ x, |ddf x|) := by
  let M : ℕ := 2^q
  let h : ℝ := gridSpacing M
  let a : ℝ := -(↑(2^(q-1) : ℕ):ℝ)*h-h/2
  let f (x : ℝ) := (g x)^2
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hx (z : Qubits q) :
      scalarGrid z = a+((bitsEquivFin q z : ℕ):ℝ)*h+h/2 := by
    rw [bitsEquivFin_apply]
    have hz : bitsToNat z = bitsValue z := rfl
    rw [hz]
    unfold scalarGrid a h gridSpacing M
    push_cast
    ring
  have hm (z : Qubits q) : ‖oscillator_sample q g z‖^2 = h*f (scalarGrid z) := by
    change ‖((Real.sqrt h*g (scalarGrid z) : ℝ) : ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hh]
  have hsum : ‖oscillator_sample q g‖^2 = h*(∑ j ∈ Finset.range M, f (a+(j:ℝ)*h+h/2)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hm,hx]
    change (∑ z : Qubits q, h*f (a+((bitsEquivFin q z : ℕ):ℝ)*h+h/2)) = _
    rw [Equiv.sum_comp (bitsEquivFin q) (fun j : Fin M => h*f (a+((j:ℕ):ℝ)*h+h/2))]
    rw [Finset.mul_sum]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => h*f (a+(j:ℝ)*h+h/2)) M
  have ha : a ≤ a+(M:ℝ)*h := le_add_of_nonneg_right (by positivity)
  have hwhole (g : ℝ → ℝ) (hg : Integrable g) (hn : ∀ x, 0 ≤ g x) :
      (∫ x in a..a+(M:ℝ)*h, g x) ≤ ∫ x, g x := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_le_integral hg (ae_of_all _ hn)
  have hff := hwhole f hfi (fun x => sq_nonneg _)
  have hsecond := hwhole (fun x => |ddf x|) hi (fun x => abs_nonneg _)
  have hm := midpoint_chain_second_derivative f df ddf hf hd hdd a h hh M
  have hc : ‖oscillator_sample q g‖^2 ≤ (∫ x, f x) + h^2*(∫ x, |ddf x|) := by
    rw [hsum]
    have hb := (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_left hsecond (sq_nonneg h)))
    linarith
  apply hc.trans_eq
  have hsq : h^2 = 4*Real.pi/(2:ℝ)^q := by
    unfold h gridSpacing M
    rw [Real.sq_sqrt (by positivity)]
    norm_cast
  rw [hsq]

private theorem prob_hermite_eq (k : ℕ) (x : ℝ) : hermiteFn k x = h1D k x := by
  simp [hermiteFn,h1D,Hpoly,Polynomial.aeval_def,Polynomial.eval_map,div_eq_mul_inv,mul_comm]

theorem oscillator_sample_wave (q k : ℕ) :
    oscillator_sample q (section5_hermite_wave k) = discreteHermiteKet q k := by
  let M : ℝ := (2:ℝ)^q
  have hm : 0 < M := by dsimp [M]; positivity
  ext i
  let x := scalarGrid i
  have hnorm : ((2/M)^(1/4:ℝ))^2 = Real.sqrt (2/M) := by
    rw [pow_two,← Real.rpow_add (by positivity : 0 < 2/M),Real.sqrt_eq_rpow]
    norm_num
  have hcoeff : Real.sqrt (2/M) = gridSpacing (2^q)*(Real.sqrt (2*Real.pi))⁻¹ := by
    unfold gridSpacing
    push_cast
    change Real.sqrt (2/M) = Real.sqrt (4*Real.pi/M)*(Real.sqrt (2*Real.pi))⁻¹
    rw [← div_eq_mul_inv,← Real.sqrt_div (by positivity : 0 ≤ 4*Real.pi/M)]
    congr 1
    field_simp
    ring
  have hexp : (Real.exp (-x^2/4))^2 = Real.exp (-(x^2/2)) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hng : 0 ≤ gridSpacing (2^q) := Real.sqrt_nonneg _
  have E : Real.sqrt (gridSpacing (2^q))*Real.sqrt (phi x) =
      (2/M)^(1/4:ℝ)*Real.exp (-x^2/4) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hng,Real.sq_sqrt (phi_pos x).le,hnorm,hexp,hcoeff,phi_def]
    ring
  change ((Real.sqrt (gridSpacing (2^q))*section5_hermite_wave k x : ℝ) : ℂ) =
    (((2/M)^(1/4:ℝ)*Real.exp (-x^2/4)*hermiteFn k x : ℝ) : ℂ)
  rw [prob_hermite_eq,section5_hermite_wave,← mul_assoc,E]

theorem oscillator_sample_residual (q L : ℕ) (g : ℝ → ℝ) (α : Fin L → ℝ) :
    oscillator_sample q (fun x => g x-∑ j : Fin L, α j*section5_hermite_wave j x) =
      oscillator_sample q g-∑ j : Fin L, (α j:ℂ) • discreteHermiteKet q j := by
  classical
  rw [show (∑ j : Fin L, (α j:ℂ) • discreteHermiteKet q j) =
      ∑ j : Fin L, (α j:ℂ) • oscillator_sample q (section5_hermite_wave j) by
    simp only [oscillator_sample_wave]]
  ext i
  let a := Real.sqrt (gridSpacing (2^q))
  let x := scalarGrid i
  change ((a*(g x-∑ j : Fin L, α j*section5_hermite_wave j x) : ℝ) : ℂ) =
    (oscillator_sample q g) i-((∑ j : Fin L, (α j:ℂ) • oscillator_sample q (section5_hermite_wave j)).ofLp i)
  push_cast
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · change (a:ℂ)*(g x:ℂ) = ((a*g x:ℝ):ℂ)
    push_cast
    rfl
  · simp only [WithLp.ofLp_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (a:ℂ)*((α j:ℂ)*(section5_hermite_wave j x:ℂ)) =
      (α j:ℂ)*((a*section5_hermite_wave j x:ℝ):ℂ)
    push_cast
    ring
open scoped ENNReal

private theorem l2_product (f g : ℝ → ℝ) (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, |f x*g x|) ≤ Real.sqrt (∫ x, (f x)^2)*Real.sqrt (∫ x, (g x)^2) := by
  have E := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have hn : (1/(2:ℝ)) = 1/2 := rfl
  simp only [Real.norm_eq_abs,abs_mul,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at *
  exact E

theorem oscillator_residual_sample (q : ℕ) (g g' g'' : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt g (g' x) x)
    (h₂ : ∀ x, HasDerivAt g' (g'' x) x)
    (hc : Continuous g'')
    (hg : MemLp g 2) (hg' : MemLp g' 2) (hg'' : MemLp g'' 2) :
    ‖oscillator_sample q g‖^2 ≤
      (∫ x, (g x)^2) + (16*Real.pi/(2:ℝ)^q) *
        (Real.sqrt (∫ x, (g x)^2)*Real.sqrt (∫ x, (g'' x)^2)) := by
  let d (x : ℝ) := 2*g x*g' x
  let e (x : ℝ) := 2*(g' x)^2+2*g x*g'' x
  have hd (x : ℝ) : HasDerivAt (fun y => (g y)^2) (d x) x := by
    have H := (h₁ x).mul (h₁ x)
    change HasDerivAt (fun y => g y * g y) (g' x * g x + g x * g' x) x at H
    simpa [pow_two,d,show g' x*g x+g x*g' x = 2*g x*g' x by ring] using H
  have he (x : ℝ) : HasDerivAt d (e x) x := by
    have H := (((h₁ x).const_mul 2).mul (h₂ x))
    have E : 2*g' x*g' x+2*g x*g'' x = e x := by unfold e; ring
    exact E ▸ H
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have ce : Continuous e := by unfold e; fun_prop
  have I : Integrable (fun x => (g x)^2) := (memLp_two_iff_integrable_sq hg.1).mp hg
  have I' : Integrable (fun x => (g' x)^2) := (memLp_two_iff_integrable_sq hg'.1).mp hg'
  have I₁ : Integrable (fun x => g x*g'' x) := hg.integrable_mul hg''
  have I₂ : Integrable (fun x => g x*g' x) := hg.integrable_mul hg'
  have Ie : Integrable (fun x => |e x|) := by
    simpa [e,Pi.add_apply,mul_assoc] using ((I'.const_mul 2).add (I₁.const_mul 2)).abs
  have Z : (∫ x, g x*g'' x) = -(∫ x, g' x*g' x) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => h₁ x) (fun x _ => h₂ x)
      I₁ (hg'.integrable_mul hg') I₂
  have Z' : (∫ x, (g' x)^2) = -(∫ x, g x*g'' x) := by
    simpa only [pow_two,neg_neg] using (congrArg Neg.neg Z).symm
  have hB : (∫ x, (g' x)^2) ≤ (∫ x, |g x*g'' x|) := by
    rw [Z',← integral_neg]
    apply integral_mono I₁.neg I₁.abs
    exact fun _ => neg_le_abs _
  have HE : (∫ x, |e x|) ≤ 4*(∫ x, |g x*g'' x|) := by
    have H : (∫ x, |e x|) ≤ ∫ x, 2*(g' x)^2+2*|g x*g'' x| := by
      apply integral_mono Ie ((I'.const_mul 2).add (I₁.abs.const_mul 2))
      intro x
      unfold e
      refine (abs_add_le ..).trans_eq ?_
      rw [abs_of_nonneg (by positivity),mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      rfl
    rw [integral_add (I'.const_mul 2) (I₁.abs.const_mul 2),integral_const_mul,integral_const_mul] at H
    linarith
  have HB := HE.trans (mul_le_mul_of_nonneg_left (l2_product g g'' hg hg'') (by norm_num))
  refine (oscillator_sample_upper q g d e hd he ce Ie I).trans ?_
  have HH := mul_le_mul_of_nonneg_left HB (show 0 ≤ 4*Real.pi/(2:ℝ)^q by positivity)
  apply add_le_add_right
  exact HH.trans_eq (by ring)

open MeasureTheory QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private noncomputable def lower (j : ℕ) : ℝ := Real.sqrt j / 2
private noncomputable def upper (j : ℕ) : ℝ := -(Real.sqrt ((j : ℝ)+1) / 2)
private noncomputable def w := section5_hermite_wave

private theorem w_sq_integrable (j : ℕ) : Integrable (fun x => (w j x)^2) := by
  simpa only [w,pow_two] using section5_hermite_wave_integrable_product j j

private theorem w_sq_integral (j : ℕ) : (∫ x, (w j x)^2) = 1 := by
  simpa [w,pow_two] using
    (section5_wave_sum_product_integral (ι := Unit) (κ := Unit)
      (fun _ => 1) (fun _ => 1) (fun _ => j) (fun _ => j))

private theorem w_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (w j) (lower j*w (j-1) x + upper j*w (j+1) x) x := by
  have h := qht_wave_hasDerivAt j x
  have he : lower j*w (j-1) x + upper j*w (j+1) x =
      (Real.sqrt (j:ℝ)*w (j-1) x - Real.sqrt ((j:ℝ)+1)*w (j+1) x)/2 := by
    unfold lower upper
    ring
  rw [he]
  exact h

private theorem weight_sq_bound (j k : ℕ) (h : j ≤ k+1) :
    (lower j)^2 ≤ (k:ℝ)+2 ∧ (upper j)^2 ≤ (k:ℝ)+2 := by
  have h' : (j:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast h
  have hl := Real.sq_sqrt (show 0 ≤ (j:ℝ) by positivity)
  have hu := Real.sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity)
  unfold lower upper
  constructor <;> nlinarith


private noncomputable def waveD (k : ℕ) (x : ℝ) :=
  lower k*w (k-1) x + upper k*w (k+1) x

private noncomputable def waveDD (k : ℕ) (x : ℝ) :=
  lower k*waveD (k-1) x + upper k*waveD (k+1) x

private theorem waveD_spec (k : ℕ) (x : ℝ) :
    HasDerivAt (w k) (waveD k x) x := w_deriv k x

private theorem waveDD_spec (k : ℕ) (x : ℝ) :
    HasDerivAt (waveD k) (waveDD k x) x :=
  ((waveD_spec (k-1) x).const_mul (lower k)).add ((waveD_spec (k+1) x).const_mul (upper k))

private theorem waveDD_cont (k : ℕ) : Continuous (waveDD k) := by
  have H (j : ℕ) : Continuous (w j) := section5_hermite_wave_continuous j
  unfold waveDD waveD
  fun_prop

private theorem waveDD_square (k : ℕ) : Integrable (fun x => (waveDD k x)^2) ∧
    (∫ x, (waveDD k x)^2) ≤ 16*((k:ℝ)+2)^2 := by
  let j := k-1
  let l := k+1
  let K := (k:ℝ)+2
  obtain ⟨hlk,huk⟩ := weight_sq_bound k k (by omega)
  obtain ⟨hlj,huj⟩ := weight_sq_bound j k (by dsimp [j]; omega)
  obtain ⟨hll,hul⟩ := weight_sq_bound l k (le_refl _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let a := lower k*lower j
  let b := lower k*upper j
  let c := upper k*lower l
  let d := upper k*upper l
  have hcoef (u v : ℝ) (hu : u^2 ≤ K) (hv : v^2 ≤ K) : (u*v)^2 ≤ K^2 := by
    rw [mul_pow]
    simpa only [pow_two] using (mul_le_mul hu hv (sq_nonneg v) hK)
  have Hₐ : a^2 ≤ K^2 := hcoef _ _ hlk hlj
  have Hᵦ : b^2 ≤ K^2 := hcoef _ _ hlk huj
  have Hc : c^2 ≤ K^2 := hcoef _ _ huk hll
  have Hd : d^2 ≤ K^2 := hcoef _ _ huk hul
  let B (x : ℝ) := 4*K^2*((w (j-1) x)^2+(w (j+1) x)^2+(w (l-1) x)^2+(w (l+1) x)^2)
  have HB (x : ℝ) : (waveDD k x)^2 ≤ B x := by
    let u := w (j-1) x
    let v := w (j+1) x
    let s := w (l-1) x
    let t := w (l+1) x
    have H : waveDD k x = a*u+b*v+c*s+d*t := by unfold waveDD waveD a b c d u v s t j l; ring
    rw [H]
    change (a*u+b*v+c*s+d*t)^2 ≤ 4*K^2*(u^2+v^2+s^2+t^2)
    have h₁ := mul_le_mul_of_nonneg_right Hₐ (sq_nonneg u)
    have h₂ := mul_le_mul_of_nonneg_right Hᵦ (sq_nonneg v)
    have h₃ := mul_le_mul_of_nonneg_right Hc (sq_nonneg s)
    have h₄ := mul_le_mul_of_nonneg_right Hd (sq_nonneg t)
    nlinarith [sq_nonneg (a*u-b*v),sq_nonneg (c*s-d*t),sq_nonneg (a*u+b*v-(c*s+d*t))]
  have hB : Integrable B :=
    ((((w_sq_integrable (j-1)).add (w_sq_integrable (j+1))).add (w_sq_integrable (l-1))).add
      (w_sq_integrable (l+1))).const_mul _
  have hi : Integrable (fun x => (waveDD k x)^2) :=
    hB.mono' ((waveDD_cont k).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (waveDD k x))] using HB x)
  refine ⟨hi,(integral_mono hi hB HB).trans_eq ?_⟩
  have hp (i : ℕ) : Integrable (fun x => (w i x)^2) := w_sq_integrable i
  have hp' (i j : ℕ) : Integrable (fun x => (w i x)^2+(w j x)^2) := (hp i).add (hp j)
  have A (i j k l : ℕ) :
      (∫ x : ℝ, w i x^2+w j x^2+w k x^2+w l x^2) = 1+1+1+1 := by
    have HI : Integrable (fun x : ℝ => w i x^2+w j x^2+w k x^2) := (hp' i j).add (hp k)
    rw [integral_add HI (hp l),integral_add (hp' i j) (hp k), integral_add (hp i) (hp j)]
    simp only [w_sq_integral]
  have E : (∫ x, B x) = 4*K^2*(1+1+1+1) := by
    unfold B
    rw [integral_const_mul,A]
  rw [E]
  unfold K
  ring

private theorem finite_derivative_upper (L : ℕ) (a : Fin L → ℝ) :
    let d (x : ℝ) := ∑ j : Fin L, a j*waveDD j x
    Integrable (fun x => (d x)^2) ∧
      (∫ x, (d x)^2) ≤ (∑ j : Fin L, (a j)^2)*((L:ℝ)*(16*((L:ℝ)+1)^2)) := by
  classical
  intro d
  let B (x : ℝ) := (∑ j : Fin L, (a j)^2)*(∑ j : Fin L, (waveDD j x)^2)
  have HB (x : ℝ) : (d x)^2 ≤ B x := by
    apply Finset.sum_mul_sq_le_sq_mul_sq
  have hB : Integrable B := by
    exact (integrable_finsetSum (Finset.univ : Finset (Fin L))
      (f := fun j x => (waveDD j x)^2) (fun j _ => (waveDD_square j).1)).const_mul _
  have cd : Continuous d := by
    unfold d
    exact continuous_finset_sum _ fun j _ => (waveDD_cont j).const_mul (a j)
  have hd : Integrable (fun x => (d x)^2) :=
    hB.mono' (cd.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (d x))] using HB x)
  refine ⟨hd,(integral_mono hd hB HB).trans ?_⟩
  unfold B
  rw [integral_const_mul,integral_finsetSum (Finset.univ : Finset (Fin L)) (f := fun j x => (waveDD j x)^2) (fun j _ => (waveDD_square j).1)]
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _ : Fin L, (16*((L:ℝ)+1)^2) := by
      apply Finset.sum_le_sum
      intro j _
      refine (waveDD_square j).2.trans ?_
      have hj : (j.val:ℝ)+2 ≤ (L:ℝ)+1 := by exact_mod_cast (show j.val+2 ≤ L+1 by omega)
      gcongr
    _ = _ := by simp [nsmul_eq_mul]
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem oscillator_filter_grid (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ G : ℝ, 1 ≤ G ∧
      ∀ D q : ℕ, 2 ≤ D →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
        G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        let L := ⌈K*(D:ℝ)/δ⌉₊
        D ≤ L ∧ L ≤ 2^q ∧ (L:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) ∧
        (L:ℝ)/(2:ℝ)^q ≤ ε*δ^2 ∧ ((L:ℝ)^2)/(2:ℝ)^q ≤ ε*δ := by
  let G := max 1 (max ((K+1)^(9/4:ℝ)) ((K+1)^2/ε))
  refine ⟨G,le_max_left _ _,?_⟩
  intro D q hD δ hδ hδ₁ hgrid L
  let d := (D:ℝ)
  let u := 1/δ
  let M := (2:ℝ)^q
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ D by omega)
  have hu : 1 ≤ u := (le_div_iff₀ hδ).mpr (by linarith)
  have huP : 0 < u := zero_lt_one.trans_le hu
  have hdP : 0 < d := zero_lt_one.trans_le hd
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; exact one_le_pow₀ (by norm_num)
  have hG₁ : (K+1)^(9/4:ℝ) ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hG₃ : (K+1)^2/ε ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  have hG₂ : (K+1)/ε ≤ G := by
    refine (div_le_div_of_nonneg_right ?_ hε.le).trans hG₃
    nlinarith
  have hkP : 0 ≤ K := zero_le_one.trans hK
  have hL : (L:ℝ) ≤ (K+1)*d*u := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ K*d/δ by positivity)
    change (L:ℝ) < K*d/δ+1 at H
    have H' : 1 ≤ d*u := one_le_mul_of_one_le_of_one_le hd hu
    unfold u at *
    calc
      _ ≤ K*d/δ+1 := H.le
      _ ≤ K*d/δ+d*(1/δ) := by linarith
      _ = _ := by ring
  have hlower : D ≤ L := by
    have H := Nat.le_ceil (K*d/δ)
    have H' : d ≤ K*d/δ := by
      change d ≤ K*d/δ
      rw [div_eq_mul_inv]
      have h := mul_le_mul hK hu (by norm_num : (0:ℝ) ≤ 1) hkP
      calc
        d = d*(1*1) := by ring
        _ ≤ d*(K*(1/δ)) := mul_le_mul_of_nonneg_left h hdP.le
        _ = _ := by ring
    have hh := H'.trans H
    change (D:ℝ) ≤ (L:ℝ) at hh
    exact_mod_cast hh
  have hPow (z : ℝ) (hz : 1 ≤ z) {a b : ℝ} (h : a ≤ b) : z^a ≤ z^b :=
    Real.rpow_le_rpow_of_exponent_le hz h
  have hTwo : ((L:ℝ)^(9/4:ℝ)) ≤ M := calc
    _ ≤ ((K+1)*d*u)^(9/4:ℝ) := Real.rpow_le_rpow (by positivity) hL (by norm_num)
    _ = (K+1)^(9/4:ℝ)*d^(9/4:ℝ)*u^(9/4:ℝ) := by
      rw [Real.mul_rpow (by positivity) huP.le,Real.mul_rpow (by positivity) hdP.le]
    _ ≤ G*d^(9/4:ℝ)*u^(13/4:ℝ) := by
      have HU := hPow u hu (show (9/4:ℝ) ≤ 13/4 by norm_num)
      gcongr
    _ ≤ M := hgrid
  have hLM : (L:ℝ) ≤ M^(4/9:ℝ) := by
    have H := Real.rpow_le_rpow (by positivity) hTwo (show (0:ℝ) ≤ 4/9 by norm_num)
    rw [← Real.rpow_mul (by positivity : 0 ≤ (L:ℝ)),show (9/4:ℝ)*(4/9)=1 by norm_num,Real.rpow_one] at H
    exact H
  have hLM' : (L:ℝ) ≤ M :=
    hLM.trans ((hPow M hM₁ (show (4/9:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  change (L:ℝ) ≤ (2:ℝ)^q at hLM'
  refine ⟨hlower,by exact_mod_cast hLM',hLM,?_ ,?_⟩
  · have hu₃ : u^3 ≤ u^(13/4:ℝ) := by
      rw [← Real.rpow_natCast]
      exact hPow u hu (by norm_num)
    have hd₁ : d ≤ d^(9/4:ℝ) := (Real.rpow_one d).symm.trans_le (hPow d hd (by norm_num))
    have Hb : (K+1)/ε*d*u^3 ≤ M := calc
      _ ≤ G*d^(9/4:ℝ)*u^(13/4:ℝ) := by gcongr
      _ ≤ _ := hgrid
    apply (div_le_iff₀ hM).mpr
    apply hL.trans
    have H := mul_le_mul_of_nonneg_left Hb (show 0 ≤ ε*δ^2 by positivity)
    have he : ε*δ^2*((K+1)/ε*d*u^3) = (K+1)*d*u := by
      dsimp [u]
      field_simp [hδ.ne',hε.ne']
    rw [he] at H
    exact H
  · have hu₃ : u^3 ≤ u^(13/4:ℝ) := by
      rw [← Real.rpow_natCast]
      exact hPow u hu (by norm_num)
    have hd₂ : d^2 ≤ d^(9/4:ℝ) := by
      rw [← Real.rpow_natCast]
      exact hPow d hd (by norm_num)
    have HH : (K+1)^2/ε*d^2*u^3 ≤ M := calc
      _ ≤ G*d^(9/4:ℝ)*u^(13/4:ℝ) := by gcongr
      _ ≤ _ := hgrid
    apply (div_le_iff₀ hM).mpr
    have H := mul_le_mul_of_nonneg_left HH (show 0 ≤ ε*δ by positivity)
    have he : ε*δ*((K+1)^2/ε*d^2*u^3) = ((K+1)*d*u)^2 := by
      dsimp [u]
      field_simp [hδ.ne',hε.ne'] <;> ring
    rw [he] at H
    exact (pow_le_pow_left₀ (by positivity) hL 2).trans H
theorem oscillator_sampled_band {R H S η : ℝ} (hR : 0 < R) (hH : 0 < H) (hS : 0 < S)
    (hη : 0 < η) :
    ∃ G : ℝ, 0 < G ∧
      ∀ D q : ℕ, 2 ≤ D →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
        G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ L : ℕ, D ≤ L ∧ L ≤ 2^q ∧ (L:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) ∧
          ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
            (∫ x, (f x)^2) ≤ R^2 →
            Real.sqrt (∫ x, (-deriv (deriv f) x+(x^2/4-1/2)*f x)^2) ≤ H*(D:ℝ) →
            Real.sqrt (∫ x, (deriv (deriv f) x)^2) ≤ S*(D:ℝ) →
            let c (j : Fin L) := ∫ x, section5_hermite_wave j x*f x
            (∑ j : Fin L, (c j)^2) ≤ R^2 ∧
              ‖oscillator_sample q f - ∑ j : Fin L, (c j:ℂ) • discreteHermiteKet q j‖ ≤ η*δ := by
  let K := max 1 (2*H/η)
  let A := S+8*R
  let B := 2*A
  let ε := η/(32*Real.pi*B)
  have hK : 1 ≤ K := le_max_left _ _
  have hB : 0 < B := by dsimp [B,A]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨G,hG,hGrid⟩ := oscillator_filter_grid K ε hK hε
  refine ⟨G,zero_lt_one.trans_le hG,?_⟩
  intro D q hD δ hδ hδ' hgrid
  let L := ⌈K*(D:ℝ)/δ⌉₊
  obtain ⟨hDL,hLM,hband,_,hbudget⟩ := hGrid D q hD δ hδ hδ' hgrid
  have hL : 0 < L := by omega
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  refine ⟨L,hDL,hLM,hband,?_⟩
  intro f hf hfc hfNorm hfEnergy hfSecond c
  let g (x : ℝ) := f x-∑ j : Fin L, c j*w j x
  let g₁ (x : ℝ) := deriv f x-∑ j : Fin L, c j*waveD j x
  let g₂ (x : ℝ) := deriv (deriv f) x-∑ j : Fin L, c j*waveDD j x
  obtain ⟨htail,hcoef⟩ := oscillator_continuous_spectral_tail f hf hfc L hL
  have he (x : ℝ) : ∑ j : Fin L, c j*w j x =
      ∑ j ∈ Finset.range L, (∫ y, section5_hermite_wave j y*f y)*w j x := by
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (∫ y, section5_hermite_wave j y*f y)*w j x) L
  have hcoef' : (∑ j : Fin L, (c j)^2) ≤ R^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (∫ x, section5_hermite_wave j x*f x)^2) L]
    exact hcoef.trans hfNorm
  have hhf : ContDiff ℝ 1 (deriv f) := by
    have H' : ContDiff ℝ ((1:WithTop ℕ∞)+1) f := by norm_num <;> exact hf
    exact ContDiff.deriv' H'
  have hg (x : ℝ) : HasDerivAt g (g₁ x) x := by
    have H := (hf.differentiable (by norm_num) x).hasDerivAt
    have U := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin L))) (A := fun j y => c j*w j y)
      (fun j _ => (waveD_spec j x).const_mul (c j))
    exact H.sub U
  have hg₁ (x : ℝ) : HasDerivAt g₁ (g₂ x) x := by
    have H := (hhf.differentiable (by norm_num) x).hasDerivAt
    have U := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin L))) (A := fun j y => c j*waveD j y)
      (fun j _ => (waveDD_spec j x).const_mul (c j))
    exact H.sub U
  have fm (j : ℕ) : MemLp (w j) 2 := (memLp_two_iff_integrable_sq
    (section5_hermite_wave_continuous j).aestronglyMeasurable).mpr (w_sq_integrable j)
  have fd (j : ℕ) : MemLp (waveD j) 2 := by
    exact ((fm (j-1)).const_smul (lower j)).add ((fm (j+1)).const_smul (upper j))
  have fd₂ (j : ℕ) : MemLp (waveDD j) 2 :=
    (memLp_two_iff_integrable_sq (waveDD_cont j).aestronglyMeasurable).mpr (waveDD_square j).1
  have hcf₀ := hf.continuous
  have hcf₁ := hf.continuous_deriv (by norm_num)
  have hcf₂ := hhf.continuous_deriv (by norm_num)
  have compactLp (v : ℝ → ℝ) (hv : Continuous v) (hc : HasCompactSupport v) : MemLp v 2 := by
    apply (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
    exact (hv.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using (hc.mul_left (f' := v)))
  have diffLp (v : ℝ → ℝ) (V : Fin L → ℝ → ℝ) (hv : MemLp v 2)
      (hV : ∀ j, MemLp (V j) 2) : MemLp (fun x => v x-∑ j : Fin L, c j*V j x) 2 := by
    have E : (fun x => v x-∑ j : Fin L, c j*V j x) = v-∑ j : Fin L, c j • V j := by
      funext x
      simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [E]
    exact hv.sub (memLp_finsetSum' _ fun j _ => (hV j).const_smul (c j))
  have gm : MemLp g 2 := diffLp f _ (compactLp _ hcf₀ hfc) (fun j => fm j)
  have gm₁ : MemLp g₁ 2 := diffLp (deriv f) _ (compactLp _ hcf₁ hfc.deriv) (fun j => fd j)
  have gm₂ : MemLp g₂ 2 := diffLp (deriv (deriv f)) _ (compactLp _ hcf₂ hfc.deriv.deriv) (fun j => fd₂ j)
  have cg₂ : Continuous g₂ := hcf₂.sub
    (continuous_finsetSum _ fun j _ => (waveDD_cont j).const_mul (c j))
  have hgN : Real.sqrt (∫ x, (g x)^2) ≤ η*δ/2 := by
    have T : Real.sqrt (∫ x, (g x)^2) ≤
        Real.sqrt (∫ x, (-deriv (deriv f) x+(x^2/4-1/2)*f x)^2)/(L:ℝ) := by
      dsimp [g]
      simp_rw [he]
      exact htail
    refine T.trans ((div_le_div_of_nonneg_right hfEnergy hL'.le).trans ?_)
    apply (div_le_iff₀ hL').mpr
    have H₀ := (Nat.le_ceil (K*(D:ℝ)/δ))
    change K*(D:ℝ)/δ ≤ (L:ℝ) at H₀
    have H₁ := (div_le_iff₀ hδ).mp H₀
    have H₂ := (div_le_iff₀ hη).mp (show 2*H/η ≤ K from le_max_right _ _)
    have H₃ := mul_le_mul_of_nonneg_left H₁ hη.le
    have H₄ := mul_le_mul_of_nonneg_right H₂ (show 0 ≤ (D:ℝ) by positivity)
    nlinarith
  have hg₂N : Real.sqrt (∫ x, (g₂ x)^2) ≤ B*(L:ℝ)^2 := by
    let a (x : ℝ) := deriv (deriv f) x
    let d (x : ℝ) := ∑ j : Fin L, c j*waveDD j x
    obtain ⟨id,hd⟩ := finite_derivative_upper L c
    have ia : Integrable (fun x => (a x)^2) :=
      (memLp_two_iff_integrable_sq hcf₂.aestronglyMeasurable).mp (compactLp _ hcf₂ hfc.deriv.deriv)
    have ig : Integrable (fun x => (g₂ x)^2) := (memLp_two_iff_integrable_sq gm₂.1).mp gm₂
    have H : (∫ x, (g₂ x)^2) ≤ 2*((∫ x, (a x)^2)+(∫ x, (d x)^2)) := by
      rw [← integral_add ia id,← integral_const_mul]
      apply integral_mono ig ((ia.add id).const_mul 2)
      intro x
      change (a x-d x)^2 ≤ 2*((a x)^2+(d x)^2)
      nlinarith [sq_nonneg (a x+d x)]
    have hda : (∫ x, (a x)^2) ≤ (S*(D:ℝ))^2 := by
      have ha : 0 ≤ ∫ x, (a x)^2 := integral_nonneg (fun x => sq_nonneg (a x))
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfSecond 2
      rw [Real.sq_sqrt ha] at hh
      exact hh
    have hD' : (D:ℝ) ≤ (L:ℝ) := by exact_mod_cast hDL
    have hLa : (S*(D:ℝ))^2 ≤ (S*(L:ℝ)^2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hS.le
      exact hD'.trans (by nlinarith)
    have hdb : (∫ x, (d x)^2) ≤ (8*R*(L:ℝ)^2)^2 := by
      refine hd.trans ?_
      calc
        _ ≤ R^2*((L:ℝ)*(16*((L:ℝ)+1)^2)) := by gcongr
        _ ≤ R^2*((L:ℝ)^2*(16*(2*(L:ℝ))^2)) := by
          have HH : (L:ℝ) ≤ (L:ℝ)^2 := by nlinarith
          have Hd : (L:ℝ)+1 ≤ 2*(L:ℝ) := by linarith
          gcongr
        _ = _ := by ring
    have HG : (∫ x, (g₂ x)^2) ≤ (B*(L:ℝ)^2)^2 := by
      refine H.trans ?_
      have HA := (hda.trans hLa)
      dsimp [B,A]
      nlinarith [sq_nonneg (S*(L:ℝ)^2-8*R*(L:ℝ)^2)]
    exact (Real.sqrt_le_sqrt HG).trans_eq (Real.sqrt_sq (by positivity))
  have hsample := oscillator_residual_sample q g g₁ g₂ hg hg₁ cg₂ gm gm₁ gm₂
  have hgI : (∫ x, (g x)^2) ≤ (η*δ/2)^2 := by
    have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgN 2
    rwa [Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (g x)))] at H
  have hX : (16*Real.pi/(2:ℝ)^q) *
      (Real.sqrt (∫ x, (g x)^2)*Real.sqrt (∫ x, (g₂ x)^2)) ≤ (η*δ)^2/4 := by
    calc
      _ ≤ (16*Real.pi/(2:ℝ)^q)*((η*δ/2)*(B*(L:ℝ)^2)) := by gcongr
      _ = (16*Real.pi*(η*δ/2)*B)*((L:ℝ)^2/(2:ℝ)^q) := by ring
      _ ≤ (16*Real.pi*(η*δ/2)*B)*(ε*δ) := by gcongr
      _ = _ := by dsimp [ε]; field_simp [Real.pi_ne_zero,hB.ne'] <;> ring
  have hfin : ‖oscillator_sample q g‖ ≤ η*δ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith [sq_nonneg (η*δ)]
  refine ⟨hcoef',?_⟩
  rw [← oscillator_sample_residual]
  exact hfin

open QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives

set_option maxHeartbeats 1500000 in
theorem solution :
    ∃ G C b R : ℝ, 0 < G ∧ 0 < C ∧ 0 < b ∧ b < 1 ∧ 0 < R ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (L a : ℕ) (A : Circuit gates12 (q+(q+a))), ∃ hDL : D ≤ L,
          L ≤ 2^q ∧ (L:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) ∧
          qhtPreservesTag A ∧ ((A.size+2*q+a+1 : ℕ):ℝ) ≤ C*Real.log ((2:ℝ)^q)^3 ∧
          ∀ k : Fin D, ∃ (c : EuclideanSpace ℂ (Fin L)) (α : ℝ),
            ‖qhtGoodSamples A k‖ ≤ 1 ∧ ‖c‖ ≤ R ∧
            2*b ≤ α ∧ c (Fin.castLE hDL k) = (α:ℂ) ∧
            ‖qhtGoodSamples A k-∑ j : Fin L, c j • discreteHermiteKet q j‖ ≤ b*δ/128 := by
  obtain ⟨G₁,C,b,R,H,S,hG₁,hC,hb,hb₁,hR,hH,hS,hG⟩ := qht_clean_continuous_proposal
  have hη : (0:ℝ) < b/256 := by positivity
  obtain ⟨G₂,hG₂,hBand⟩ := oscillator_sampled_band hR hH hS hη
  let G := max G₁ G₂
  refine ⟨G,C,b,R,hG₁.trans_le (le_max_left _ _),hC,hb,hb₁,hR,?_⟩
  intro D q hD hDq δ hδ hδ₁ hlog hgrid
  have Hg (g : ℝ) (hg : g ≤ G) :
      g*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity)) (by positivity)).trans hgrid
  obtain ⟨a,A,hA,hAs,hPrep⟩ := hG D q hD hDq δ hδ hδ₁ hlog (Hg G₁ (le_max_left _ _))
  obtain ⟨L,hDL,hL,hLM,hfilt⟩ := hBand D q hD δ hδ hδ₁ (Hg G₂ (le_max_right _ _))
  refine ⟨L,a,A,hDL,hL,hLM,hA,hAs,?_⟩
  intro k
  obtain ⟨f,hf,hfc,hn,hE,hD₂,hov,hAn,hAclose⟩ := hPrep k
  obtain ⟨hc,he⟩ := hfilt f hf hfc hn hE hD₂
  let c : EuclideanSpace ℂ (Fin L) :=
    WithLp.toLp 2 fun j => ((∫ x, section5_hermite_wave j x*f x : ℝ):ℂ)
  have hc' : ‖c‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ j : Fin L, ‖((∫ x, section5_hermite_wave j x*f x : ℝ):ℂ)‖^2) ≤ _
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hc
  refine ⟨c,∫ x, section5_hermite_wave k x*f x,hAn,hc',hov,rfl,?_⟩
  let p := ∑ j : Fin L, c j • discreteHermiteKet q j
  change ‖qhtGoodSamples A k-p‖ ≤ b*δ/128
  change ‖oscillator_sample q f-p‖ ≤ (b/256)*δ at he
  change ‖qhtGoodSamples A k-oscillator_sample q f‖ ≤ b*δ/256 at hAclose
  have hb' : ‖qhtGoodSamples A k-p‖ ≤ ‖qhtGoodSamples A k-oscillator_sample q f‖ +
      ‖oscillator_sample q f-p‖ := by
    simpa only [dist_eq_norm] using dist_triangle (qhtGoodSamples A k) (oscillator_sample q f) p
  linarith
