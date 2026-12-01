-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.eq_3_8_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:29:22.589993+00:00
-- url     : https://prove2.me/submissions/a6410b43-6fd8-4053-aa8a-52b43b34f8f2

import Mathlib
import Definitions.hex_bc.hex_73.Def_GPhNGIDiffusion_OccupationCLT_Jacobian

open MeasureTheory Filter Topology
open scoped NNReal
open Matrix

namespace GPhNGIDiffusion.OccupationCLT.JJe

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Integral Grönwall. -/
lemma gronwall_int {u α : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Continuous u)
    (hα : MonotoneOn α (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → u t ≤ α t + L * ∫ s in (0:ℝ)..t, u s)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ α T * Real.exp (L * T) := by
  set f : ℝ → ℝ := fun t => α T + L * ∫ s in (0:ℝ)..t, u s with hf
  have hderiv : ∀ t, HasDerivAt f (L * u t) t := by
    intro t
    have := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact (this.const_mul L).const_add _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => L * u t)
    (δ := α T) (K := L) (ε := 0) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hderiv x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (by
      intro x hx
      have h1 := h x hx.1
      have h2 : α x ≤ α T := hα hx.1 hT hx.2.le
      simp only [hf, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (show u x ≤ α T + L * ∫ s in (0:ℝ)..x, u s by linarith) hL])
    T ⟨hT, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at key
  have := h T hT
  simp only [hf] at key
  linarith

/-- The derivative of the mollifier `ρ_ε`. -/
noncomputable def rhoD (ε y : ℝ) : ℝ :=
  if y < -ε then 0
  else if ε < y then 1
  else -(y ^ 3) / (4 * ε ^ 3) + 3 * y / (4 * ε) + 1 / 2

/-- The middle polynomial piece of `ρ_ε`. -/
noncomputable def rhoP (ε y : ℝ) : ℝ := 3 * ε / 16 - y ^ 4 / (16 * ε ^ 3) + 3 * y ^ 2 / (8 * ε) + y / 2

noncomputable def rhoPD (ε y : ℝ) : ℝ := -(y ^ 3) / (4 * ε ^ 3) + 3 * y / (4 * ε) + 1 / 2

lemma hasDerivAt_rhoP (ε y : ℝ) : HasDerivAt (rhoP ε) (rhoPD ε y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 4 / (16 * ε ^ 3)) ((4 * y ^ 3) / (16 * ε ^ 3)) y := by
    have := (hasDerivAt_pow 4 y).div_const (16 * ε ^ 3)
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => 3 * y ^ 2 / (8 * ε)) (3 * (2 * y) / (8 * ε)) y := by
    have := ((hasDerivAt_pow 2 y).const_mul 3).div_const (8 * ε)
    simpa using this
  have h3 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  have := (((hasDerivAt_const y (3 * ε / 16)).sub h1).add h2).add h3
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp only [rhoPD]
    by_cases hε : ε = 0
    · subst hε; simp
    · field_simp; ring
  · simp [rhoP]

lemma rho_eq_rhoP (ε y : ℝ) (h1 : -ε ≤ y) (h2 : y ≤ ε) : rho ε y = rhoP ε y := by
  unfold rho rhoP
  rw [if_neg (by linarith), if_neg (by linarith)]

lemma rhoP_neg (ε : ℝ) (hε : 0 < ε) : rhoP ε (-ε) = 0 := by
  unfold rhoP; field_simp; ring

lemma rhoP_pos (ε : ℝ) (hε : 0 < ε) : rhoP ε ε = ε := by
  unfold rhoP; field_simp; ring

lemma rhoPD_neg (ε : ℝ) (hε : 0 < ε) : rhoPD ε (-ε) = 0 := by
  unfold rhoPD; field_simp; ring

lemma rhoPD_pos (ε : ℝ) (hε : 0 < ε) : rhoPD ε ε = 1 := by
  unfold rhoPD; field_simp; ring

/-- `ρ_ε` is differentiable with derivative `rhoD ε`. -/
lemma hasDerivAt_rho (ε : ℝ) (hε : 0 < ε) (y : ℝ) : HasDerivAt (rho ε) (rhoD ε y) y := by
  rcases lt_trichotomy y (-ε) with hy | hy | hy
  · -- left region
    have hev : rho ε =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [rho, show z < -ε from hz]
    rw [show rhoD ε y = 0 by simp [rhoD, hy]]
    exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
  · -- junction at -ε
    subst hy
    have hD : rhoD ε (-ε) = 0 := by
      simp only [rhoD, lt_irrefl, if_false]
      rw [if_neg (by linarith)]
      have := rhoPD_neg ε hε; simpa [rhoPD] using this
    rw [hD]
    have hleft : HasDerivWithinAt (rho ε) 0 (Set.Iic (-ε)) (-ε) := by
      have : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 (Set.Iic (-ε)) (-ε) :=
        (hasDerivAt_const _ _).hasDerivWithinAt
      refine this.congr (fun z hz => ?_) ?_
      · rcases lt_or_eq_of_le (Set.mem_Iic.1 hz) with h | h
        · simp [rho, h]
        · subst h; rw [rho_eq_rhoP ε (-ε) le_rfl (by linarith), rhoP_neg ε hε]
      · rw [rho_eq_rhoP ε (-ε) le_rfl (by linarith), rhoP_neg ε hε]
    have hright : HasDerivWithinAt (rho ε) 0 (Set.Ici (-ε)) (-ε) := by
      have h0 := (hasDerivAt_rhoP ε (-ε)).hasDerivWithinAt (s := Set.Ici (-ε))
      rw [rhoPD_neg ε hε] at h0
      refine h0.congr_of_eventuallyEq ?_ (rho_eq_rhoP ε (-ε) le_rfl (by linarith))
      have : Set.Ico (-ε) ε ∈ 𝓝[Set.Ici (-ε)] (-ε) :=
        Ico_mem_nhdsGE (by linarith)
      filter_upwards [this] with z hz
      exact rho_eq_rhoP ε z hz.1 hz.2.le
    have := hleft.union hright
    rw [Set.Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy y ε with hy2 | hy2 | hy2
    · -- middle region
      have hev : rho ε =ᶠ[𝓝 y] rhoP ε := by
        filter_upwards [Ioo_mem_nhds hy hy2] with z hz
        exact rho_eq_rhoP ε z hz.1.le hz.2.le
      have hD : rhoD ε y = rhoPD ε y := by
        simp only [rhoD, rhoPD]; rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hD]
      exact (hasDerivAt_rhoP ε y).congr_of_eventuallyEq hev
    · -- junction at ε
      subst hy2
      have hD : rhoD y y = 1 := by
        simp only [rhoD, lt_irrefl, if_false]
        rw [if_neg (by linarith)]
        have := rhoPD_pos y hε; simpa [rhoPD] using this
      rw [hD]
      have hright : HasDerivWithinAt (rho y) 1 (Set.Ici y) y := by
        have : HasDerivWithinAt (fun z : ℝ => z) 1 (Set.Ici y) y :=
          (hasDerivAt_id y).hasDerivWithinAt
        have hyy : rho y y = y := by rw [rho_eq_rhoP y y (by linarith) le_rfl, rhoP_pos y hε]
        refine this.congr (fun z hz => ?_) hyy
        rcases lt_or_eq_of_le (Set.mem_Ici.1 hz) with h | h
        · simp only [rho]; rw [if_neg (by linarith), if_pos h]
        · rw [← h]; exact hyy
      have hleft : HasDerivWithinAt (rho y) 1 (Set.Iic y) y := by
        have h0 := (hasDerivAt_rhoP y y).hasDerivWithinAt (s := Set.Iic y)
        rw [rhoPD_pos y hε] at h0
        refine h0.congr_of_eventuallyEq ?_ (rho_eq_rhoP y y (by linarith) le_rfl)
        have : Set.Ioc (-y) y ∈ 𝓝[Set.Iic y] y :=
          Ioc_mem_nhdsLE (by linarith)
        filter_upwards [this] with z hz
        exact rho_eq_rhoP y z hz.1.le hz.2
      have := hleft.union hright
      rw [Set.Iic_union_Ici] at this
      exact this.hasDerivAt Filter.univ_mem
    · -- right region
      have hev : rho ε =ᶠ[𝓝 y] fun z => z := by
        filter_upwards [Ioi_mem_nhds hy2] with z hz
        have hz' : ε < z := hz
        simp only [rho]; rw [if_neg (by linarith), if_pos hz']
      rw [show rhoD ε y = 1 by simp only [rhoD]; rw [if_neg (by linarith), if_pos hy2]]
      exact (hasDerivAt_id y).congr_of_eventuallyEq hev

/-- `0 ≤ ρ̇_ε ≤ 1`. -/
lemma rhoD_mem (ε : ℝ) (hε : 0 < ε) (y : ℝ) : 0 ≤ rhoD ε y ∧ rhoD ε y ≤ 1 := by
  unfold rhoD
  split_ifs with h1 h2
  · simp
  · simp
  · push Not at h1 h2
    set z := y / ε with hz
    have hy : y = z * ε := by rw [hz]; field_simp
    have hz1 : -1 ≤ z := by rw [hz, le_div_iff₀ hε]; linarith
    have hz2 : z ≤ 1 := by rw [hz, div_le_iff₀ hε]; linarith
    have heq : -(y ^ 3) / (4 * ε ^ 3) + 3 * y / (4 * ε) + 1 / 2 = (2 - z) * (z + 1) ^ 2 / 4 := by
      rw [hy]; field_simp; ring
    rw [heq]
    constructor
    · have : 0 ≤ 2 - z := by linarith
      positivity
    · rw [div_le_iff₀ (by norm_num)]
      nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1)]

/-- `e′x` as a continuous linear functional. -/
noncomputable def eDotCLM (d : ℕ) : E d →L[ℝ] ℝ := ∑ i : Fin d, EuclideanSpace.proj i

lemma eDotCLM_apply (x : E d) : eDotCLM d x = eDot x := by
  simp [eDotCLM, eDot]

/-- `(R − αI)pe′ x = (e′x)(R − αI)p`. -/
lemma mat_Q_apply (M : Model d) (y : E d) :
    mat M.Q y = eDot y • mat (M.R - M.α • 1) M.pE := by
  have h1 : (Matrix.vecMulVec M.p fun _ => (1:ℝ)) *ᵥ (WithLp.ofLp y) = (∑ j, y j) • M.p := by
    ext k; simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.sum_mul, mul_comm]
  ext i
  simp only [mat, Model.Q, Matrix.ofLp_toEuclideanCLM, ← Matrix.mulVec_mulVec, h1,
    Matrix.mulVec_smul, Model.pE, eDot, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul,
    Pi.smul_apply]

lemma mat_Q_eq (M : Model d) :
    mat M.Q = (eDotCLM d).smulRight (mat (M.R - M.α • 1) M.pE) := by
  ext1 y
  rw [mat_Q_apply, ContinuousLinearMap.smulRight_apply, eDotCLM_apply]

/-- (3.4): `∇g_ε(x) = −R + ρ̇_ε(e′x)(R − αI)pe′`. -/
lemma hasFDerivAt_gEps (M : Model d) (ε : ℝ) (hε : 0 < ε) (x : E d) :
    HasFDerivAt (M.gEps ε) (-mat M.R + rhoD ε (eDot x) • mat M.Q) x := by
  have he : HasFDerivAt (fun y : E d => eDot y) (eDotCLM d) x :=
    (eDotCLM d).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => (eDotCLM_apply y).symm)
  have hr : HasFDerivAt (fun y : E d => rho ε (eDot y)) (rhoD ε (eDot x) • eDotCLM d) x :=
    (hasDerivAt_rho ε hε (eDot x)).comp_hasFDerivAt x he
  have hs := hr.smul_const (mat (M.R - M.α • 1) M.pE)
  have hlin : HasFDerivAt (fun y : E d => -(M.β • M.pE) - mat M.R y) (-mat M.R) x := by
    have := ((mat M.R).hasFDerivAt (x := x)).const_sub (-(M.β • M.pE))
    simpa using this
  have := hlin.add hs
  refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  rw [mat_Q_eq]
  ext1 y
  simp [ContinuousLinearMap.smulRight_apply, mul_smul]

lemma gradEps_eq (M : Model d) (ε : ℝ) (hε : 0 < ε) (x : E d) :
    M.gradEps ε x = -mat M.R + rhoD ε (eDot x) • mat M.Q :=
  (hasFDerivAt_gEps M ε hε x).fderiv

lemma norm_neg_add_smul_le (M : Model d) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖-mat M.R + c • mat M.Q‖ ≤ M.Cop := by
  calc ‖-mat M.R + c • mat M.Q‖ ≤ ‖-mat M.R‖ + ‖c • mat M.Q‖ := norm_add_le _ _
    _ = ‖mat M.R‖ + |c| * ‖mat M.Q‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖mat M.R‖ + 1 * ‖mat M.Q‖ := by
        gcongr; rw [abs_of_nonneg hc0]; exact hc1
    _ = M.Cop := by simp [Model.Cop]

/-- (e:Ngeop) for the mollified drift. -/
lemma norm_gradEps_le (M : Model d) (ε : ℝ) (hε : 0 < ε) (x : E d) :
    ‖M.gradEps ε x‖ ≤ M.Cop := by
  rw [gradEps_eq M ε hε x]
  exact norm_neg_add_smul_le M _ (rhoD_mem ε hε _).1 (rhoD_mem ε hε _).2

/-- (e:Ngeop) for `∇g̃`. -/
lemma norm_gradTilde_le (M : Model d) (x : E d) : ‖M.gradTilde x‖ ≤ M.Cop := by
  unfold Model.gradTilde
  split_ifs <;> [exact norm_neg_add_smul_le M 1 zero_le_one le_rfl;
    exact norm_neg_add_smul_le M 0 le_rfl zero_le_one]

/-- Grönwall bound for propagators: if `‖A(r)‖ ≤ K` then `‖J_{s,t}‖ ≤ e^{K(t−s)}`. -/
lemma propagator_norm_le (A : ℝ≥0 → E d →L[ℝ] E d) (J : ℝ≥0 → ℝ≥0 → E d →L[ℝ] E d)
    (hJ : IsPropagator A J) (K : ℝ) (hK : 0 ≤ K) (hA : ∀ r, ‖A r‖ ≤ K)
    (s t : ℝ≥0) (hst : s ≤ t) : ‖J s t‖ ≤ Real.exp (K * ((t : ℝ) - s)) := by
  obtain ⟨hcont, heq⟩ := hJ s
  set v : ℝ → ℝ := fun τ => ‖J s (max ((s : ℝ) + τ) s).toNNReal‖ with hv
  have hvc : Continuous v := by
    have hm : Continuous (fun τ : ℝ => max ((s : ℝ) + τ) s) := by fun_prop
    have : ContinuousOn (fun t : ℝ => J s t.toNNReal) (Set.Ici (s : ℝ)) := hcont
    have hc2 : Continuous (fun τ : ℝ => J s (max ((s : ℝ) + τ) s).toNNReal) :=
      this.comp_continuous hm (fun τ => Set.mem_Ici.2 (le_max_right _ _))
    exact continuous_norm.comp hc2
  have hvr : ∀ r : ℝ, (s : ℝ) ≤ r → ‖J s r.toNNReal‖ = v (r - s) := by
    intro r hr
    simp only [hv]
    congr 3
    rw [add_sub_cancel, max_eq_left hr]
  have hmain : ∀ τ, 0 ≤ τ → v τ ≤ 1 + K * ∫ r in (0:ℝ)..τ, v r := by
    intro τ hτ
    have hsτ : (s : ℝ) ≤ s + τ := by linarith
    have hJe := heq ((s : ℝ) + τ).toNNReal (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; exact hsτ)
    rw [Real.coe_toNNReal _ (by positivity)] at hJe
    have hvτ : v τ = ‖J s ((s : ℝ) + τ).toNNReal‖ := by
      simp only [hv]; rw [max_eq_left hsτ]
    -- the integral bound
    have hgi : IntervalIntegrable (fun r : ℝ => K * v (r - s)) volume (s : ℝ) (s + τ) :=
      (continuous_const.mul (hvc.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun r : ℝ => (A r.toNNReal).comp (J s r.toNNReal))
      (g := fun r : ℝ => K * v (r - s)) (μ := volume) hsτ
      (Eventually.of_forall fun r hr => by
        calc ‖(A r.toNNReal).comp (J s r.toNNReal)‖
            ≤ ‖A r.toNNReal‖ * ‖J s r.toNNReal‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K * ‖J s r.toNNReal‖ := by gcongr; exact hA _
          _ = K * v (r - s) := by rw [hvr r hr.1.le]) hgi
    have hsub : (∫ r in (s : ℝ)..(s + τ), K * v (r - s)) = K * ∫ r in (0:ℝ)..τ, v r := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
      simp
    calc v τ = ‖J s ((s : ℝ) + τ).toNNReal‖ := hvτ
      _ = ‖1 + ∫ r in (s : ℝ)..(s + τ), (A r.toNNReal).comp (J s r.toNNReal)‖ := by rw [hJe]
      _ ≤ ‖(1 : E d →L[ℝ] E d)‖ + ‖∫ r in (s : ℝ)..(s + τ), (A r.toNNReal).comp (J s r.toNNReal)‖ :=
          norm_add_le _ _
      _ ≤ 1 + K * ∫ r in (0:ℝ)..τ, v r := by
          rw [← hsub]; gcongr
          exact ContinuousLinearMap.norm_id_le
  have hg := gronwall_int hK hvc (monotoneOn_const) hmain ((t : ℝ) - s) (by
    have : (s : ℝ) ≤ t := hst; linarith)
  have hvt : v ((t : ℝ) - s) = ‖J s t‖ := by
    simp only [hv]
    rw [add_sub_cancel, max_eq_left (show (s : ℝ) ≤ t from hst), Real.toNNReal_coe]
  rw [hvt] at hg
  simpa using hg

end GPhNGIDiffusion.OccupationCLT.JJe

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.JJe in
theorem solution {d : ℕ} (M : Model d) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : E d, ‖M.gradEps ε x‖ ≤ M.Cop) ∧
    (∀ x : E d, ‖M.gradTilde x‖ ≤ M.Cop) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ (Y : ℝ≥0 → E d) (J : ℝ≥0 → ℝ≥0 → E d →L[ℝ] E d),
      IsPropagator (fun r => M.gradEps ε (Y r)) J →
      ∀ s t : ℝ≥0, s ≤ t → ‖J s t‖ ≤ Real.exp (M.Cop * ((t : ℝ) - s))) ∧
    (∀ (Y : ℝ≥0 → E d) (J : ℝ≥0 → ℝ≥0 → E d →L[ℝ] E d),
      IsPropagator (fun r => M.gradTilde (Y r)) J →
      ∀ s t : ℝ≥0, s ≤ t → ‖J s t‖ ≤ Real.exp (M.Cop * ((t : ℝ) - s))) := by
  have hC : 0 ≤ M.Cop := by unfold Model.Cop; positivity
  refine ⟨fun ε hε x => norm_gradEps_le M ε hε.1 x, norm_gradTilde_le M,
    fun ε hε Y J hJ s t hst => ?_, fun Y J hJ s t hst => ?_⟩
  · exact propagator_norm_le _ J hJ M.Cop hC (fun r => norm_gradEps_le M ε hε.1 _) s t hst
  · exact propagator_norm_le _ J hJ M.Cop hC (fun r => norm_gradTilde_le M _) s t hst
