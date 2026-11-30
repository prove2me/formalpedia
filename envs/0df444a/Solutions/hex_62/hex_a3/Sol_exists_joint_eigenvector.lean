-- Prove2me | solution 1 for exists_joint_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:48.256436+00:00
-- url     : https://prove2.me/submissions/96b8af18-7b1c-4623-b8dd-81ecb27036e9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_e7.hex_61.Thm_norm_real_inv_norm_smul
public import Theorems.hex_77.hex_e7.Thm_finiteDimensional_ker_of_isCompactOperator
public import Theorems.hex_8f.hex_13.Thm_norm_apply_sq_le_of_isPositive

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {G U : E →L[ℂ] E} (hGc : IsCompactOperator (G : E → E))
    (hGs : IsSelfAdjoint G) (hcomm : U * G = G * U) {y₀ : E}
    (hy₀ : 0 < RCLike.re ⟪y₀, G y₀⟫_ℂ) :
    ∃ M : ℝ, 0 < M ∧ ∃ x : E, x ≠ 0 ∧ G x = (M : ℂ) • x ∧ ∃ μ : ℂ, U x = μ • x := by
  classical
  have hscale : ∀ (c : ℝ) (k : E), RCLike.re ⟪(c : ℂ) • k, G ((c : ℂ) • k)⟫_ℂ =
      c ^ 2 * RCLike.re ⟪k, G k⟫_ℂ := by
    intro c k
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
    ring
  have hbd : ∀ y : E, RCLike.re ⟪y, G y⟫_ℂ ≤ ‖G‖ * ‖y‖ ^ 2 := fun y =>
    calc RCLike.re ⟪y, G y⟫_ℂ ≤ ‖⟪y, G y⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖y‖ * ‖G y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖G‖ * ‖y‖) := by gcongr; exact G.le_opNorm _
      _ = ‖G‖ * ‖y‖ ^ 2 := by ring
  set S := (fun y => RCLike.re ⟪y, G y⟫_ℂ) '' closedBall (0 : E) 1 with hSdef
  have hSne : S.Nonempty := ⟨_, 0, by simp, rfl⟩
  have hSbdd : BddAbove S := ⟨‖G‖, by
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa using hy
    calc RCLike.re ⟪y, G y⟫_ℂ ≤ ‖G‖ * ‖y‖ ^ 2 := hbd y
      _ ≤ ‖G‖ * 1 := by gcongr; nlinarith [norm_nonneg y]
      _ = ‖G‖ := mul_one _⟩
  set M := sSup S with hMdef
  have hle : ∀ z : E, RCLike.re ⟪z, G z⟫_ℂ ≤ M * ‖z‖ ^ 2 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hmem : RCLike.re ⟪((‖z‖⁻¹ : ℝ) : ℂ) • z, G (((‖z‖⁻¹ : ℝ) : ℂ) • z)⟫_ℂ ∈ S :=
      ⟨_, by rw [mem_closedBall_zero_iff, norm_real_inv_norm_smul hz], rfl⟩
    have h1 := le_csSup hSbdd hmem
    rw [hscale, inv_pow] at h1
    rw [← hMdef] at h1
    have := (inv_mul_le_iff₀ (by positivity : (0:ℝ) < ‖z‖ ^ 2)).1 h1
    linarith
  have hMpos : 0 < M := by
    have := hle y₀
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg ‖y₀‖]
  -- a maximizing sequence
  have hseq : ∀ n : ℕ, ∃ y ∈ closedBall (0 : E) 1,
      M - 1 / (n + 1) < RCLike.re ⟪y, G y⟫_ℂ := by
    intro n
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup hSne
      (show M - 1 / ((n : ℝ) + 1) < M by linarith [show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity])
    exact ⟨y, hy, h⟩
  choose y hy hyM using hseq
  set A : E →L[ℂ] E := (M : ℂ) • 1 - G with hA
  have hAre : ∀ x, RCLike.re ⟪x, A x⟫_ℂ = M * ‖x‖ ^ 2 - RCLike.re ⟪x, G x⟫_ℂ := by
    intro x
    have e1 : ⟪x, A x⟫_ℂ = (M:ℂ) * ⟪x, x⟫_ℂ - ⟪x, G x⟫_ℂ := by
      simp only [hA, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, inner_sub_right, inner_smul_right]
    rw [e1, map_sub, @norm_sq_eq_re_inner ℂ]
    congr 1
    simp
  have hApos : A.IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.2 ⟨?_, fun x => ?_⟩
    · refine IsSelfAdjoint.sub ?_ hGs
      rw [IsSelfAdjoint, star_smul, star_one]
      simp [Complex.conj_ofReal]
    · rw [ContinuousLinearMap.reApplyInnerSelf]
      have h1 : RCLike.re ⟪A x, x⟫_ℂ = RCLike.re ⟪x, A x⟫_ℂ := by
        rw [← inner_conj_symm (A x) x, RCLike.conj_re]
      rw [h1, hAre]
      linarith [hle x]
  have hAy : ∀ n, ‖A (y n)‖ ^ 2 ≤ ‖A‖ * (1 / (n + 1)) := by
    intro n
    have hy1 : ‖y n‖ ≤ 1 := by simpa using hy n
    refine (norm_apply_sq_le_of_isPositive hApos _).trans ?_
    gcongr
    rw [hAre]
    have : M * ‖y n‖ ^ 2 ≤ M := by
      have : ‖y n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y n)]
      nlinarith
    linarith [hyM n]
  have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hAy0 : Tendsto (fun n => A (y n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (‖A‖ * (1 / (n + 1)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => ‖A‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1n.const_mul ‖A‖
      have := (Real.continuous_sqrt.tendsto 0).comp h3
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm (fun n => ?_) h2
    exact Real.le_sqrt_of_sq_le (hAy n)
  obtain ⟨Sc, hSc, hCS⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (G : E →ₗ[ℂ] E)) hGc 1
  have hGyS : ∀ n, G (y n) ∈ Sc := fun n => hCS ⟨y n, hy n, rfl⟩
  obtain ⟨z, -, ψ, hψ, hz⟩ := hSc.tendsto_subseq hGyS
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hid : ∀ n, y n = (M : ℂ)⁻¹ • (A (y n) + G (y n)) := by
    intro n
    simp only [hA, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_add_cancel, smul_smul, inv_mul_cancel₀ hMne, one_smul]
  set x := (M : ℂ)⁻¹ • z with hx
  have hyx : Tendsto (fun n => y (ψ n)) atTop (𝓝 x) := by
    have := ((hAy0.comp hψt).add hz).const_smul (M : ℂ)⁻¹
    rw [zero_add] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    exact (hid _).symm
  have hAx : A x = 0 :=
    tendsto_nhds_unique ((A.continuous.tendsto x).comp hyx) (hAy0.comp hψt)
  have hGx : G x = (M : ℂ) • x := by
    have := hAx
    simp only [hA, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_eq_zero] at this
    exact this.symm
  have hxM : M ≤ RCLike.re ⟪x, G x⟫_ℂ := by
    have hc : Continuous fun w : E => RCLike.re ⟪w, G w⟫_ℂ := by fun_prop
    have hl : Tendsto (fun n => M - 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 M) := by
      have := (tendsto_const_nhds (x := M)).sub (h1n.comp hψt)
      rw [sub_zero] at this
      exact this
    refine le_of_tendsto_of_tendsto' hl ((hc.tendsto x).comp hyx) (fun n => ?_)
    simp only [Function.comp_apply]
    exact (hyM (ψ n)).le
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hxM
    simp at hxM
    linarith
  -- the eigenspace `ker (G - M)` is finite-dimensional and `U`-invariant
  set K := LinearMap.ker ((G - (M : ℂ) • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) with hK
  have hfd : FiniteDimensional ℂ K := by
    have hC : IsCompactOperator ((G + 1 - 1 : E →L[ℂ] E) : E → E) := by
      rw [add_sub_cancel_right]; exact hGc
    have h := finiteDimensional_ker_of_isCompactOperator hC (w := (M : ℂ) + 1)
      (by intro h; have : (M : ℂ) = 0 := by linear_combination h
          exact hMpos.ne' (by exact_mod_cast this))
    have he : (G + 1 - ((M : ℂ) + 1) • 1 : E →L[ℂ] E) = G - (M : ℂ) • 1 := by
      rw [add_smul, one_smul]; abel
    rw [he] at h
    exact h
  have hmem : ∀ w : E, w ∈ K ↔ G w = (M : ℂ) • w := by
    intro w
    simp [hK, sub_eq_zero]
  have hxK : x ∈ K := (hmem x).2 hGx
  have hmaps : ∀ w ∈ K, (U : E →ₗ[ℂ] E) w ∈ K := by
    intro w hw
    rw [hmem] at hw ⊢
    have : G (U w) = U (G w) := by
      rw [← ContinuousLinearMap.mul_apply, ← hcomm, ContinuousLinearMap.mul_apply]
    simp only [ContinuousLinearMap.coe_coe]
    rw [this, hw, map_smul]
  set f : Module.End ℂ K := (U : E →ₗ[ℂ] E).restrict hmaps
  haveI : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, by
    intro h; apply hx0; simpa using congrArg Subtype.val h⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨M, hMpos, v, ?_, (hmem v).1 v.2, c, ?_⟩
  · intro h; exact hv.2 (Subtype.ext h)
  · have := Module.End.mem_eigenspace_iff.1 hv.1
    have := congrArg Subtype.val this
    simpa [f] using this
