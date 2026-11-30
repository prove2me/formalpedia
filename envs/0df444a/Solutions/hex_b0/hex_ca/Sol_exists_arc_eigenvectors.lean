-- Prove2me | solution 1 for exists_arc_eigenvectors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:53.466083+00:00
-- url     : https://prove2.me/submissions/3b0ed4cd-fc82-408e-9f5b-78d57e959f95

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_e7.hex_61.Thm_norm_real_inv_norm_smul
public import Theorems.hex_90.hex_35.Thm_star_apply_of_eigen
public import Theorems.hex_62.hex_a3.Thm_exists_joint_eigenvector
public import Theorems.hex_48.hex_cb.Thm_norm_apply_eq_of_mem_unitary
public import Theorems.hex_bb.hex_1f.Thm_re_inner_arcForm
public import Theorems.hex_37.hex_66.Thm_isSelfAdjoint_arcForm
public import Theorems.hex_65.hex_31.Thm_isCompactOperator_arcForm
public import Theorems.hex_e8.hex_93.Thm_commute_arcForm
public import Theorems.hex_2d.hex_ce.Thm_lt_of_cot_form_pos

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((U - 1 : E →L[ℂ] E) : E → E)) {α : ℝ}
    (hα : α ∈ Ioo 0 (2 * Real.pi)) {m : ℕ} (Y : Submodule ℂ E) [FiniteDimensional ℂ Y]
    (hYm : Module.finrank ℂ Y = m)
    (hq : ∀ y ∈ Y, y ≠ 0 → 2 * (⟪y, U y⟫_ℂ).im < Real.cot (α / 2) * ‖y - U y‖ ^ 2) :
    ∃ (u : Fin m → E) (θ : Fin m → ℝ), Orthonormal ℂ u ∧
      (∀ i, θ i ∈ Ioo α (2 * Real.pi)) ∧ ∀ i, U (u i) = exp (θ i * I) • u i := by
  classical
  set c := Real.cot (α / 2) with hc
  set G := arcForm U c with hG
  have hGc := isCompactOperator_arcForm hU hC c
  have hGs := isSelfAdjoint_arcForm U c
  have hcomm := commute_arcForm hU c
  have hGre := re_inner_arcForm hU c
  have heig_form : ∀ (x : E) (μ : ℂ), U x = μ • x →
      RCLike.re ⟪x, G x⟫_ℂ = (c * ‖1 - μ‖ ^ 2 - 2 * μ.im) * ‖x‖ ^ 2 := by
    intro x μ hx
    rw [hGre, hx]
    have h1 : x - μ • x = (1 - μ) • x := by rw [sub_smul, one_smul]
    have hyy : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h1, norm_smul, inner_smul_right, hyy, Complex.im_mul_ofReal]
    ring
  suffices H : ∀ p ≤ m, ∃ (u : Fin p → E) (θ : Fin p → ℝ), Orthonormal ℂ u ∧
      (∀ i, θ i ∈ Ioo α (2 * Real.pi)) ∧ ∀ i, U (u i) = exp (θ i * I) • u i from H m le_rfl
  intro p
  induction p with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [orthonormal_iff_ite]
    intro i; exact i.elim0
  | succ p ih =>
    intro hp
    obtain ⟨u, θ, hon, hθ, heig⟩ := ih (Nat.le_of_succ_le hp)
    set Q := Submodule.span ℂ (Set.range u) with hQ
    haveI : FiniteDimensional ℂ Q := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
    have hnorm1 : ∀ i, ‖exp (θ i * I)‖ = 1 := fun i => by
      rw [Complex.norm_exp_ofReal_mul_I]
    have hQU : ∀ q ∈ Q, U q ∈ Q := by
      intro q hq
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hq
      rw [map_sum]
      refine Q.sum_mem fun i _ => ?_
      rw [map_smul, heig, smul_smul]
      exact Q.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hQS : ∀ q ∈ Q, star U q ∈ Q := by
      intro q hq
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hq
      rw [map_sum]
      refine Q.sum_mem fun i _ => ?_
      rw [map_smul, star_apply_of_eigen hU (hnorm1 i) (heig i), smul_smul]
      exact Q.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hQoU : ∀ z ∈ Qᗮ, U z ∈ Qᗮ := by
      intro z hz
      rw [Submodule.mem_orthogonal] at hz ⊢
      intro q hq
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      exact hz _ (hQS q hq)
    set P : E →L[ℂ] E := Qᗮ.starProjection with hP
    have hPval : ∀ z, P z = z - Q.starProjection z := fun z =>
      Submodule.starProjection_orthogonal_val z
    have hPmem : ∀ z, P z ∈ Qᗮ := fun z => by
      rw [hPval]; exact Submodule.sub_starProjection_mem_orthogonal z
    have hPfix : ∀ z ∈ Qᗮ, P z = z := fun z hz => Submodule.starProjection_eq_self_iff.2 hz
    have hPsa : IsSelfAdjoint P := isSelfAdjoint_starProjection _
    have hprojU : ∀ z, Q.starProjection (U z) = U (Q.starProjection z) := by
      intro z
      have hsplit : U z = U (Q.starProjection z) + U (z - Q.starProjection z) := by
        rw [← map_add, add_sub_cancel]
      rw [hsplit, map_add, Submodule.starProjection_eq_self_iff.2
        (hQU _ (Submodule.starProjection_apply_mem Q z)),
        (Submodule.starProjection_apply_eq_zero_iff Q).2
          (hQoU _ (Submodule.sub_starProjection_mem_orthogonal z)), add_zero]
    have hPU : U * P = P * U := by
      ext z
      simp only [ContinuousLinearMap.mul_apply, hPval, map_sub, hprojU]
    set G' := P * G * P with hG'
    have hG'c : IsCompactOperator (G' : E → E) := by
      rw [hG', hG]
      simpa [ContinuousLinearMap.coe_comp, Function.comp_def] using (hGc.comp_clm P).clm_comp P
    have hG's : IsSelfAdjoint G' := by
      rw [hG', IsSelfAdjoint, star_mul, star_mul, hPsa.star_eq, hGs.star_eq, mul_assoc]
    have hG'comm : U * G' = G' * U := by
      rw [hG', ← mul_assoc, ← mul_assoc, hPU, mul_assoc P U G, hcomm, ← mul_assoc,
        mul_assoc (P * G) U P, hPU, ← mul_assoc]
    have hG'inner : ∀ z ∈ Qᗮ, ⟪z, G' z⟫_ℂ = ⟪z, G z⟫_ℂ := by
      intro z hz
      rw [hG', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hPfix z hz,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hPsa.star_eq, hPfix z hz]
    -- a nonzero vector of `Y ∩ Qᗮ`
    have hQrank : Module.finrank ℂ Q ≤ p := by
      rw [hQ]
      have hli := hon.linearIndependent
      simpa using (finrank_span_eq_card hli).le
    obtain ⟨y₀, hy₀Y, hy₀Q, hy₀0⟩ : ∃ y ∈ Y, y ∈ Qᗮ ∧ y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      let T : Y →ₗ[ℂ] Q := (Q.orthogonalProjection : E →ₗ[ℂ] Q).comp Y.subtype
      have hT : Function.Injective T := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro y hy
        have h1 : (y : E) ∈ Qᗮ := Submodule.orthogonalProjection_eq_zero_iff.1 hy
        exact Subtype.ext (hcon y y.2 h1)
      have := LinearMap.finrank_le_finrank_of_injective hT
      omega
    have hpos0 : 0 < RCLike.re ⟪y₀, G' y₀⟫_ℂ := by
      rw [hG'inner y₀ hy₀Q, hGre]
      linarith [hq y₀ hy₀Y hy₀0]
    obtain ⟨M, hM, x, hx0, hGx, μ, hUx⟩ := exists_joint_eigenvector hG'c hG's hG'comm hpos0
    have hxQ : x ∈ Qᗮ := by
      have : x = (M : ℂ)⁻¹ • G' x := by
        rw [hGx, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
      rw [this, hG', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      exact Submodule.smul_mem _ _ (hPmem (G (P x)))
    have hμ : ‖μ‖ = 1 := by
      have h1 := norm_apply_eq_of_mem_unitary hU x
      rw [hUx, norm_smul] at h1
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have h2 : (‖μ‖ - 1) * ‖x‖ = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · linarith
    have hform : 0 < c * ‖1 - μ‖ ^ 2 - 2 * μ.im := by
      have h1 : RCLike.re ⟪x, G x⟫_ℂ = M * ‖x‖ ^ 2 := by
        rw [← hG'inner x hxQ, hGx, inner_smul_right, @norm_sq_eq_re_inner ℂ]
        simp
      rw [heig_form x μ hUx] at h1
      have hxn : ‖x‖ ^ 2 ≠ 0 := by positivity
      have := mul_right_cancel₀ hxn h1
      rw [this]; exact hM
    -- the eigenphase
    set θ₀ := if Complex.arg μ ≤ 0 then Complex.arg μ + 2 * Real.pi else Complex.arg μ with hθ₀
    have hμexp : μ = exp (θ₀ * I) := by
      have h1 : μ = exp (Complex.arg μ * I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I μ, hμ]
        simp
      have h2 : exp (((Complex.arg μ + 2 * Real.pi : ℝ) : ℂ) * I) = exp (Complex.arg μ * I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hθ₀]
      split_ifs
      · rw [h2]; exact h1
      · exact h1
    have hθ₀mem : θ₀ ∈ Ioc 0 (2 * Real.pi) := by
      have h1 := Complex.neg_pi_lt_arg μ
      have h2 := Complex.arg_le_pi μ
      rw [hθ₀]
      split_ifs with h
      · constructor <;> linarith
      · push_neg at h
        constructor <;> linarith [Real.pi_pos]
    have hθ₀ne : θ₀ ≠ 2 * Real.pi := by
      intro h
      rw [h] at hμexp
      have : μ = 1 := by rw [hμexp]; push_cast; exact Complex.exp_two_pi_mul_I
      rw [this] at hform
      simp at hform
    have hθ₀Ioo : θ₀ ∈ Ioo 0 (2 * Real.pi) := ⟨hθ₀mem.1, lt_of_le_of_ne hθ₀mem.2 hθ₀ne⟩
    have hαθ : α < θ₀ := by
      refine lt_of_cot_form_pos hα hθ₀Ioo ?_
      have h1 : ‖1 - μ‖ ^ 2 = 2 - 2 * Real.cos θ₀ := by
        rw [hμexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
          Complex.one_im, Complex.exp_ofReal_mul_I_im]
        nlinarith [Real.sin_sq_add_cos_sq θ₀]
      have h2 : μ.im = Real.sin θ₀ := by rw [hμexp, Complex.exp_ofReal_mul_I_im]
      rw [← h1, ← h2]
      exact hform
    -- extend the family
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    set x' : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hx'
    have hx'n : ‖x'‖ = 1 := norm_real_inv_norm_smul hx0
    have hx'Q : x' ∈ Qᗮ := Submodule.smul_mem _ _ hxQ
    have hUx' : U x' = exp (θ₀ * I) • x' := by
      rw [hx', map_smul, hUx, hμexp, smul_comm]
    have horth : ∀ i, ⟪u i, x'⟫_ℂ = 0 := fun i =>
      (Submodule.mem_orthogonal Q x').1 hx'Q (u i) (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨Fin.snoc u x', Fin.snoc θ θ₀, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite] at hon ⊢
      intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp [Fin.snoc_last, inner_self_eq_norm_sq_to_K, hx'n]
        | cast j =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [← inner_conj_symm, horth j, map_zero]
          simp [(Fin.castSucc_lt_last j).ne']
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, horth i]
          simp [(Fin.castSucc_lt_last i).ne]
        | cast j =>
          simp only [Fin.snoc_castSucc, hon i j, Fin.castSucc_inj]
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [Fin.snoc_last] using ⟨hαθ, hθ₀Ioo.2⟩
      | cast i => simpa [Fin.snoc_castSucc] using hθ i
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [Fin.snoc_last] using hUx'
      | cast i => simpa [Fin.snoc_castSucc] using heig i
