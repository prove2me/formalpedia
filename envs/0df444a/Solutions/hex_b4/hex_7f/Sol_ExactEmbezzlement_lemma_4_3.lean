-- Prove2me | solution 1 for ExactEmbezzlement.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:25:34.970162+00:00
-- url     : https://prove2.me/submissions/46845211-fc38-4288-9f2b-9a8fb96f5499

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_b47f8c21

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma blockOp_single {d : ℕ} (R : BlockMat d H) (k : Fin d) (w : H) (i : Fin d) :
    (blockOp R (PiLp.single 2 k w)).ofLp i = R i k w := by
  simp only [blockOp, ContinuousLinearMap.coe_comp', Function.comp_apply]
  simp
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma col_bound {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (k : Fin d) (w : H) :
    ∑ i, ‖R i k w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  set x : PiLp 2 (fun _ : Fin d => H) := PiLp.single 2 k w with hx
  have h1 : ‖blockOp R x‖ ≤ ‖w‖ := by
    calc ‖blockOp R x‖ ≤ ‖blockOp R‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x‖ := by
          exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
      _ = ‖w‖ := by rw [one_mul, hx, PiLp.norm_single]
  have h2 : ‖blockOp R x‖ ^ 2 = ∑ i, ‖R i k w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, hx]
    simp only [blockOp_single]
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma re_inner_P {d : ℕ} (R : BlockMat d H) (k : Fin d) (x : H) :
    RCLike.re ⟪(1 - ∑ i, star (R i k) * R i k) x, x⟫_ℂ = ‖x‖ ^ 2 - ∑ i, ‖R i k x‖ ^ 2 := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, inner_sub_left, sum_inner,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, map_sub,
    map_sum, inner_self_eq_norm_sq]

lemma col_isometry_on {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (k : Fin d) (ψ : H)
    (hψ : ∑ i, ‖R i k ψ‖ ^ 2 = ‖ψ‖ ^ 2) :
    ∑ i, star (R i k) (R i k ψ) = ψ := by
  set P : H →L[ℂ] H := 1 - ∑ i, star (R i k) * R i k with hP
  have hPpos : P.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨?_, ?_⟩
    · rw [hP]
      refine IsSelfAdjoint.sub (IsSelfAdjoint.one _) ?_
      refine isSelfAdjoint_sum _ (fun i _ => ?_)
      exact IsSelfAdjoint.star_mul_self _
    · intro x
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, hP, re_inner_P]
      have := col_bound R hR k x
      linarith
  have h0 : 0 ≤ P := (ContinuousLinearMap.nonneg_iff_isPositive P).2 hPpos
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  have hre : RCLike.re ⟪P ψ, ψ⟫_ℂ = 0 := by
    rw [hP, re_inner_P, hψ, sub_self]
  have hbψ : b ψ = 0 := by
    rw [hb] at hre
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq] at hre
    have : ‖b ψ‖ = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hre
      exact this
    exact norm_eq_zero.1 this
  have hPψ : P ψ = 0 := by
    rw [hb, ContinuousLinearMap.mul_apply, hbψ, map_zero]
  rw [hP] at hPψ
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply] at hPψ
  exact (sub_eq_zero.1 hPψ).symm

end P2M_b47f8c21

theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ)
    (hsep : IsSeparating (M : Set (H →L[ℂ] H)) ψ) (t : ℝ) (u : H →L[ℂ] H) (huM : u ∈ M)
    (hu : u ∈ unitary (H →L[ℂ] H))
    (hconj : ∀ j, u * star (R j φ.zero) * star u =
      (((φ.α j : ℝ) : ℂ) ^ ((-2 : ℂ) * Complex.I * (t : ℂ))) • star (R j φ.zero))
    (hω : marginal ψ u ≠ 0) : t ∈ Hphi φ := by
  obtain ⟨_, hRc, hψ, hmono⟩ := hR
  set c : Fin d → ℂ := fun j => ((φ.α j : ℝ) : ℂ) ^ ((-2 : ℂ) * Complex.I * (t : ℂ)) with hc
  -- (a) `u R_j^* = c_j R_j^* u`
  have ha : ∀ j, u * star (R j φ.zero) = c j • (star (R j φ.zero) * u) := by
    intro j
    have h : u * star (R j φ.zero) * star u * u = c j • star (R j φ.zero) * u := by
      rw [hconj j]
    rw [mul_assoc (u * star (R j φ.zero)), Unitary.star_mul_self_of_mem hu, mul_one,
      smul_mul_assoc] at h
    exact h
  -- (b) `ω(u R_j^* R_j) = c_j α_j² ω(u)`
  have hb : ∀ j, marginal ψ (u * star (R j φ.zero) * R j φ.zero) =
      c j * (((φ.α j ^ 2 : ℝ) : ℂ) * marginal ψ u) := by
    intro j
    have hm := hmono u huM j j
    rw [if_pos rfl] at hm
    rw [ha j, smul_mul_assoc, ← hm]
    simp only [marginal, ContinuousLinearMap.smul_apply, inner_smul_right]
  -- (c) `‖R_j ψ‖² = α_j²` and `Σ_j R_j^* R_j ψ = ψ`
  have hnorm : ∀ i, ‖R i φ.zero ψ‖ ^ 2 = φ.α i ^ 2 := by
    intro i
    have hm := hmono 1 (one_mem _) i i
    rw [if_pos rfl, mul_one] at hm
    simp only [marginal, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.one_apply,
      inner_self_eq_norm_sq_to_K, hψ] at hm
    norm_num at hm
    exact_mod_cast hm
  have hsq : ∑ i, ‖R i φ.zero ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [hψ, one_pow, Finset.sum_congr rfl (fun i _ => hnorm i), φ.sum_sq]
  have hcol := P2M_b47f8c21.col_isometry_on R hRc φ.zero ψ hsq
  -- (d) `ω(u) = Σ_j ω(u R_j^* R_j)`
  have hd : marginal ψ u = ∑ j, marginal ψ (u * star (R j φ.zero) * R j φ.zero) := by
    simp only [marginal, ContinuousLinearMap.mul_apply]
    rw [← inner_sum, ← map_sum u, hcol]
  -- (e) `Σ_j c_j α_j² = 1`
  have he : ∑ j, c j * ((φ.α j ^ 2 : ℝ) : ℂ) = 1 := by
    have h1 : marginal ψ u = (∑ j, c j * ((φ.α j ^ 2 : ℝ) : ℂ)) * marginal ψ u := by
      rw [Finset.sum_mul]
      conv_lhs => rw [hd]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hb j]
      ring
    have h2 : (1 - ∑ j, c j * ((φ.α j ^ 2 : ℝ) : ℂ)) * marginal ψ u = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hω
  -- (f) real parts: `Re c_j = cos θ_j`, so all `cos θ_j = 1`
  have hcre : ∀ j, (c j).re = Real.cos (-2 * t * Real.log (φ.α j)) := by
    intro j
    have hαne : ((φ.α j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (φ.pos j).ne'
    simp only [hc]
    rw [Complex.cpow_def_of_ne_zero hαne, ← Complex.ofReal_log (φ.pos j).le]
    have : (Real.log (φ.α j) : ℂ) * ((-2 : ℂ) * Complex.I * (t : ℂ)) =
        ((-2 * t * Real.log (φ.α j) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have hre : ∑ j, φ.α j ^ 2 * Real.cos (-2 * t * Real.log (φ.α j)) = 1 := by
    have := congrArg Complex.re he
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.one_re, hcre] at this
    rw [show (∑ j, φ.α j ^ 2 * Real.cos (-2 * t * Real.log (φ.α j))) =
        ∑ j, Real.cos (-2 * t * Real.log (φ.α j)) * φ.α j ^ 2 from
      Finset.sum_congr rfl (fun j _ => mul_comm _ _)]
    exact this
  have hzero : ∑ j, φ.α j ^ 2 * (1 - Real.cos (-2 * t * Real.log (φ.α j))) = 0 := by
    have : ∑ j, φ.α j ^ 2 * (1 - Real.cos (-2 * t * Real.log (φ.α j))) =
        ∑ j, φ.α j ^ 2 - ∑ j, φ.α j ^ 2 * Real.cos (-2 * t * Real.log (φ.α j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [this, hre, φ.sum_sq, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (sq_nonneg (φ.α j))
    (sub_nonneg.2 (Real.cos_le_one _)))).1 hzero
  -- (g) `cos θ_j = 1` gives `t ∈ H_{α_j}`
  refine Set.mem_iInter.2 (fun j => ?_)
  have hj := hterm j (Finset.mem_univ j)
  have hαpos : 0 < φ.α j ^ 2 := pow_pos (φ.pos j) 2
  have hcos : Real.cos (-2 * t * Real.log (φ.α j)) = 1 := by
    rcases mul_eq_zero.1 hj with h | h
    · linarith
    · linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hcos
  have hlt : φ.α j < 1 := by
    have hsum := φ.sum_sq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
    have hne : (Finset.univ.erase j).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
      have := φ.two_le
      omega
    have hpos : 0 < ∑ i ∈ Finset.univ.erase j, φ.α i ^ 2 :=
      Finset.sum_pos (fun i _ => pow_pos (φ.pos i) 2) hne
    have h1 : φ.α j ^ 2 < 1 := by linarith
    nlinarith [φ.pos j]
  have hlog : Real.log (φ.α j) < 0 := Real.log_neg (φ.pos j) hlt
  have hL : Real.log (φ.α j) ≠ 0 := hlog.ne
  refine ⟨m, ?_⟩
  rw [mul_div_assoc', eq_div_iff hL]
  linarith

