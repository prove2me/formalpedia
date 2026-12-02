-- Prove2me | solution 1 for TDHamSim.QueryOptimal.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:48:29.698001+00:00
-- url     : https://prove2.me/submissions/b3422de9-a61d-4b51-b540-0ac5ca48751a

import Definitions.hex_7a.hex_28.Def_TDHamSim_QueryOptimal_Model
import Mathlib
import Definitions.hex_1d.hex_48.Def_TDHamSim_QueryOptimal_Cayley

section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.L12

open Matrix

theorem act_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (v : Ket κ) : act M v = Matrix.toEuclideanLin M v := rfl

theorem act_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (M : Matrix ι κ ℂ)
    (N : Matrix κ μ ℂ) (v : Ket μ) : act (M * N) v = act M (act N v) := by
  unfold act
  congr 1
  rw [← Matrix.mulVec_mulVec]

theorem act_one {ι : Type} [Fintype ι] [DecidableEq ι] (v : Ket ι) : act (1 : Mat ι) v = v := by
  unfold act
  ext i
  simp

theorem inner_act {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (x : Ket κ) (y : Ket ι) :
    inner ℂ (act M x) y = inner ℂ x (act Mᴴ y) := by
  rw [act_eq, act_eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem norm_act_sq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (v : Ket κ) :
    ‖act M v‖ ^ 2 = RCLike.re (inner ℂ v (act (Mᴴ * M) v)) := by
  rw [act_mul, ← inner_act, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem opNorm_unitary_le {ι : Type} [Fintype ι] [DecidableEq ι] (U : Mat ι) (h : IsUnitary U) :
    opNorm U ≤ 1 := by
  unfold opNorm
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h1 := norm_act_sq U x
  rw [h.1, act_one, inner_self_eq_norm_sq_to_K] at h1
  have : ‖act U x‖ = ‖x‖ := by
    have h2 : ‖act U x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h1]; norm_cast
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  simpa [act_eq] using this.le

end TDHamSim.QueryOptimal.Dev.L12
end

section
namespace TDHamSim.QueryOptimal.Dev.Eq13

open Real

theorem arctan_bounds (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t - arctan t ∧ t - arctan t ≤ t ^ 3 / 3 := by
  have hg : MonotoneOn (fun s : ℝ => s - arctan s) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub continuous_arctan).continuousOn
    · exact fun s _ => ((differentiableAt_id.sub (differentiableAt_arctan s))).differentiableWithinAt
    · intro s _
      have h : HasDerivAt (fun s : ℝ => s - arctan s) (1 - 1 / (1 + s ^ 2)) s :=
        (hasDerivAt_id' s).sub (hasDerivAt_arctan s)
      rw [h.deriv]
      have : 0 < 1 + s ^ 2 := by positivity
      rw [sub_nonneg, div_le_one this]
      nlinarith [sq_nonneg s]
  have hf : MonotoneOn (fun s : ℝ => s ^ 3 / 3 - s + arctan s) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_pow 3).div_const 3 |>.sub continuous_id |>.add continuous_arctan).continuousOn
    · intro s _
      exact ((((differentiableAt_pow 3).div_const 3).sub differentiableAt_id).add
        (differentiableAt_arctan s)).differentiableWithinAt
    · intro s _
      have h : HasDerivAt (fun s : ℝ => s ^ 3 / 3 - s + arctan s)
          (↑3 * s ^ (3 - 1) / 3 - 1 + 1 / (1 + s ^ 2)) s :=
        (((hasDerivAt_pow 3 s).div_const 3).sub (hasDerivAt_id' s)).add (hasDerivAt_arctan s)
      rw [h.deriv]
      have : 0 < 1 + s ^ 2 := by positivity
      have e : (↑3 * s ^ (3 - 1) / 3 - 1 + 1 / (1 + s ^ 2)) = s ^ 4 / (1 + s ^ 2) := by
        field_simp
        ring
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one] at e ⊢
      rw [e]; positivity
  have h0 := hg (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have h1 := hf (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp at h0 h1
  constructor <;> linarith


theorem arctan_abs (t : ℝ) : |t - arctan t| ≤ |t| ^ 3 / 3 := by
  rcases le_total 0 t with h | h
  · obtain ⟨h1, h2⟩ := arctan_bounds t h
    rw [abs_of_nonneg h1, abs_of_nonneg h]; exact h2
  · obtain ⟨h1, h2⟩ := arctan_bounds (-t) (by linarith)
    rw [arctan_neg] at h1 h2
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    linarith [h2]

theorem cay_scalar (t : ℝ) :
    ‖(1 - Complex.I * t) / (1 + Complex.I * t) - Complex.exp (-2 * Complex.I * t)‖ ≤ 2 * |t| ^ 3 / 3 := by
  set θ := arctan t with hθ
  set r : ℝ := √(1 + t ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hc : Real.cos θ = 1 / r := cos_arctan t
  have hs : Real.sin θ = t / r := sin_arctan t
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have h1 : (1 + Complex.I * t) = r * Complex.exp (Complex.I * θ) := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    push_cast
    field_simp
  have h2 : (1 - Complex.I * t) = r * Complex.exp (-(Complex.I * θ)) := by
    have : -(Complex.I * θ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hc, hs]
    push_cast
    field_simp
    ring
  have hratio : (1 - Complex.I * t) / (1 + Complex.I * t) = Complex.exp (-2 * Complex.I * θ) := by
    rw [h1, h2]
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [mul_div_mul_left _ _ this, ← Complex.exp_sub]
    congr 1; ring
  rw [hratio]
  have hfac : Complex.exp (-2 * Complex.I * θ) - Complex.exp (-2 * Complex.I * t) =
      Complex.exp (-2 * Complex.I * θ) * (1 - Complex.exp (Complex.I * ((-2 * (t - θ) : ℝ) : ℂ))) := by
    have : Complex.exp (-2 * Complex.I * θ) * Complex.exp (Complex.I * ((-2 * (t - θ) : ℝ) : ℂ)) =
        Complex.exp (-2 * Complex.I * t) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_sub, this, mul_one]
  have hn : ‖Complex.exp (-2 * Complex.I * θ)‖ = 1 := by
    have : (-2 * Complex.I * θ) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hfac, norm_mul, hn, one_mul, norm_sub_rev]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul]
  have := arctan_abs t
  have h22 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h22]
  nlinarith [this]

end TDHamSim.QueryOptimal.Dev.Eq13
end

section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.Eq13

open Matrix

theorem conj_diag_inv {ι : Type} [Fintype ι] [DecidableEq ι] (U : Mat ι) (hU1 : U * Uᴴ = 1)
    (hU2 : Uᴴ * U = 1) (d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * Uᴴ)⁻¹ = U * diagonal (fun i => (d i)⁻¹) * Uᴴ := by
  apply Matrix.inv_eq_right_inv
  calc U * diagonal d * Uᴴ * (U * diagonal (fun i => (d i)⁻¹) * Uᴴ)
      = U * diagonal d * (Uᴴ * U) * diagonal (fun i => (d i)⁻¹) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hU2, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℂ) := by
        funext i; exact mul_inv_cancel₀ (hd i)
      rw [this]
      simp [hU1]

theorem main_bound {n : ℕ} (K : Mat (Fin n → Bool)) (α w : ℝ) (hα : 0 < α)
    (hw : 0 < w) (hw1 : w ≤ 1) (hK : K.IsHermitian) (hbound : ‖K‖ ≤ α) :
    ‖cayley α w K - NormedSpace.exp ((-Complex.I * (w / α : ℝ)) • K)‖ ≤ w ^ 3 / 12 := by
  classical
  set Uu : Mat (Fin n → Bool) := (hK.eigenvectorUnitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) with hUu
  have hU1 : Uu * Uuᴴ = 1 := by
    have := Unitary.coe_mul_star_self hK.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU2 : Uuᴴ * Uu = 1 := by
    have := Unitary.coe_star_mul_self hK.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  set ev : (Fin n → Bool) → ℝ := hK.eigenvalues with hev
  have hspec : K = Uu * diagonal (fun i => (ev i : ℂ)) * Uuᴴ := by
    have := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have hunit : IsUnit Uu := ⟨⟨Uu, Uuᴴ, hU1, hU2⟩, rfl⟩
  have hinv : Uu⁻¹ = Uuᴴ := Matrix.inv_eq_right_inv hU1
  have hdiag_conj : ∀ c : ℂ, c • K = Uu * diagonal (fun i => c * (ev i : ℂ)) * Uuᴴ := by
    intro c
    conv_lhs => rw [hspec]
    have : diagonal (fun i => c * (ev i : ℂ)) = c • diagonal (fun i => (ev i : ℂ)) := by
      rw [← diagonal_smul]; rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hone : (1 : Mat (Fin n → Bool)) = Uu * diagonal (fun _ => (1 : ℂ)) * Uuᴴ := by
    rw [diagonal_one, Matrix.mul_one, hU1]
  have hexp : ∀ c : ℂ, NormedSpace.exp (c • K) = Uu * diagonal (fun i => Complex.exp (c * (ev i : ℂ))) * Uuᴴ := by
    intro c
    rw [hdiag_conj c, ← hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, Pi.exp_def]
    simp only [Complex.exp_eq_exp_ℂ]
  set c : ℂ := Complex.I * ((w / (2 * α) : ℝ) : ℂ) with hc
  have hsum : ∀ a b : (Fin n → Bool) → ℂ, Uu * diagonal a * Uuᴴ + Uu * diagonal b * Uuᴴ =
      Uu * diagonal (fun i => a i + b i) * Uuᴴ := by
    intro a b
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  have hdif : ∀ a b : (Fin n → Bool) → ℂ, Uu * diagonal a * Uuᴴ - Uu * diagonal b * Uuᴴ =
      Uu * diagonal (fun i => a i - b i) * Uuᴴ := by
    intro a b
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  have hmul : ∀ a b : (Fin n → Bool) → ℂ, Uu * diagonal a * Uuᴴ * (Uu * diagonal b * Uuᴴ) =
      Uu * diagonal (fun i => a i * b i) * Uuᴴ := by
    intro a b
    calc Uu * diagonal a * Uuᴴ * (Uu * diagonal b * Uuᴴ)
        = Uu * diagonal a * (Uuᴴ * Uu) * diagonal b * Uuᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hU2, Matrix.mul_one, Matrix.mul_assoc Uu, Matrix.diagonal_mul_diagonal]
  have hA : 1 + c • K = Uu * diagonal (fun i => 1 + c * (ev i : ℂ)) * Uuᴴ := by
    rw [hdiag_conj c, hone, hsum]
  have hB : 1 - c • K = Uu * diagonal (fun i => 1 - c * (ev i : ℂ)) * Uuᴴ := by
    rw [hdiag_conj c, hone, hdif]
  have hne : ∀ i, (1 + c * (ev i : ℂ)) ≠ 0 := by
    have hx : ∀ x y : ℝ, (1 + Complex.I * (x : ℂ) * (y : ℂ)) ≠ 0 := by
      intro x y h
      have := congrArg Complex.re h
      simp at this
    intro i
    exact hx _ _
  have hcay : cayley α w K = Uu * diagonal (fun i => (1 - c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹) * Uuᴴ := by
    unfold cayley
    rw [← hc, hA, hB, conj_diag_inv Uu hU1 hU2 _ hne, hmul]
  have hdiff : cayley α w K - NormedSpace.exp ((-Complex.I * ((w / α : ℝ) : ℂ)) • K) =
      Uu * diagonal (fun i => (1 - c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹ -
        Complex.exp ((-Complex.I * ((w / α : ℝ) : ℂ)) * (ev i : ℂ))) * Uuᴴ := by
    rw [hcay, hexp, hdif]
  rw [hdiff]
  have hUn : ‖Uu‖ ≤ 1 := Dev.L12.opNorm_unitary_le Uu ⟨hU2, hU1⟩
  have hUn' : ‖Uuᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
  have hevb : ∀ i, |ev i| ≤ α := by
    intro i
    have hD : Uuᴴ * K * Uu = diagonal (fun i => (ev i : ℂ)) := by
      conv_lhs => rw [hspec]
      calc Uuᴴ * (Uu * diagonal (fun i => (ev i : ℂ)) * Uuᴴ) * Uu
          = (Uuᴴ * Uu) * diagonal (fun i => (ev i : ℂ)) * (Uuᴴ * Uu) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    have h1 : ‖(fun i => (ev i : ℂ))‖ ≤ α := by
      rw [← Matrix.l2_opNorm_diagonal, ← hD]
      calc ‖Uuᴴ * K * Uu‖ ≤ ‖Uuᴴ * K‖ * ‖Uu‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Uuᴴ‖ * ‖K‖) * ‖Uu‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * α) * 1 := by gcongr
        _ = α := by ring
    have h2 := norm_le_pi_norm (fun i => (ev i : ℂ)) i
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    exact h2.trans h1
  have hg : ∀ i, ‖(1 - c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹ -
        Complex.exp ((-Complex.I * ((w / α : ℝ) : ℂ)) * (ev i : ℂ))‖ ≤ w ^ 3 / 12 := by
    intro i
    set t : ℝ := (w / (2 * α)) * ev i with ht
    have e1 : c * (ev i : ℂ) = Complex.I * (t : ℂ) := by
      rw [hc, ht]; push_cast; ring
    have e2 : (-Complex.I * ((w / α : ℝ) : ℂ)) * (ev i : ℂ) = -2 * Complex.I * (t : ℂ) := by
      rw [ht]; push_cast
      have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      field_simp
    rw [e1, e2, ← div_eq_mul_inv]
    refine (cay_scalar t).trans ?_
    have hx0 : 0 ≤ w / (2 * α) := by positivity
    have hta : |t| ≤ w / 2 := by
      rw [ht, abs_mul, abs_of_nonneg hx0]
      calc w / (2 * α) * |ev i| ≤ w / (2 * α) * α := by gcongr; exact hevb i
        _ = w / 2 := by field_simp
    have h3 : |t| ^ 3 ≤ (w / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hta 3
    nlinarith [h3]
  have hfin : ‖diagonal (fun i => (1 - c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹ -
        Complex.exp ((-Complex.I * ((w / α : ℝ) : ℂ)) * (ev i : ℂ)))‖ ≤ w ^ 3 / 12 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hg
  calc _ ≤ ‖Uu * diagonal (fun i => (1 - c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹ -
        Complex.exp ((-Complex.I * ((w / α : ℝ) : ℂ)) * (ev i : ℂ)))‖ * ‖Uuᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Uu‖ * ‖diagonal (fun i => (1 - c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹ -
        Complex.exp ((-Complex.I * ((w / α : ℝ) : ℂ)) * (ev i : ℂ)))‖) * ‖Uuᴴ‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * (w ^ 3 / 12)) * 1 := by gcongr
    _ = w ^ 3 / 12 := by ring

end TDHamSim.QueryOptimal.Dev.Eq13

namespace TDHamSim.QueryOptimal

theorem chk_eq_13 {n : ℕ} (K : Mat (Bits n)) (α w : ℝ) (hα : 0 < α)
    (hw : 0 < w) (hw1 : w ≤ 1) (hK : K.IsHermitian) (hbound : opNorm K ≤ α) :
    opNorm (cayley α w K - NormedSpace.exp ((-Complex.I * (w / α : ℝ)) • K)) ≤ w^3/12 :=
  Dev.Eq13.main_bound K α w hα hw hw1 hK hbound

end TDHamSim.QueryOptimal
end

theorem solution : type_of% @TDHamSim.QueryOptimal.chk_eq_13 := @TDHamSim.QueryOptimal.chk_eq_13
