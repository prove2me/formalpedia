-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.schatten_column_support
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T23:21:38.555241+00:00
-- url     : https://prove2.me/submissions/e985edbe-e26f-40b3-8f4c-a018ae175926

import Definitions.hex_75.hex_e3.Def_HlawkaSchatten_SchattenNorm
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
/-! The Schatten norm for p ≥ 2 as a maximum over orthonormal bases. -/

namespace HlawkaSchatten.SchattenSharpness

open scoped RealInnerProductSpace

private theorem singular_power_sum_fin (p : ℝ) (hp : 0 < p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) :
    singularValuePowerSum p T =
      ∑ i : Fin (Module.finrank ℝ H), T.singularValues i ^ p := by
  unfold singularValuePowerSum
  rw [T.support_singularValues]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range
    (fun i : ℕ => T.singularValues i ^ p) (Module.finrank ℝ H)).symm
  apply Finset.sum_subset (Finset.range_mono T.finrank_range_le)
  intro i _ hi
  rw [T.singularValues_eq_zero_iff_le_finrank_range.mpr
    (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))), Real.zero_rpow hp.ne']

private theorem gram_expansion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) (x : H) :
    ‖T x‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ H),
      ⟪T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i, x⟫ ^ 2 *
      T.singularValues i ^ 2 := by
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have h := T.isSymmetric_adjoint_comp_self
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← e.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪x, e i⟫ * ⟪e i, (T.adjoint.comp T) x⟫ =
    ⟪e i, x⟫ ^ 2 * T.singularValues i ^ 2
  rw [← h (e i) x, show T.adjoint.comp T (e i) =
    (h.eigenvalues rfl i) • e i from h.apply_eigenvectorBasis rfl i,
    T.sq_singularValues_fin rfl, real_inner_smul_left, real_inner_comm x (e i)]
  ring

private theorem rpow_half_of_sq {s : ℝ} (hs : 0 ≤ s) (p : ℝ) :
    (s ^ 2) ^ (p/2) = s ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul hs, show (2:ℝ)*(p/2) = p by ring]

/-- In any orthonormal basis, the column p-norm is bounded by the Schatten p-norm. -/
theorem schatten_onb_le (p : ℝ) (hp : 2 ≤ p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) :
    (∑ i, ‖T (b i)‖ ^ p) ^ (1 / p) ≤ schattenPNorm p T := by
  have hpos : 0 < p := by linarith
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let w := fun i j => ⟪e j, b i⟫ ^ 2
  have rows (i) : ∑ j, w i j = 1 := by simp [w, e.sum_sq_inner_right]
  have cols (j) : ∑ i, w i j = 1 := by simp [w, b.sum_sq_inner_left]
  have point (i) : ‖T (b i)‖ ^ p ≤ ∑ j, w i j * T.singularValues j ^ p := by
    have jensen := (convexOn_rpow (show 1 ≤ p/2 by linarith)).map_sum_le
      (p := fun j : Fin (Module.finrank ℝ H) => T.singularValues j ^ 2)
      (fun j _ => show 0 ≤ w i j from sq_nonneg _) (rows i)
      (fun j _ => Set.mem_Ici.mpr (sq_nonneg (T.singularValues j)))
    rw [← rpow_half_of_sq (norm_nonneg _) p, gram_expansion]
    simpa only [smul_eq_mul, rpow_half_of_sq (T.singularValues_nonneg _) p] using jensen
  unfold schattenPNorm
  rw [singular_power_sum_fin p hpos]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    ((Finset.sum_le_sum fun i _ => point i).trans_eq ?_) (one_div_pos.mpr hpos).le
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, cols, one_mul]

/-- The eigenbasis of the domain Gram operator attains the bound. -/
theorem exists_schatten_onb (p : ℝ) (hp : 2 ≤ p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H,
      (∑ i, ‖T (b i)‖ ^ p) ^ (1 / p) = schattenPNorm p T := by
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  refine ⟨e, ?_⟩
  unfold schattenPNorm
  rw [singular_power_sum_fin p (by linarith)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : ‖T (e i)‖ ^ 2 = T.singularValues i ^ 2 := by
    rw [gram_expansion]
    change (∑ j, ⟪e j, e i⟫ ^ 2 * T.singularValues j ^ 2) = _
    simp [e.inner_eq_ite]
  rw [← rpow_half_of_sq (norm_nonneg _) p, h, rpow_half_of_sq (T.singularValues_nonneg _) p]

end HlawkaSchatten.SchattenSharpness

open HlawkaSchatten HlawkaSchatten.SchattenSharpness

theorem solution
    (p : ℝ) (hp : 2 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    (∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) (X : H →ₗ[ℝ] H),
        (∑ i, ‖X (b i)‖ ^ p) ^ (1 / p) ≤ schattenPNorm p X) ∧
    (∀ T : H →ₗ[ℝ] H, ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
      (f : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ),
        (∀ X, f X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1 / p)) ∧ f T = schattenPNorm p T) := by
  refine ⟨fun b X => schatten_onb_le p hp X b, ?_⟩
  intro T
  obtain ⟨b,hb⟩ := exists_schatten_onb p hp T
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  let h1 : Fact (1 ≤ q) := ⟨by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  let L : (H →ₗ[ℝ] H) →ₗ[ℝ] PiLp q (fun _ : Fin (Module.finrank ℝ H) => H) :=
    (WithLp.linearEquiv q ℝ (Fin (Module.finrank ℝ H) → H)).symm.toLinearMap.comp
      (LinearMap.pi (fun i => LinearMap.applyₗ (R := ℝ) (M₂ := H) (b i)))
  have normL (X : H →ₗ[ℝ] H) : ‖L X‖ = (∑ i, ‖X (b i)‖ ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum (show 0 < q.toReal by rwa [hq]), hq]
    rfl
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (L T)
  refine ⟨b, g.toLinearMap.comp L, ?_, ?_⟩
  · intro X
    change g (L X) ≤ _
    rw [← normL]
    calc
      _ ≤ ‖g (L X)‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖L X‖ := g.le_opNorm _
      _ ≤ ‖L X‖ := mul_le_of_le_one_left (norm_nonneg _) hg
  · change g (L T) = _
    rw [he, normL, hb]
    rfl
