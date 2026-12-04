-- Prove2me | solution 1 for PiNormality.ClearedMinor.cleared_det_exists
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:32:53.33748+00:00
-- url     : https://prove2.me/submissions/ec66e86e-2f55-4e0e-b795-ff47ccf6cbf9

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_b1.hex_14.Thm_PiNormality_ClearedMinor_selectedMinor_row_decomposition
import Theorems.hex_9f.hex_90.Thm_PiOrbit_Determinant_weight_budget
/-! A common integer-power divisor survives a multilinear expansion of the rows
of a determinant. The base need not be prime. -/
open Finset Matrix

namespace PiOrbit.Determinant

theorem shared_power_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J]
    (b : R) (L : ℕ) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (hL : ∀ f : I → J, Function.Injective f → L ≤ ∑ i, e i (f i)) :
    b ^ L ∣ Matrix.det (fun i => ∑ j, (b ^ e i j * c i j) • v j) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  change b^L ∣ D.toMultilinearMap (fun i => ∑ j, (b ^ e i j * c i j) • v j)
  rw [D.toMultilinearMap.map_sum]
  refine Finset.dvd_sum (fun f _ => ?_)
  change b ^ L ∣ D (fun i => (b^e i (f i) * c i (f i)) • v (f i))
  rw [D.map_smul_univ, smul_eq_mul]
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow b (hL f hf)) _) _
  · obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hf
    have H : D (fun i => v (f i)) = 0 :=
      D.map_eq_zero_of_eq _ (congrArg v hik) hne
    simp [H]



theorem capacity_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b : R) (A : ℕ) (cost : J → ℕ) (offset : I → ℕ)
    (c : I → J → R) (v : J → I → R) (bad : Finset J)
    (hbad : ∀ j ∉ bad, A ≤ cost j) :
    b^((Fintype.card I - bad.card) * A - ∑ i, offset i) ∣
      Matrix.det (fun i => ∑ j, (b ^ (cost j - offset i) * c i j) • v j) :=
  shared_power_dvd_det b _ _ c v (weight_budget cost offset A bad hbad)



end PiOrbit.Determinant
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedMinor
open PiNormality.ClearedMinor
theorem solution {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t) :
    ∃ z : GaussianInt, (clearedMatrix (F := F) p q selection).det =
      ((b : ℂ) ^ ((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset n ρ)) * (z : ℂ) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let J := Label K (logWeights q) w0 H
  obtain ⟨hc, hv, hrows⟩ := selectedMinor_row_decomposition (F := F) p b hb n q hqn hq hw0 selection
  let c (ρ : I) (t : J) : GaussianInt := ((hc ρ t).choose : ℤ)
  let v (t : J) (σ : I) : GaussianInt := (hv t σ).choose
  let B : Matrix I I GaussianInt :=
    fun ρ => ∑ t : J, ((b : GaussianInt) ^ (labelCost n t - rowOffset n ρ) * c ρ t) • v t
  have hce (ρ : I) (t : J) : GaussianInt.toComplex (c ρ t) = labelScalar (F := F) q ρ t := by
    simpa [c] using (hc ρ t).choose_spec
  have hve (t : J) (σ : I) : GaussianInt.toComplex (v t σ) = labelVector p selection t σ :=
    (hv t σ).choose_spec
  have he (ρ σ : I) : GaussianInt.toComplex (B ρ σ) =
      clearedMatrix (F := F) p q selection ρ σ := by
    simpa only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_pow, map_natCast, hce, hve] using (hrows ρ σ).symm
  have hmatrix : B.map GaussianInt.toComplex = clearedMatrix (F := F) p q selection :=
    Matrix.ext he
  obtain ⟨z, hz⟩ := PiOrbit.Determinant.capacity_dvd_det (b : GaussianInt) A
    (labelCost n : J → ℕ) (rowOffset n : I → ℕ) c v bad hbad
  refine ⟨z, ?_⟩
  rw [← hmatrix]
  change (GaussianInt.toComplex.mapMatrix B).det = _
  rw [← RingHom.map_det]
  change B.det = _ at hz
  rw [hz, map_mul, map_pow, map_natCast]
