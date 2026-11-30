-- Prove2me | solution 2 for NCGchk.sewing_absolute_convergence
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:42:11.340132+00:00
-- url     : https://prove2.me/submissions/810dab99-9216-4245-8041-5d596272466c

import Theorems.hex_25.hex_78.Thm_NullConeGravity_finite_window_hilbert_schmidt_approximation
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.NormNum

open Filter
open scoped ENNReal Topology

private theorem finite_basis_recovery {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : ι → E) (he : Orthonormal ℂ e)
    (htotal : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤) (x : E) :
    Tendsto (fun S : Finset ι => ∑ i ∈ S, inner ℂ (e i) x • e i) atTop (𝓝 x) := by
  let b := HilbertBasis.mk he htotal.ge
  have hb : (b : ι → E) = e := HilbertBasis.coe_mk _ _
  have hnorm : ‖x‖ ^ 2 = ∑' i, ‖inner ℂ (e i) x‖ ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum
      (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (b.repr x)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply, hb] using hlp
  let q : PUnit.{1} × ι → E := fun p => e p.2
  have hq : Orthonormal ℂ q := he.comp (Equiv.punitProd ι) (Equiv.punitProd ι).injective
  let N := fun p => inner ℂ (q p) x
  have hmass : ‖x‖ ^ 2 = ∑' p, ‖N p‖ ^ 2 := by
    rw [hnorm]
    exact ((Equiv.punitProd ι).tsum_eq (fun i => ‖inner ℂ (e i) x‖ ^ 2)).symm
  have h := NullConeGravity.finite_window_hilbert_schmidt_approximation
    (atTop : Filter ℕ) q hq x N (fun _ => N) (fun _ => rfl) hmass
      (fun _ => tendsto_const_nhds)
  have hrect : Tendsto (fun S : Finset ι => ((Finset.univ : Finset PUnit.{1}), S)) atTop atTop := by
    refine tendsto_atTop.2 (fun S => ?_)
    filter_upwards [eventually_ge_atTop S.2] with T hT
    exact ⟨Finset.subset_univ _, hT⟩
  simpa [Function.comp_def, N, q, Finset.sum_product] using h.1.comp hrect

private theorem basis_abs_bound {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ι ℂ E) (x y : E) :
    Summable (fun i => ‖inner ℂ x (b i) * inner ℂ (b i) y‖) ∧
    (∑' i, ‖inner ℂ x (b i) * inner ℂ (b i) y‖) ≤ ‖x‖ * ‖y‖ := by
  have h := lp.tsum_mul_le_mul_norm (by rw [Real.holderConjugate_iff]; norm_num)
    (b.repr x) (b.repr y)
  have hnorm (i : ι) : ‖inner ℂ x (b i) * inner ℂ (b i) y‖ =
      ‖b.repr x i‖ * ‖b.repr y i‖ := by
    rw [norm_mul, b.repr_apply_apply, b.repr_apply_apply, norm_inner_symm (𝕜 := ℂ) x (b i)]
  simpa only [hnorm, LinearIsometryEquiv.norm_map] using h

theorem solution {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : ι → E) (he : Orthonormal ℂ e)
    (htotal : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (U₁ U₂ : E ≃ₗᵢ[ℂ] E) (φ ψ : E) :
    Summable (fun i : ι => ‖inner ℂ φ (U₂ (e i)) * inner ℂ (e i) (U₁ ψ)‖) ∧
    (∑' i : ι, inner ℂ φ (U₂ (e i)) * inner ℂ (e i) (U₁ ψ)) = inner ℂ φ (U₂ (U₁ ψ)) ∧
    (∑' i : ι, ‖inner ℂ φ (U₂ (e i)) * inner ℂ (e i) (U₁ ψ)‖) ≤ ‖φ‖ * ‖ψ‖ := by
  let b := HilbertBasis.mk he htotal.ge
  have hb : (b : ι → E) = e := HilbertBasis.coe_mk _ _
  have move (z : E) : inner ℂ φ (U₂ z) = inner ℂ (U₂.symm φ) z := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using (U₂.symm.inner_map_map φ (U₂ z)).symm
  have habs := basis_abs_bound b (U₂.symm φ) (U₁ ψ)
  simp only [hb, ← move, LinearIsometryEquiv.norm_map] at habs
  have hcont : Continuous (fun z => inner ℂ φ (U₂ z)) :=
    continuous_const.inner U₂.continuous
  have hlim := (hcont.continuousAt (x := U₁ ψ)).tendsto.comp
    (finite_basis_recovery e he htotal (U₁ ψ))
  have hsum : HasSum (fun i : ι => inner ℂ φ (U₂ (e i)) * inner ℂ (e i) (U₁ ψ))
      (inner ℂ φ (U₂ (U₁ ψ))) := by
    simpa [HasSum, Function.comp_def, map_sum, map_smul, inner_sum, inner_smul_right, mul_comm] using hlim
  exact ⟨habs.1, hsum.tsum_eq, habs.2⟩
