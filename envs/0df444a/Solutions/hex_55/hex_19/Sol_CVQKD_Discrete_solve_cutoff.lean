-- Prove2me | solution 1 for CVQKD.Discrete.solve_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:26.031264+00:00
-- url     : https://prove2.me/submissions/afc6672b-12b4-410c-84f4-fd97b43174fc

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_a6.hex_73.Thm_CVQKD_Discrete_cutoff_coercivity
import Theorems.hex_ba.hex_e5.Thm_CVQKD_Operator_truncatedOperator_cutoff_commutation

noncomputable section

section
/-! Exact synthesis of the canonical vector via the inverse of the finite
cutoff restriction of the full coherent mixture. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

open CVQKD.Invariant CVQKD.TraceClass
variable {n K : ℕ} {η : ℝ}

private theorem cutoff_stable (hn : 4 ≤ n) (hη : η < 1) {v : PhysicalSpace n}
    (hv : v ∈ pairCutoff n K) : truncatedOperator n η v ∈ pairCutoff n K := by
  apply (pairCutoff n K).starProjection_eq_self_iff.mp
  change (pairCutoffProjection n K).comp (truncatedOperator n η) v = _
  rw [← truncatedOperator_cutoff_commutation n hn K hη, ContinuousLinearMap.comp_apply,
    pairCutoffProjection, (pairCutoff n K).starProjection_eq_self_iff.mpr hv]
end CVQKD.Discrete
end

/-! Exact synthesis of the canonical vector via the inverse of the finite
cutoff restriction of the full coherent mixture. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
open CVQKD.Invariant CVQKD.TraceClass
variable {n K : ℕ} {η : ℝ}

theorem solution (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n K η < 1)
    {ψ : PhysicalSpace n} (hψ : ψ ∈ pairCutoff n K) :
    ∃ v ∈ pairCutoff n K, truncatedOperator n η v = ψ := by
  let A : pairCutoff n K →ₗ[ℂ] pairCutoff n K :=
    (truncatedOperator n η).toLinearMap.restrict (fun _ hx => cutoff_stable hn h1 hx)
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have hz : truncatedOperator n η v.val = 0 := congrArg Subtype.val hv
    have he := cutoff_coercivity hn h0 h1 v.property
    rw [hz, inner_zero_right, Complex.zero_re] at he
    have hn' := nonpos_of_mul_nonpos_right he (sub_pos.mpr herr)
    apply Subtype.ext
    simpa using le_antisymm hn' (sq_nonneg _)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (⟨ψ,hψ⟩ : pairCutoff n K)
  exact ⟨v, v.property, congrArg Subtype.val hv⟩
