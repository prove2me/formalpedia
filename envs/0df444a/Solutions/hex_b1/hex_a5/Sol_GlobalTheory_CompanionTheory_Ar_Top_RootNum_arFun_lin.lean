-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.RootNum.arFun_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:35:01.691239+00:00
-- url     : https://prove2.me/submissions/9538c873-72f7-410f-ac32-866a557c2a1b

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_7a.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_smooth_line
import Theorems.hex_14.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_linA_eq
import Theorems.hex_ee.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_arFun_monomial
import Theorems.hex_14.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_prod_cS
import Theorems.hex_c8.hex_c9.Thm_GlobalTheory_T_functional_product_linear_forms
import Theorems.hex_96.hex_aa.Thm_GlobalTheory_T_monomial_lines_permutation
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.RootNum
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
variable (M : RootModel Ψ N) (II : IntersectionSystem)
namespace GlobalTheory.CompanionTheory.Ar.Top.RootNum
theorem _root_.solution (hII : IsFullIntersectionSystem II) (lam : Wt Ψ N) (s t : ℝ) :
    M.arFun II t (linA lam s ^ (dimFl Ψ N + 1)) =
      (∑ w : Fin (dimFl Ψ N + 1) → Option (Ψ × Fin N), (∏ k, M.coef lam s (w k)) *
        II M.K M.ι M.P (dimFl Ψ N + 1) (fun r => M.line t (w r))) / M.δ := by
  have hk : (M.kA : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.kA_pos.ne'
  have hd : (M.δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.δ_pos.ne'
  have e : linA lam s ^ (dimFl Ψ N + 1) =
      ∏ _k : Fin (dimFl Ψ N + 1), ∑ j, C (cS lam s j) * X j := by
    rw [linA_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e]
  have h1 := GlobalTheory.T.functional_product_linear_forms (Option (Ψ × Fin N)) (dimFl Ψ N + 1) (M.arFun II t)
    (fun _ => cS lam s)
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨hdeg, σ, -, hii⟩ := GlobalTheory.T.monomial_lines_permutation II hII.1 M.K M.ι M.P (dimFl Ψ N + 1)
    (Option (Ψ × Fin N)) (M.line t) w M.arith (smooth_line M t)
  rw [arFun_monomial, RootModel.arMono, if_pos hdeg, hii, prod_cS M lam s w]
  have hp : ((M.kA : ℝ) ^ ((∑ k, Finsupp.single (w k) 1 : Option (Ψ × Fin N) →₀ ℕ) none)) ≠ 0 :=
    pow_ne_zero _ hk
  field_simp
end GlobalTheory.CompanionTheory.Ar.Top.RootNum
