-- Prove2me | solution 1 for GlobalTheory.exists_finite_net_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:24:59.085199+00:00
-- url     : https://prove2.me/submissions/40c29072-ee49-4e32-b5e8-b6c3dd09f6f1

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetMeetingFibres
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstRaisingMemEquivariant
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Theorems.hex_9b.hex_e8.Thm_GlobalTheory_exists_finite_net
import Theorems.hex_1b.hex_e5.Thm_GlobalTheory_exists_cuspData_rank_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open Matrix hiding gram
open scoped ComplexConjugate
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open FiniteNet
open ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries (E4)
namespace GlobalTheory
theorem _root_.solution : ∃ (X : DataX E4 1) (la : Wt X.Ψ 1) (P : Frame X.Ψ 1 → ℂ)
    (N : Finset (Frame X.Ψ 1)), P ∈ X.SS la ∧ la ≠ 0 ∧ (∃ x ∈ X.dom, P x ≠ 0) ∧ N.Nonempty ∧
    (∀ y ∈ N, y ∈ X.dom) ∧
    ∀ Q ∈ X.SS la, ∀ x ∈ X.dom, ∃ y ∈ N, X.pnorm la Q x ≤ 4 * X.pnorm la Q y := by
  obtain ⟨X, la, P, M, hP, hla, hx, hM, -, hT⟩ := exists_cuspData_rank_one
  obtain ⟨N, h1, h2, h3, -⟩ := exists_finite_net X la M (max 1 (∑ τ, X.spread la τ)) hM
    (le_max_right _ _) (lt_of_lt_of_le one_pos (le_max_left _ _)) hT
  exact ⟨X, la, P, N, hP, hla, hx, h1, h2, h3⟩
end GlobalTheory
