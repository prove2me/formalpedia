-- Prove2me | solution 1 for PositivityTheory.Xgn.DegreeMultiplicationNorm.quad_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:28.73261+00:00
-- url     : https://prove2.me/submissions/64ee1b74-b811-4af4-b13c-dba989d81291

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
import Theorems.hex_cc.hex_b5.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_quad_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open NumberField
namespace PositivityTheory.Xgn.DegreeMultiplicationNorm
theorem _root_.solution {A P ι : Type*} [AddCommGroup A] [AddCommGroup P] (q : A → P) (h0 : q 0 = 0)
    (hq : ∀ a b, q (a + b) + q (a - b) = 2 • q a + 2 • q b) (S : AddSubmonoid P) (h : P) (hh : h ∈ S)
    (hS : ∀ a, q a ∈ S) (hN : ∀ a, ∃ N : ℕ, N • h - q a ∈ S) (ω : ι → A) (s : Finset ι) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (T : ℕ) (c : ι → ℤ), (∀ i, (c i).natAbs ≤ T) → (C * T ^ 2) • h - q (∑ i ∈ s, c i • ω i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun T c _ => by rw [Finset.sum_empty, h0, sub_zero]; exact S.nsmul_mem hh _⟩
  | insert i s hi ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨N, hN⟩ := hN (ω i)
    refine ⟨2 * N + 2 * C, by omega, fun T c hc => ?_⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hc i) 2)
    rw [Finset.sum_insert hi, eq_sub_of_add_eq (hq _ _), quad_int q h0 hq]
    have e := S.add_mem (S.add_mem (S.nsmul_mem (S.add_mem (S.nsmul_mem hN ((c i).natAbs ^ 2))
      (S.nsmul_mem hh (N * r))) 2) (S.nsmul_mem (ih T c hc) 2)) (hS (c i • ω i - ∑ j ∈ s, c j • ω j))
    rw [hr] at e ⊢
    convert e using 1
    module
end PositivityTheory.Xgn.DegreeMultiplicationNorm
