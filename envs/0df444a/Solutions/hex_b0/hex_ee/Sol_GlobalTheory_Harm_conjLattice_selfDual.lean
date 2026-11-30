-- Prove2me | solution 1 for GlobalTheory.Harm.conjLattice_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:34.884043+00:00
-- url     : https://prove2.me/submissions/46b1471e-ac23-4f3a-809f-e60113fe89fb

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SpanGridPerpVecEqOrbitSpanOfLe
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L1NormRowBlockLeadingMinorProductLe
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_Harm_herm_conjVec
import Theorems.hex_99.hex_0e.Thm_GlobalTheory_DualFamily_herm_one_symm
import Theorems.hex_24.hex_92.Thm_GlobalTheory_DualFamily_isIntegral_cc
import Theorems.hex_0a.hex_0e.Thm_GlobalTheory_TraceDualMin_isIntegral_cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.TB (perpVec)
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.MvPoly GlobalTheory.GridSize
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {Λ : Submodule (𝓞 E) (Fin n → E)}
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.Harm
namespace _root_.GlobalTheory.Harm
theorem _root_.solution (hfg : Λ.FG)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y))
    (hdual : ∀ x, (∀ y ∈ Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y)) → x ∈ Λ) :
    (_root_.GlobalTheory.Harm.conjLattice Λ).FG ∧
      (∀ x ∈ _root_.GlobalTheory.Harm.conjLattice Λ, ∀ y ∈ _root_.GlobalTheory.Harm.conjLattice Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y)) ∧
      ∀ x, (∀ y ∈ _root_.GlobalTheory.Harm.conjLattice Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y)) →
        x ∈ _root_.GlobalTheory.Harm.conjLattice Λ := by
  refine ⟨hfg.map _, ?_, ?_⟩
  · intro x hx y hy
    rw [_root_.GlobalTheory.Harm.mem_conjLattice] at hx hy
    have h := hint _ hy _ hx
    rwa [_root_.GlobalTheory.Harm.herm_conjVec] at h
  · intro x hx
    rw [_root_.GlobalTheory.Harm.mem_conjLattice]
    refine hdual _ fun y hy => ?_
    have hy' : _root_.GlobalTheory.Harm.conjVec E n y ∈ _root_.GlobalTheory.Harm.conjLattice Λ := by
      rw [_root_.GlobalTheory.Harm.mem_conjLattice, _root_.GlobalTheory.Harm.conjVec_conjVec]
      exact hy
    have h := _root_.GlobalTheory.TraceDualMin.isIntegral_cc (hx _ hy')
    rw [← _root_.GlobalTheory.DualFamily.herm_one_symm] at h
    have h2 := _root_.GlobalTheory.Harm.herm_conjVec (E := E) x (_root_.GlobalTheory.Harm.conjVec E n y)
    rw [_root_.GlobalTheory.Harm.conjVec_conjVec] at h2
    rw [h2]
    exact h
end _root_.GlobalTheory.Harm
end GlobalTheory.Harm
