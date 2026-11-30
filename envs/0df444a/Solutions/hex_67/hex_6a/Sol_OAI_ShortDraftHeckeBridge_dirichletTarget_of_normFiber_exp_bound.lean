-- Prove2me | solution 1 for OAI.ShortDraftHeckeBridge.dirichletTarget_of_normFiber_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:23:50.575675+00:00
-- url     : https://prove2.me/submissions/ceea9900-9bb5-40cb-a591-7f66d2d1029e

import Definitions.hex_6e.hex_99.Def_OAI_NumberTheory_DirichletL_Hecke_NormFiberCharacters
import Definitions.hex_c0.hex_98.Def_OAI_NumberTheory_DirichletL_Hecke_LocalEulerIdentities
import Theorems.hex_ab.hex_b2.Thm_OAI_ShortDraftHeckeBridge_normFiberCoeff_baseChange_eq_pairInverseCoeff
import Theorems.hex_38.hex_4f.Thm_OAI_ShortDraftHeckeBridge_dirichletTarget_of_ideal_base_change


set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open OAI.ShortDraftHeckeBridge
namespace OAI.ShortDraftHeckeBridge
theorem _root_.solution
    (hbound : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (ρ : ℂ), (23 / 24 : ℝ) < ρ.re → ρ.re < 1 →
        ∃ σ : ℝ, 0 < σ ∧ σ < ρ.re ∧
          (fun D : ℝ => normFiberExpSum (baseChangeWeight χ) D⁻¹) =O[atTop]
            (fun D : ℝ => D ^ σ)) :
    ShortDraft.DirichletTarget := by
  apply dirichletTarget_of_ideal_base_change ?_ hbound
  intro q _ χ n hn
  exact normFiberCoeff_baseChange_eq_pairInverseCoeff χ n hn
end OAI.ShortDraftHeckeBridge
