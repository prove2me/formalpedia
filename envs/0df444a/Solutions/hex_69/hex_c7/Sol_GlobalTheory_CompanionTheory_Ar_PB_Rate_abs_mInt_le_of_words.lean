-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Rate.abs_mInt_le_of_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:08.211847+00:00
-- url     : https://prove2.me/submissions/e8164a9e-364e-4935-8783-1a49ab75c699

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_b9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereRegularizationLogLogBound
import Theorems.hex_13.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_Rate_update_add
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Rate
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.PB.Rate
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (P : Fin e → LocPot X)
    (Θ : LocPot X) (hP : ∀ i, IsPotential A (P i)) (hΘ : IsPotential A Θ) (g : X → ℝ)
    (hg : Continuous g) (B : ℝ)
    (hB : ∀ T : Finset (Fin e), |mInt A (fun i => if i ∈ T then P i + Θ else Θ) g| ≤ B) :
    |mInt A P g| ≤ 2 ^ e * B := by
  classical
  have key : ∀ D T : Finset (Fin e),
      |mInt A (fun k => if k ∈ D then P k else if k ∈ T then P k + Θ else Θ) g| ≤ 2 ^ D.card * B := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro T; simpa using hB T
    | insert i D hi ih =>
      intro T
      have hF : ∀ k, IsPotential A
          ((fun k => if k ∈ D then P k else if k ∈ T then P k + Θ else Θ) k) := by
        intro k
        dsimp only
        split_ifs
        · exact hP k
        · exact isPotentialAdd A _ _ (hP k) hΘ
        · exact hΘ
      have e1 : (fun k => if k ∈ insert i D then P k else if k ∈ T then P k + Θ else Θ) =
          Function.update (fun k => if k ∈ D then P k else if k ∈ T then P k + Θ else Θ) i (P i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, Finset.mem_insert, hk]
      have e2 : (fun k => if k ∈ D then P k else if k ∈ insert i T then P k + Θ else Θ) =
          Function.update (fun k => if k ∈ D then P k else if k ∈ T then P k + Θ else Θ) i (P i + Θ) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [Function.update_of_ne hk, Finset.mem_insert, hk]
      have e3 : (fun k => if k ∈ D then P k else if k ∈ T.erase i then P k + Θ else Θ) =
          Function.update (fun k => if k ∈ D then P k else if k ∈ T then P k + Θ else Θ) i Θ := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [Function.update_of_ne hk, Finset.mem_erase, hk]
      have hadd := update_add A _ i (P i) Θ hF (hP i) hΘ g hg
      rw [← e1, ← e2, ← e3] at hadd
      have h1 := ih (insert i T)
      have h2 := ih (T.erase i)
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      have hEq : mInt A (fun k => if k ∈ insert i D then P k else if k ∈ T then P k + Θ else Θ) g =
          mInt A (fun k => if k ∈ D then P k else if k ∈ insert i T then P k + Θ else Θ) g -
            mInt A (fun k => if k ∈ D then P k else if k ∈ T.erase i then P k + Θ else Θ) g := by
        linarith
      rw [hEq]
      refine (abs_sub _ _).trans ?_
      linarith
  have := key Finset.univ ∅
  simpa using this
end GlobalTheory.CompanionTheory.Ar.PB.Rate
