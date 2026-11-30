-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovLift.exists_value_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:20:52.203448+00:00
-- url     : https://prove2.me/submissions/446f7554-a4eb-4a06-bf95-34a6e53dffd5

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Theorems.hex_ac.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_analyticAt_eval
import Theorems.hex_6d.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_notMem_of_eval_ne_zero
import Theorems.hex_64.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_aeval_ne_zero_of_notMem
import Theorems.hex_52.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_eval_ne_zero_of_notMem
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovLift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.CovLift
theorem _root_.solution {A : Type} [Finite A] {x : (Σ k, ι k) → Ω} {b : (Σ k, ι k) → ℂ}
    (hb : b ∈ mcPts (mCoordIdeal x)) (e : A → Ω) (he : ∀ a, RegAt x (mCoordIdeal b) (e a)) :
    ∃ (W : Set ((Σ k, ι k) → ℂ)) (r : A → ((Σ k, ι k) → ℂ) → ℂ), IsOpen W ∧ b ∈ W ∧
      (∀ t t', SameOrbit t' t → t ∈ W → t' ∈ W) ∧ (∀ a, AnalyticOnNhd ℂ (r a) W) ∧
      ∀ a, ∀ t ∈ W, IsValueAt x (e a) t (r a t) ∧ RegAt x (mCoordIdeal t) (e a) := by
  choose d g h hg hh hn heq using he
  have hW : ∀ a, ∀ t ∈ {t : (Σ k, ι k) → ℂ | ∀ a, eval t (map (Int.castRingHom ℂ) (h a)) ≠ 0},
      eval t (map (Int.castRingHom ℂ) (h a)) ≠ 0 := fun a t ht => ht a
  refine ⟨{t | ∀ a, eval t (map (Int.castRingHom ℂ) (h a)) ≠ 0},
    fun a t => eval t (map (Int.castRingHom ℂ) (g a)) / eval t (map (Int.castRingHom ℂ) (h a)), ?_,
    fun a => ValRing.eval_ne_zero_of_notMem (hh a) (hn a), ?_, ?_, ?_⟩
  · rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun a => ?_
    have hc : Continuous fun t : (Σ k, ι k) → ℂ => eval t (map (Int.castRingHom ℂ) (h a)) :=
      continuous_iff_continuousAt.2 fun t => (analyticAt_eval _ t).continuousAt
    exact isOpen_ne_fun hc continuous_const
  · rintro t t' ⟨c, hc, rfl⟩ ht a
    rw [eval_smul_homog (h a) (d a) (hh a) c t]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)) (ht a)
  · intro a t ht
    exact (analyticAt_eval _ t).div (analyticAt_eval _ t) (ht a)
  · intro a t ht
    exact ⟨⟨d a, g a, h a, hg a, hh a, ValRing.aeval_ne_zero_of_notMem hb (hh a) (hn a), heq a, ht a, rfl⟩,
      d a, g a, h a, hg a, hh a, notMem_of_eval_ne_zero (hh a) (ht a), heq a⟩
end GlobalTheory.CompanionTheory.Ar.PB.CovLift
