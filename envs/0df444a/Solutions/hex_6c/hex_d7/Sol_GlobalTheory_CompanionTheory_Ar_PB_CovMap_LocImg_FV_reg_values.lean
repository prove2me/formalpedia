-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV.reg_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:17:16.516566+00:00
-- url     : https://prove2.me/submissions/bca82168-91c8-4c1a-b0d2-9503b5bae89b

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_df.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBlkCover
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_71.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactorStatement
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_reg_minor
import Theorems.hex_cd.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_reg_mul
import Theorems.hex_47.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_reg_sum
import Theorems.hex_5e.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_regAt_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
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
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV
variable {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] {Ω₂ : Type} [Field Ω₂]
  {x₂ : (Σ k, ι₂ k) → Ω₂} {zb : (Σ k, ι₂ k) → ℂ}
namespace GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV
theorem _root_.solution (hz : zb ∈ mcPts (mCoordIdeal x₂)) {N j : ℕ} (i : Fin N) {μ : Type} [Fintype μ]
    (U₁ U₂ : μ → Finset (Fin N) → Ω₂) (V : μ → Ω₂) (A : Matrix (Fin N) (Fin N) Ω₂) (r : Ω₂)
    (I₀ : Finset (Fin N)) (hI₀ : IsStepRows N j i I₀)
    (hU₁ : ∀ m I, RegAt x₂ (mCoordIdeal zb) (U₁ m I)) (hU₂ : ∀ m I, RegAt x₂ (mCoordIdeal zb) (U₂ m I))
    (hV : ∀ m, RegAt x₂ (mCoordIdeal zb) (V m)) (hA : ∀ a b, RegAt x₂ (mCoordIdeal zb) (A a b))
    (hrel : ∀ m I', IsStepRows N j i I' → ∑ I, U₁ m I * minorIJ A I I' = r * U₂ m I')
    (hinv : ∑ m, V m * U₂ m I₀ = 1) :
    RegAt x₂ (mCoordIdeal zb) r ∧ ∀ m I', IsStepRows N j i I' →
      ∑ I, valAt x₂ (U₁ m I) zb * minorIJ (valMat x₂ zb A) I I' = valAt x₂ r zb * valAt x₂ (U₂ m I') zb := by
  have hsum : ∀ m I', RegAt x₂ (mCoordIdeal zb) (∑ I, U₁ m I * minorIJ A I I') ∧
      valAt x₂ (∑ I, U₁ m I * minorIJ A I I') zb =
        ∑ I, valAt x₂ (U₁ m I) zb * minorIJ (valMat x₂ zb A) I I' := fun m I' => by
    obtain ⟨h1, h2⟩ := reg_sum hz Finset.univ (fun I => U₁ m I * minorIJ A I I') fun I _ =>
      ValRing.regAt_mul (hU₁ m I) (reg_minor hz hA I I').1
    refine ⟨h1, h2.trans (Finset.sum_congr rfl fun I _ => ?_)⟩
    rw [(reg_mul hz (hU₁ m I) (reg_minor hz hA I I').1).2, (reg_minor hz hA I I').2]
  have hr : RegAt x₂ (mCoordIdeal zb) r := by
    have e : r = ∑ m, V m * ∑ I, U₁ m I * minorIJ A I I₀ := by
      simp only [hrel _ I₀ hI₀]
      calc r = r * ∑ m, V m * U₂ m I₀ := by rw [hinv, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    exact (reg_sum hz _ _ fun m _ => ValRing.regAt_mul (hV m) (hsum m I₀).1).1
  refine ⟨hr, fun m I' hI' => ?_⟩
  rw [← (hsum m I').2, hrel m I' hI']
  exact (reg_mul hz hr (hU₂ m I')).2
end GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV
