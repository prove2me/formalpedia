-- Prove2me | solution 2 for GlobalTheory.RamStepZero.isLinearMap_of_inner
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:30:01.628489+00:00
-- url     : https://prove2.me/submissions/93bbfef5-583a-41d2-b9b9-196ca90d00bd

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_35.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonStepZeroScalarFormsEqPosMulInnerStatement
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsStepZeroScaleNorms
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RamStepZero
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : E → E) (Q : ℝ)
    (h : ∀ x y, inner ℂ (f x) (f y) = (Q : ℂ) * inner ℂ x y) : IsLinearMap ℂ f := by
  constructor
  · intro x y
    have h0 : inner ℂ (f (x + y) - f x - f y) (f (x + y) - f x - f y) = 0 := by
      simp only [inner_sub_left, inner_sub_right, h, inner_add_left, inner_add_right]; ring
    have := inner_self_eq_zero.1 h0
    rw [sub_sub, sub_eq_zero] at this; exact this
  · intro c x
    have h0 : inner ℂ (f (c • x) - c • f x) (f (c • x) - c • f x) = 0 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h]; ring
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
