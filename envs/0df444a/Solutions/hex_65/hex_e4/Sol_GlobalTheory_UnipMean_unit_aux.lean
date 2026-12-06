-- Prove2me | solution 1 for GlobalTheory.UnipMean.unit_aux
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:15.260675+00:00
-- url     : https://prove2.me/submissions/d3b0db6f-a408-422b-88b0-d7114748fef5

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7}
theorem solution {S R : Type*} [CommRing S] [Ring R] [Algebra S R] (h : S) (hh : h + h = 1) (g u q us qs : R)
    (hu : us * g = -(g * u)) (hq : qs * g = g * q) (huu : u * u = -q) (huq : u * q = 0) (hqu : q * u = 0) :
    (1 + us - h • qs) * g * (1 + u - h • q) = g := by
  have hqq : q * q = 0 := by
    have : q * (u * u) = 0 := by rw [← mul_assoc, hqu, zero_mul]
    rwa [huu, mul_neg, neg_eq_zero] at this
  have e1 : (1 + us - h • qs) * g = g * (1 - u - h • q) := by
    rw [sub_mul, add_mul, one_mul, hu, smul_mul_assoc, hq, mul_sub, mul_sub, mul_one, mul_smul_comm]
    abel
  have e2 : (1 - u - h • q) * (1 + u - h • q) = 1 := by
    simp only [sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, huu, huq, hqu,
      hqq, smul_zero, smul_smul]
    linear_combination (norm := module) (-1 : S) • hh • q
  rw [e1, mul_assoc, e2, mul_one]
