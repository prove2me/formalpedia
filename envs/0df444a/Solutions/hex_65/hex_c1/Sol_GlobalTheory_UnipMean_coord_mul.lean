-- Prove2me | solution 1 for GlobalTheory.UnipMean.coord_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:48.202501+00:00
-- url     : https://prove2.me/submissions/30197708-7b33-4b3d-b104-a586193e758c

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_84.hex_b3.Thm_GlobalTheory_UnipMean_mem_NI_prop
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_UnipMean_mul_sub_one_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (V : HSp D) {r s k : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E)
    (M : Matrix (Fin s) (Fin V.rank) D.host.E) (B : Matrix (Fin V.rank) (Fin k) D.host.E)
    (hB : adj D C * V.gram * B = 0) (x y : NI V C) :
    coord V M B ((x * y : NI V C) : GA D V) = coord V M B x + coord V M B y := by
  obtain ⟨hx1, -⟩ := mem_NI_prop V C B hB x.2
  obtain ⟨-, Yy, hy2⟩ := mem_NI_prop V C B hB y.2
  have e : mt V ((x * y : NI V C) : GA D V) - 1 =
      (mt V x - 1) * (mt V y - 1) + (mt V x - 1) + (mt V y - 1) := by
    rw [Subgroup.coe_mul, GlobalTheory.MixModel.mt_mul]; exact mul_sub_one_eq _ _
  simp only [coord]
  rw [e, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc _ ((mt V x - 1) * _),
    Matrix.mul_assoc (mt V x - 1), hy2, ← Matrix.mul_assoc (mt V x - 1), hx1, Matrix.zero_mul, Matrix.mul_zero,
    zero_add]
