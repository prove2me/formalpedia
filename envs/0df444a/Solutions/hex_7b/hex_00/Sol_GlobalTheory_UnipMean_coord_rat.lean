-- Prove2me | solution 1 for GlobalTheory.UnipMean.coord_rat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:58:37.316651+00:00
-- url     : https://prove2.me/submissions/d4d0839b-9318-4bae-91d6-9ffd988628c1

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_09.hex_c0.Thm_GlobalTheory_MixModel_ratMx_one
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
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
    (M : Matrix (Fin s) (Fin V.rank) D.host.E) (B : Matrix (Fin V.rank) (Fin k) D.host.E) (γ : NI V C)
    (hγ : γ ∈ NIQ V C) : coord V M B γ ∈ ratMx D s k := by
  have h := (GlobalTheory.MixModel.mem_GQ_iff V (γ : GA D V)).1 hγ
  have h1 : mt V γ - 1 ∈ GlobalTheory.MixModel.ratMx D V.rank V.rank := sub_mem h GlobalTheory.MixModel.ratMx_one
  exact GlobalTheory.MixModel.ratMx_mul (GlobalTheory.MixModel.ratMx_mul (GlobalTheory.MixModel.rat_mem M) h1) (GlobalTheory.MixModel.rat_mem B)
