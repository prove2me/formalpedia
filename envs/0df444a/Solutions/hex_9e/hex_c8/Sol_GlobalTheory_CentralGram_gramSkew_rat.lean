-- Prove2me | solution 1 for GlobalTheory.CentralGram.gramSkew_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:35:17.703238+00:00
-- url     : https://prove2.me/submissions/6d21e6f4-6040-4fbe-a837-c410e520d3ac

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_a5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelCentralTermsGramIdentitiesStatement
import Definitions.hex_a8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SkewHermitianTracePairingStandardCharacterPerfecStatement
import Definitions.hex_8d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelCentralTermsViaGramMatrices
import Theorems.hex_5d.hex_be.Thm_GlobalTheory_MixModel_rat_conjTranspose
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.rat_smul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.CentralGram
variable {D : D7}
namespace GlobalTheory.CentralGram
theorem _root_.solution (T : HSp D) {ρ : ℕ} (X : Matrix (Fin T.rank) (Fin ρ) D.host.E) :
    GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.gramSkew T (rat X) = rat (gramE T X) := by
  rw [GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.gramSkew, ← rat_conjTranspose, gA, ← rat_mul, ← rat_mul, ← map_neg (incA D), gramE, rat_smul]
  rfl
end GlobalTheory.CentralGram
