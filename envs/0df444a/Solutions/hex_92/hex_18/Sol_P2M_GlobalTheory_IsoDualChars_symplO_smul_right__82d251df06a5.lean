-- Prove2me | solution 1 for P2M_GlobalTheory_IsoDualChars_symplO_smul_right__82d251df06a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:24:43.015385+00:00
-- url     : https://prove2.me/submissions/abd51451-b3e3-4f55-99eb-38fc2023a0a9

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_44.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomSpaceDualIsotropicMiddleDecompositionStatement
import Definitions.hex_e6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicDualMiddlePartsSymplecticOrthogonalStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicPartRationalCharactersAdelicMatrices
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_FinTranslate_symplOH_smul_right
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IsoDualChars
variable {D : D7}
namespace GlobalTheory.IsoDualChars
theorem _root_.solution (S T : HSp D) (c : AF D.host.F) (x y : WO S T) :
    symplO S T x (c • y) = c * symplO S T x y := by
  rw [← GlobalTheory.SplitScalar.symplOH_add_self, ← GlobalTheory.SplitScalar.symplOH_add_self,
    GlobalTheory.FinTranslate.symplOH_smul_right, mul_add]
end GlobalTheory.IsoDualChars
