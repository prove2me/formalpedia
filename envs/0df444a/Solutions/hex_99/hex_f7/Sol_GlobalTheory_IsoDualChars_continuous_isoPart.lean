-- Prove2me | solution 1 for GlobalTheory.IsoDualChars.continuous_isoPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:12.836699+00:00
-- url     : https://prove2.me/submissions/0c799416-6c57-489e-9bf4-0374f7041b62

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_44.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomSpaceDualIsotropicMiddleDecompositionStatement
import Definitions.hex_e6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicDualMiddlePartsSymplecticOrthogonalStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicPartRationalCharactersAdelicMatrices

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
theorem _root_.solution (V W : HSp D) {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) :
    Continuous fun y : Mx D W.rank r => isoPart V W C y := by
  unfold isoPart
  exact continuous_id.matrix_mul continuous_const
end GlobalTheory.IsoDualChars
