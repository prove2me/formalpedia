-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.borel_tup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:40:45.270732+00:00
-- url     : https://prove2.me/submissions/059bde92-0a89-4d8d-8104-3907e0b374a7

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_2d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
import Theorems.hex_77.hex_2f.Thm_Formalism_IndefR_Eqv_ae_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND
variable {D : D7} {m r : ℕ}
namespace GlobalTheory.CompanionTheory.SiegelND
theorem _root_.solution : BorelSpace (Fin r → Fin m → AE D) := by
  obtain ⟨-, -, -, i4, i5⟩ := Formalism.IndefR.Eqv.ae_facts D
  haveI : BorelSpace (Fin m → AE D) := Pi.borelSpace
  exact Pi.borelSpace
end GlobalTheory.CompanionTheory.SiegelND
