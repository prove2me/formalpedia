-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbExist.kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:23.792375+00:00
-- url     : https://prove2.me/submissions/d366e74e-5e9a-46b8-8323-f91921b2e1d3

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_07.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestAlg
import Definitions.hex_d9.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbscissaConvergenceIdentity
import Definitions.hex_fc.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinedBlockFormula
import Definitions.hex_08.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousThetaKernelComponents
import Definitions.hex_f8.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IpSmulRight
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulInvSub
import Definitions.hex_27.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIpFst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbExist
variable {D : D7} {a n r t : ℕ}
namespace GlobalTheory.CompanionTheory.OrbExist
theorem _root_.solution (A : ℝ≥0) (hA : A ≠ 0) (N r t : ℕ) (hN : N = r + 2 * t) : (A⁻¹) ^ N * ((A⁻¹)⁻¹) ^ t = (A⁻¹) ^ (r + t) := by
  subst hN
  rw [inv_inv, two_mul, ← add_assoc, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hA, one_pow, mul_one]
end GlobalTheory.CompanionTheory.OrbExist
