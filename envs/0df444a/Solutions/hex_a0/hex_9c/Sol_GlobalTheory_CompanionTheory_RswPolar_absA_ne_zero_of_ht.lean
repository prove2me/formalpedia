-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RswPolar.absA_ne_zero_of_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:09:55.235049+00:00
-- url     : https://prove2.me/submissions/dbdcd43c-d67b-4d3a-8107-5d1215b950f2

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_54.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaar
import Definitions.hex_de.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarPartIdentity
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswPolar
variable {D : D7} {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.RswPolar
theorem _root_.solution {H : G D n → ℝ≥0} (hH : IsHt H) {q : G D n} (hq : q ∈ P D n)
    {a : GL (Fin n) (AE D)} (ha : blkA (mat q) = a.1) :
    absA D (Matrix.GeneralLinearGroup.det a) ≠ 0 := by
  intro h0
  have h1 := hH.2.1 (q * 1)
  rw [hH.2.2 q hq a ha 1, h0, zero_mul] at h1
  exact lt_irrefl _ h1
end GlobalTheory.CompanionTheory.RswPolar
