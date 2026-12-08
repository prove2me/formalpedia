-- Prove2me | solution 3 for GlobalTheory.LiftLaw.coeff_cmap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:39:03.663356+00:00
-- url     : https://prove2.me/submissions/4e1a35be-6c1a-4448-a9af-c4acca4b1b42

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_6b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSinglePair
import Definitions.hex_de.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumElimPowerSeriesSwapVariableGroups
import Definitions.hex_e2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLiftOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftLaw
theorem solution {σ R S : Type} [CommRing R] [CommRing S] (g : R → S) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (cmap g f) = g (coeff α f) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold cmap; first | rfl | omega | ring | norm_num | simp_all | grind)
