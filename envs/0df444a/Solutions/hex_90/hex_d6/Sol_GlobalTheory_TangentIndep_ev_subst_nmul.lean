-- Prove2me | solution 1 for GlobalTheory.TangentIndep.ev_subst_nmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:58:21.510485+00:00
-- url     : https://prove2.me/submissions/04fd6b8d-9520-492b-8392-100ffdb92d16

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_3e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegral
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySum
import Definitions.hex_a1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNat
import Definitions.hex_b5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapAlgebraMapPowerSeriesEvalTwoGroups
import Definitions.hex_fd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfForallConstantCoeffZero
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsMemIdeal
import Definitions.hex_4c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvMemIdealSmulAddP
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegree
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApply
import Definitions.hex_41.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCoordsNonunit
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_EvMul_ev_subst_nmul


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
open GlobalTheory GlobalTheory.TangentIndep
namespace GlobalTheory.TangentIndep
theorem _root_.solution (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n k : ℕ) (h : MvPowerSeries (Fin d) O) :
    c.ev n (subst (nmul c.μ k) h) = PDiv.mulBy O (G.A n) k (c.ev n h) := _root_.GlobalTheory.EvMul.ev_subst_nmul p O G d c n k h
end GlobalTheory.TangentIndep
