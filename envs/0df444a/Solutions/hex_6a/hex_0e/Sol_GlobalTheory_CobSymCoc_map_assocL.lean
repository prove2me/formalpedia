-- Prove2me | solution 1 for GlobalTheory.CobSymCoc.map_assocL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:53:21.708037+00:00
-- url     : https://prove2.me/submissions/92262c87-b7b0-4b50-ab85-82092482595e

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_cc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubInStatement
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleMod
import Theorems.hex_00.hex_83.Thm_GlobalTheory_CobSymCoc_map_op
import Theorems.hex_3f.hex_e2.Thm_GlobalTheory_CobSymCoc_map_threeGroupsFirstVariables
import Theorems.hex_96.hex_10.Thm_GlobalTheory_CobSymCoc_map_threeGroupsSecondVariables
import Theorems.hex_4a.hex_5d.Thm_GlobalTheory_CobSymCoc_map_threeGroupsThirdVariables
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_48.hex_23.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsFirstVariables
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsSecondVariables
import Theorems.hex_93.hex_b9.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsThirdVariables
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_Katz_CobCob_op_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory
open GlobalTheory.CobSymCoc
open GlobalTheory.Katz.CobCob
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}
namespace GlobalTheory.CobSymCoc
theorem _root_.solution (φ : R →+* S) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (h : ∀ i, constantCoeff (μ i) = 0) :
    (fun i => map φ (op μ x1 (op μ x2 x3) i)) =
      op (fun j => map φ (μ j)) x1 (op (fun j => map φ (μ j)) x2 x3) := by
  funext i
  rw [map_op φ μ constantCoeff_threeGroupsFirstVariables (op_const h constantCoeff_threeGroupsSecondVariables constantCoeff_threeGroupsThirdVariables), map_threeGroupsFirstVariables]
  congr 1
  funext j
  rw [map_op φ μ constantCoeff_threeGroupsSecondVariables constantCoeff_threeGroupsThirdVariables, map_threeGroupsSecondVariables, map_threeGroupsThirdVariables]
end GlobalTheory.CobSymCoc
