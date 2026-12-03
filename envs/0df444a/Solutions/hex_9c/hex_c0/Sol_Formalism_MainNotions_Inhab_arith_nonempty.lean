-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.arith_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:49:19.973404+00:00
-- url     : https://prove2.me/submissions/8a2d4ba0-678d-4c71-b4f8-b524eec18fa9

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Theorems.hex_de.hex_28.Thm_Formalism_MainNotions_Inhab_exists_d
import Theorems.hex_b9.hex_02.Thm_Formalism_MainNotions_Inhab_exists_q
import Theorems.hex_de.hex_98.Thm_Formalism_MainNotions_Inhab_exists_one_mod
import Theorems.hex_79.hex_53.Thm_Formalism_MainNotions_Inhab_exists_bb_disjoint
import Theorems.hex_13.hex_ba.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
attribute [instance] Arith.instField Arith.instNF
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (B N : ℕ) : Nonempty (Arith B N) := by
  obtain ⟨d, hdN, hdp, hd16, hsp⟩ := exists_d B N
  obtain ⟨q, hqN, hqp, hq8, hj⟩ := exists_q d N hd16
  have hM : 16 * q * d ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hqp.ne_zero) hdp.ne_zero
  obtain ⟨g0, h0, h0p, h0m⟩ := exists_one_mod (16 * q * d) 61 hM
  obtain ⟨g1, h1, h1p, h1m, hbb⟩ := exists_bb_disjoint (16 * q * d) g0 hM h0p
  obtain ⟨L, iF, iN, ζ, a, b, hl⟩ := Formalism.TwoAdicCyclotomicDecomposition.layerExists 4 q d
  exact ⟨⟨q, d, ⟨hqp, hdp, hq8, hd16, hj⟩, hqN, hdN, hsp, g0, g1, h0p, h1p, h0, h1, h0m, h1m, hbb, L, ζ, a, b, hl⟩⟩
end Formalism.MainNotions.Inhab
