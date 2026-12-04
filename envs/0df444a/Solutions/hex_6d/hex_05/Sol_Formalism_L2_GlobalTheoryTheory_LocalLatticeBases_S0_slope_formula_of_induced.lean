-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slope_formula_of_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:42.936401+00:00
-- url     : https://prove2.me/submissions/23eeee21-2234-4aef-9294-cec6ffa05317

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_84.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slope_ramified_induced_prime_field
import Theorems.hex_88.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_three_le_level_prime
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable (D : D7) (u : D.what₂.Word)
open Classical
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) (h : InducedLattice D u) : RamifiedSlopeFormula D u := by
  obtain ⟨Wh, hW, hW0, Ψ, hΨ, hmaj, hL, hU⟩ := h
  have hB : FrameOK ((D.fm u).lat 0) := ((D.fm u).lat_good 0).1
  have hG : ∀ v, Fintype.card (t2sG D u v) = (D.mem u).A.T - 1 := fun v => by
    rw [Fintype.card_units, (D.mem u).A.card_Fv v]
  have e := slope_ramified_induced_prime_field (t2sG D u) ((D.fm u).lat 0) Wh hB hW hW0 Ψ hΨ hmaj hL (D.fm u).ramSub hU
    (D.mem u).A.T (three_le_level_prime D u hS) hG
  rw [(D.mem u).A.card_vT] at e
  exact e
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
