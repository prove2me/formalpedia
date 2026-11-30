-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.hc_int_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:57:58.166339+00:00
-- url     : https://prove2.me/submissions/039300d2-0818-4633-83fa-afb451e8059a

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.BasicNotions
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution {n : ℕ} {μ : Fin n → ℝ} (h : IsHCParam μ) : ∀ a b, ∃ m : ℤ, μ a - μ b = (m : ℝ) := by
  have h' : StrictAnti μ ∧ ∀ a, ∃ m : ℤ, μ a - ((n : ℝ) - 1) / 2 = (m : ℝ) := h
  intro a b
  obtain ⟨ma, ha⟩ := h'.2 a
  obtain ⟨mb, hb⟩ := h'.2 b
  exact ⟨ma - mb, by push_cast; linarith⟩
end Formalism.MainNotions.LowestKTypeMultiplicity
