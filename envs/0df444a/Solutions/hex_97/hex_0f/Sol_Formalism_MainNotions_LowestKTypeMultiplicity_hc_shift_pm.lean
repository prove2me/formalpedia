-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.hc_shift_pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:02:57.468751+00:00
-- url     : https://prove2.me/submissions/51563f87-a495-43e1-b2f9-07372ccd0000

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_e2.hex_d7.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_hc_shift
import Theorems.hex_9a.hex_2c.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_int_l1_norm_single_le
import Theorems.hex_f8.hex_ca.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_add_single_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
variable {n : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution {lam : Fin n → ℝ} (hlam : IsHCParam lam) {G : ℝ} (hgap : AllGaps lam G) (ν : Fin n → ℤ) (t : Fin n)
    (c : ℤ) (hc : c = 1 ∨ c = -1) (hν : (nat1 ν : ℝ) + 1 < G) :
    IsHCParam ((lam + fun s => (ν s : ℝ)) + (Pi.single t (c : ℝ) : Fin n → ℝ)) := by
  have hle : nat1 (ν + Pi.single t c) ≤ nat1 ν + 1 := int_l1_norm_single_le ν t c hc
  have hle' : ((nat1 (ν + Pi.single t c) : ℕ) : ℝ) ≤ ((nat1 ν + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
  push_cast at hle'
  have h2 := hc_shift hlam hgap (ν + Pi.single t c) (by linarith)
  rw [add_single_cast] at h2
  exact h2
end Formalism.MainNotions.LowestKTypeMultiplicity
