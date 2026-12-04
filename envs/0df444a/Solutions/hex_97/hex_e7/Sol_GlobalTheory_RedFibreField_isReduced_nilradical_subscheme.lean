-- Prove2me | solution 1 for GlobalTheory.RedFibreField.isReduced_nilradical_subscheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:26:39.425478+00:00
-- url     : https://prove2.me/submissions/14970379-332d-4a9a-9a11-e31e89a03a56

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalField
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ReducedSubgroup_isReduced_subscheme_vanishingIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.RedFibreField
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open Scheme.IdealSheafData
namespace GlobalTheory.RedFibreField
namespace _root_.GlobalTheory.RedFibreField
theorem _root_.solution (X : Scheme.{0}) : IsReduced X.nilradical.subscheme := by
  have h : X.nilradical = vanishingIdeal (⊥ : X.IdealSheafData).support := by
    rw [Scheme.nilradical, vanishingIdeal_support]
  rw [h]
  exact _root_.GlobalTheory.ReducedSubgroup.isReduced_subscheme_vanishingIdeal _
end _root_.GlobalTheory.RedFibreField
end GlobalTheory.RedFibreField
