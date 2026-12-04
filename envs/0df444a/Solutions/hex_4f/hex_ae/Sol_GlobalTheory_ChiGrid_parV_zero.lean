-- Prove2me | solution 1 for GlobalTheory.ChiGrid.parV_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:43:22.018359+00:00
-- url     : https://prove2.me/submissions/10af04cf-9464-44ce-b9b5-da4780603a88

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Theorems.hex_c5.hex_80.Thm_GlobalTheory_SignedHC_GridData_dpar_eq
import Theorems.hex_6e.hex_d0.Thm_GlobalTheory_SignedHC_GridData_ofHCParam_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
namespace GlobalTheory.ChiGrid
theorem _root_.solution (C : ℝ) {j : ℕ} (hj : j ≤ D.R.m) (τ : D.what₂.Tau) : parV D C 0 j τ = (Ptw D).Dpar j τ := by
  have h := GridData.ofHCParam_spec (D.hc τ) (sLen D) (gap D C) (cen D C τ)
  rw [GridData.dpar_eq (num D C τ) (Ptw D) τ rfl rfl rfl h.1 h.2.1 h.2.2 hj, parV, zero_add]
  rfl
end GlobalTheory.ChiGrid
