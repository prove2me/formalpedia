-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.Sep.curve_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:34:53.323487+00:00
-- url     : https://prove2.me/submissions/26c3470a-d22c-4419-92d6-0982c2f7aa58

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_30.hex_49.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_Imports
import Definitions.hex_ae.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOnUnitaryOfVanishAtOne
import Theorems.hex_23.hex_55.Thm_GlobalTheory_CompanionTheory_ModelS_Sep_AX_apply
import Theorems.hex_5b.hex_dc.Thm_GlobalTheory_CompanionTheory_ModelS_Sep_exp_deriv
import Theorems.hex_1f.hex_e1.Thm_GlobalTheory_CompanionTheory_ModelS_Sep_exp_mem
import Theorems.hex_dc.hex_3f.Thm_Formalism_FourierDecayAlt_P_B4_exp_mem
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_B6_exp_mem
import Theorems.hex_f9.hex_7d.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_exp_mem
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth
import Theorems.hex_a9.hex_f7.Thm_GlobalTheory_GardingVec_exp_mem
import Theorems.hex_94.hex_2d.Thm_GlobalTheory_UnitaryHighestWeight_exp_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Sep
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.Sep
theorem _root_.solution (X : Mat n) (hX : Xᴴ = -X) (w : GlobalTheory.CompanionTheory.ModelS.SmF n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => w.1 (NormedSpace.exp ((t : ℂ) • X))) ((AX X w).1 (NormedSpace.exp ((t : ℂ) • X))) t := by
  have hg := exp_mem X t
  have hd := (GlobalTheory.CompanionTheory.RCalc.differentiableAt_of_smooth w.2.1 hg).hasFDerivAt
  have := hd.comp_hasDerivAt t (exp_deriv X t)
  rw [AX_apply X hX w hg]
  exact this
end GlobalTheory.CompanionTheory.ModelS.Sep
