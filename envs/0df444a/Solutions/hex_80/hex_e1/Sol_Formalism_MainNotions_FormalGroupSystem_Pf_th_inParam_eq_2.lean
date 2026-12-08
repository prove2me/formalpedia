-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.th_inParam_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:33:48.448998+00:00
-- url     : https://prove2.me/submissions/64f8424d-ebcf-4c56-8ecc-85a034ed8b29

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]
theorem solution {σ : Type} (f : MvPowerSeries σ (K0 p)) : inParam p f = inParamK p (K0 p) f := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
