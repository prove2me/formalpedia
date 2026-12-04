-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.gramAt_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:25:23.464464+00:00
-- url     : https://prove2.me/submissions/42dcc0bd-2b10-4809-8dae-ed73defb3391

import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_3d.hex_7b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D)
variable {θ V}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (V : HSp D) (τ : D.what₂.Tau) : (gramAt D V τ)ᴴ = gramAt D V τ := gram_herm V (tauE D τ)
end Formalism.L2.Fam.ThC
