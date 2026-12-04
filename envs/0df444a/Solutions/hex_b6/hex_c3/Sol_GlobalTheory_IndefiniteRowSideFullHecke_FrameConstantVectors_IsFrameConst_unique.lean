-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors.IsFrameConst.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:23:07.045221+00:00
-- url     : https://prove2.me/submissions/7d0c1c17-76db-4fe2-8a72-59b53792cae2

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum
  Formalism.IndefR.FWT Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.FD (Frame)
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
namespace IsFrameConst
theorem _root_.solution {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {vac : WO S T → ℂ} {g : GA D T}
    {th : WO S T → ℂ} {c c' : ℂ} (h : IsFrameConst om vac g th c) (h' : IsFrameConst om vac g th c') : c = c' :=
  smul_left_injective ℂ h.1 (h.2.symm.trans h'.2)
end IsFrameConst
end GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
