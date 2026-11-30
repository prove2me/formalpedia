-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.cdScaleTie_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:09:41.623203+00:00
-- url     : https://prove2.me/submissions/0b97920e-1f90-40a9-9fe1-7edf4c985b1a

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol
namespace GlobalTheory.Mem.Vol
theorem _root_.solution (D : D7) : cdScaleTie D ↔ CdScaleIs D.cd D.s.cdScale := Iff.rfl
end GlobalTheory.Mem.Vol
