-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sum__143db278d258
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:19.988857+00:00
-- url     : https://prove2.me/submissions/64f2da2c-1715-4bfa-a2ac-b3b02b45c76d

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
theorem _root_.solution {ι : Type*} (s : Finset ι) (v : NumberField.InfinitePlace X.B.I.F) (x : ι → Fin X.B.I.n → X.B.I.E) :
    rv X.B.I v (∑ i ∈ s, x i) = ∑ i ∈ s, rv X.B.I v (x i) :=
  map_sum (Formalism.L2.SG.Pf.Level.rvHom X v) x s
end Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
