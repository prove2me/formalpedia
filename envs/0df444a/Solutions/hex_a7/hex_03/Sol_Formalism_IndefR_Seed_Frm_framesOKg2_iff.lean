-- Prove2me | solution 1 for Formalism.IndefR.Seed.Frm.framesOKg2_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:43.170942+00:00
-- url     : https://prove2.me/submissions/088f78b8-bcc5-4911-a16d-a398b965baa7

import Definitions.hex_a4.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FramesOKg2
import Definitions.hex_03.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistGOfFramesExist
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.IndefR.Mi IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace Formalism.IndefR.Seed.Frm
theorem _root_.solution (Rl : RealDat3 D A3 Ks) :
    FramesOKg2 Rl ↔ NormalFrameConditionsDiagonal Rl.toRealDat.Pg Rl.toRealDat.βY Rl.toRealDat.βW := by
  first
  | exact Iff.rfl
  | (unfold FramesOKg2 NormalFrameConditionsDiagonal; done)
end Formalism.IndefR.Seed.Frm
