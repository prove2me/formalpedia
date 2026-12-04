-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_LocJEq_phi__def_82bf8bbac059
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:48:40.197863+00:00
-- url     : https://prove2.me/submissions/3d890648-baf5-4918-9427-7028814ac43c

import Mathlib
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_69.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEq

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
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
variable (hB : WuBessel C)
namespace Formalism.L2.SG.Pf.LocJEq
theorem _root_.solution (u u' : D.what₂.Word) (τ : D.what₂.Tau) (m : MatKR D.R.k D.R.rS) :
    (locS hB u u' τ).Φ' m = sclOf hB u u' τ • bOf hB u' τ (X.B.σ (vOf X τ) (C.Q τ * m * C.Qi τ)
      (X.B.σ (vOf X τ) (C.Q τ * C.y τ * C.Qi τ) (X.B.w (vOf X τ)))) := rfl
end Formalism.L2.SG.Pf.LocJEq
