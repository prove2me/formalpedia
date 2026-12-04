-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_LocJEq_umat_ujOf__bf33439ff799
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:48:47.115489+00:00
-- url     : https://prove2.me/submissions/2945c208-5388-44d7-80f6-80f356f9d6c5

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
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ UJset ε) :
    umat (ujOf' M hM) = M := rfl
end Formalism.L2.SG.Pf.LocJEq
