-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelHermitian.blockDiag_LkB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:41.489478+00:00
-- url     : https://prove2.me/submissions/1892209c-22b5-4332-ac2f-8913b6e84389

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
import Theorems.hex_19.hex_ce.Thm_Formalism_L2_G_Pend_LkB_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelHermitian
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3
open Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
namespace Formalism.L2.KerInert.SecondKernelHermitian
theorem _root_.solution [Algebra (Formalism.L2.G.Pend.K0 p) Kc] (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) :
    BlockDiag X Kc j (LkB X Kc j B) :=
  fun x y h => LkB_ne X Kc j B x y h
end Formalism.L2.KerInert.SecondKernelHermitian
