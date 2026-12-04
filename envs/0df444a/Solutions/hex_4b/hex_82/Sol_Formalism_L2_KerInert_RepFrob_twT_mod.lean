-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrob.twT_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:56:37.450417+00:00
-- url     : https://prove2.me/submissions/6b9e2480-6bc4-4e5a-9a75-75cd1a299480

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrob
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
variable (X : Sys p) (E : Formalism.L2.G.Pend.CEmbC X.G)
namespace Formalism.L2.KerInert.RepFrob
theorem _root_.solution (v : X.Pl) (t : ℕ) : twT X E v t = twT X E v (t % X.G.P.n' v) := by
  have hs : (X.G.P.σ v ^ t : X.G.P.Qq v ≃+* X.G.P.Qq v) = X.G.P.σ v ^ (t % X.G.P.n' v) := by
    conv_lhs => rw [← Nat.div_add_mod t (X.G.P.n' v)]
    rw [pow_add, pow_mul, (X.G.P.setting v).period, one_pow, one_mul]
  unfold twT
  rw [hs]
end Formalism.L2.KerInert.RepFrob
