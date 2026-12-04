-- Prove2me | solution 1 for Formalism.L2.G.iC_int_Cp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:39:34.727183+00:00
-- url     : https://prove2.me/submissions/e3e76394-f1a3-4dd5-9a7a-ae5e80b70b3f

import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Theorems.hex_7f.hex_d3.Thm_Formalism_L2_G_iC_int
import Theorems.hex_93.hex_f6.Thm_Formalism_L2_G_norm_p_lt_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.G
theorem _root_.solution (f : K0 p →+* ℂ_[p]) (hf : ∀ x : WW p, ‖f (algebraMap (WW p) (K0 p) x)‖ ≤ 1) (x : Kc p) :
    x ∈ Oc p ↔ ‖iC f x‖ ≤ 1 :=
  iC_int f hf norm_p_lt_one x
end Formalism.L2.G
