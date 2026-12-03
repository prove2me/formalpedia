-- Prove2me | solution 1 for Formalism.L2.G.Model.operators_preserve_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:49:15.739368+00:00
-- url     : https://prove2.me/submissions/fd1c2c0c-ed17-4214-8c96-6a82bc4a25e2

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_fc.hex_4f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LEhwLemmas
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Theorems.hex_8d.hex_70.Thm_Formalism_L2_G_Model_dl_pos
import Theorems.hex_c6.hex_2b.Thm_Formalism_L2_G_Model_steps_gen
import Theorems.hex_b8.hex_71.Thm_Formalism_L2_G_Model_yv_pres
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_ab.hex_0f.Thm_Formalism_MainNotions_G_LatticeSystems_lb_inj
import Theorems.hex_9e.hex_e3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) : Formalism.MainNotions.FormalGroupSystem.adm12 D G := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · exact yv_pres G v (fun u Lu => Hten G.O (G.P.lam0 u) fun s => extO G.O (G.P.ι u) (G.P.σ u) s.val Lu)
      (fun e he => steps_gen G v (fun lam Λ => H0 G.O G.P.m lam Λ)
        (fun lam hl g hg F hF => lb_pos G.O G.Kf (lb_inj G v) G.P.m G.P.r lam hl G.P.w (ch_w_ne_zero G v) g hg F hF)
        e he)
  · exact yv_pres G v (fun u Lu => HtenW G.O (G.P.lam0 u) fun s => extO G.O (G.P.ι u) (G.P.σ u) s.val Lu)
      (fun e he => steps_gen G v (fun lam Λ => Dl0 G.O G.P.m lam Λ)
        (fun lam hl g hg F hF => dl_pos G.O G.Kf (lb_inj G v) G.P.m G.P.r lam hl G.P.w (ch_w_ne_zero G v) g hg F hF)
        e he)
end Formalism.L2.G.Model
