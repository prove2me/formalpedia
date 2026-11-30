-- Prove2me | solution 1 for Formalism.L2.G.Cmp.dw_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:13.78228+00:00
-- url     : https://prove2.me/submissions/399ee750-9cb2-47cf-a3dc-b4915a0b8210

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Theorems.hex_83.hex_81.Thm_P2M_Formalism_L2_G_Cmp_dw_HtenW__de54c194f13c
import Theorems.hex_5c.hex_e1.Thm_Formalism_MainNotions_G_LatticeSystems_je_dom
import Theorems.hex_0b.hex_30.Thm_Formalism_MainNotions_G_LatticeSystems_je_extO
import Theorems.hex_c9.hex_44.Thm_Formalism_MainNotions_G_LatticeSystems_je_extO_lat
import Theorems.hex_ec.hex_6d.Thm_Formalism_MainNotions_G_LatticeSystems_je_g_det
import Theorems.hex_ab.hex_0f.Thm_Formalism_MainNotions_G_LatticeSystems_lb_inj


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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
variable {p : ℕ}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (Lv : Lat G v)
    (hLv : IsLattice (G.P.W v) Lv) (z : Pol G v)
    (hz : z ∈ HtenW G.O (G.P.lam0 v) fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv) :
    je_loc G v A z ∈ HtenW G.O (G.P.lam0 v) fun s =>
      extO G.O (G.P.ι v) (G.P.σ v) s.val (Lv.map (nt_phi (G.P.W v) A)) :=
  dw_HtenW' (lb_inj G v) (G.P.lam0 v) (je_dom G v) (je_g G v A) (je_g_det G v A) _ _
    (fun s => je_extO_lat G v s.val Lv hLv) (fun s => je_extO G v A s Lv) z hz
end Formalism.L2.G.Cmp
