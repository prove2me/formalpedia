-- Prove2me | solution 1 for Formalism.L2.Pj.cusp_eq_of_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:25:15.33184+00:00
-- url     : https://prove2.me/submissions/a576e14f-1e78-4eea-947a-267c4d82a089

import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (hR : RdUIndep D) (Q : Par D) (j : ℕ) (U U' : ∀ σ : Q.c.F →+* ℂ, Unf (Q.Xo j) Q.c σ D.R.r)
    (hU : ∀ σ, GoodEmb Q.c σ → IsUnf (U σ)) (hU' : ∀ σ, GoodEmb Q.c σ → IsUnf (U' σ))
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hdom : Dom a n) :
    cusp (Q.Xo j) Q.c U a n = cusp (Q.Xo j) Q.c U' a n := by
  ext f
  rw [mem_cusp, mem_cusp]
  refine and_congr_right fun hf => forall_congr' fun σ => forall_congr' fun hσ => ?_
  exact (hR Q j σ hσ (U σ) (U' σ) (hU σ hσ) (hU' σ hσ) a n hdom f hf).1
end Formalism.L2.Pj
