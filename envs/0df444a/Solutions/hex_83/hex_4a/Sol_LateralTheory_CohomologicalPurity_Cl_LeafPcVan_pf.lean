-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafPcVan_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:51.659108+00:00
-- url     : https://prove2.me/submissions/2a5ab826-0aa2-409c-ab0a-4b959c1e479f

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Theorems.hex_46.hex_ce.Thm_LateralTheory_CohomologicalPurity_Cl_pc_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution : LeafPcVan := by
  intro q X U m i hL x W hx
  obtain ⟨p, hxp, hpW, hs⟩ := hL x W hx
  refine ⟨p.j.opensRange, fun y hy => hpW hy, hxp, fun n hn => ?_⟩
  have := hs n hn
  exact (pc_bij p n i).1.subsingleton
end LateralTheory.CohomologicalPurity.Cl
