-- Prove2me | solution 1 for Freiman.section14_s0012_plan0000_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T05:47:47.785102+00:00
-- url     : https://prove2.me/submissions/ca25621e-c19c-4334-bf18-7ec4a6892091

import Theorems.hex_a2.hex_5c.Thm_Freiman_section14_s0012_plan0000_metadata
import Theorems.hex_32.hex_4c.Thm_Freiman_section14_s0012_plan0000_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 12).plans.drop 0).take 1, section14PlanValid section14Catalog (section14State section14Catalog 12) p := by
  have hs : ((section14State section14Catalog 12).plans.drop 0).take 1 = [((section14State section14Catalog 12).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0012_plan0000_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0012_plan0000_specs_all⟩

#print axioms solution
