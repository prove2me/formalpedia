-- Prove2me | solution 1 for Freiman.section14_s0004_plan0004_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T03:19:35.380267+00:00
-- url     : https://prove2.me/submissions/56975fe6-8263-421e-a754-c4c0163293d6

import Theorems.hex_d1.hex_0c.Thm_Freiman_section14_s0004_plan0004_metadata
import Theorems.hex_62.hex_ce.Thm_Freiman_section14_s0004_plan0004_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 4).plans.drop 4).take 1, section14PlanValid section14Catalog (section14State section14Catalog 4) p := by
  have hs : ((section14State section14Catalog 4).plans.drop 4).take 1 = [((section14State section14Catalog 4).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0004_plan0004_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0004_plan0004_specs_all⟩

#print axioms solution
