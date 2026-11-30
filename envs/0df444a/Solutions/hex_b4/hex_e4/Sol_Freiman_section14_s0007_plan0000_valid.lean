-- Prove2me | solution 1 for Freiman.section14_s0007_plan0000_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T11:25:07.556048+00:00
-- url     : https://prove2.me/submissions/b09a14d7-c553-49df-9b5d-1c5d3f80a0d6

import Theorems.hex_92.hex_fb.Thm_Freiman_section14_s0007_plan0000_metadata
import Theorems.hex_62.hex_c1.Thm_Freiman_section14_s0007_plan0000_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 7).plans.drop 0).take 1, section14PlanValid section14Catalog (section14State section14Catalog 7) p := by
  have hs : ((section14State section14Catalog 7).plans.drop 0).take 1 = [((section14State section14Catalog 7).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0007_plan0000_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0007_plan0000_specs_all⟩

#print axioms solution
