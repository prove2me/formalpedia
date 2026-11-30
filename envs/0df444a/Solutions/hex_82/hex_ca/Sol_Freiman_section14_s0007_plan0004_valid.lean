-- Prove2me | solution 1 for Freiman.section14_s0007_plan0004_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T11:29:15.404435+00:00
-- url     : https://prove2.me/submissions/e17ba2f6-4c87-4c22-8046-aa4e6d38fa6f

import Theorems.hex_12.hex_02.Thm_Freiman_section14_s0007_plan0004_metadata
import Theorems.hex_0a.hex_ef.Thm_Freiman_section14_s0007_plan0004_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 7).plans.drop 4).take 1, section14PlanValid section14Catalog (section14State section14Catalog 7) p := by
  have hs : ((section14State section14Catalog 7).plans.drop 4).take 1 = [((section14State section14Catalog 7).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0007_plan0004_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0007_plan0004_specs_all⟩

#print axioms solution
