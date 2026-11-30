-- Prove2me | solution 1 for Freiman.section14_s0016_plan0006_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T01:02:53.776199+00:00
-- url     : https://prove2.me/submissions/762c24ca-f5ed-4e56-bbd9-9be7bd310661

import Theorems.hex_78.hex_52.Thm_Freiman_section14_s0016_plan0006_metadata
import Theorems.hex_08.hex_98.Thm_Freiman_section14_s0016_plan0006_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 16).plans.drop 6).take 1, section14PlanValid section14Catalog (section14State section14Catalog 16) p := by
  have hs : ((section14State section14Catalog 16).plans.drop 6).take 1 = [((section14State section14Catalog 16).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0016_plan0006_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0016_plan0006_specs_all⟩

#print axioms solution
