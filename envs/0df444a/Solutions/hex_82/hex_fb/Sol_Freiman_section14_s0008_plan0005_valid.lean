-- Prove2me | solution 1 for Freiman.section14_s0008_plan0005_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T08:22:25.452944+00:00
-- url     : https://prove2.me/submissions/ee0e1f55-1eb9-4fe9-a569-2b825064a914

import Theorems.hex_b0.hex_92.Thm_Freiman_section14_s0008_plan0005_metadata
import Theorems.hex_85.hex_fc.Thm_Freiman_section14_s0008_plan0005_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 8).plans.drop 5).take 1, section14PlanValid section14Catalog (section14State section14Catalog 8) p := by
  have hs : ((section14State section14Catalog 8).plans.drop 5).take 1 = [((section14State section14Catalog 8).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0008_plan0005_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0008_plan0005_specs_all⟩

#print axioms solution
