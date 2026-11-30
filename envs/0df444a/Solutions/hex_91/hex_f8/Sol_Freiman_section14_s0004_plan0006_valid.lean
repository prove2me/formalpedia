-- Prove2me | solution 1 for Freiman.section14_s0004_plan0006_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T03:22:50.67095+00:00
-- url     : https://prove2.me/submissions/d0dcb146-5a92-44f7-9cf4-e240af0a8843

import Theorems.hex_ab.hex_b4.Thm_Freiman_section14_s0004_plan0006_metadata
import Theorems.hex_a4.hex_1b.Thm_Freiman_section14_s0004_plan0006_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 4).plans.drop 6).take 1, section14PlanValid section14Catalog (section14State section14Catalog 4) p := by
  have hs : ((section14State section14Catalog 4).plans.drop 6).take 1 = [((section14State section14Catalog 4).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0004_plan0006_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0004_plan0006_specs_all⟩

#print axioms solution
