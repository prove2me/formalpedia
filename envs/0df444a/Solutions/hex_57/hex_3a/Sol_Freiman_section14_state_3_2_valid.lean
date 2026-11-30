-- Prove2me | solution 1 for Freiman.section14_state_3_2_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T18:37:35.463986+00:00
-- url     : https://prove2.me/submissions/41a20c0e-ad4e-40f9-897d-39a6598e2862

import Theorems.hex_66.hex_09.Thm_Freiman_section14_pairWitnesses_all
import Theorems.hex_a0.hex_7c.Thm_Freiman_section14_s0010_metadata
import Theorems.hex_5b.hex_b2.Thm_Freiman_section14_s0010_plans_all
import Theorems.hex_ae.hex_87.Thm_Freiman_section14_s0010_records_all
import Theorems.hex_c0.hex_6b.Thm_Freiman_section14_s0010_coverage_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : section14StateValid section14Catalog 10 := by
  rcases Freiman.section14_s0010_metadata with ⟨hrect,hr,hs,hparents⟩
  refine ⟨hrect,hr,hs,hparents,Freiman.section14_s0010_plans_all,?_,Freiman.section14_s0010_coverage_all⟩
  intro r hmem hstate
  apply Freiman.section14_s0010_records_all Freiman.section14_pairWitnesses_all r
  exact List.mem_filter.mpr ⟨hmem, by simp [hstate]⟩

#print axioms solution
