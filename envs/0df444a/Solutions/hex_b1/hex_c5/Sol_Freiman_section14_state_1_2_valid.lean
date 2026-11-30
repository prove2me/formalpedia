-- Prove2me | solution 1 for Freiman.section14_state_1_2_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-20T09:32:16.004625+00:00
-- url     : https://prove2.me/submissions/203d6234-dfbc-40ba-96a3-0593f2f35003

import Theorems.hex_66.hex_09.Thm_Freiman_section14_pairWitnesses_all
import Theorems.hex_9a.hex_b6.Thm_Freiman_section14_s0002_metadata
import Theorems.hex_98.hex_ba.Thm_Freiman_section14_s0002_plans_all
import Theorems.hex_1a.hex_85.Thm_Freiman_section14_s0002_records_all
import Theorems.hex_df.hex_e7.Thm_Freiman_section14_s0002_coverage_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : section14StateValid section14Catalog 2 := by
  rcases Freiman.section14_s0002_metadata with ⟨hrect,hr,hs,hparents⟩
  refine ⟨hrect,hr,hs,hparents,Freiman.section14_s0002_plans_all,?_,Freiman.section14_s0002_coverage_all⟩
  intro r hmem hstate
  apply Freiman.section14_s0002_records_all Freiman.section14_pairWitnesses_all r
  exact List.mem_filter.mpr ⟨hmem, by simp [hstate]⟩

#print axioms solution
