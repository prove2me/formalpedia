-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.storage_minimal_exists_unique_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:21:54.606645+00:00
-- url     : https://prove2.me/submissions/b2cea21f-7ed5-47f1-bf4f-3fa338400809

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_4e.hex_2b.Thm_Kyprianou_Ch08_StorageV2_post_contact_full_path_unique
import Theorems.hex_e0.hex_a8.Thm_Kyprianou_Ch08_StorageV2_storage_minimal_exists_v1

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StorageV2
open scoped NNReal

theorem solution : storage_constructionObligation := by
  intro Ω mΩ P iP D x c hx hxc
  obtain ⟨S⟩ := storage_minimal_exists_v1 Ω P D x c hx hxc
  refine ⟨S, fun T => ?_⟩
  filter_upwards [S.goodAlmostSure, T.goodAlmostSure] with ω hS hT
  exact fun t => post_contact_full_path_unique P (fun u w => -D.X u w) x c
    (hx.trans hxc) S T ω hS hT t
