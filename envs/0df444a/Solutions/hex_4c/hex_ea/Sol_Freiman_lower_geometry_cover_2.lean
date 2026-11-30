-- Prove2me | solution 2 for Freiman.lower_geometry_cover
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-09-16T00:46:41.245102+00:00
-- url     : https://prove2.me/submissions/1caebe25-3bab-42da-a362-2c90eef9413a

import Theorems.hex_e4.hex_ea.Thm_Freiman_section14_select_open
import Theorems.hex_44.hex_a5.Thm_Freiman_section14_select_p97
import Theorems.hex_d4.hex_98.Thm_Freiman_section14_select_three
import Theorems.hex_08.hex_d0.Thm_Freiman_section14_select_long
import Theorems.hex_02.hex_56.Thm_Freiman_lower_geometry_equal_open
import Theorems.hex_bb.hex_6b.Thm_Freiman_lower_geometry_equal_small_left
import Theorems.hex_06.hex_52.Thm_Freiman_lower_geometry_equal_small_plain
import Theorems.hex_99.hex_78.Thm_Freiman_lower_geometry_equal_early
import Theorems.hex_0b.hex_3f.Thm_Freiman_lower_late_parent_gluing
import Theorems.hex_32.hex_71.Thm_Freiman_lower_late_route
import Theorems.hex_28.hex_33.Thm_Freiman_section14_raw_geometry
import Theorems.hex_7a.hex_32.Thm_Freiman_lower_geometry_equal_large_plain
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

theorem solution (t : ℝ) (p : LowerPair) (hs : lowerState t p) (hb : lowerSuffixBounds p t)
    (hp97 : lowerP97Anchor p t) (hlate : lowerLateEntryDomain p) : lowerNumericSuccessor t p := by
  by_cases hm : lowerMixed p
  · have hg := section14_raw_geometry t p hs hm
    by_cases h2 : lowerH p 2
    · exact section14_select_open t p hs hb hp97 hlate ⟨hm,h2⟩ hg
    · by_cases h5 : lowerH p 5
      · by_cases hl : lowerL p
        · exact section14_select_p97 t p hs hb hp97 hlate ⟨hm,h2,h5,hl⟩ hg
        · exact section14_select_three t p hs hb hp97 hlate ⟨hm,h2,h5,hl⟩ hg
      · exact section14_select_long t p hs hb hp97 hlate ⟨hm,h2,h5⟩ hg
  · by_cases h3 : lowerA p 3
    · exact lower_geometry_equal_open t p hs hb hp97 hlate ⟨hm,h3⟩
    · by_cases h9 : lowerA p 9
      · by_cases hl : lowerL p
        · exact lower_geometry_equal_small_left t p hs hb hp97 hlate ⟨hm,h3,h9,hl⟩
        · by_cases hr : ¬ lowerR p ∨ lowerA p 16
          · exact lower_geometry_equal_small_plain t p hs hb hp97 hlate ⟨hm,h3,h9,hl,hr⟩
          · push_neg at hr
            exact lower_geometry_equal_early t p hs hb hp97 hlate ⟨hm,h3,h9,hl,hr.1,hr.2⟩
      · by_cases hl : lowerL p
        · exact lower_late_parent_gluing lower_late_route t p hs hb hp97 hlate ⟨hm,h3,h9,hl⟩
        · exact lower_geometry_equal_large_plain t p hs hb hp97 hlate ⟨hm,h3,h9,hl⟩
