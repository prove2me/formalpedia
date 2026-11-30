-- Prove2me | solution 1 for N4Code.n3_classify_columns17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:58:01.747342+00:00
-- url     : https://prove2.me/submissions/26a7ad1d-3de8-4f29-9775-bef954c37200

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_b9.hex_2c.Thm_N4Code_classify3_of_equiv
import Theorems.hex_d4.hex_3c.Thm_N4Code_n3_classify_columns356
import Theorems.hex_d2.hex_0e.Thm_N4Code_n3_caseB_col2_reduce
import Theorems.hex_1d.hex_34.Thm_N4Code_n3_caseB_col4_reduce
import Theorems.hex_ae.hex_21.Thm_N4Code_n3_caseB_col7_reduce
import Theorems.hex_a0.hex_ad.Thm_N4Code_n3_classify_caseB_analysis
import Theorems.hex_68.hex_cd.Thm_N4Code_n3_classify_caseC_17
import Theorems.hex_a0.hex_1f.Thm_N4Code_n3_caseA_types_356
import Theorems.hex_27.hex_5f.Thm_N4Code_n3_case1_types_1356
import Theorems.hex_ba.hex_5a.Thm_N4Code_n3_caseC_2_reduce
import Theorems.hex_25.hex_32.Thm_N4Code_n3_caseC_4_reduce
import Theorems.hex_10.hex_fc.Thm_N4Code_n3_caseC_no7_reduce
import Theorems.hex_e4.hex_ab.Thm_N4Code_n3_caseC_14_reduce
import Theorems.hex_ab.hex_f7.Thm_N4Code_n3_caseC_24_reduce
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    InSet3 C ∨ StrictBetter3 C := by
  by_cases hA : count C 1 = 0 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 7 = 0
  · exact n3_classify_columns356 C (fun t => n3_caseA_types_356 C hcols hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 t)
  ·
    by_cases h7 : 0 < count C 7
    · by_cases h1 : 0 < count C 1
      · exact n3_classify_caseC_17 C hcols h1 h7
      · have h1z : count C 1 = 0 := by omega
        by_cases h2 : 0 < count C 2
        · rcases n3_caseC_2_reduce C hcols h2 h7 with ⟨Ct, hEqCt, h1', h7', hcolsCt⟩
          exact classify3_of_equiv hEqCt (n3_classify_caseC_17 Ct hcolsCt h1' h7')
        · have h2z : count C 2 = 0 := by omega
          by_cases h4 : 0 < count C 4
          · rcases n3_caseC_4_reduce C hcols h4 h7 with ⟨Ct, hEqCt, h1', h7', hcolsCt⟩
            exact classify3_of_equiv hEqCt (n3_classify_caseC_17 Ct hcolsCt h1' h7')
          · have h4z : count C 4 = 0 := by omega
            rcases n3_caseB_col7_reduce C hcols h7 h1z h2z h4z with ⟨Ct, hEqCt, h1', hcolsCt⟩
            exact classify3_of_equiv hEqCt (n3_classify_caseB_analysis Ct hcolsCt h1')
    · have h7z : count C 7 = 0 := by omega
      by_cases h1 : 0 < count C 1
      · by_cases h2 : 0 < count C 2
        · rcases n3_caseC_no7_reduce C hcols h7z h1 h2 with ⟨Ct, hEqCt, h1', h7', hcolsCt⟩
          exact classify3_of_equiv hEqCt (n3_classify_caseC_17 Ct hcolsCt h1' h7')
        · have h2z : count C 2 = 0 := by omega
          by_cases h4 : 0 < count C 4
          · rcases n3_caseC_14_reduce C hcols h7z h1 h4 with ⟨Ct, hEqCt, h1', h2', h7zCt, hcolsCt⟩
            rcases n3_caseC_no7_reduce Ct hcolsCt h7zCt h1' h2' with ⟨Ct2, hEqCt2, h1'', h7'', hcolsCt2⟩
            exact classify3_of_equiv (equivalent_trans hEqCt hEqCt2)
              (n3_classify_caseC_17 Ct2 hcolsCt2 h1'' h7'')
          · have h4z : count C 4 = 0 := by omega
            exact n3_classify_caseB_analysis C (fun t => n3_case1_types_1356 C hcols h2z h4z h7z t) h1
      · have h1z : count C 1 = 0 := by omega
        by_cases h2 : 0 < count C 2
        · by_cases h4 : 0 < count C 4
          · rcases n3_caseC_24_reduce C hcols h7z h2 h4 with ⟨Ct, hEqCt, h1', h2', h7zCt, hcolsCt⟩
            rcases n3_caseC_no7_reduce Ct hcolsCt h7zCt h1' h2' with ⟨Ct2, hEqCt2, h1'', h7'', hcolsCt2⟩
            exact classify3_of_equiv (equivalent_trans hEqCt hEqCt2)
              (n3_classify_caseC_17 Ct2 hcolsCt2 h1'' h7'')
          · have h4z : count C 4 = 0 := by omega
            rcases n3_caseB_col2_reduce C hcols h2 h1z h4z h7z with ⟨Ct, hEqCt, h1', hcolsCt⟩
            exact classify3_of_equiv hEqCt (n3_classify_caseB_analysis Ct hcolsCt h1')
        · have h2z : count C 2 = 0 := by omega
          by_cases h4 : 0 < count C 4
          · rcases n3_caseB_col4_reduce C hcols h4 h1z h2z h7z with ⟨Ct, hEqCt, h1', hcolsCt⟩
            exact classify3_of_equiv hEqCt (n3_classify_caseB_analysis Ct hcolsCt h1')
          · have h4z : count C 4 = 0 := by omega
            exact False.elim (hA ⟨h1z, h2z, h4z, h7z⟩)
end N4Code
