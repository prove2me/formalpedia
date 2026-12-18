-- Prove2me | solution 1 for YuHalf.yuHalfFullBounded
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:16:17.010752+00:00
-- url     : https://prove2.me/submissions/efbb19d4-f3da-4ed3-9a3c-1b2d3d8cb967

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_18.hex_b3.Def_SymQStabBridge
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly
import Theorems.hex_9e.hex_91.Thm_SymQStab_Half_highRhoBounded

set_option autoImplicit false

/-- Full unconditional Yu half-order (q = 1/2) inequality, in the YuHalf
    vocabulary.  Split at R_old: the certified upstream radius via
    QStab.halfOrderOld_both.1, and the high-correlation band via the Proved
    card SymQStab.Half.highRhoBounded.  The two vocabularies are
    byte-identical copies, so the transfer is by rfl. -/
theorem solution : YuHalf.Spec.YuHalfFullBounded := by
  have h9 : (9 / 10 : ℝ) ≤ SymQStab.Structure.R_old := by
    unfold SymQStab.Structure.R_old
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  intro N f ρ hbal hbd hρ
  rcases le_or_gt (abs ρ) SymQStab.Structure.R_old with hle | hgt
  · have hold := QStab.halfOrderOld_both.1 N f ρ hbal hbd
        (by simpa only [← SymQStab.Bridge.r_old_eq] using hle)
    exact hold
  · exact SymQStab.Half.highRhoBounded N f ρ hbal hbd (le_trans h9 hgt.le) hρ
