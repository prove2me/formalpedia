-- Prove2me | solution 3 for YuHalf.yuHalfFullBoundedEq
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:29:07.449686+00:00
-- url     : https://prove2.me/submissions/46e07a83-ac2d-4c08-800f-cb98500d4ec6

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_18.hex_b3.Def_SymQStabBridge
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly
import Theorems.hex_69.hex_c8.Thm_SymQStab_Half_highRhoBoundedEq

set_option autoImplicit false

/-- Equality cases of the full unconditional Yu half-order inequality, in the
    YuHalf vocabulary: certified upstream radius via QStab.halfOrderOld_both.2
    and the high-correlation band via the Proved card
    SymQStab.Half.highRhoBoundedEq. -/
theorem solution : YuHalf.Spec.YuHalfFullBoundedEq := by
  have h9 : (9 / 10 : ℝ) ≤ SymQStab.Structure.R_old := by
    unfold SymQStab.Structure.R_old
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  intro N f ρ hbal hbd h0 hlt1
  rcases le_or_gt (abs ρ) SymQStab.Structure.R_old with hle | hgt
  · have hold := QStab.halfOrderOld_both.2 N f ρ hbal hbd h0
        (by simpa only [← SymQStab.Bridge.r_old_eq] using hle)
    constructor
    · intro hz
      have hz' : QStab.Spec.deficit ρ f = 0 := hz
      exact ((SymQStab.Bridge.isDictator_iff f).mpr (hold.mp hz'))
    · intro hd
      exact hold.mpr (((SymQStab.Bridge.isDictator_iff f).mp hd))
  · exact SymQStab.Half.highRhoBoundedEq N f ρ hbal hbd (le_trans h9 hgt.le) hlt1
