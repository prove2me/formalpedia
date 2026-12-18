-- Prove2me | solution 2 for SymQStab.Half.lowMidBoundedEq
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:28:55.520076+00:00
-- url     : https://prove2.me/submissions/32a66e1b-057d-4b91-9eb6-c0b4ceff54bf

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_18.hex_b3.Def_SymQStabBridge
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

set_option autoImplicit false

theorem solution : HalfOrderOldEquality := by
  intro N f ρ hbal hbd h0 hρ
  have hold := QStab.halfOrderOld_both.2 N f ρ
        ((SymQStab.Bridge.isBalanced_iff f).mp hbal)
        ((SymQStab.Bridge.isBounded_iff f).mp hbd)
        h0
        (by simpa only [← SymQStab.Bridge.r_old_eq] using hρ)
  constructor
  · intro hz
    have hz' : QStab.Spec.deficit ρ f = 0 := hz
    exact ((SymQStab.Bridge.isDictator_iff f).mpr (hold.mp hz'))
  · intro hd
    exact hold.mpr (((SymQStab.Bridge.isDictator_iff f).mp hd))
