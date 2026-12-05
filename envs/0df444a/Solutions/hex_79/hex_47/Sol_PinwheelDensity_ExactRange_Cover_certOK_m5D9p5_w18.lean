-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w18
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:20.254869+00:00
-- url     : https://prove2.me/submissions/3a38e9c3-a8af-4c37-91f4-a7da7af4c583

import Theorems.hex_ce.hex_68.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w48
import Theorems.hex_ff.hex_d3.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w49
import Theorems.hex_27.hex_6f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w50
import Theorems.hex_94.hex_4a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w51
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_01.hex_30.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w18
namespace PinwheelDensity.ExactRange.Cover

private def selectChild (right : Bool) : BT → BT
  | .leaf w b => .leaf w b
  | .node l r => if right then r else l

private theorem child_valid (right : Bool) {t : BT} (h : btOK t = true) :
    btOK (selectChild right t) = true := by
  cases t with
  | leaf w b => exact h
  | node l r =>
    change (btOK l && btOK r) = true at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases right with
    | false => exact hl
    | true => exact hr

private abbrev CertifiedTree := {t : BT // btOK t = true}

private def certificateChild (right : Bool) (tree : CertifiedTree) : CertifiedTree :=
  ⟨selectChild right tree.1, child_valid right tree.2⟩

private def certificatePair (l r : CertifiedTree) : CertifiedTree :=
  ⟨nd l.1 r.1, Bool.and_eq_true_iff.mpr ⟨l.2, r.2⟩⟩

set_option maxRecDepth 8000 in
theorem _root_.solution :
    btOK certM5D9p5W18 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW48, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w48⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := ⟨certM5D9p5bW49, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w49⟩
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree5 tree10
  let tree12 : CertifiedTree := certificateChild true tree9
  let tree13 : CertifiedTree := certificateChild true tree8
  let tree14 : CertifiedTree := certificatePair tree12 tree13
  let tree15 : CertifiedTree := certificatePair tree11 tree14
  let tree16 : CertifiedTree := certificateChild true tree7
  let tree17 : CertifiedTree := certificatePair tree15 tree16
  let tree18 : CertifiedTree := certificateChild true tree6
  let tree19 : CertifiedTree := certificatePair tree17 tree18
  let tree20 : CertifiedTree := ⟨certM5D9p5bW50, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w50⟩
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild true tree20
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild true tree22
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild true tree25
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificatePair tree26 tree28
  let tree30 : CertifiedTree := certificateChild true tree27
  let tree31 : CertifiedTree := certificateChild true tree24
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild true tree31
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificatePair tree32 tree34
  let tree36 : CertifiedTree := certificatePair tree30 tree35
  let tree37 : CertifiedTree := certificatePair tree29 tree36
  let tree38 : CertifiedTree := certificatePair tree23 tree37
  let tree39 : CertifiedTree := certificatePair tree21 tree38
  let tree40 : CertifiedTree := certificatePair tree19 tree39
  let tree41 : CertifiedTree := certificateChild true tree33
  let tree42 : CertifiedTree := ⟨certM5D9p5bW51, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w51⟩
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree41 tree47
  let tree49 : CertifiedTree := certificateChild true tree46
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild true tree49
  let tree52 : CertifiedTree := certificateChild true tree45
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificatePair tree51 tree53
  let tree55 : CertifiedTree := certificatePair tree50 tree54
  let tree56 : CertifiedTree := certificatePair tree48 tree55
  let tree57 : CertifiedTree := certificateChild true tree52
  let tree58 : CertifiedTree := certificateChild true tree44
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree57 tree59
  let tree61 : CertifiedTree := certificatePair tree56 tree60
  let tree62 : CertifiedTree := certificateChild true tree58
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificateChild true tree62
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild true tree64
  let tree67 : CertifiedTree := certificateChild true tree43
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificatePair tree66 tree70
  let tree72 : CertifiedTree := certificatePair tree65 tree71
  let tree73 : CertifiedTree := certificatePair tree63 tree72
  let tree74 : CertifiedTree := certificateChild true tree69
  let tree75 : CertifiedTree := certificateChild true tree68
  let tree76 : CertifiedTree := certificatePair tree74 tree75
  let tree77 : CertifiedTree := certificatePair tree73 tree76
  let tree78 : CertifiedTree := certificatePair tree61 tree77
  let tree79 : CertifiedTree := certificateChild true tree67
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificateChild true tree80
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificatePair tree81 tree83
  let tree85 : CertifiedTree := certificateChild true tree82
  let tree86 : CertifiedTree := certificateChild true tree79
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificatePair tree85 tree87
  let tree89 : CertifiedTree := certificatePair tree84 tree88
  let tree90 : CertifiedTree := certificateChild true tree86
  let tree91 : CertifiedTree := certificateChild true tree42
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificatePair tree90 tree94
  let tree96 : CertifiedTree := certificatePair tree89 tree95
  let tree97 : CertifiedTree := certificateChild true tree93
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild true tree97
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificatePair tree98 tree100
  let tree102 : CertifiedTree := certificateChild true tree99
  let tree103 : CertifiedTree := certificateChild true tree92
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild true tree104
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificatePair tree105 tree107
  let tree109 : CertifiedTree := certificatePair tree102 tree108
  let tree110 : CertifiedTree := certificatePair tree101 tree109
  let tree111 : CertifiedTree := certificateChild true tree106
  let tree112 : CertifiedTree := certificateChild true tree103
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificatePair tree111 tree113
  let tree115 : CertifiedTree := certificateChild true tree112
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild true tree115
  let tree118 : CertifiedTree := certificateChild true tree91
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificatePair tree117 tree121
  let tree123 : CertifiedTree := certificatePair tree116 tree122
  let tree124 : CertifiedTree := certificatePair tree114 tree123
  let tree125 : CertifiedTree := certificatePair tree110 tree124
  let tree126 : CertifiedTree := certificatePair tree96 tree125
  let tree127 : CertifiedTree := certificatePair tree78 tree126
  let tree128 : CertifiedTree := certificatePair tree40 tree127
  have htree : certM5D9p5W18 = tree128.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree128.2

end PinwheelDensity.ExactRange.Cover
