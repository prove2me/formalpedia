-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w57
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:48.302589+00:00
-- url     : https://prove2.me/submissions/134c42fd-e19d-44fa-bae8-c737c8673676

import Theorems.hex_60.hex_b2.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w154
import Theorems.hex_e3.hex_57.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w155
import Theorems.hex_c8.hex_d2.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w156
import Theorems.hex_f3.hex_b8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w157
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e9.hex_a9.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w57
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
    btOK certM5D9p5W57 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW154, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w154⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree4
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificatePair tree5 tree7
  let tree9 : CertifiedTree := certificateChild true tree6
  let tree10 : CertifiedTree := ⟨certM5D9p5bW155, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w155⟩
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificatePair tree9 tree14
  let tree16 : CertifiedTree := certificatePair tree8 tree15
  let tree17 : CertifiedTree := certificateChild true tree13
  let tree18 : CertifiedTree := certificateChild true tree12
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree17 tree19
  let tree21 : CertifiedTree := certificateChild true tree18
  let tree22 : CertifiedTree := certificateChild true tree11
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificatePair tree21 tree24
  let tree26 : CertifiedTree := certificatePair tree20 tree25
  let tree27 : CertifiedTree := certificatePair tree16 tree26
  let tree28 : CertifiedTree := certificateChild true tree23
  let tree29 : CertifiedTree := certificateChild true tree22
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificatePair tree28 tree30
  let tree32 : CertifiedTree := certificateChild true tree29
  let tree33 : CertifiedTree := certificateChild true tree10
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificatePair tree32 tree36
  let tree38 : CertifiedTree := certificatePair tree31 tree37
  let tree39 : CertifiedTree := certificateChild true tree35
  let tree40 : CertifiedTree := certificateChild true tree34
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree39 tree41
  let tree43 : CertifiedTree := certificateChild true tree40
  let tree44 : CertifiedTree := certificateChild true tree33
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificatePair tree43 tree46
  let tree48 : CertifiedTree := certificatePair tree42 tree47
  let tree49 : CertifiedTree := certificatePair tree38 tree48
  let tree50 : CertifiedTree := certificatePair tree27 tree49
  let tree51 : CertifiedTree := certificateChild true tree45
  let tree52 : CertifiedTree := certificateChild true tree44
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificatePair tree51 tree53
  let tree55 : CertifiedTree := certificateChild true tree52
  let tree56 : CertifiedTree := ⟨certM5D9p5bW156, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w156⟩
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificatePair tree55 tree60
  let tree62 : CertifiedTree := certificatePair tree54 tree61
  let tree63 : CertifiedTree := certificateChild true tree59
  let tree64 : CertifiedTree := certificateChild true tree58
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificatePair tree63 tree65
  let tree67 : CertifiedTree := certificatePair tree62 tree66
  let tree68 : CertifiedTree := certificateChild true tree64
  let tree69 : CertifiedTree := certificateChild true tree57
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificatePair tree68 tree71
  let tree73 : CertifiedTree := certificateChild true tree70
  let tree74 : CertifiedTree := certificateChild true tree69
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificatePair tree73 tree75
  let tree77 : CertifiedTree := certificatePair tree72 tree76
  let tree78 : CertifiedTree := certificatePair tree67 tree77
  let tree79 : CertifiedTree := certificatePair tree50 tree78
  let tree80 : CertifiedTree := certificateChild true tree74
  let tree81 : CertifiedTree := certificateChild true tree56
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild true tree83
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificatePair tree84 tree86
  let tree88 : CertifiedTree := certificatePair tree80 tree87
  let tree89 : CertifiedTree := certificateChild true tree85
  let tree90 : CertifiedTree := certificateChild true tree82
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree89 tree92
  let tree94 : CertifiedTree := certificateChild true tree91
  let tree95 : CertifiedTree := certificateChild true tree90
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificatePair tree94 tree96
  let tree98 : CertifiedTree := certificatePair tree93 tree97
  let tree99 : CertifiedTree := certificatePair tree88 tree98
  let tree100 : CertifiedTree := certificateChild true tree95
  let tree101 : CertifiedTree := certificateChild true tree81
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificatePair tree100 tree104
  let tree106 : CertifiedTree := certificateChild true tree103
  let tree107 : CertifiedTree := certificateChild true tree102
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificatePair tree106 tree108
  let tree110 : CertifiedTree := certificatePair tree105 tree109
  let tree111 : CertifiedTree := certificateChild true tree107
  let tree112 : CertifiedTree := certificateChild true tree101
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificatePair tree111 tree114
  let tree116 : CertifiedTree := certificateChild true tree113
  let tree117 : CertifiedTree := certificateChild true tree112
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificatePair tree116 tree118
  let tree120 : CertifiedTree := certificatePair tree115 tree119
  let tree121 : CertifiedTree := certificatePair tree110 tree120
  let tree122 : CertifiedTree := certificatePair tree99 tree121
  let tree123 : CertifiedTree := certificateChild true tree117
  let tree124 : CertifiedTree := ⟨certM5D9p5bW157, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w157⟩
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificatePair tree123 tree128
  let tree130 : CertifiedTree := certificateChild true tree127
  let tree131 : CertifiedTree := certificatePair tree129 tree130
  let tree132 : CertifiedTree := certificateChild true tree126
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild true tree132
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree133 tree135
  let tree137 : CertifiedTree := certificateChild true tree134
  let tree138 : CertifiedTree := certificateChild true tree125
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificatePair tree137 tree140
  let tree142 : CertifiedTree := certificatePair tree136 tree141
  let tree143 : CertifiedTree := certificatePair tree131 tree142
  let tree144 : CertifiedTree := certificateChild true tree139
  let tree145 : CertifiedTree := certificateChild true tree138
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificateChild true tree145
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificatePair tree146 tree148
  let tree150 : CertifiedTree := certificatePair tree144 tree149
  let tree151 : CertifiedTree := certificateChild true tree147
  let tree152 : CertifiedTree := certificateChild true tree124
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificatePair tree151 tree155
  let tree157 : CertifiedTree := certificateChild true tree154
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificateChild true tree157
  let tree160 : CertifiedTree := certificateChild true tree153
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificatePair tree159 tree161
  let tree163 : CertifiedTree := certificatePair tree158 tree162
  let tree164 : CertifiedTree := certificatePair tree156 tree163
  let tree165 : CertifiedTree := certificatePair tree150 tree164
  let tree166 : CertifiedTree := certificatePair tree143 tree165
  let tree167 : CertifiedTree := certificatePair tree122 tree166
  let tree168 : CertifiedTree := certificatePair tree79 tree167
  have htree : certM5D9p5W57 = tree168.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree168.2

end PinwheelDensity.ExactRange.Cover
