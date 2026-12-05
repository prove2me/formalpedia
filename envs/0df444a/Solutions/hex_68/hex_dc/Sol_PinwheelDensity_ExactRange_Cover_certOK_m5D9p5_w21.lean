-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w21
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:15.166333+00:00
-- url     : https://prove2.me/submissions/b677b110-cd4c-483c-9317-131d8b9c7b01

import Theorems.hex_aa.hex_e5.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w57
import Theorems.hex_c5.hex_de.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w58
import Theorems.hex_c6.hex_da.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w59
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1c.hex_c5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w21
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
    btOK certM5D9p5W21 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW57, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w57⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree2
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificatePair tree4 tree6
  let tree8 : CertifiedTree := certificateChild true tree5
  let tree9 : CertifiedTree := certificateChild true tree1
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree8 tree10
  let tree12 : CertifiedTree := certificatePair tree7 tree11
  let tree13 : CertifiedTree := certificateChild true tree9
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild true tree13
  let tree16 : CertifiedTree := certificateChild true tree0
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree15 tree19
  let tree21 : CertifiedTree := certificatePair tree14 tree20
  let tree22 : CertifiedTree := certificateChild true tree18
  let tree23 : CertifiedTree := certificateChild true tree17
  let tree24 : CertifiedTree := certificatePair tree22 tree23
  let tree25 : CertifiedTree := certificatePair tree21 tree24
  let tree26 : CertifiedTree := certificatePair tree12 tree25
  let tree27 : CertifiedTree := certificateChild true tree16
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild true tree27
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificateChild true tree29
  let tree32 : CertifiedTree := ⟨certM5D9p5bW58, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w58⟩
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificatePair tree31 tree37
  let tree39 : CertifiedTree := certificatePair tree30 tree38
  let tree40 : CertifiedTree := certificatePair tree28 tree39
  let tree41 : CertifiedTree := certificateChild true tree36
  let tree42 : CertifiedTree := certificateChild true tree35
  let tree43 : CertifiedTree := certificatePair tree41 tree42
  let tree44 : CertifiedTree := certificateChild true tree34
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild true tree45
  let tree48 : CertifiedTree := certificateChild true tree44
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificatePair tree47 tree49
  let tree51 : CertifiedTree := certificatePair tree46 tree50
  let tree52 : CertifiedTree := certificatePair tree43 tree51
  let tree53 : CertifiedTree := certificatePair tree40 tree52
  let tree54 : CertifiedTree := certificatePair tree26 tree53
  let tree55 : CertifiedTree := certificateChild true tree48
  let tree56 : CertifiedTree := certificateChild true tree33
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild true tree58
  let tree61 : CertifiedTree := certificateChild true tree57
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificatePair tree60 tree62
  let tree64 : CertifiedTree := certificatePair tree59 tree63
  let tree65 : CertifiedTree := certificatePair tree55 tree64
  let tree66 : CertifiedTree := certificateChild true tree61
  let tree67 : CertifiedTree := certificateChild true tree56
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificatePair tree66 tree68
  let tree70 : CertifiedTree := certificateChild true tree67
  let tree71 : CertifiedTree := certificatePair tree69 tree70
  let tree72 : CertifiedTree := certificatePair tree65 tree71
  let tree73 : CertifiedTree := certificateChild true tree32
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificateChild true tree75
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild true tree77
  let tree80 : CertifiedTree := certificateChild true tree74
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificatePair tree79 tree82
  let tree84 : CertifiedTree := certificatePair tree78 tree83
  let tree85 : CertifiedTree := certificatePair tree76 tree84
  let tree86 : CertifiedTree := certificateChild true tree81
  let tree87 : CertifiedTree := certificateChild true tree80
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificateChild true tree87
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree88 tree90
  let tree92 : CertifiedTree := certificatePair tree86 tree91
  let tree93 : CertifiedTree := certificateChild true tree89
  let tree94 : CertifiedTree := certificateChild true tree73
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificatePair tree93 tree96
  let tree98 : CertifiedTree := certificatePair tree92 tree97
  let tree99 : CertifiedTree := certificatePair tree85 tree98
  let tree100 : CertifiedTree := certificatePair tree72 tree99
  let tree101 : CertifiedTree := certificatePair tree54 tree100
  let tree102 : CertifiedTree := certificateChild true tree95
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild true tree102
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificatePair tree103 tree105
  let tree107 : CertifiedTree := certificateChild true tree104
  let tree108 : CertifiedTree := certificateChild true tree94
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificatePair tree107 tree109
  let tree111 : CertifiedTree := certificatePair tree106 tree110
  let tree112 : CertifiedTree := certificateChild true tree108
  let tree113 : CertifiedTree := ⟨certM5D9p5bW59, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w59⟩
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree112 tree117
  let tree119 : CertifiedTree := certificatePair tree111 tree118
  let tree120 : CertifiedTree := certificateChild true tree116
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild true tree120
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificatePair tree121 tree123
  let tree125 : CertifiedTree := certificateChild true tree122
  let tree126 : CertifiedTree := certificateChild true tree115
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificateChild true tree127
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificatePair tree128 tree130
  let tree132 : CertifiedTree := certificatePair tree125 tree131
  let tree133 : CertifiedTree := certificatePair tree124 tree132
  let tree134 : CertifiedTree := certificateChild true tree129
  let tree135 : CertifiedTree := certificateChild true tree126
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild true tree135
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificatePair tree136 tree138
  let tree140 : CertifiedTree := certificatePair tree134 tree139
  let tree141 : CertifiedTree := certificateChild true tree137
  let tree142 : CertifiedTree := certificateChild true tree114
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificateChild true tree144
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificatePair tree145 tree147
  let tree149 : CertifiedTree := certificatePair tree141 tree148
  let tree150 : CertifiedTree := certificatePair tree140 tree149
  let tree151 : CertifiedTree := certificatePair tree133 tree150
  let tree152 : CertifiedTree := certificatePair tree119 tree151
  let tree153 : CertifiedTree := certificateChild true tree146
  let tree154 : CertifiedTree := certificateChild true tree143
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificatePair tree153 tree155
  let tree157 : CertifiedTree := certificateChild true tree154
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificateChild true tree157
  let tree160 : CertifiedTree := certificateChild true tree142
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificatePair tree159 tree162
  let tree164 : CertifiedTree := certificatePair tree158 tree163
  let tree165 : CertifiedTree := certificatePair tree156 tree164
  let tree166 : CertifiedTree := certificateChild true tree161
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild true tree166
  let tree169 : CertifiedTree := certificateChild true tree160
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificatePair tree168 tree170
  let tree172 : CertifiedTree := certificatePair tree167 tree171
  let tree173 : CertifiedTree := certificateChild true tree169
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificateChild true tree173
  let tree176 : CertifiedTree := certificateChild true tree113
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificatePair tree175 tree180
  let tree182 : CertifiedTree := certificatePair tree174 tree181
  let tree183 : CertifiedTree := certificatePair tree172 tree182
  let tree184 : CertifiedTree := certificatePair tree165 tree183
  let tree185 : CertifiedTree := certificateChild true tree179
  let tree186 : CertifiedTree := certificateChild true tree178
  let tree187 : CertifiedTree := certificatePair tree185 tree186
  let tree188 : CertifiedTree := certificateChild true tree177
  let tree189 : CertifiedTree := certificatePair tree187 tree188
  let tree190 : CertifiedTree := certificatePair tree184 tree189
  let tree191 : CertifiedTree := certificatePair tree152 tree190
  let tree192 : CertifiedTree := certificatePair tree101 tree191
  have htree : certM5D9p5W21 = tree192.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree192.2

end PinwheelDensity.ExactRange.Cover
