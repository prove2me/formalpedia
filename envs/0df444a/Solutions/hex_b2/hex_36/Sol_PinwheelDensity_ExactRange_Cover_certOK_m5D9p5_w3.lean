-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:15.345429+00:00
-- url     : https://prove2.me/submissions/4f0af5f4-f4db-49bb-8bd9-c2eec7f0c5f5

import Theorems.hex_cb.hex_4a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w10
import Theorems.hex_e4.hex_b4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w8
import Theorems.hex_8f.hex_28.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w9
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bc.hex_24.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w3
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
    btOK certM5D9p5W3 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW8, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w8⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree2
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild true tree7
  let tree10 : CertifiedTree := certificateChild true tree6
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificatePair tree9 tree11
  let tree13 : CertifiedTree := certificatePair tree8 tree12
  let tree14 : CertifiedTree := certificatePair tree5 tree13
  let tree15 : CertifiedTree := certificateChild true tree10
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificateChild true tree15
  let tree18 : CertifiedTree := certificateChild true tree1
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificatePair tree17 tree21
  let tree23 : CertifiedTree := certificatePair tree16 tree22
  let tree24 : CertifiedTree := certificateChild true tree20
  let tree25 : CertifiedTree := certificateChild true tree19
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild true tree25
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificatePair tree26 tree28
  let tree30 : CertifiedTree := certificatePair tree24 tree29
  let tree31 : CertifiedTree := certificatePair tree23 tree30
  let tree32 : CertifiedTree := certificatePair tree14 tree31
  let tree33 : CertifiedTree := certificateChild true tree27
  let tree34 : CertifiedTree := certificateChild true tree18
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificatePair tree33 tree36
  let tree38 : CertifiedTree := certificateChild true tree35
  let tree39 : CertifiedTree := certificateChild true tree34
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild true tree39
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificatePair tree40 tree42
  let tree44 : CertifiedTree := certificatePair tree38 tree43
  let tree45 : CertifiedTree := certificatePair tree37 tree44
  let tree46 : CertifiedTree := certificateChild true tree41
  let tree47 : CertifiedTree := certificateChild true tree0
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificatePair tree46 tree50
  let tree52 : CertifiedTree := certificateChild true tree49
  let tree53 : CertifiedTree := certificatePair tree51 tree52
  let tree54 : CertifiedTree := certificatePair tree45 tree53
  let tree55 : CertifiedTree := certificatePair tree32 tree54
  let tree56 : CertifiedTree := certificateChild true tree48
  let tree57 : CertifiedTree := certificateChild true tree47
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificateChild true tree59
  let tree62 : CertifiedTree := certificateChild true tree58
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificatePair tree61 tree63
  let tree65 : CertifiedTree := certificatePair tree60 tree64
  let tree66 : CertifiedTree := certificateChild true tree62
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificateChild true tree66
  let tree69 : CertifiedTree := certificateChild true tree57
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificatePair tree68 tree71
  let tree73 : CertifiedTree := certificatePair tree67 tree72
  let tree74 : CertifiedTree := certificatePair tree65 tree73
  let tree75 : CertifiedTree := certificatePair tree56 tree74
  let tree76 : CertifiedTree := certificateChild true tree70
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild true tree76
  let tree79 : CertifiedTree := certificateChild true tree69
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificatePair tree78 tree80
  let tree82 : CertifiedTree := certificatePair tree77 tree81
  let tree83 : CertifiedTree := certificateChild true tree79
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild true tree83
  let tree86 : CertifiedTree := ⟨certM5D9p5bW9, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w9⟩
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree85 tree90
  let tree92 : CertifiedTree := certificatePair tree84 tree91
  let tree93 : CertifiedTree := certificatePair tree82 tree92
  let tree94 : CertifiedTree := certificateChild true tree89
  let tree95 : CertifiedTree := certificateChild true tree88
  let tree96 : CertifiedTree := certificatePair tree94 tree95
  let tree97 : CertifiedTree := certificateChild true tree87
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild true tree98
  let tree101 : CertifiedTree := certificateChild true tree97
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificatePair tree100 tree102
  let tree104 : CertifiedTree := certificatePair tree99 tree103
  let tree105 : CertifiedTree := certificatePair tree96 tree104
  let tree106 : CertifiedTree := certificatePair tree93 tree105
  let tree107 : CertifiedTree := certificatePair tree75 tree106
  let tree108 : CertifiedTree := certificatePair tree55 tree107
  let tree109 : CertifiedTree := certificateChild true tree101
  let tree110 : CertifiedTree := certificateChild true tree86
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificateChild true tree112
  let tree115 : CertifiedTree := certificateChild true tree111
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificatePair tree114 tree116
  let tree118 : CertifiedTree := certificatePair tree113 tree117
  let tree119 : CertifiedTree := certificatePair tree109 tree118
  let tree120 : CertifiedTree := certificateChild true tree115
  let tree121 : CertifiedTree := certificateChild true tree110
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree120 tree122
  let tree124 : CertifiedTree := certificateChild true tree121
  let tree125 : CertifiedTree := certificatePair tree123 tree124
  let tree126 : CertifiedTree := certificatePair tree119 tree125
  let tree127 : CertifiedTree := ⟨certM5D9p5bW10, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w10⟩
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild true tree131
  let tree134 : CertifiedTree := certificateChild true tree130
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree133 tree135
  let tree137 : CertifiedTree := certificatePair tree132 tree136
  let tree138 : CertifiedTree := certificateChild true tree134
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificateChild true tree138
  let tree141 : CertifiedTree := certificateChild true tree129
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificatePair tree140 tree143
  let tree145 : CertifiedTree := certificatePair tree139 tree144
  let tree146 : CertifiedTree := certificatePair tree137 tree145
  let tree147 : CertifiedTree := certificateChild true tree142
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild true tree147
  let tree150 : CertifiedTree := certificateChild true tree141
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificatePair tree149 tree151
  let tree153 : CertifiedTree := certificatePair tree148 tree152
  let tree154 : CertifiedTree := certificateChild true tree150
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificateChild true tree154
  let tree157 : CertifiedTree := certificateChild true tree128
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificateChild false tree158
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificatePair tree156 tree160
  let tree162 : CertifiedTree := certificatePair tree155 tree161
  let tree163 : CertifiedTree := certificatePair tree153 tree162
  let tree164 : CertifiedTree := certificatePair tree146 tree163
  let tree165 : CertifiedTree := certificatePair tree126 tree164
  let tree166 : CertifiedTree := certificateChild true tree159
  let tree167 : CertifiedTree := certificateChild true tree158
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree166 tree168
  let tree170 : CertifiedTree := certificateChild true tree167
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificateChild true tree170
  let tree173 : CertifiedTree := certificateChild true tree157
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificatePair tree172 tree175
  let tree177 : CertifiedTree := certificatePair tree171 tree176
  let tree178 : CertifiedTree := certificatePair tree169 tree177
  let tree179 : CertifiedTree := certificateChild true tree174
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificateChild true tree179
  let tree182 : CertifiedTree := certificateChild true tree173
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificatePair tree181 tree183
  let tree185 : CertifiedTree := certificatePair tree180 tree184
  let tree186 : CertifiedTree := certificateChild true tree182
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild true tree186
  let tree189 : CertifiedTree := certificateChild true tree127
  let tree190 : CertifiedTree := certificateChild false tree189
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree188 tree193
  let tree195 : CertifiedTree := certificatePair tree187 tree194
  let tree196 : CertifiedTree := certificatePair tree185 tree195
  let tree197 : CertifiedTree := certificatePair tree178 tree196
  let tree198 : CertifiedTree := certificateChild true tree192
  let tree199 : CertifiedTree := certificateChild true tree191
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificateChild true tree199
  let tree202 : CertifiedTree := certificateChild false tree201
  let tree203 : CertifiedTree := certificatePair tree200 tree202
  let tree204 : CertifiedTree := certificatePair tree198 tree203
  let tree205 : CertifiedTree := certificateChild true tree201
  let tree206 : CertifiedTree := certificateChild true tree190
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificateChild true tree207
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificatePair tree208 tree210
  let tree212 : CertifiedTree := certificatePair tree205 tree211
  let tree213 : CertifiedTree := certificatePair tree204 tree212
  let tree214 : CertifiedTree := certificateChild true tree209
  let tree215 : CertifiedTree := certificateChild true tree206
  let tree216 : CertifiedTree := certificateChild false tree215
  let tree217 : CertifiedTree := certificateChild true tree215
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree216 tree218
  let tree220 : CertifiedTree := certificatePair tree214 tree219
  let tree221 : CertifiedTree := certificateChild true tree217
  let tree222 : CertifiedTree := certificateChild true tree189
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild true tree224
  let tree227 : CertifiedTree := certificateChild false tree226
  let tree228 : CertifiedTree := certificatePair tree225 tree227
  let tree229 : CertifiedTree := certificatePair tree221 tree228
  let tree230 : CertifiedTree := certificatePair tree220 tree229
  let tree231 : CertifiedTree := certificatePair tree213 tree230
  let tree232 : CertifiedTree := certificatePair tree197 tree231
  let tree233 : CertifiedTree := certificatePair tree165 tree232
  let tree234 : CertifiedTree := certificatePair tree108 tree233
  have htree : certM5D9p5W3 = tree234.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree234.2

end PinwheelDensity.ExactRange.Cover
