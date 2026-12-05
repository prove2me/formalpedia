-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w39
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:46.426072+00:00
-- url     : https://prove2.me/submissions/b235e0e5-ecbf-48a2-9009-90460f06a56a

import Theorems.hex_d2.hex_58.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w106
import Theorems.hex_f0.hex_07.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w107
import Theorems.hex_27.hex_86.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w108
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7a.hex_66.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w39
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
    btOK certM5D9p5W39 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW106, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w106⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree4
  let tree7 : CertifiedTree := certificateChild true tree3
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree6 tree8
  let tree10 : CertifiedTree := certificatePair tree5 tree9
  let tree11 : CertifiedTree := certificateChild true tree7
  let tree12 : CertifiedTree := certificateChild true tree2
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificatePair tree11 tree13
  let tree15 : CertifiedTree := certificatePair tree10 tree14
  let tree16 : CertifiedTree := certificateChild true tree12
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificateChild true tree16
  let tree19 : CertifiedTree := certificateChild true tree1
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree18 tree22
  let tree24 : CertifiedTree := certificatePair tree17 tree23
  let tree25 : CertifiedTree := certificateChild true tree21
  let tree26 : CertifiedTree := certificateChild true tree20
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificatePair tree25 tree27
  let tree29 : CertifiedTree := certificateChild true tree26
  let tree30 : CertifiedTree := certificateChild true tree19
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificatePair tree29 tree32
  let tree34 : CertifiedTree := certificatePair tree28 tree33
  let tree35 : CertifiedTree := certificatePair tree24 tree34
  let tree36 : CertifiedTree := certificatePair tree15 tree35
  let tree37 : CertifiedTree := certificateChild true tree31
  let tree38 : CertifiedTree := certificateChild true tree30
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificateChild true tree38
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree39 tree41
  let tree43 : CertifiedTree := certificatePair tree37 tree42
  let tree44 : CertifiedTree := certificateChild true tree40
  let tree45 : CertifiedTree := certificateChild true tree0
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificatePair tree44 tree48
  let tree50 : CertifiedTree := certificatePair tree43 tree49
  let tree51 : CertifiedTree := certificateChild true tree47
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild true tree51
  let tree54 : CertifiedTree := certificateChild true tree46
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificatePair tree53 tree56
  let tree58 : CertifiedTree := certificatePair tree52 tree57
  let tree59 : CertifiedTree := certificateChild true tree55
  let tree60 : CertifiedTree := certificateChild true tree54
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificatePair tree59 tree61
  let tree63 : CertifiedTree := certificateChild true tree60
  let tree64 : CertifiedTree := certificatePair tree62 tree63
  let tree65 : CertifiedTree := certificatePair tree58 tree64
  let tree66 : CertifiedTree := certificatePair tree50 tree65
  let tree67 : CertifiedTree := certificatePair tree36 tree66
  let tree68 : CertifiedTree := certificateChild true tree45
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificateChild true tree70
  let tree73 : CertifiedTree := certificateChild true tree69
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificatePair tree72 tree74
  let tree76 : CertifiedTree := certificatePair tree71 tree75
  let tree77 : CertifiedTree := certificateChild true tree73
  let tree78 : CertifiedTree := certificateChild true tree68
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificatePair tree77 tree79
  let tree81 : CertifiedTree := certificatePair tree76 tree80
  let tree82 : CertifiedTree := certificateChild true tree78
  let tree83 : CertifiedTree := ⟨certM5D9p5bW107, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w107⟩
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild true tree86
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild true tree88
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificatePair tree89 tree91
  let tree93 : CertifiedTree := certificatePair tree87 tree92
  let tree94 : CertifiedTree := certificatePair tree82 tree93
  let tree95 : CertifiedTree := certificatePair tree81 tree94
  let tree96 : CertifiedTree := certificateChild true tree90
  let tree97 : CertifiedTree := certificateChild true tree85
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree96 tree98
  let tree100 : CertifiedTree := certificateChild true tree97
  let tree101 : CertifiedTree := certificatePair tree99 tree100
  let tree102 : CertifiedTree := certificateChild true tree84
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild true tree104
  let tree107 : CertifiedTree := certificateChild true tree103
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificatePair tree106 tree108
  let tree110 : CertifiedTree := certificatePair tree105 tree109
  let tree111 : CertifiedTree := certificateChild true tree107
  let tree112 : CertifiedTree := certificateChild true tree102
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificatePair tree111 tree113
  let tree115 : CertifiedTree := certificatePair tree110 tree114
  let tree116 : CertifiedTree := certificatePair tree101 tree115
  let tree117 : CertifiedTree := certificatePair tree95 tree116
  let tree118 : CertifiedTree := certificatePair tree67 tree117
  let tree119 : CertifiedTree := certificateChild true tree112
  let tree120 : CertifiedTree := certificateChild true tree83
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificateChild true tree123
  let tree126 : CertifiedTree := certificateChild true tree122
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificatePair tree125 tree127
  let tree129 : CertifiedTree := certificatePair tree124 tree128
  let tree130 : CertifiedTree := certificatePair tree119 tree129
  let tree131 : CertifiedTree := certificateChild true tree126
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild true tree131
  let tree134 : CertifiedTree := certificateChild true tree121
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificatePair tree133 tree136
  let tree138 : CertifiedTree := certificatePair tree132 tree137
  let tree139 : CertifiedTree := certificateChild true tree135
  let tree140 : CertifiedTree := certificateChild true tree134
  let tree141 : CertifiedTree := certificateChild false tree140
  let tree142 : CertifiedTree := certificatePair tree139 tree141
  let tree143 : CertifiedTree := certificateChild true tree140
  let tree144 : CertifiedTree := certificatePair tree142 tree143
  let tree145 : CertifiedTree := certificatePair tree138 tree144
  let tree146 : CertifiedTree := certificatePair tree130 tree145
  let tree147 : CertifiedTree := certificateChild true tree120
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificateChild true tree149
  let tree152 : CertifiedTree := certificateChild true tree148
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificatePair tree151 tree153
  let tree155 : CertifiedTree := certificatePair tree150 tree154
  let tree156 : CertifiedTree := certificateChild true tree152
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild true tree156
  let tree159 : CertifiedTree := certificateChild true tree147
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificatePair tree158 tree161
  let tree163 : CertifiedTree := certificatePair tree157 tree162
  let tree164 : CertifiedTree := certificatePair tree155 tree163
  let tree165 : CertifiedTree := certificateChild true tree160
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificateChild true tree165
  let tree168 : CertifiedTree := certificateChild true tree159
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificatePair tree167 tree169
  let tree171 : CertifiedTree := certificatePair tree166 tree170
  let tree172 : CertifiedTree := certificateChild true tree168
  let tree173 : CertifiedTree := ⟨certM5D9p5bW108, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w108⟩
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificatePair tree172 tree177
  let tree179 : CertifiedTree := certificatePair tree171 tree178
  let tree180 : CertifiedTree := certificatePair tree164 tree179
  let tree181 : CertifiedTree := certificatePair tree146 tree180
  let tree182 : CertifiedTree := certificateChild true tree176
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificateChild true tree182
  let tree185 : CertifiedTree := certificateChild true tree175
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree184 tree187
  let tree189 : CertifiedTree := certificatePair tree183 tree188
  let tree190 : CertifiedTree := certificateChild true tree186
  let tree191 : CertifiedTree := certificateChild true tree185
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild true tree191
  let tree194 : CertifiedTree := certificateChild false tree193
  let tree195 : CertifiedTree := certificatePair tree192 tree194
  let tree196 : CertifiedTree := certificatePair tree190 tree195
  let tree197 : CertifiedTree := certificatePair tree189 tree196
  let tree198 : CertifiedTree := certificateChild true tree193
  let tree199 : CertifiedTree := certificateChild true tree174
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificatePair tree198 tree201
  let tree203 : CertifiedTree := certificateChild true tree200
  let tree204 : CertifiedTree := certificateChild false tree203
  let tree205 : CertifiedTree := certificateChild true tree203
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificatePair tree204 tree206
  let tree208 : CertifiedTree := certificateChild true tree205
  let tree209 : CertifiedTree := certificateChild true tree199
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificatePair tree208 tree211
  let tree213 : CertifiedTree := certificatePair tree207 tree212
  let tree214 : CertifiedTree := certificatePair tree202 tree213
  let tree215 : CertifiedTree := certificatePair tree197 tree214
  let tree216 : CertifiedTree := certificateChild true tree210
  let tree217 : CertifiedTree := certificateChild true tree209
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificateChild true tree217
  let tree220 : CertifiedTree := certificateChild false tree219
  let tree221 : CertifiedTree := certificatePair tree218 tree220
  let tree222 : CertifiedTree := certificatePair tree216 tree221
  let tree223 : CertifiedTree := certificateChild true tree219
  let tree224 : CertifiedTree := certificateChild true tree173
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificateChild false tree226
  let tree228 : CertifiedTree := certificatePair tree223 tree227
  let tree229 : CertifiedTree := certificatePair tree222 tree228
  let tree230 : CertifiedTree := certificateChild true tree226
  let tree231 : CertifiedTree := certificateChild true tree225
  let tree232 : CertifiedTree := certificateChild false tree231
  let tree233 : CertifiedTree := certificateChild true tree231
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificateChild true tree233
  let tree236 : CertifiedTree := certificateChild false tree235
  let tree237 : CertifiedTree := certificatePair tree234 tree236
  let tree238 : CertifiedTree := certificatePair tree232 tree237
  let tree239 : CertifiedTree := certificatePair tree230 tree238
  let tree240 : CertifiedTree := certificatePair tree229 tree239
  let tree241 : CertifiedTree := certificatePair tree215 tree240
  let tree242 : CertifiedTree := certificatePair tree181 tree241
  let tree243 : CertifiedTree := certificatePair tree118 tree242
  have htree : certM5D9p5W39 = tree243.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree243.2

end PinwheelDensity.ExactRange.Cover
