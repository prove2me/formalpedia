-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:23.159674+00:00
-- url     : https://prove2.me/submissions/14d0c090-9101-4870-8b5a-e96307c06836

import Theorems.hex_cb.hex_4a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w10
import Theorems.hex_39.hex_44.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w11
import Theorems.hex_b3.hex_9c.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w12
import Theorems.hex_e9.hex_d2.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w13
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8c.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w4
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
    btOK certM5D9p5W4 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW10, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w10⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree3
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild true tree7
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree8 tree10
  let tree12 : CertifiedTree := certificatePair tree6 tree11
  let tree13 : CertifiedTree := certificateChild true tree9
  let tree14 : CertifiedTree := certificateChild true tree2
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificatePair tree13 tree16
  let tree18 : CertifiedTree := certificateChild true tree15
  let tree19 : CertifiedTree := certificatePair tree17 tree18
  let tree20 : CertifiedTree := certificatePair tree12 tree19
  let tree21 : CertifiedTree := certificateChild true tree14
  let tree22 : CertifiedTree := ⟨certM5D9p5bW11, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w11⟩
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificateChild true tree26
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificatePair tree27 tree29
  let tree31 : CertifiedTree := certificateChild true tree28
  let tree32 : CertifiedTree := certificateChild true tree25
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificatePair tree31 tree33
  let tree35 : CertifiedTree := certificatePair tree30 tree34
  let tree36 : CertifiedTree := certificatePair tree21 tree35
  let tree37 : CertifiedTree := certificatePair tree20 tree36
  let tree38 : CertifiedTree := certificateChild true tree32
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificateChild true tree38
  let tree41 : CertifiedTree := certificateChild true tree24
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree40 tree43
  let tree45 : CertifiedTree := certificatePair tree39 tree44
  let tree46 : CertifiedTree := certificateChild true tree42
  let tree47 : CertifiedTree := certificateChild true tree41
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificatePair tree46 tree48
  let tree50 : CertifiedTree := certificatePair tree45 tree49
  let tree51 : CertifiedTree := certificateChild true tree47
  let tree52 : CertifiedTree := certificateChild true tree23
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificateChild true tree54
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificatePair tree55 tree57
  let tree59 : CertifiedTree := certificatePair tree51 tree58
  let tree60 : CertifiedTree := certificateChild true tree56
  let tree61 : CertifiedTree := certificateChild true tree53
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificatePair tree60 tree62
  let tree64 : CertifiedTree := certificateChild true tree61
  let tree65 : CertifiedTree := certificatePair tree63 tree64
  let tree66 : CertifiedTree := certificatePair tree59 tree65
  let tree67 : CertifiedTree := certificatePair tree50 tree66
  let tree68 : CertifiedTree := certificatePair tree37 tree67
  let tree69 : CertifiedTree := certificateChild true tree52
  let tree70 : CertifiedTree := certificateChild true tree22
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificateChild true tree73
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificatePair tree74 tree76
  let tree78 : CertifiedTree := certificateChild true tree75
  let tree79 : CertifiedTree := certificateChild true tree72
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificatePair tree78 tree80
  let tree82 : CertifiedTree := certificatePair tree77 tree81
  let tree83 : CertifiedTree := certificateChild true tree79
  let tree84 : CertifiedTree := certificateChild true tree71
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild true tree85
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree86 tree88
  let tree90 : CertifiedTree := certificatePair tree83 tree89
  let tree91 : CertifiedTree := certificatePair tree82 tree90
  let tree92 : CertifiedTree := certificatePair tree69 tree91
  let tree93 : CertifiedTree := certificateChild true tree87
  let tree94 : CertifiedTree := certificateChild true tree84
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificatePair tree93 tree95
  let tree97 : CertifiedTree := certificateChild true tree94
  let tree98 : CertifiedTree := certificateChild true tree70
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificateChild true tree100
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificatePair tree101 tree103
  let tree105 : CertifiedTree := certificatePair tree97 tree104
  let tree106 : CertifiedTree := certificatePair tree96 tree105
  let tree107 : CertifiedTree := certificateChild true tree102
  let tree108 : CertifiedTree := certificateChild true tree99
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificatePair tree107 tree110
  let tree112 : CertifiedTree := certificateChild true tree109
  let tree113 : CertifiedTree := certificateChild true tree108
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificatePair tree112 tree114
  let tree116 : CertifiedTree := certificatePair tree111 tree115
  let tree117 : CertifiedTree := certificateChild true tree113
  let tree118 : CertifiedTree := certificateChild true tree98
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificatePair tree117 tree120
  let tree122 : CertifiedTree := certificateChild true tree119
  let tree123 : CertifiedTree := certificatePair tree121 tree122
  let tree124 : CertifiedTree := certificatePair tree116 tree123
  let tree125 : CertifiedTree := certificatePair tree106 tree124
  let tree126 : CertifiedTree := certificatePair tree92 tree125
  let tree127 : CertifiedTree := certificatePair tree68 tree126
  let tree128 : CertifiedTree := certificateChild true tree118
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificateChild true tree129
  let tree132 : CertifiedTree := certificateChild true tree128
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificatePair tree131 tree133
  let tree135 : CertifiedTree := certificatePair tree130 tree134
  let tree136 : CertifiedTree := certificateChild true tree132
  let tree137 : CertifiedTree := ⟨certM5D9p5bW12, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w12⟩
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificateChild false tree140
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificatePair tree136 tree142
  let tree144 : CertifiedTree := certificateChild true tree141
  let tree145 : CertifiedTree := certificateChild true tree140
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificatePair tree144 tree146
  let tree148 : CertifiedTree := certificatePair tree143 tree147
  let tree149 : CertifiedTree := certificatePair tree135 tree148
  let tree150 : CertifiedTree := certificateChild true tree145
  let tree151 : CertifiedTree := certificateChild true tree139
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificatePair tree150 tree153
  let tree155 : CertifiedTree := certificateChild true tree152
  let tree156 : CertifiedTree := certificateChild true tree151
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificatePair tree155 tree157
  let tree159 : CertifiedTree := certificatePair tree154 tree158
  let tree160 : CertifiedTree := certificateChild true tree156
  let tree161 : CertifiedTree := certificateChild true tree138
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificatePair tree160 tree164
  let tree166 : CertifiedTree := certificateChild true tree163
  let tree167 : CertifiedTree := certificateChild true tree162
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree166 tree168
  let tree170 : CertifiedTree := certificatePair tree165 tree169
  let tree171 : CertifiedTree := certificatePair tree159 tree170
  let tree172 : CertifiedTree := certificatePair tree149 tree171
  let tree173 : CertifiedTree := certificateChild true tree167
  let tree174 : CertifiedTree := certificateChild true tree161
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificatePair tree173 tree175
  let tree177 : CertifiedTree := certificateChild true tree174
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild true tree177
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificatePair tree178 tree180
  let tree182 : CertifiedTree := certificateChild true tree179
  let tree183 : CertifiedTree := certificateChild true tree137
  let tree184 : CertifiedTree := certificateChild false tree183
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree182 tree187
  let tree189 : CertifiedTree := certificatePair tree181 tree188
  let tree190 : CertifiedTree := certificatePair tree176 tree189
  let tree191 : CertifiedTree := certificateChild true tree186
  let tree192 : CertifiedTree := certificateChild true tree185
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree191 tree193
  let tree195 : CertifiedTree := certificateChild true tree192
  let tree196 : CertifiedTree := certificateChild true tree184
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificatePair tree195 tree198
  let tree200 : CertifiedTree := certificatePair tree194 tree199
  let tree201 : CertifiedTree := certificateChild true tree197
  let tree202 : CertifiedTree := certificateChild true tree196
  let tree203 : CertifiedTree := certificateChild false tree202
  let tree204 : CertifiedTree := certificatePair tree201 tree203
  let tree205 : CertifiedTree := certificateChild true tree202
  let tree206 : CertifiedTree := certificateChild true tree183
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificateChild false tree208
  let tree210 : CertifiedTree := certificatePair tree205 tree209
  let tree211 : CertifiedTree := certificatePair tree204 tree210
  let tree212 : CertifiedTree := certificatePair tree200 tree211
  let tree213 : CertifiedTree := certificatePair tree190 tree212
  let tree214 : CertifiedTree := certificatePair tree172 tree213
  let tree215 : CertifiedTree := certificateChild true tree208
  let tree216 : CertifiedTree := certificateChild true tree207
  let tree217 : CertifiedTree := certificatePair tree215 tree216
  let tree218 : CertifiedTree := certificateChild true tree206
  let tree219 : CertifiedTree := certificateChild false tree218
  let tree220 : CertifiedTree := certificateChild true tree218
  let tree221 : CertifiedTree := certificateChild false tree220
  let tree222 : CertifiedTree := certificateChild true tree220
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificatePair tree221 tree223
  let tree225 : CertifiedTree := certificatePair tree219 tree224
  let tree226 : CertifiedTree := certificatePair tree217 tree225
  let tree227 : CertifiedTree := certificateChild true tree222
  let tree228 : CertifiedTree := ⟨certM5D9p5bW13, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w13⟩
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificateChild false tree231
  let tree233 : CertifiedTree := certificateChild false tree232
  let tree234 : CertifiedTree := certificatePair tree227 tree233
  let tree235 : CertifiedTree := certificateChild true tree232
  let tree236 : CertifiedTree := certificateChild true tree231
  let tree237 : CertifiedTree := certificateChild false tree236
  let tree238 : CertifiedTree := certificatePair tree235 tree237
  let tree239 : CertifiedTree := certificatePair tree234 tree238
  let tree240 : CertifiedTree := certificateChild true tree236
  let tree241 : CertifiedTree := certificateChild true tree230
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificatePair tree240 tree242
  let tree244 : CertifiedTree := certificatePair tree239 tree243
  let tree245 : CertifiedTree := certificatePair tree226 tree244
  let tree246 : CertifiedTree := certificateChild true tree241
  let tree247 : CertifiedTree := certificateChild true tree229
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificateChild false tree248
  let tree250 : CertifiedTree := certificateChild true tree248
  let tree251 : CertifiedTree := certificateChild false tree250
  let tree252 : CertifiedTree := certificateChild true tree250
  let tree253 : CertifiedTree := certificateChild false tree252
  let tree254 : CertifiedTree := certificatePair tree251 tree253
  let tree255 : CertifiedTree := certificatePair tree249 tree254
  let tree256 : CertifiedTree := certificatePair tree246 tree255
  let tree257 : CertifiedTree := certificateChild true tree252
  let tree258 : CertifiedTree := certificateChild true tree247
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificateChild false tree259
  let tree261 : CertifiedTree := certificatePair tree257 tree260
  let tree262 : CertifiedTree := certificateChild true tree259
  let tree263 : CertifiedTree := certificateChild true tree258
  let tree264 : CertifiedTree := certificateChild false tree263
  let tree265 : CertifiedTree := certificatePair tree262 tree264
  let tree266 : CertifiedTree := certificatePair tree261 tree265
  let tree267 : CertifiedTree := certificateChild true tree263
  let tree268 : CertifiedTree := certificateChild true tree228
  let tree269 : CertifiedTree := certificateChild false tree268
  let tree270 : CertifiedTree := certificateChild false tree269
  let tree271 : CertifiedTree := certificateChild false tree270
  let tree272 : CertifiedTree := certificatePair tree267 tree271
  let tree273 : CertifiedTree := certificatePair tree266 tree272
  let tree274 : CertifiedTree := certificatePair tree256 tree273
  let tree275 : CertifiedTree := certificatePair tree245 tree274
  let tree276 : CertifiedTree := certificatePair tree214 tree275
  let tree277 : CertifiedTree := certificatePair tree127 tree276
  have htree : certM5D9p5W4 = tree277.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree277.2

end PinwheelDensity.ExactRange.Cover
