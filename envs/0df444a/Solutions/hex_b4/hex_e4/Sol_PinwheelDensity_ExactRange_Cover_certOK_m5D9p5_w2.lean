-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:23.205868+00:00
-- url     : https://prove2.me/submissions/1d3ffc0b-8d58-4912-bbb4-7678421b34e0

import Theorems.hex_66.hex_a4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w5
import Theorems.hex_c8.hex_2f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w6
import Theorems.hex_64.hex_80.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w7
import Theorems.hex_e4.hex_b4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w8
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_65.hex_78.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w2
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
    btOK certM5D9p5W2 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW5, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w5⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree2
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild true tree6
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificatePair tree7 tree9
  let tree11 : CertifiedTree := certificateChild true tree8
  let tree12 : CertifiedTree := certificateChild true tree5
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificatePair tree11 tree13
  let tree15 : CertifiedTree := certificatePair tree10 tree14
  let tree16 : CertifiedTree := certificatePair tree4 tree15
  let tree17 : CertifiedTree := certificateChild true tree12
  let tree18 : CertifiedTree := certificateChild true tree0
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificateChild true tree21
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificatePair tree22 tree24
  let tree26 : CertifiedTree := certificatePair tree17 tree25
  let tree27 : CertifiedTree := certificateChild true tree23
  let tree28 : CertifiedTree := certificateChild true tree20
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificatePair tree27 tree29
  let tree31 : CertifiedTree := certificateChild true tree28
  let tree32 : CertifiedTree := certificatePair tree30 tree31
  let tree33 : CertifiedTree := certificatePair tree26 tree32
  let tree34 : CertifiedTree := certificatePair tree16 tree33
  let tree35 : CertifiedTree := certificateChild true tree19
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild true tree35
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificateChild true tree37
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificatePair tree38 tree40
  let tree42 : CertifiedTree := certificateChild true tree39
  let tree43 : CertifiedTree := certificateChild true tree18
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificatePair tree42 tree46
  let tree48 : CertifiedTree := certificatePair tree41 tree47
  let tree49 : CertifiedTree := certificatePair tree36 tree48
  let tree50 : CertifiedTree := certificateChild true tree45
  let tree51 : CertifiedTree := certificateChild true tree44
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild true tree51
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree52 tree54
  let tree56 : CertifiedTree := certificatePair tree50 tree55
  let tree57 : CertifiedTree := certificateChild true tree53
  let tree58 : CertifiedTree := certificateChild true tree43
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificatePair tree57 tree60
  let tree62 : CertifiedTree := certificateChild true tree59
  let tree63 : CertifiedTree := certificatePair tree61 tree62
  let tree64 : CertifiedTree := certificatePair tree56 tree63
  let tree65 : CertifiedTree := certificatePair tree49 tree64
  let tree66 : CertifiedTree := certificatePair tree34 tree65
  let tree67 : CertifiedTree := certificateChild true tree58
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild true tree68
  let tree71 : CertifiedTree := certificateChild true tree67
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificatePair tree70 tree72
  let tree74 : CertifiedTree := certificatePair tree69 tree73
  let tree75 : CertifiedTree := certificateChild true tree71
  let tree76 : CertifiedTree := ⟨certM5D9p5bW6, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w6⟩
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree75 tree81
  let tree83 : CertifiedTree := certificateChild true tree80
  let tree84 : CertifiedTree := certificatePair tree82 tree83
  let tree85 : CertifiedTree := certificatePair tree74 tree84
  let tree86 : CertifiedTree := certificateChild true tree79
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild true tree86
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificatePair tree87 tree89
  let tree91 : CertifiedTree := certificateChild true tree88
  let tree92 : CertifiedTree := certificateChild true tree78
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificatePair tree91 tree94
  let tree96 : CertifiedTree := certificatePair tree90 tree95
  let tree97 : CertifiedTree := certificateChild true tree93
  let tree98 : CertifiedTree := certificateChild true tree92
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild true tree98
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificatePair tree99 tree101
  let tree103 : CertifiedTree := certificatePair tree97 tree102
  let tree104 : CertifiedTree := certificatePair tree96 tree103
  let tree105 : CertifiedTree := certificatePair tree85 tree104
  let tree106 : CertifiedTree := certificateChild true tree100
  let tree107 : CertifiedTree := certificateChild true tree77
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild true tree109
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificatePair tree110 tree112
  let tree114 : CertifiedTree := certificatePair tree106 tree113
  let tree115 : CertifiedTree := certificateChild true tree111
  let tree116 : CertifiedTree := certificateChild true tree108
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree115 tree117
  let tree119 : CertifiedTree := certificateChild true tree116
  let tree120 : CertifiedTree := certificatePair tree118 tree119
  let tree121 : CertifiedTree := certificatePair tree114 tree120
  let tree122 : CertifiedTree := certificateChild true tree107
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificateChild true tree123
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificatePair tree124 tree126
  let tree128 : CertifiedTree := certificateChild true tree125
  let tree129 : CertifiedTree := certificateChild true tree122
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificatePair tree128 tree130
  let tree132 : CertifiedTree := certificatePair tree127 tree131
  let tree133 : CertifiedTree := certificateChild true tree129
  let tree134 : CertifiedTree := certificateChild true tree76
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificateChild true tree137
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificatePair tree138 tree140
  let tree142 : CertifiedTree := certificatePair tree133 tree141
  let tree143 : CertifiedTree := certificatePair tree132 tree142
  let tree144 : CertifiedTree := certificatePair tree121 tree143
  let tree145 : CertifiedTree := certificatePair tree105 tree144
  let tree146 : CertifiedTree := certificatePair tree66 tree145
  let tree147 : CertifiedTree := certificateChild true tree139
  let tree148 : CertifiedTree := certificateChild true tree136
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificateChild true tree148
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificatePair tree149 tree151
  let tree153 : CertifiedTree := certificatePair tree147 tree152
  let tree154 : CertifiedTree := certificateChild true tree150
  let tree155 : CertifiedTree := certificateChild true tree135
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificatePair tree154 tree157
  let tree159 : CertifiedTree := certificateChild true tree156
  let tree160 : CertifiedTree := certificatePair tree158 tree159
  let tree161 : CertifiedTree := certificatePair tree153 tree160
  let tree162 : CertifiedTree := certificateChild true tree155
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificateChild true tree162
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificatePair tree163 tree165
  let tree167 : CertifiedTree := certificateChild true tree164
  let tree168 : CertifiedTree := certificateChild true tree134
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificatePair tree167 tree171
  let tree173 : CertifiedTree := certificatePair tree166 tree172
  let tree174 : CertifiedTree := certificateChild true tree170
  let tree175 : CertifiedTree := certificateChild true tree169
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild true tree175
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificatePair tree176 tree178
  let tree180 : CertifiedTree := certificatePair tree174 tree179
  let tree181 : CertifiedTree := certificatePair tree173 tree180
  let tree182 : CertifiedTree := certificatePair tree161 tree181
  let tree183 : CertifiedTree := certificateChild true tree177
  let tree184 : CertifiedTree := certificateChild true tree168
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild true tree185
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificatePair tree186 tree188
  let tree190 : CertifiedTree := certificatePair tree183 tree189
  let tree191 : CertifiedTree := certificateChild true tree187
  let tree192 : CertifiedTree := certificateChild true tree184
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificateChild false tree193
  let tree195 : CertifiedTree := certificatePair tree191 tree194
  let tree196 : CertifiedTree := certificateChild true tree193
  let tree197 : CertifiedTree := certificateChild true tree192
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificatePair tree196 tree198
  let tree200 : CertifiedTree := certificatePair tree195 tree199
  let tree201 : CertifiedTree := certificatePair tree190 tree200
  let tree202 : CertifiedTree := certificateChild true tree197
  let tree203 : CertifiedTree := ⟨certM5D9p5bW7, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w7⟩
  let tree204 : CertifiedTree := certificateChild false tree203
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificatePair tree202 tree208
  let tree210 : CertifiedTree := certificateChild true tree207
  let tree211 : CertifiedTree := certificateChild true tree206
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificatePair tree210 tree212
  let tree214 : CertifiedTree := certificatePair tree209 tree213
  let tree215 : CertifiedTree := certificateChild true tree211
  let tree216 : CertifiedTree := certificateChild true tree205
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree215 tree218
  let tree220 : CertifiedTree := certificateChild true tree217
  let tree221 : CertifiedTree := certificateChild true tree216
  let tree222 : CertifiedTree := certificateChild false tree221
  let tree223 : CertifiedTree := certificatePair tree220 tree222
  let tree224 : CertifiedTree := certificatePair tree219 tree223
  let tree225 : CertifiedTree := certificatePair tree214 tree224
  let tree226 : CertifiedTree := certificatePair tree201 tree225
  let tree227 : CertifiedTree := certificatePair tree182 tree226
  let tree228 : CertifiedTree := certificateChild true tree221
  let tree229 : CertifiedTree := certificateChild true tree204
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificatePair tree228 tree231
  let tree233 : CertifiedTree := certificateChild true tree230
  let tree234 : CertifiedTree := certificateChild true tree229
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificatePair tree233 tree235
  let tree237 : CertifiedTree := certificatePair tree232 tree236
  let tree238 : CertifiedTree := certificateChild true tree234
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificateChild true tree238
  let tree241 : CertifiedTree := certificateChild false tree240
  let tree242 : CertifiedTree := certificatePair tree239 tree241
  let tree243 : CertifiedTree := certificateChild true tree240
  let tree244 : CertifiedTree := certificateChild true tree203
  let tree245 : CertifiedTree := certificateChild false tree244
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificatePair tree243 tree248
  let tree250 : CertifiedTree := certificatePair tree242 tree249
  let tree251 : CertifiedTree := certificateChild true tree247
  let tree252 : CertifiedTree := certificateChild true tree246
  let tree253 : CertifiedTree := certificateChild false tree252
  let tree254 : CertifiedTree := certificatePair tree251 tree253
  let tree255 : CertifiedTree := certificateChild true tree252
  let tree256 : CertifiedTree := certificateChild true tree245
  let tree257 : CertifiedTree := certificateChild false tree256
  let tree258 : CertifiedTree := certificateChild false tree257
  let tree259 : CertifiedTree := certificatePair tree255 tree258
  let tree260 : CertifiedTree := certificatePair tree254 tree259
  let tree261 : CertifiedTree := certificatePair tree250 tree260
  let tree262 : CertifiedTree := certificatePair tree237 tree261
  let tree263 : CertifiedTree := certificateChild true tree257
  let tree264 : CertifiedTree := certificateChild true tree256
  let tree265 : CertifiedTree := certificateChild false tree264
  let tree266 : CertifiedTree := certificatePair tree263 tree265
  let tree267 : CertifiedTree := certificateChild true tree264
  let tree268 : CertifiedTree := certificatePair tree266 tree267
  let tree269 : CertifiedTree := certificateChild true tree244
  let tree270 : CertifiedTree := certificateChild false tree269
  let tree271 : CertifiedTree := certificatePair tree268 tree270
  let tree272 : CertifiedTree := certificateChild true tree269
  let tree273 : CertifiedTree := certificateChild false tree272
  let tree274 : CertifiedTree := certificateChild true tree272
  let tree275 : CertifiedTree := certificateChild false tree274
  let tree276 : CertifiedTree := certificateChild true tree274
  let tree277 : CertifiedTree := certificateChild false tree276
  let tree278 : CertifiedTree := certificatePair tree275 tree277
  let tree279 : CertifiedTree := certificatePair tree273 tree278
  let tree280 : CertifiedTree := certificateChild true tree276
  let tree281 : CertifiedTree := ⟨certM5D9p5bW8, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w8⟩
  let tree282 : CertifiedTree := certificateChild false tree281
  let tree283 : CertifiedTree := certificateChild false tree282
  let tree284 : CertifiedTree := certificateChild false tree283
  let tree285 : CertifiedTree := certificateChild false tree284
  let tree286 : CertifiedTree := certificateChild false tree285
  let tree287 : CertifiedTree := certificatePair tree280 tree286
  let tree288 : CertifiedTree := certificateChild true tree285
  let tree289 : CertifiedTree := certificateChild true tree284
  let tree290 : CertifiedTree := certificateChild false tree289
  let tree291 : CertifiedTree := certificatePair tree288 tree290
  let tree292 : CertifiedTree := certificatePair tree287 tree291
  let tree293 : CertifiedTree := certificatePair tree279 tree292
  let tree294 : CertifiedTree := certificatePair tree271 tree293
  let tree295 : CertifiedTree := certificatePair tree262 tree294
  let tree296 : CertifiedTree := certificatePair tree227 tree295
  let tree297 : CertifiedTree := certificatePair tree146 tree296
  have htree : certM5D9p5W2 = tree297.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree297.2

end PinwheelDensity.ExactRange.Cover
