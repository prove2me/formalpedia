-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w25
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:21.570605+00:00
-- url     : https://prove2.me/submissions/47da0773-1278-439a-9b5e-07b8e680707d

import Theorems.hex_32.hex_51.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w67
import Theorems.hex_b3.hex_8d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w68
import Theorems.hex_9c.hex_51.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w69
import Theorems.hex_42.hex_dd.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w70
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_13.hex_bb.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w25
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
    btOK certM5D9p5W25 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW67, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w67⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := ⟨certM5D9p5bW68, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w68⟩
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificatePair tree5 tree11
  let tree13 : CertifiedTree := certificateChild true tree10
  let tree14 : CertifiedTree := certificateChild true tree9
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificatePair tree13 tree15
  let tree17 : CertifiedTree := certificatePair tree12 tree16
  let tree18 : CertifiedTree := certificateChild true tree14
  let tree19 : CertifiedTree := certificateChild true tree8
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild true tree20
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificatePair tree21 tree23
  let tree25 : CertifiedTree := certificatePair tree18 tree24
  let tree26 : CertifiedTree := certificatePair tree17 tree25
  let tree27 : CertifiedTree := certificateChild true tree22
  let tree28 : CertifiedTree := certificateChild true tree19
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificatePair tree27 tree29
  let tree31 : CertifiedTree := certificateChild true tree28
  let tree32 : CertifiedTree := certificatePair tree30 tree31
  let tree33 : CertifiedTree := certificateChild true tree7
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificatePair tree32 tree34
  let tree36 : CertifiedTree := certificatePair tree26 tree35
  let tree37 : CertifiedTree := certificateChild true tree33
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificateChild true tree38
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree39 tree41
  let tree43 : CertifiedTree := certificateChild true tree40
  let tree44 : CertifiedTree := certificateChild true tree37
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificatePair tree43 tree45
  let tree47 : CertifiedTree := certificatePair tree42 tree46
  let tree48 : CertifiedTree := certificateChild true tree44
  let tree49 : CertifiedTree := certificateChild true tree6
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificatePair tree48 tree52
  let tree54 : CertifiedTree := certificatePair tree47 tree53
  let tree55 : CertifiedTree := certificateChild true tree51
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificateChild true tree55
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificateChild true tree57
  let tree61 : CertifiedTree := certificateChild true tree50
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificatePair tree60 tree63
  let tree65 : CertifiedTree := certificatePair tree59 tree64
  let tree66 : CertifiedTree := certificateChild true tree62
  let tree67 : CertifiedTree := certificateChild true tree61
  let tree68 : CertifiedTree := certificatePair tree66 tree67
  let tree69 : CertifiedTree := certificatePair tree65 tree68
  let tree70 : CertifiedTree := certificatePair tree54 tree69
  let tree71 : CertifiedTree := certificatePair tree36 tree70
  let tree72 : CertifiedTree := certificateChild true tree49
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificateChild true tree73
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificateChild true tree75
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificatePair tree76 tree78
  let tree80 : CertifiedTree := certificatePair tree74 tree79
  let tree81 : CertifiedTree := certificateChild true tree77
  let tree82 : CertifiedTree := certificateChild true tree72
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificatePair tree81 tree84
  let tree86 : CertifiedTree := certificateChild true tree83
  let tree87 : CertifiedTree := certificatePair tree85 tree86
  let tree88 : CertifiedTree := certificatePair tree80 tree87
  let tree89 : CertifiedTree := certificateChild true tree82
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificateChild true tree89
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree90 tree92
  let tree94 : CertifiedTree := certificateChild true tree91
  let tree95 : CertifiedTree := ⟨certM5D9p5bW69, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w69⟩
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificatePair tree94 tree100
  let tree102 : CertifiedTree := certificatePair tree93 tree101
  let tree103 : CertifiedTree := certificateChild true tree99
  let tree104 : CertifiedTree := certificateChild true tree98
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificatePair tree103 tree105
  let tree107 : CertifiedTree := certificateChild true tree104
  let tree108 : CertifiedTree := certificateChild true tree97
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificatePair tree107 tree109
  let tree111 : CertifiedTree := certificatePair tree106 tree110
  let tree112 : CertifiedTree := certificatePair tree102 tree111
  let tree113 : CertifiedTree := certificatePair tree88 tree112
  let tree114 : CertifiedTree := certificateChild true tree108
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild true tree114
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree115 tree117
  let tree119 : CertifiedTree := certificateChild true tree116
  let tree120 : CertifiedTree := certificateChild true tree96
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificatePair tree119 tree123
  let tree125 : CertifiedTree := certificatePair tree118 tree124
  let tree126 : CertifiedTree := certificateChild true tree122
  let tree127 : CertifiedTree := certificateChild true tree121
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificatePair tree126 tree128
  let tree130 : CertifiedTree := certificateChild true tree127
  let tree131 : CertifiedTree := certificatePair tree129 tree130
  let tree132 : CertifiedTree := certificatePair tree125 tree131
  let tree133 : CertifiedTree := certificateChild true tree120
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild true tree133
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild true tree135
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificatePair tree136 tree138
  let tree140 : CertifiedTree := certificatePair tree134 tree139
  let tree141 : CertifiedTree := certificateChild true tree137
  let tree142 : CertifiedTree := certificateChild true tree95
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificatePair tree141 tree146
  let tree148 : CertifiedTree := certificateChild true tree145
  let tree149 : CertifiedTree := certificateChild true tree144
  let tree150 : CertifiedTree := certificatePair tree148 tree149
  let tree151 : CertifiedTree := certificatePair tree147 tree150
  let tree152 : CertifiedTree := certificatePair tree140 tree151
  let tree153 : CertifiedTree := certificatePair tree132 tree152
  let tree154 : CertifiedTree := certificatePair tree113 tree153
  let tree155 : CertifiedTree := certificatePair tree71 tree154
  let tree156 : CertifiedTree := certificateChild true tree143
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild true tree156
  let tree159 : CertifiedTree := certificateChild false tree158
  let tree160 : CertifiedTree := certificateChild true tree158
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificatePair tree159 tree161
  let tree163 : CertifiedTree := certificatePair tree157 tree162
  let tree164 : CertifiedTree := certificateChild true tree160
  let tree165 : CertifiedTree := certificateChild true tree142
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree164 tree168
  let tree170 : CertifiedTree := certificateChild true tree167
  let tree171 : CertifiedTree := certificateChild true tree166
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificatePair tree170 tree172
  let tree174 : CertifiedTree := certificatePair tree169 tree173
  let tree175 : CertifiedTree := certificatePair tree163 tree174
  let tree176 : CertifiedTree := certificateChild true tree171
  let tree177 : CertifiedTree := certificateChild true tree165
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificatePair tree176 tree178
  let tree180 : CertifiedTree := certificateChild true tree177
  let tree181 : CertifiedTree := certificateChild false tree180
  let tree182 : CertifiedTree := certificateChild true tree180
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificatePair tree181 tree183
  let tree185 : CertifiedTree := certificateChild true tree182
  let tree186 : CertifiedTree := ⟨certM5D9p5bW70, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w70⟩
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificateChild false tree189
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificatePair tree185 tree191
  let tree193 : CertifiedTree := certificatePair tree184 tree192
  let tree194 : CertifiedTree := certificatePair tree179 tree193
  let tree195 : CertifiedTree := certificatePair tree175 tree194
  let tree196 : CertifiedTree := certificateChild true tree190
  let tree197 : CertifiedTree := certificateChild true tree189
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificatePair tree196 tree198
  let tree200 : CertifiedTree := certificateChild true tree197
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificateChild true tree200
  let tree203 : CertifiedTree := certificateChild false tree202
  let tree204 : CertifiedTree := certificatePair tree201 tree203
  let tree205 : CertifiedTree := certificateChild true tree202
  let tree206 : CertifiedTree := certificateChild true tree188
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificateChild false tree208
  let tree210 : CertifiedTree := certificatePair tree205 tree209
  let tree211 : CertifiedTree := certificatePair tree204 tree210
  let tree212 : CertifiedTree := certificatePair tree199 tree211
  let tree213 : CertifiedTree := certificateChild true tree208
  let tree214 : CertifiedTree := certificateChild true tree207
  let tree215 : CertifiedTree := certificateChild false tree214
  let tree216 : CertifiedTree := certificatePair tree213 tree215
  let tree217 : CertifiedTree := certificateChild true tree214
  let tree218 : CertifiedTree := certificateChild true tree206
  let tree219 : CertifiedTree := certificateChild false tree218
  let tree220 : CertifiedTree := certificateChild false tree219
  let tree221 : CertifiedTree := certificatePair tree217 tree220
  let tree222 : CertifiedTree := certificatePair tree216 tree221
  let tree223 : CertifiedTree := certificateChild true tree219
  let tree224 : CertifiedTree := certificateChild true tree218
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificatePair tree223 tree225
  let tree227 : CertifiedTree := certificateChild true tree224
  let tree228 : CertifiedTree := certificateChild false tree227
  let tree229 : CertifiedTree := certificateChild true tree227
  let tree230 : CertifiedTree := certificateChild true tree187
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificateChild false tree231
  let tree233 : CertifiedTree := certificateChild false tree232
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificatePair tree229 tree234
  let tree236 : CertifiedTree := certificatePair tree228 tree235
  let tree237 : CertifiedTree := certificatePair tree226 tree236
  let tree238 : CertifiedTree := certificatePair tree222 tree237
  let tree239 : CertifiedTree := certificatePair tree212 tree238
  let tree240 : CertifiedTree := certificatePair tree195 tree239
  let tree241 : CertifiedTree := certificateChild true tree233
  let tree242 : CertifiedTree := certificateChild true tree232
  let tree243 : CertifiedTree := certificateChild false tree242
  let tree244 : CertifiedTree := certificatePair tree241 tree243
  let tree245 : CertifiedTree := certificateChild true tree242
  let tree246 : CertifiedTree := certificateChild true tree231
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificatePair tree245 tree248
  let tree250 : CertifiedTree := certificatePair tree244 tree249
  let tree251 : CertifiedTree := certificateChild true tree247
  let tree252 : CertifiedTree := certificateChild true tree246
  let tree253 : CertifiedTree := certificateChild false tree252
  let tree254 : CertifiedTree := certificatePair tree251 tree253
  let tree255 : CertifiedTree := certificateChild true tree252
  let tree256 : CertifiedTree := certificatePair tree254 tree255
  let tree257 : CertifiedTree := certificatePair tree250 tree256
  let tree258 : CertifiedTree := certificateChild true tree230
  let tree259 : CertifiedTree := certificatePair tree257 tree258
  let tree260 : CertifiedTree := certificateChild true tree186
  let tree261 : CertifiedTree := certificateChild false tree260
  let tree262 : CertifiedTree := certificateChild false tree261
  let tree263 : CertifiedTree := certificateChild false tree262
  let tree264 : CertifiedTree := certificateChild true tree262
  let tree265 : CertifiedTree := certificateChild false tree264
  let tree266 : CertifiedTree := certificateChild true tree264
  let tree267 : CertifiedTree := certificateChild false tree266
  let tree268 : CertifiedTree := certificateChild true tree266
  let tree269 : CertifiedTree := certificateChild false tree268
  let tree270 : CertifiedTree := certificatePair tree267 tree269
  let tree271 : CertifiedTree := certificatePair tree265 tree270
  let tree272 : CertifiedTree := certificatePair tree263 tree271
  let tree273 : CertifiedTree := certificateChild true tree268
  let tree274 : CertifiedTree := certificateChild true tree261
  let tree275 : CertifiedTree := certificateChild false tree274
  let tree276 : CertifiedTree := certificateChild false tree275
  let tree277 : CertifiedTree := certificateChild false tree276
  let tree278 : CertifiedTree := certificatePair tree273 tree277
  let tree279 : CertifiedTree := certificateChild true tree276
  let tree280 : CertifiedTree := certificateChild true tree275
  let tree281 : CertifiedTree := certificateChild false tree280
  let tree282 : CertifiedTree := certificatePair tree279 tree281
  let tree283 : CertifiedTree := certificatePair tree278 tree282
  let tree284 : CertifiedTree := certificateChild true tree280
  let tree285 : CertifiedTree := certificateChild true tree274
  let tree286 : CertifiedTree := certificateChild false tree285
  let tree287 : CertifiedTree := certificateChild false tree286
  let tree288 : CertifiedTree := certificatePair tree284 tree287
  let tree289 : CertifiedTree := certificateChild true tree286
  let tree290 : CertifiedTree := certificateChild true tree285
  let tree291 : CertifiedTree := certificateChild false tree290
  let tree292 : CertifiedTree := certificateChild true tree290
  let tree293 : CertifiedTree := certificateChild false tree292
  let tree294 : CertifiedTree := certificatePair tree291 tree293
  let tree295 : CertifiedTree := certificatePair tree289 tree294
  let tree296 : CertifiedTree := certificatePair tree288 tree295
  let tree297 : CertifiedTree := certificatePair tree283 tree296
  let tree298 : CertifiedTree := certificatePair tree272 tree297
  let tree299 : CertifiedTree := certificatePair tree259 tree298
  let tree300 : CertifiedTree := certificatePair tree240 tree299
  let tree301 : CertifiedTree := certificatePair tree155 tree300
  have htree : certM5D9p5W25 = tree301.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree301.2

end PinwheelDensity.ExactRange.Cover
