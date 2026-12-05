-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:20.677832+00:00
-- url     : https://prove2.me/submissions/cf7fc566-9cec-4999-9a80-92421b360c0d

import Theorems.hex_d3.hex_b1.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w10
import Theorems.hex_0c.hex_a7.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w11
import Theorems.hex_5c.hex_05.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w12
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_67.hex_86.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w5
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
    btOK certM4F9I3W5 = true := by
  let tree0 : CertifiedTree := ⟨certM4F9I3bW10, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w10⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild true tree5
  let tree8 : CertifiedTree := certificateChild true tree3
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree7 tree10
  let tree12 : CertifiedTree := certificatePair tree6 tree11
  let tree13 : CertifiedTree := certificateChild true tree9
  let tree14 : CertifiedTree := certificateChild true tree8
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificatePair tree13 tree15
  let tree17 : CertifiedTree := certificateChild true tree14
  let tree18 : CertifiedTree := certificatePair tree16 tree17
  let tree19 : CertifiedTree := certificatePair tree12 tree18
  let tree20 : CertifiedTree := certificateChild true tree1
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificateChild true tree21
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild true tree23
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild true tree25
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificatePair tree26 tree28
  let tree30 : CertifiedTree := certificatePair tree24 tree29
  let tree31 : CertifiedTree := certificatePair tree22 tree30
  let tree32 : CertifiedTree := certificatePair tree19 tree31
  let tree33 : CertifiedTree := certificateChild true tree27
  let tree34 : CertifiedTree := certificateChild true tree20
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificatePair tree33 tree36
  let tree38 : CertifiedTree := certificateChild true tree35
  let tree39 : CertifiedTree := certificateChild true tree34
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificatePair tree38 tree40
  let tree42 : CertifiedTree := certificatePair tree37 tree41
  let tree43 : CertifiedTree := certificateChild true tree39
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild true tree43
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificatePair tree44 tree46
  let tree48 : CertifiedTree := certificateChild true tree45
  let tree49 : CertifiedTree := certificateChild true tree0
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree48 tree54
  let tree56 : CertifiedTree := certificatePair tree47 tree55
  let tree57 : CertifiedTree := certificateChild true tree53
  let tree58 : CertifiedTree := certificateChild true tree52
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree57 tree59
  let tree61 : CertifiedTree := certificateChild true tree58
  let tree62 : CertifiedTree := certificateChild true tree51
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificatePair tree61 tree64
  let tree66 : CertifiedTree := certificatePair tree60 tree65
  let tree67 : CertifiedTree := certificatePair tree56 tree66
  let tree68 : CertifiedTree := certificatePair tree42 tree67
  let tree69 : CertifiedTree := certificatePair tree32 tree68
  let tree70 : CertifiedTree := certificateChild true tree63
  let tree71 : CertifiedTree := certificateChild true tree62
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificateChild true tree71
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificatePair tree72 tree74
  let tree76 : CertifiedTree := certificatePair tree70 tree75
  let tree77 : CertifiedTree := certificateChild true tree73
  let tree78 : CertifiedTree := certificateChild true tree50
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree77 tree81
  let tree83 : CertifiedTree := certificateChild true tree80
  let tree84 : CertifiedTree := certificateChild true tree79
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificatePair tree83 tree85
  let tree87 : CertifiedTree := certificatePair tree82 tree86
  let tree88 : CertifiedTree := certificatePair tree76 tree87
  let tree89 : CertifiedTree := certificateChild true tree84
  let tree90 : CertifiedTree := certificateChild true tree78
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree89 tree92
  let tree94 : CertifiedTree := certificateChild true tree91
  let tree95 : CertifiedTree := certificateChild true tree90
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificatePair tree94 tree96
  let tree98 : CertifiedTree := certificatePair tree93 tree97
  let tree99 : CertifiedTree := certificateChild true tree95
  let tree100 : CertifiedTree := certificateChild true tree49
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificatePair tree99 tree103
  let tree105 : CertifiedTree := certificatePair tree98 tree104
  let tree106 : CertifiedTree := certificatePair tree88 tree105
  let tree107 : CertifiedTree := certificateChild true tree102
  let tree108 : CertifiedTree := certificateChild true tree101
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificatePair tree107 tree109
  let tree111 : CertifiedTree := certificateChild true tree108
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild true tree111
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificatePair tree112 tree114
  let tree116 : CertifiedTree := certificateChild true tree113
  let tree117 : CertifiedTree := certificateChild true tree100
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificatePair tree116 tree120
  let tree122 : CertifiedTree := certificatePair tree115 tree121
  let tree123 : CertifiedTree := certificatePair tree110 tree122
  let tree124 : CertifiedTree := certificateChild true tree119
  let tree125 : CertifiedTree := certificateChild true tree118
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificatePair tree124 tree126
  let tree128 : CertifiedTree := certificateChild true tree125
  let tree129 : CertifiedTree := certificatePair tree127 tree128
  let tree130 : CertifiedTree := certificateChild true tree117
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild true tree130
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild true tree132
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree133 tree135
  let tree137 : CertifiedTree := certificatePair tree131 tree136
  let tree138 : CertifiedTree := certificatePair tree129 tree137
  let tree139 : CertifiedTree := certificatePair tree123 tree138
  let tree140 : CertifiedTree := certificatePair tree106 tree139
  let tree141 : CertifiedTree := certificatePair tree69 tree140
  let tree142 : CertifiedTree := certificateChild true tree134
  let tree143 : CertifiedTree := ⟨certM4F9I3bW11, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w11⟩
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild true tree147
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificatePair tree148 tree150
  let tree152 : CertifiedTree := certificatePair tree142 tree151
  let tree153 : CertifiedTree := certificateChild true tree149
  let tree154 : CertifiedTree := certificateChild true tree146
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificatePair tree153 tree155
  let tree157 : CertifiedTree := certificateChild true tree154
  let tree158 : CertifiedTree := certificatePair tree156 tree157
  let tree159 : CertifiedTree := certificatePair tree152 tree158
  let tree160 : CertifiedTree := certificateChild true tree145
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificateChild true tree161
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificatePair tree162 tree164
  let tree166 : CertifiedTree := certificateChild true tree163
  let tree167 : CertifiedTree := certificateChild true tree160
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificatePair tree166 tree169
  let tree171 : CertifiedTree := certificatePair tree165 tree170
  let tree172 : CertifiedTree := certificateChild true tree168
  let tree173 : CertifiedTree := certificateChild true tree167
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificatePair tree172 tree174
  let tree176 : CertifiedTree := certificateChild true tree173
  let tree177 : CertifiedTree := certificateChild true tree144
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificatePair tree176 tree180
  let tree182 : CertifiedTree := certificatePair tree175 tree181
  let tree183 : CertifiedTree := certificatePair tree171 tree182
  let tree184 : CertifiedTree := certificatePair tree159 tree183
  let tree185 : CertifiedTree := certificateChild true tree179
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild true tree185
  let tree188 : CertifiedTree := certificateChild true tree178
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificateChild false tree189
  let tree191 : CertifiedTree := certificatePair tree187 tree190
  let tree192 : CertifiedTree := certificatePair tree186 tree191
  let tree193 : CertifiedTree := certificateChild true tree189
  let tree194 : CertifiedTree := certificateChild true tree188
  let tree195 : CertifiedTree := certificateChild false tree194
  let tree196 : CertifiedTree := certificatePair tree193 tree195
  let tree197 : CertifiedTree := certificateChild true tree194
  let tree198 : CertifiedTree := certificateChild true tree177
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificatePair tree197 tree200
  let tree202 : CertifiedTree := certificatePair tree196 tree201
  let tree203 : CertifiedTree := certificatePair tree192 tree202
  let tree204 : CertifiedTree := certificateChild true tree199
  let tree205 : CertifiedTree := certificateChild true tree198
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificatePair tree204 tree206
  let tree208 : CertifiedTree := certificateChild true tree205
  let tree209 : CertifiedTree := certificateChild true tree143
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificateChild true tree212
  let tree215 : CertifiedTree := certificateChild false tree214
  let tree216 : CertifiedTree := certificatePair tree213 tree215
  let tree217 : CertifiedTree := certificatePair tree208 tree216
  let tree218 : CertifiedTree := certificatePair tree207 tree217
  let tree219 : CertifiedTree := certificatePair tree203 tree218
  let tree220 : CertifiedTree := certificatePair tree184 tree219
  let tree221 : CertifiedTree := certificateChild true tree214
  let tree222 : CertifiedTree := certificateChild true tree211
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificateChild true tree222
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificatePair tree223 tree225
  let tree227 : CertifiedTree := certificatePair tree221 tree226
  let tree228 : CertifiedTree := certificateChild true tree224
  let tree229 : CertifiedTree := certificateChild true tree210
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificatePair tree228 tree231
  let tree233 : CertifiedTree := certificateChild true tree230
  let tree234 : CertifiedTree := certificatePair tree232 tree233
  let tree235 : CertifiedTree := certificatePair tree227 tree234
  let tree236 : CertifiedTree := certificateChild true tree229
  let tree237 : CertifiedTree := certificateChild true tree209
  let tree238 : CertifiedTree := certificateChild false tree237
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificateChild false tree239
  let tree241 : CertifiedTree := certificateChild true tree239
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificatePair tree240 tree242
  let tree244 : CertifiedTree := certificateChild true tree241
  let tree245 : CertifiedTree := certificateChild true tree238
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificatePair tree244 tree247
  let tree249 : CertifiedTree := certificatePair tree243 tree248
  let tree250 : CertifiedTree := certificatePair tree236 tree249
  let tree251 : CertifiedTree := certificatePair tree235 tree250
  let tree252 : CertifiedTree := certificateChild true tree246
  let tree253 : CertifiedTree := certificateChild true tree245
  let tree254 : CertifiedTree := certificateChild false tree253
  let tree255 : CertifiedTree := certificatePair tree252 tree254
  let tree256 : CertifiedTree := certificateChild true tree253
  let tree257 : CertifiedTree := certificateChild true tree237
  let tree258 : CertifiedTree := certificateChild false tree257
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificatePair tree256 tree259
  let tree261 : CertifiedTree := certificatePair tree255 tree260
  let tree262 : CertifiedTree := certificateChild true tree258
  let tree263 : CertifiedTree := certificateChild true tree257
  let tree264 : CertifiedTree := certificateChild false tree263
  let tree265 : CertifiedTree := certificatePair tree262 tree264
  let tree266 : CertifiedTree := certificatePair tree261 tree265
  let tree267 : CertifiedTree := certificateChild true tree263
  let tree268 : CertifiedTree := ⟨certM4F9I3bW12, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w12⟩
  let tree269 : CertifiedTree := certificateChild false tree268
  let tree270 : CertifiedTree := certificateChild false tree269
  let tree271 : CertifiedTree := certificateChild false tree270
  let tree272 : CertifiedTree := certificateChild false tree271
  let tree273 : CertifiedTree := certificateChild false tree272
  let tree274 : CertifiedTree := certificatePair tree267 tree273
  let tree275 : CertifiedTree := certificateChild true tree272
  let tree276 : CertifiedTree := certificateChild true tree271
  let tree277 : CertifiedTree := certificateChild false tree276
  let tree278 : CertifiedTree := certificatePair tree275 tree277
  let tree279 : CertifiedTree := certificatePair tree274 tree278
  let tree280 : CertifiedTree := certificatePair tree266 tree279
  let tree281 : CertifiedTree := certificatePair tree251 tree280
  let tree282 : CertifiedTree := certificatePair tree220 tree281
  let tree283 : CertifiedTree := certificatePair tree141 tree282
  have htree : certM4F9I3W5 = tree283.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree283.2

end PinwheelDensity.ExactRange.Cover
