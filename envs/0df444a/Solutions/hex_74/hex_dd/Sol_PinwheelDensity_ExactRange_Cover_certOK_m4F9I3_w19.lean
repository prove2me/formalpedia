-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w19
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:31:42.026967+00:00
-- url     : https://prove2.me/submissions/9499cfb4-7dde-4c3a-b644-736667b96f73

import Theorems.hex_f8.hex_3e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w38
import Theorems.hex_54.hex_05.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w39
import Theorems.hex_ee.hex_99.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w40
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_85.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w19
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
    btOK certM4F9I3W19 = true := by
  let tree0 : CertifiedTree := ⟨certM4F9I3bW38, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w38⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild true tree5
  let tree8 : CertifiedTree := certificateChild true tree1
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificatePair tree7 tree11
  let tree13 : CertifiedTree := certificatePair tree6 tree12
  let tree14 : CertifiedTree := certificateChild true tree10
  let tree15 : CertifiedTree := certificateChild true tree9
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificatePair tree14 tree16
  let tree18 : CertifiedTree := certificatePair tree13 tree17
  let tree19 : CertifiedTree := certificateChild true tree15
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild true tree19
  let tree22 : CertifiedTree := certificateChild true tree8
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificatePair tree21 tree25
  let tree27 : CertifiedTree := certificatePair tree20 tree26
  let tree28 : CertifiedTree := certificateChild true tree24
  let tree29 : CertifiedTree := certificateChild true tree23
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificatePair tree28 tree30
  let tree32 : CertifiedTree := certificateChild true tree29
  let tree33 : CertifiedTree := certificateChild true tree22
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificatePair tree32 tree35
  let tree37 : CertifiedTree := certificatePair tree31 tree36
  let tree38 : CertifiedTree := certificatePair tree27 tree37
  let tree39 : CertifiedTree := certificatePair tree18 tree38
  let tree40 : CertifiedTree := certificateChild true tree34
  let tree41 : CertifiedTree := certificateChild true tree33
  let tree42 : CertifiedTree := certificatePair tree40 tree41
  let tree43 : CertifiedTree := certificateChild true tree0
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild true tree46
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificatePair tree47 tree49
  let tree51 : CertifiedTree := certificateChild true tree48
  let tree52 : CertifiedTree := certificateChild true tree45
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree51 tree54
  let tree56 : CertifiedTree := certificatePair tree50 tree55
  let tree57 : CertifiedTree := certificatePair tree42 tree56
  let tree58 : CertifiedTree := certificateChild true tree53
  let tree59 : CertifiedTree := certificateChild true tree52
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificatePair tree58 tree60
  let tree62 : CertifiedTree := certificateChild true tree59
  let tree63 : CertifiedTree := certificateChild true tree44
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificatePair tree62 tree66
  let tree68 : CertifiedTree := certificatePair tree61 tree67
  let tree69 : CertifiedTree := certificateChild true tree65
  let tree70 : CertifiedTree := certificateChild true tree64
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificatePair tree69 tree71
  let tree73 : CertifiedTree := certificateChild true tree70
  let tree74 : CertifiedTree := certificateChild true tree63
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificatePair tree73 tree76
  let tree78 : CertifiedTree := certificatePair tree72 tree77
  let tree79 : CertifiedTree := certificatePair tree68 tree78
  let tree80 : CertifiedTree := certificatePair tree57 tree79
  let tree81 : CertifiedTree := certificatePair tree39 tree80
  let tree82 : CertifiedTree := certificateChild true tree75
  let tree83 : CertifiedTree := certificateChild true tree74
  let tree84 : CertifiedTree := certificatePair tree82 tree83
  let tree85 : CertifiedTree := certificateChild true tree43
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificateChild true tree87
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree88 tree90
  let tree92 : CertifiedTree := certificateChild true tree89
  let tree93 : CertifiedTree := certificateChild true tree86
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificatePair tree92 tree95
  let tree97 : CertifiedTree := certificatePair tree91 tree96
  let tree98 : CertifiedTree := certificatePair tree84 tree97
  let tree99 : CertifiedTree := certificateChild true tree94
  let tree100 : CertifiedTree := certificateChild true tree93
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificatePair tree99 tree101
  let tree103 : CertifiedTree := certificateChild true tree100
  let tree104 : CertifiedTree := certificateChild true tree85
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificatePair tree103 tree107
  let tree109 : CertifiedTree := certificatePair tree102 tree108
  let tree110 : CertifiedTree := certificateChild true tree106
  let tree111 : CertifiedTree := certificateChild true tree105
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificatePair tree110 tree112
  let tree114 : CertifiedTree := certificateChild true tree111
  let tree115 : CertifiedTree := certificateChild true tree104
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree114 tree117
  let tree119 : CertifiedTree := certificatePair tree113 tree118
  let tree120 : CertifiedTree := certificatePair tree109 tree119
  let tree121 : CertifiedTree := certificatePair tree98 tree120
  let tree122 : CertifiedTree := certificateChild true tree116
  let tree123 : CertifiedTree := certificateChild true tree115
  let tree124 : CertifiedTree := certificatePair tree122 tree123
  let tree125 : CertifiedTree := ⟨certM4F9I3bW39, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w39⟩
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificateChild true tree129
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificatePair tree130 tree132
  let tree134 : CertifiedTree := certificateChild true tree131
  let tree135 : CertifiedTree := certificateChild true tree128
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificatePair tree134 tree137
  let tree139 : CertifiedTree := certificatePair tree133 tree138
  let tree140 : CertifiedTree := certificatePair tree124 tree139
  let tree141 : CertifiedTree := certificateChild true tree136
  let tree142 : CertifiedTree := certificateChild true tree135
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificatePair tree141 tree143
  let tree145 : CertifiedTree := certificateChild true tree142
  let tree146 : CertifiedTree := certificateChild true tree127
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificatePair tree145 tree148
  let tree150 : CertifiedTree := certificatePair tree144 tree149
  let tree151 : CertifiedTree := certificateChild true tree147
  let tree152 : CertifiedTree := certificateChild true tree146
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificatePair tree151 tree153
  let tree155 : CertifiedTree := certificatePair tree150 tree154
  let tree156 : CertifiedTree := certificatePair tree140 tree155
  let tree157 : CertifiedTree := certificatePair tree121 tree156
  let tree158 : CertifiedTree := certificatePair tree81 tree157
  let tree159 : CertifiedTree := certificateChild true tree152
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificateChild true tree159
  let tree162 : CertifiedTree := certificateChild true tree126
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificatePair tree161 tree165
  let tree167 : CertifiedTree := certificatePair tree160 tree166
  let tree168 : CertifiedTree := certificateChild true tree164
  let tree169 : CertifiedTree := certificateChild true tree163
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificatePair tree168 tree170
  let tree172 : CertifiedTree := certificatePair tree167 tree171
  let tree173 : CertifiedTree := certificateChild true tree169
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificateChild true tree173
  let tree176 : CertifiedTree := certificateChild true tree162
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificatePair tree175 tree178
  let tree180 : CertifiedTree := certificatePair tree174 tree179
  let tree181 : CertifiedTree := certificateChild true tree177
  let tree182 : CertifiedTree := certificateChild true tree176
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificatePair tree181 tree183
  let tree185 : CertifiedTree := certificatePair tree180 tree184
  let tree186 : CertifiedTree := certificatePair tree172 tree185
  let tree187 : CertifiedTree := certificateChild true tree182
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificateChild true tree187
  let tree190 : CertifiedTree := certificateChild true tree125
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificateChild false tree193
  let tree195 : CertifiedTree := certificatePair tree189 tree194
  let tree196 : CertifiedTree := certificatePair tree188 tree195
  let tree197 : CertifiedTree := certificateChild true tree193
  let tree198 : CertifiedTree := certificateChild true tree192
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificatePair tree197 tree199
  let tree201 : CertifiedTree := certificatePair tree196 tree200
  let tree202 : CertifiedTree := certificateChild true tree198
  let tree203 : CertifiedTree := certificateChild true tree191
  let tree204 : CertifiedTree := certificateChild false tree203
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild true tree204
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificatePair tree205 tree207
  let tree209 : CertifiedTree := certificatePair tree202 tree208
  let tree210 : CertifiedTree := certificateChild true tree206
  let tree211 : CertifiedTree := certificateChild true tree203
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificatePair tree210 tree213
  let tree215 : CertifiedTree := certificateChild true tree212
  let tree216 : CertifiedTree := certificateChild true tree211
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificatePair tree215 tree217
  let tree219 : CertifiedTree := certificatePair tree214 tree218
  let tree220 : CertifiedTree := certificatePair tree209 tree219
  let tree221 : CertifiedTree := certificatePair tree201 tree220
  let tree222 : CertifiedTree := certificatePair tree186 tree221
  let tree223 : CertifiedTree := certificateChild true tree216
  let tree224 : CertifiedTree := certificateChild true tree190
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificateChild false tree226
  let tree228 : CertifiedTree := certificateChild true tree226
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificatePair tree227 tree229
  let tree231 : CertifiedTree := certificatePair tree223 tree230
  let tree232 : CertifiedTree := certificateChild true tree228
  let tree233 : CertifiedTree := certificateChild true tree225
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificatePair tree232 tree235
  let tree237 : CertifiedTree := certificateChild true tree234
  let tree238 : CertifiedTree := certificateChild true tree233
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificatePair tree237 tree239
  let tree241 : CertifiedTree := certificatePair tree236 tree240
  let tree242 : CertifiedTree := certificatePair tree231 tree241
  let tree243 : CertifiedTree := certificateChild true tree238
  let tree244 : CertifiedTree := certificateChild true tree224
  let tree245 : CertifiedTree := certificateChild false tree244
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificatePair tree243 tree246
  let tree248 : CertifiedTree := certificateChild true tree245
  let tree249 : CertifiedTree := certificatePair tree247 tree248
  let tree250 : CertifiedTree := certificateChild true tree244
  let tree251 : CertifiedTree := certificatePair tree249 tree250
  let tree252 : CertifiedTree := certificatePair tree242 tree251
  let tree253 : CertifiedTree := ⟨certM4F9I3bW40, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w40⟩
  let tree254 : CertifiedTree := certificateChild false tree253
  let tree255 : CertifiedTree := certificateChild false tree254
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificateChild false tree256
  let tree258 : CertifiedTree := certificateChild true tree256
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificateChild true tree258
  let tree261 : CertifiedTree := certificateChild false tree260
  let tree262 : CertifiedTree := certificatePair tree259 tree261
  let tree263 : CertifiedTree := certificateChild true tree260
  let tree264 : CertifiedTree := certificateChild true tree255
  let tree265 : CertifiedTree := certificateChild false tree264
  let tree266 : CertifiedTree := certificateChild false tree265
  let tree267 : CertifiedTree := certificatePair tree263 tree266
  let tree268 : CertifiedTree := certificatePair tree262 tree267
  let tree269 : CertifiedTree := certificatePair tree257 tree268
  let tree270 : CertifiedTree := certificateChild true tree265
  let tree271 : CertifiedTree := certificateChild true tree264
  let tree272 : CertifiedTree := certificateChild false tree271
  let tree273 : CertifiedTree := certificateChild true tree271
  let tree274 : CertifiedTree := certificateChild false tree273
  let tree275 : CertifiedTree := certificatePair tree272 tree274
  let tree276 : CertifiedTree := certificatePair tree270 tree275
  let tree277 : CertifiedTree := certificateChild true tree273
  let tree278 : CertifiedTree := certificateChild true tree254
  let tree279 : CertifiedTree := certificateChild false tree278
  let tree280 : CertifiedTree := certificateChild false tree279
  let tree281 : CertifiedTree := certificateChild false tree280
  let tree282 : CertifiedTree := certificatePair tree277 tree281
  let tree283 : CertifiedTree := certificateChild true tree280
  let tree284 : CertifiedTree := certificatePair tree282 tree283
  let tree285 : CertifiedTree := certificatePair tree276 tree284
  let tree286 : CertifiedTree := certificatePair tree269 tree285
  let tree287 : CertifiedTree := certificatePair tree252 tree286
  let tree288 : CertifiedTree := certificatePair tree222 tree287
  let tree289 : CertifiedTree := certificatePair tree158 tree288
  have htree : certM4F9I3W19 = tree289.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree289.2

end PinwheelDensity.ExactRange.Cover
