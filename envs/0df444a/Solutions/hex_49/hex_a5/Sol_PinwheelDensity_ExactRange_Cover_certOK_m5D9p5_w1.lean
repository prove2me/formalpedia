-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:51.495214+00:00
-- url     : https://prove2.me/submissions/a4a50265-b016-4a09-b386-21a2b8fdf043

import Theorems.hex_9b.hex_4f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w2
import Theorems.hex_c9.hex_d4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w3
import Theorems.hex_af.hex_6f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w4
import Theorems.hex_66.hex_a4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w5
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_26.hex_72.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w1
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
    btOK certM5D9p5W1 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW2, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w2⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree4
  let tree8 : CertifiedTree := certificatePair tree6 tree7
  let tree9 : CertifiedTree := certificateChild true tree2
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree8 tree10
  let tree12 : CertifiedTree := certificateChild true tree9
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild true tree13
  let tree16 : CertifiedTree := certificateChild true tree12
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificatePair tree15 tree17
  let tree19 : CertifiedTree := certificatePair tree14 tree18
  let tree20 : CertifiedTree := certificateChild true tree16
  let tree21 : CertifiedTree := ⟨certM5D9p5bW3, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w3⟩
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree20 tree26
  let tree28 : CertifiedTree := certificateChild true tree25
  let tree29 : CertifiedTree := certificateChild true tree24
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificatePair tree28 tree30
  let tree32 : CertifiedTree := certificatePair tree27 tree31
  let tree33 : CertifiedTree := certificatePair tree19 tree32
  let tree34 : CertifiedTree := certificatePair tree11 tree33
  let tree35 : CertifiedTree := certificateChild true tree29
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild true tree35
  let tree38 : CertifiedTree := certificateChild true tree23
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificatePair tree37 tree40
  let tree42 : CertifiedTree := certificatePair tree36 tree41
  let tree43 : CertifiedTree := certificateChild true tree39
  let tree44 : CertifiedTree := certificateChild true tree38
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild true tree44
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree45 tree47
  let tree49 : CertifiedTree := certificatePair tree43 tree48
  let tree50 : CertifiedTree := certificatePair tree42 tree49
  let tree51 : CertifiedTree := certificateChild true tree46
  let tree52 : CertifiedTree := certificateChild true tree22
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificatePair tree51 tree55
  let tree57 : CertifiedTree := certificateChild true tree54
  let tree58 : CertifiedTree := certificateChild true tree53
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree57 tree59
  let tree61 : CertifiedTree := certificatePair tree56 tree60
  let tree62 : CertifiedTree := certificateChild true tree58
  let tree63 : CertifiedTree := certificateChild true tree52
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild true tree64
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificatePair tree65 tree67
  let tree69 : CertifiedTree := certificatePair tree62 tree68
  let tree70 : CertifiedTree := certificatePair tree61 tree69
  let tree71 : CertifiedTree := certificatePair tree50 tree70
  let tree72 : CertifiedTree := certificatePair tree34 tree71
  let tree73 : CertifiedTree := certificateChild true tree66
  let tree74 : CertifiedTree := certificateChild true tree63
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificateChild true tree74
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificatePair tree75 tree77
  let tree79 : CertifiedTree := certificatePair tree73 tree78
  let tree80 : CertifiedTree := certificateChild true tree76
  let tree81 : CertifiedTree := certificateChild true tree21
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificatePair tree80 tree85
  let tree87 : CertifiedTree := certificateChild true tree84
  let tree88 : CertifiedTree := certificateChild true tree83
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificatePair tree87 tree89
  let tree91 : CertifiedTree := certificatePair tree86 tree90
  let tree92 : CertifiedTree := certificatePair tree79 tree91
  let tree93 : CertifiedTree := certificateChild true tree88
  let tree94 : CertifiedTree := certificateChild true tree82
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificateChild true tree95
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree96 tree98
  let tree100 : CertifiedTree := certificatePair tree93 tree99
  let tree101 : CertifiedTree := certificateChild true tree97
  let tree102 : CertifiedTree := certificateChild true tree94
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificatePair tree101 tree103
  let tree105 : CertifiedTree := certificateChild true tree102
  let tree106 : CertifiedTree := certificatePair tree104 tree105
  let tree107 : CertifiedTree := certificatePair tree100 tree106
  let tree108 : CertifiedTree := certificatePair tree92 tree107
  let tree109 : CertifiedTree := certificateChild true tree81
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificateChild true tree110
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificateChild true tree112
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificatePair tree113 tree115
  let tree117 : CertifiedTree := certificateChild true tree114
  let tree118 : CertifiedTree := certificateChild true tree109
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificatePair tree117 tree120
  let tree122 : CertifiedTree := certificatePair tree116 tree121
  let tree123 : CertifiedTree := certificatePair tree111 tree122
  let tree124 : CertifiedTree := certificateChild true tree119
  let tree125 : CertifiedTree := certificateChild true tree118
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild true tree125
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificatePair tree126 tree128
  let tree130 : CertifiedTree := certificatePair tree124 tree129
  let tree131 : CertifiedTree := certificateChild true tree127
  let tree132 : CertifiedTree := ⟨certM5D9p5bW4, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w4⟩
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificatePair tree131 tree137
  let tree139 : CertifiedTree := certificateChild true tree136
  let tree140 : CertifiedTree := certificateChild true tree135
  let tree141 : CertifiedTree := certificateChild false tree140
  let tree142 : CertifiedTree := certificatePair tree139 tree141
  let tree143 : CertifiedTree := certificatePair tree138 tree142
  let tree144 : CertifiedTree := certificatePair tree130 tree143
  let tree145 : CertifiedTree := certificatePair tree123 tree144
  let tree146 : CertifiedTree := certificatePair tree108 tree145
  let tree147 : CertifiedTree := certificatePair tree72 tree146
  let tree148 : CertifiedTree := certificateChild true tree140
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificateChild true tree148
  let tree151 : CertifiedTree := certificateChild true tree134
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificatePair tree150 tree153
  let tree155 : CertifiedTree := certificatePair tree149 tree154
  let tree156 : CertifiedTree := certificateChild true tree152
  let tree157 : CertifiedTree := certificateChild true tree151
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificateChild true tree157
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificatePair tree158 tree160
  let tree162 : CertifiedTree := certificatePair tree156 tree161
  let tree163 : CertifiedTree := certificatePair tree155 tree162
  let tree164 : CertifiedTree := certificateChild true tree159
  let tree165 : CertifiedTree := certificateChild true tree133
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificateChild true tree167
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificatePair tree168 tree170
  let tree172 : CertifiedTree := certificatePair tree164 tree171
  let tree173 : CertifiedTree := certificateChild true tree169
  let tree174 : CertifiedTree := certificateChild true tree166
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificatePair tree173 tree175
  let tree177 : CertifiedTree := certificateChild true tree174
  let tree178 : CertifiedTree := certificatePair tree176 tree177
  let tree179 : CertifiedTree := certificatePair tree172 tree178
  let tree180 : CertifiedTree := certificatePair tree163 tree179
  let tree181 : CertifiedTree := certificateChild true tree165
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificateChild true tree181
  let tree184 : CertifiedTree := certificateChild false tree183
  let tree185 : CertifiedTree := certificateChild true tree183
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificatePair tree184 tree186
  let tree188 : CertifiedTree := certificateChild true tree185
  let tree189 : CertifiedTree := certificateChild true tree132
  let tree190 : CertifiedTree := certificateChild false tree189
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree188 tree193
  let tree195 : CertifiedTree := certificatePair tree187 tree194
  let tree196 : CertifiedTree := certificatePair tree182 tree195
  let tree197 : CertifiedTree := certificateChild true tree192
  let tree198 : CertifiedTree := certificateChild true tree191
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificateChild true tree198
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificatePair tree199 tree201
  let tree203 : CertifiedTree := certificatePair tree197 tree202
  let tree204 : CertifiedTree := certificateChild true tree200
  let tree205 : CertifiedTree := certificateChild true tree190
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificatePair tree204 tree207
  let tree209 : CertifiedTree := certificateChild true tree206
  let tree210 : CertifiedTree := certificatePair tree208 tree209
  let tree211 : CertifiedTree := certificatePair tree203 tree210
  let tree212 : CertifiedTree := certificatePair tree196 tree211
  let tree213 : CertifiedTree := certificatePair tree180 tree212
  let tree214 : CertifiedTree := certificateChild true tree205
  let tree215 : CertifiedTree := certificateChild true tree189
  let tree216 : CertifiedTree := certificateChild false tree215
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificateChild true tree217
  let tree220 : CertifiedTree := certificateChild false tree219
  let tree221 : CertifiedTree := certificatePair tree218 tree220
  let tree222 : CertifiedTree := certificateChild true tree219
  let tree223 : CertifiedTree := certificateChild true tree216
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificatePair tree222 tree224
  let tree226 : CertifiedTree := certificatePair tree221 tree225
  let tree227 : CertifiedTree := certificatePair tree214 tree226
  let tree228 : CertifiedTree := certificateChild true tree223
  let tree229 : CertifiedTree := certificateChild true tree215
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificateChild true tree230
  let tree233 : CertifiedTree := certificateChild false tree232
  let tree234 : CertifiedTree := certificatePair tree231 tree233
  let tree235 : CertifiedTree := certificatePair tree228 tree234
  let tree236 : CertifiedTree := certificateChild true tree232
  let tree237 : CertifiedTree := certificateChild true tree229
  let tree238 : CertifiedTree := certificateChild false tree237
  let tree239 : CertifiedTree := certificatePair tree236 tree238
  let tree240 : CertifiedTree := certificateChild true tree237
  let tree241 : CertifiedTree := certificatePair tree239 tree240
  let tree242 : CertifiedTree := certificatePair tree235 tree241
  let tree243 : CertifiedTree := certificatePair tree227 tree242
  let tree244 : CertifiedTree := ⟨certM5D9p5bW5, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w5⟩
  let tree245 : CertifiedTree := certificateChild false tree244
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificateChild true tree247
  let tree250 : CertifiedTree := certificateChild false tree249
  let tree251 : CertifiedTree := certificateChild true tree249
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificatePair tree250 tree252
  let tree254 : CertifiedTree := certificateChild true tree251
  let tree255 : CertifiedTree := certificateChild true tree246
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificateChild false tree256
  let tree258 : CertifiedTree := certificatePair tree254 tree257
  let tree259 : CertifiedTree := certificatePair tree253 tree258
  let tree260 : CertifiedTree := certificatePair tree248 tree259
  let tree261 : CertifiedTree := certificateChild true tree256
  let tree262 : CertifiedTree := certificateChild true tree255
  let tree263 : CertifiedTree := certificateChild false tree262
  let tree264 : CertifiedTree := certificateChild true tree262
  let tree265 : CertifiedTree := certificateChild false tree264
  let tree266 : CertifiedTree := certificatePair tree263 tree265
  let tree267 : CertifiedTree := certificatePair tree261 tree266
  let tree268 : CertifiedTree := certificateChild true tree264
  let tree269 : CertifiedTree := certificateChild true tree245
  let tree270 : CertifiedTree := certificateChild false tree269
  let tree271 : CertifiedTree := certificateChild false tree270
  let tree272 : CertifiedTree := certificateChild false tree271
  let tree273 : CertifiedTree := certificatePair tree268 tree272
  let tree274 : CertifiedTree := certificateChild true tree271
  let tree275 : CertifiedTree := certificatePair tree273 tree274
  let tree276 : CertifiedTree := certificatePair tree267 tree275
  let tree277 : CertifiedTree := certificatePair tree260 tree276
  let tree278 : CertifiedTree := certificatePair tree243 tree277
  let tree279 : CertifiedTree := certificatePair tree213 tree278
  let tree280 : CertifiedTree := certificatePair tree147 tree279
  have htree : certM5D9p5W1 = tree280.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree280.2

end PinwheelDensity.ExactRange.Cover
