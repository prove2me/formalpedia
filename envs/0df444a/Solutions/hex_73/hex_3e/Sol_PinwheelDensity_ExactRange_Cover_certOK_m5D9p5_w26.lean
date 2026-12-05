-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w26
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:29.123574+00:00
-- url     : https://prove2.me/submissions/44bba90a-a22a-4d34-ab98-55af9faceac2

import Theorems.hex_42.hex_dd.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w70
import Theorems.hex_cc.hex_b4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w71
import Theorems.hex_d3.hex_83.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w72
import Theorems.hex_88.hex_91.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w73
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_9b.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w26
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
    btOK certM5D9p5W26 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW70, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w70⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree6
  let tree8 : CertifiedTree := certificateChild true tree1
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificatePair tree7 tree12
  let tree14 : CertifiedTree := certificateChild true tree11
  let tree15 : CertifiedTree := certificateChild true tree10
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificatePair tree14 tree16
  let tree18 : CertifiedTree := certificatePair tree13 tree17
  let tree19 : CertifiedTree := certificateChild true tree15
  let tree20 : CertifiedTree := certificateChild true tree9
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree19 tree22
  let tree24 : CertifiedTree := certificateChild true tree21
  let tree25 : CertifiedTree := certificateChild true tree20
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree24 tree26
  let tree28 : CertifiedTree := certificatePair tree23 tree27
  let tree29 : CertifiedTree := certificatePair tree18 tree28
  let tree30 : CertifiedTree := certificateChild true tree25
  let tree31 : CertifiedTree := certificateChild true tree8
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificatePair tree30 tree33
  let tree35 : CertifiedTree := certificateChild true tree32
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild true tree35
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificatePair tree36 tree38
  let tree40 : CertifiedTree := certificateChild true tree37
  let tree41 : CertifiedTree := certificateChild true tree31
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree40 tree43
  let tree45 : CertifiedTree := certificatePair tree39 tree44
  let tree46 : CertifiedTree := certificatePair tree34 tree45
  let tree47 : CertifiedTree := certificatePair tree29 tree46
  let tree48 : CertifiedTree := certificateChild true tree42
  let tree49 : CertifiedTree := certificateChild true tree41
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificatePair tree48 tree50
  let tree52 : CertifiedTree := certificateChild true tree49
  let tree53 : CertifiedTree := certificatePair tree51 tree52
  let tree54 : CertifiedTree := ⟨certM5D9p5bW71, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w71⟩
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree53 tree58
  let tree60 : CertifiedTree := certificateChild true tree57
  let tree61 : CertifiedTree := certificateChild true tree56
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificatePair tree60 tree62
  let tree64 : CertifiedTree := certificatePair tree59 tree63
  let tree65 : CertifiedTree := certificatePair tree47 tree64
  let tree66 : CertifiedTree := certificateChild true tree61
  let tree67 : CertifiedTree := certificateChild true tree55
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificatePair tree66 tree69
  let tree71 : CertifiedTree := certificateChild true tree68
  let tree72 : CertifiedTree := certificateChild true tree67
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificatePair tree71 tree73
  let tree75 : CertifiedTree := certificatePair tree70 tree74
  let tree76 : CertifiedTree := certificateChild true tree72
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild true tree76
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild true tree78
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree79 tree81
  let tree83 : CertifiedTree := certificatePair tree77 tree82
  let tree84 : CertifiedTree := certificateChild true tree80
  let tree85 : CertifiedTree := certificateChild true tree54
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree84 tree90
  let tree92 : CertifiedTree := certificateChild true tree89
  let tree93 : CertifiedTree := certificateChild true tree88
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificatePair tree92 tree94
  let tree96 : CertifiedTree := certificatePair tree91 tree95
  let tree97 : CertifiedTree := certificatePair tree83 tree96
  let tree98 : CertifiedTree := certificateChild true tree93
  let tree99 : CertifiedTree := certificateChild true tree87
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificatePair tree98 tree101
  let tree103 : CertifiedTree := certificateChild true tree100
  let tree104 : CertifiedTree := certificateChild true tree99
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificatePair tree103 tree105
  let tree107 : CertifiedTree := certificatePair tree102 tree106
  let tree108 : CertifiedTree := certificateChild true tree104
  let tree109 : CertifiedTree := certificateChild true tree86
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificatePair tree108 tree112
  let tree114 : CertifiedTree := certificateChild true tree111
  let tree115 : CertifiedTree := certificateChild true tree110
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificatePair tree114 tree116
  let tree118 : CertifiedTree := certificatePair tree113 tree117
  let tree119 : CertifiedTree := certificatePair tree107 tree118
  let tree120 : CertifiedTree := certificatePair tree97 tree119
  let tree121 : CertifiedTree := certificatePair tree75 tree120
  let tree122 : CertifiedTree := certificatePair tree65 tree121
  let tree123 : CertifiedTree := certificateChild true tree115
  let tree124 : CertifiedTree := certificateChild true tree109
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificatePair tree123 tree126
  let tree128 : CertifiedTree := certificateChild true tree125
  let tree129 : CertifiedTree := certificateChild true tree124
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificatePair tree128 tree130
  let tree132 : CertifiedTree := certificatePair tree127 tree131
  let tree133 : CertifiedTree := certificateChild true tree129
  let tree134 : CertifiedTree := certificateChild true tree85
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificatePair tree133 tree137
  let tree139 : CertifiedTree := certificatePair tree132 tree138
  let tree140 : CertifiedTree := certificateChild true tree136
  let tree141 : CertifiedTree := certificateChild true tree135
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificatePair tree140 tree142
  let tree144 : CertifiedTree := certificateChild true tree141
  let tree145 : CertifiedTree := certificateChild true tree134
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificatePair tree144 tree147
  let tree149 : CertifiedTree := certificatePair tree143 tree148
  let tree150 : CertifiedTree := certificatePair tree139 tree149
  let tree151 : CertifiedTree := certificateChild true tree146
  let tree152 : CertifiedTree := certificateChild true tree145
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificatePair tree151 tree153
  let tree155 : CertifiedTree := certificateChild true tree152
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificateChild true tree155
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificatePair tree156 tree158
  let tree160 : CertifiedTree := certificateChild true tree157
  let tree161 : CertifiedTree := ⟨certM5D9p5bW72, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w72⟩
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificatePair tree160 tree166
  let tree168 : CertifiedTree := certificatePair tree159 tree167
  let tree169 : CertifiedTree := certificatePair tree154 tree168
  let tree170 : CertifiedTree := certificateChild true tree165
  let tree171 : CertifiedTree := certificateChild true tree164
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificatePair tree170 tree172
  let tree174 : CertifiedTree := certificateChild true tree171
  let tree175 : CertifiedTree := certificateChild true tree163
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificatePair tree174 tree177
  let tree179 : CertifiedTree := certificatePair tree173 tree178
  let tree180 : CertifiedTree := certificateChild true tree176
  let tree181 : CertifiedTree := certificateChild true tree175
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificatePair tree180 tree182
  let tree184 : CertifiedTree := certificateChild true tree181
  let tree185 : CertifiedTree := certificateChild true tree162
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificatePair tree184 tree188
  let tree190 : CertifiedTree := certificatePair tree183 tree189
  let tree191 : CertifiedTree := certificatePair tree179 tree190
  let tree192 : CertifiedTree := certificatePair tree169 tree191
  let tree193 : CertifiedTree := certificatePair tree150 tree192
  let tree194 : CertifiedTree := certificateChild true tree187
  let tree195 : CertifiedTree := certificateChild true tree186
  let tree196 : CertifiedTree := certificateChild false tree195
  let tree197 : CertifiedTree := certificatePair tree194 tree196
  let tree198 : CertifiedTree := certificateChild true tree195
  let tree199 : CertifiedTree := certificateChild true tree185
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificatePair tree198 tree201
  let tree203 : CertifiedTree := certificatePair tree197 tree202
  let tree204 : CertifiedTree := certificateChild true tree200
  let tree205 : CertifiedTree := certificateChild true tree199
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificatePair tree204 tree206
  let tree208 : CertifiedTree := certificateChild true tree205
  let tree209 : CertifiedTree := certificateChild true tree161
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificatePair tree208 tree213
  let tree215 : CertifiedTree := certificatePair tree207 tree214
  let tree216 : CertifiedTree := certificatePair tree203 tree215
  let tree217 : CertifiedTree := certificateChild true tree212
  let tree218 : CertifiedTree := certificateChild true tree211
  let tree219 : CertifiedTree := certificateChild false tree218
  let tree220 : CertifiedTree := certificatePair tree217 tree219
  let tree221 : CertifiedTree := certificateChild true tree218
  let tree222 : CertifiedTree := certificateChild true tree210
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificatePair tree221 tree224
  let tree226 : CertifiedTree := certificatePair tree220 tree225
  let tree227 : CertifiedTree := certificateChild true tree223
  let tree228 : CertifiedTree := certificateChild true tree222
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificatePair tree227 tree229
  let tree231 : CertifiedTree := certificateChild true tree228
  let tree232 : CertifiedTree := certificateChild true tree209
  let tree233 : CertifiedTree := certificateChild false tree232
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificatePair tree231 tree235
  let tree237 : CertifiedTree := certificatePair tree230 tree236
  let tree238 : CertifiedTree := certificatePair tree226 tree237
  let tree239 : CertifiedTree := certificatePair tree216 tree238
  let tree240 : CertifiedTree := certificateChild true tree234
  let tree241 : CertifiedTree := certificateChild true tree233
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificatePair tree240 tree242
  let tree244 : CertifiedTree := certificateChild true tree241
  let tree245 : CertifiedTree := certificateChild true tree232
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificatePair tree244 tree247
  let tree249 : CertifiedTree := certificatePair tree243 tree248
  let tree250 : CertifiedTree := certificateChild true tree246
  let tree251 : CertifiedTree := certificateChild true tree245
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificatePair tree250 tree252
  let tree254 : CertifiedTree := certificateChild true tree251
  let tree255 : CertifiedTree := ⟨certM5D9p5bW73, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w73⟩
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificateChild false tree256
  let tree258 : CertifiedTree := certificateChild false tree257
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificatePair tree254 tree259
  let tree261 : CertifiedTree := certificatePair tree253 tree260
  let tree262 : CertifiedTree := certificatePair tree249 tree261
  let tree263 : CertifiedTree := certificateChild true tree258
  let tree264 : CertifiedTree := certificateChild true tree257
  let tree265 : CertifiedTree := certificateChild false tree264
  let tree266 : CertifiedTree := certificateChild true tree264
  let tree267 : CertifiedTree := certificateChild false tree266
  let tree268 : CertifiedTree := certificatePair tree265 tree267
  let tree269 : CertifiedTree := certificatePair tree263 tree268
  let tree270 : CertifiedTree := certificateChild true tree266
  let tree271 : CertifiedTree := certificateChild true tree256
  let tree272 : CertifiedTree := certificateChild false tree271
  let tree273 : CertifiedTree := certificateChild false tree272
  let tree274 : CertifiedTree := certificatePair tree270 tree273
  let tree275 : CertifiedTree := certificateChild true tree272
  let tree276 : CertifiedTree := certificatePair tree274 tree275
  let tree277 : CertifiedTree := certificatePair tree269 tree276
  let tree278 : CertifiedTree := certificatePair tree262 tree277
  let tree279 : CertifiedTree := certificatePair tree239 tree278
  let tree280 : CertifiedTree := certificatePair tree193 tree279
  let tree281 : CertifiedTree := certificatePair tree122 tree280
  have htree : certM5D9p5W26 = tree281.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree281.2

end PinwheelDensity.ExactRange.Cover
