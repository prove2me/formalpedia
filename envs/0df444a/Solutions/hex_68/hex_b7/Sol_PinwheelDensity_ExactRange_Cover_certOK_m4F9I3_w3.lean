-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:51.615491+00:00
-- url     : https://prove2.me/submissions/2cc16e2d-0af4-4eb1-9920-45e6538c3300

import Theorems.hex_ee.hex_b8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w6
import Theorems.hex_f5.hex_44.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w7
import Theorems.hex_e8.hex_97.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w8
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ac.hex_8b.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w3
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
    btOK certM4F9I3W3 = true := by
  let tree0 : CertifiedTree := ⟨certM4F9I3bW6, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w6⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild true tree5
  let tree8 : CertifiedTree := certificateChild true tree2
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree7 tree10
  let tree12 : CertifiedTree := certificatePair tree6 tree11
  let tree13 : CertifiedTree := certificateChild true tree9
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild true tree13
  let tree16 : CertifiedTree := certificateChild true tree8
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificatePair tree15 tree18
  let tree20 : CertifiedTree := certificatePair tree14 tree19
  let tree21 : CertifiedTree := certificatePair tree12 tree20
  let tree22 : CertifiedTree := certificateChild true tree17
  let tree23 : CertifiedTree := certificateChild true tree16
  let tree24 : CertifiedTree := certificatePair tree22 tree23
  let tree25 : CertifiedTree := certificateChild true tree1
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificatePair tree24 tree27
  let tree29 : CertifiedTree := certificatePair tree21 tree28
  let tree30 : CertifiedTree := certificateChild true tree26
  let tree31 : CertifiedTree := certificateChild true tree25
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificatePair tree30 tree32
  let tree34 : CertifiedTree := certificateChild true tree31
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild true tree35
  let tree38 : CertifiedTree := certificateChild true tree34
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificatePair tree37 tree39
  let tree41 : CertifiedTree := certificatePair tree36 tree40
  let tree42 : CertifiedTree := certificateChild true tree38
  let tree43 : CertifiedTree := certificateChild true tree0
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild true tree46
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificatePair tree47 tree49
  let tree51 : CertifiedTree := certificatePair tree42 tree50
  let tree52 : CertifiedTree := certificatePair tree41 tree51
  let tree53 : CertifiedTree := certificatePair tree33 tree52
  let tree54 : CertifiedTree := certificatePair tree29 tree53
  let tree55 : CertifiedTree := certificateChild true tree48
  let tree56 : CertifiedTree := certificateChild true tree45
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificateChild true tree56
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree57 tree59
  let tree61 : CertifiedTree := certificatePair tree55 tree60
  let tree62 : CertifiedTree := certificateChild true tree58
  let tree63 : CertifiedTree := certificateChild true tree44
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild true tree64
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificatePair tree65 tree67
  let tree69 : CertifiedTree := certificatePair tree62 tree68
  let tree70 : CertifiedTree := certificatePair tree61 tree69
  let tree71 : CertifiedTree := certificateChild true tree66
  let tree72 : CertifiedTree := certificateChild true tree63
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificatePair tree71 tree73
  let tree75 : CertifiedTree := certificateChild true tree72
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificateChild true tree75
  let tree78 : CertifiedTree := certificateChild true tree43
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree77 tree81
  let tree83 : CertifiedTree := certificatePair tree76 tree82
  let tree84 : CertifiedTree := certificatePair tree74 tree83
  let tree85 : CertifiedTree := certificatePair tree70 tree84
  let tree86 : CertifiedTree := certificateChild true tree80
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild true tree86
  let tree89 : CertifiedTree := certificateChild true tree79
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree88 tree90
  let tree92 : CertifiedTree := certificatePair tree87 tree91
  let tree93 : CertifiedTree := certificateChild true tree89
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild true tree93
  let tree96 : CertifiedTree := certificateChild true tree78
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree95 tree98
  let tree100 : CertifiedTree := certificatePair tree94 tree99
  let tree101 : CertifiedTree := certificatePair tree92 tree100
  let tree102 : CertifiedTree := certificateChild true tree97
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild true tree102
  let tree105 : CertifiedTree := certificateChild true tree96
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificatePair tree104 tree107
  let tree109 : CertifiedTree := certificatePair tree103 tree108
  let tree110 : CertifiedTree := certificateChild true tree106
  let tree111 : CertifiedTree := certificateChild true tree105
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificatePair tree110 tree112
  let tree114 : CertifiedTree := certificateChild true tree111
  let tree115 : CertifiedTree := ⟨certM4F9I3bW7, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w7⟩
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificatePair tree114 tree120
  let tree122 : CertifiedTree := certificatePair tree113 tree121
  let tree123 : CertifiedTree := certificatePair tree109 tree122
  let tree124 : CertifiedTree := certificatePair tree101 tree123
  let tree125 : CertifiedTree := certificatePair tree85 tree124
  let tree126 : CertifiedTree := certificatePair tree54 tree125
  let tree127 : CertifiedTree := certificateChild true tree119
  let tree128 : CertifiedTree := certificateChild true tree118
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificateChild true tree128
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificatePair tree129 tree131
  let tree133 : CertifiedTree := certificatePair tree127 tree132
  let tree134 : CertifiedTree := certificateChild true tree130
  let tree135 : CertifiedTree := certificateChild true tree117
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificateChild true tree136
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificatePair tree137 tree139
  let tree141 : CertifiedTree := certificatePair tree134 tree140
  let tree142 : CertifiedTree := certificatePair tree133 tree141
  let tree143 : CertifiedTree := certificateChild true tree138
  let tree144 : CertifiedTree := certificateChild true tree135
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificateChild true tree144
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificatePair tree145 tree147
  let tree149 : CertifiedTree := certificatePair tree143 tree148
  let tree150 : CertifiedTree := certificateChild true tree146
  let tree151 : CertifiedTree := certificateChild true tree116
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificateChild true tree153
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificatePair tree154 tree156
  let tree158 : CertifiedTree := certificatePair tree150 tree157
  let tree159 : CertifiedTree := certificatePair tree149 tree158
  let tree160 : CertifiedTree := certificatePair tree142 tree159
  let tree161 : CertifiedTree := certificateChild true tree155
  let tree162 : CertifiedTree := certificateChild true tree152
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificateChild true tree162
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificatePair tree163 tree165
  let tree167 : CertifiedTree := certificatePair tree161 tree166
  let tree168 : CertifiedTree := certificateChild true tree164
  let tree169 : CertifiedTree := certificateChild true tree151
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificateChild true tree170
  let tree173 : CertifiedTree := certificateChild false tree172
  let tree174 : CertifiedTree := certificatePair tree171 tree173
  let tree175 : CertifiedTree := certificatePair tree168 tree174
  let tree176 : CertifiedTree := certificatePair tree167 tree175
  let tree177 : CertifiedTree := certificateChild true tree172
  let tree178 : CertifiedTree := certificateChild true tree169
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificateChild true tree178
  let tree181 : CertifiedTree := certificateChild false tree180
  let tree182 : CertifiedTree := certificatePair tree179 tree181
  let tree183 : CertifiedTree := certificatePair tree177 tree182
  let tree184 : CertifiedTree := certificateChild true tree180
  let tree185 : CertifiedTree := certificateChild true tree115
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificateChild true tree188
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificatePair tree189 tree191
  let tree193 : CertifiedTree := certificatePair tree184 tree192
  let tree194 : CertifiedTree := certificatePair tree183 tree193
  let tree195 : CertifiedTree := certificatePair tree176 tree194
  let tree196 : CertifiedTree := certificatePair tree160 tree195
  let tree197 : CertifiedTree := certificateChild true tree190
  let tree198 : CertifiedTree := certificateChild true tree187
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificateChild true tree198
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificatePair tree199 tree201
  let tree203 : CertifiedTree := certificatePair tree197 tree202
  let tree204 : CertifiedTree := certificateChild true tree200
  let tree205 : CertifiedTree := certificateChild true tree186
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificateChild true tree206
  let tree209 : CertifiedTree := certificateChild false tree208
  let tree210 : CertifiedTree := certificatePair tree207 tree209
  let tree211 : CertifiedTree := certificatePair tree204 tree210
  let tree212 : CertifiedTree := certificatePair tree203 tree211
  let tree213 : CertifiedTree := certificateChild true tree208
  let tree214 : CertifiedTree := certificateChild true tree205
  let tree215 : CertifiedTree := certificateChild false tree214
  let tree216 : CertifiedTree := certificateChild true tree214
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificatePair tree215 tree217
  let tree219 : CertifiedTree := certificatePair tree213 tree218
  let tree220 : CertifiedTree := certificateChild true tree216
  let tree221 : CertifiedTree := certificateChild true tree185
  let tree222 : CertifiedTree := certificateChild false tree221
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild true tree223
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificatePair tree224 tree226
  let tree228 : CertifiedTree := certificatePair tree220 tree227
  let tree229 : CertifiedTree := certificatePair tree219 tree228
  let tree230 : CertifiedTree := certificatePair tree212 tree229
  let tree231 : CertifiedTree := certificateChild true tree225
  let tree232 : CertifiedTree := certificateChild true tree222
  let tree233 : CertifiedTree := certificateChild false tree232
  let tree234 : CertifiedTree := certificateChild true tree232
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificatePair tree233 tree235
  let tree237 : CertifiedTree := certificatePair tree231 tree236
  let tree238 : CertifiedTree := certificateChild true tree234
  let tree239 : CertifiedTree := certificateChild true tree221
  let tree240 : CertifiedTree := certificateChild false tree239
  let tree241 : CertifiedTree := certificateChild false tree240
  let tree242 : CertifiedTree := certificateChild true tree240
  let tree243 : CertifiedTree := certificateChild false tree242
  let tree244 : CertifiedTree := certificatePair tree241 tree243
  let tree245 : CertifiedTree := certificatePair tree238 tree244
  let tree246 : CertifiedTree := certificatePair tree237 tree245
  let tree247 : CertifiedTree := certificateChild true tree242
  let tree248 : CertifiedTree := certificateChild true tree239
  let tree249 : CertifiedTree := certificateChild false tree248
  let tree250 : CertifiedTree := certificateChild true tree248
  let tree251 : CertifiedTree := certificateChild false tree250
  let tree252 : CertifiedTree := certificatePair tree249 tree251
  let tree253 : CertifiedTree := certificatePair tree247 tree252
  let tree254 : CertifiedTree := certificateChild true tree250
  let tree255 : CertifiedTree := ⟨certM4F9I3bW8, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w8⟩
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificateChild false tree256
  let tree258 : CertifiedTree := certificateChild false tree257
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificateChild false tree259
  let tree261 : CertifiedTree := certificatePair tree254 tree260
  let tree262 : CertifiedTree := certificateChild true tree259
  let tree263 : CertifiedTree := certificatePair tree261 tree262
  let tree264 : CertifiedTree := certificatePair tree253 tree263
  let tree265 : CertifiedTree := certificatePair tree246 tree264
  let tree266 : CertifiedTree := certificatePair tree230 tree265
  let tree267 : CertifiedTree := certificatePair tree196 tree266
  let tree268 : CertifiedTree := certificatePair tree126 tree267
  have htree : certM4F9I3W3 = tree268.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree268.2

end PinwheelDensity.ExactRange.Cover
