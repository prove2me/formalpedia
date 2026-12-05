-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:47.928884+00:00
-- url     : https://prove2.me/submissions/83218eee-cfc8-47a3-8289-6e34688d3fca

import Theorems.hex_c7.hex_cd.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w24
import Theorems.hex_d2.hex_4a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w25
import Theorems.hex_c8.hex_ae.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w26
import Theorems.hex_15.hex_5a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w27
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d4.hex_57.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w9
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
    btOK certM5D9p5W9 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW24, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w24⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree2
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild true tree6
  let tree9 : CertifiedTree := certificateChild true tree5
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree8 tree10
  let tree12 : CertifiedTree := certificatePair tree7 tree11
  let tree13 : CertifiedTree := certificatePair tree4 tree12
  let tree14 : CertifiedTree := certificateChild true tree9
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificateChild true tree14
  let tree17 : CertifiedTree := certificateChild true tree0
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificatePair tree16 tree21
  let tree23 : CertifiedTree := certificatePair tree15 tree22
  let tree24 : CertifiedTree := certificateChild true tree20
  let tree25 : CertifiedTree := certificateChild true tree19
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree24 tree26
  let tree28 : CertifiedTree := certificateChild true tree25
  let tree29 : CertifiedTree := certificatePair tree27 tree28
  let tree30 : CertifiedTree := certificatePair tree23 tree29
  let tree31 : CertifiedTree := certificatePair tree13 tree30
  let tree32 : CertifiedTree := certificateChild true tree18
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild true tree33
  let tree36 : CertifiedTree := certificateChild true tree32
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificatePair tree35 tree37
  let tree39 : CertifiedTree := certificatePair tree34 tree38
  let tree40 : CertifiedTree := certificateChild true tree36
  let tree41 : CertifiedTree := certificateChild true tree17
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree40 tree43
  let tree45 : CertifiedTree := certificatePair tree39 tree44
  let tree46 : CertifiedTree := certificateChild true tree42
  let tree47 : CertifiedTree := certificateChild true tree41
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificateChild true tree47
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild true tree49
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificatePair tree50 tree52
  let tree54 : CertifiedTree := certificatePair tree48 tree53
  let tree55 : CertifiedTree := certificatePair tree46 tree54
  let tree56 : CertifiedTree := certificatePair tree45 tree55
  let tree57 : CertifiedTree := certificatePair tree31 tree56
  let tree58 : CertifiedTree := certificateChild true tree51
  let tree59 : CertifiedTree := ⟨certM5D9p5bW25, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w25⟩
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificatePair tree58 tree63
  let tree65 : CertifiedTree := certificateChild true tree62
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificateChild true tree65
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificatePair tree66 tree68
  let tree70 : CertifiedTree := certificateChild true tree67
  let tree71 : CertifiedTree := certificateChild true tree61
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificatePair tree70 tree73
  let tree75 : CertifiedTree := certificatePair tree69 tree74
  let tree76 : CertifiedTree := certificatePair tree64 tree75
  let tree77 : CertifiedTree := certificateChild true tree72
  let tree78 : CertifiedTree := certificateChild true tree71
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild true tree78
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree79 tree81
  let tree83 : CertifiedTree := certificatePair tree77 tree82
  let tree84 : CertifiedTree := certificateChild true tree80
  let tree85 : CertifiedTree := certificateChild true tree60
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree84 tree88
  let tree90 : CertifiedTree := certificateChild true tree87
  let tree91 : CertifiedTree := certificateChild true tree86
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree90 tree92
  let tree94 : CertifiedTree := certificatePair tree89 tree93
  let tree95 : CertifiedTree := certificatePair tree83 tree94
  let tree96 : CertifiedTree := certificatePair tree76 tree95
  let tree97 : CertifiedTree := certificateChild true tree91
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild true tree97
  let tree100 : CertifiedTree := certificateChild true tree85
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificatePair tree99 tree102
  let tree104 : CertifiedTree := certificatePair tree98 tree103
  let tree105 : CertifiedTree := certificateChild true tree101
  let tree106 : CertifiedTree := certificateChild true tree100
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificatePair tree105 tree107
  let tree109 : CertifiedTree := certificateChild true tree106
  let tree110 : CertifiedTree := certificatePair tree108 tree109
  let tree111 : CertifiedTree := certificatePair tree104 tree110
  let tree112 : CertifiedTree := certificateChild true tree59
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild true tree115
  let tree118 : CertifiedTree := certificateChild true tree114
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificatePair tree117 tree119
  let tree121 : CertifiedTree := certificatePair tree116 tree120
  let tree122 : CertifiedTree := certificateChild true tree118
  let tree123 : CertifiedTree := certificateChild true tree113
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificatePair tree122 tree124
  let tree126 : CertifiedTree := certificatePair tree121 tree125
  let tree127 : CertifiedTree := certificatePair tree111 tree126
  let tree128 : CertifiedTree := certificatePair tree96 tree127
  let tree129 : CertifiedTree := certificatePair tree57 tree128
  let tree130 : CertifiedTree := certificateChild true tree123
  let tree131 : CertifiedTree := certificateChild true tree112
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild true tree133
  let tree136 : CertifiedTree := certificateChild true tree132
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificatePair tree135 tree137
  let tree139 : CertifiedTree := certificatePair tree134 tree138
  let tree140 : CertifiedTree := certificatePair tree130 tree139
  let tree141 : CertifiedTree := certificateChild true tree136
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificateChild true tree141
  let tree144 : CertifiedTree := certificateChild true tree131
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificatePair tree143 tree146
  let tree148 : CertifiedTree := certificatePair tree142 tree147
  let tree149 : CertifiedTree := certificateChild true tree145
  let tree150 : CertifiedTree := certificateChild true tree144
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificatePair tree149 tree151
  let tree153 : CertifiedTree := certificateChild true tree150
  let tree154 : CertifiedTree := certificatePair tree152 tree153
  let tree155 : CertifiedTree := certificatePair tree148 tree154
  let tree156 : CertifiedTree := certificatePair tree140 tree155
  let tree157 : CertifiedTree := ⟨certM5D9p5bW26, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w26⟩
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificateChild false tree158
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificateChild true tree161
  let tree164 : CertifiedTree := certificateChild true tree160
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificatePair tree163 tree165
  let tree167 : CertifiedTree := certificatePair tree162 tree166
  let tree168 : CertifiedTree := certificateChild true tree164
  let tree169 : CertifiedTree := certificateChild true tree159
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificatePair tree168 tree170
  let tree172 : CertifiedTree := certificatePair tree167 tree171
  let tree173 : CertifiedTree := certificateChild true tree169
  let tree174 : CertifiedTree := certificateChild true tree158
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild true tree175
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild true tree177
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificatePair tree178 tree180
  let tree182 : CertifiedTree := certificatePair tree176 tree181
  let tree183 : CertifiedTree := certificatePair tree173 tree182
  let tree184 : CertifiedTree := certificatePair tree172 tree183
  let tree185 : CertifiedTree := certificatePair tree156 tree184
  let tree186 : CertifiedTree := certificateChild true tree179
  let tree187 : CertifiedTree := certificateChild true tree174
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificatePair tree186 tree188
  let tree190 : CertifiedTree := certificateChild true tree187
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificateChild true tree190
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree191 tree193
  let tree195 : CertifiedTree := certificateChild true tree192
  let tree196 : CertifiedTree := certificateChild true tree157
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificatePair tree195 tree200
  let tree202 : CertifiedTree := certificatePair tree194 tree201
  let tree203 : CertifiedTree := certificatePair tree189 tree202
  let tree204 : CertifiedTree := certificateChild true tree199
  let tree205 : CertifiedTree := certificateChild true tree198
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificateChild true tree205
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificatePair tree206 tree208
  let tree210 : CertifiedTree := certificatePair tree204 tree209
  let tree211 : CertifiedTree := certificateChild true tree207
  let tree212 : CertifiedTree := certificateChild true tree197
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificateChild false tree213
  let tree215 : CertifiedTree := certificatePair tree211 tree214
  let tree216 : CertifiedTree := certificateChild true tree213
  let tree217 : CertifiedTree := certificateChild true tree212
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree216 tree218
  let tree220 : CertifiedTree := certificatePair tree215 tree219
  let tree221 : CertifiedTree := certificatePair tree210 tree220
  let tree222 : CertifiedTree := certificatePair tree203 tree221
  let tree223 : CertifiedTree := certificateChild true tree217
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild true tree223
  let tree226 : CertifiedTree := certificateChild true tree196
  let tree227 : CertifiedTree := certificateChild false tree226
  let tree228 : CertifiedTree := certificateChild false tree227
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificatePair tree225 tree229
  let tree231 : CertifiedTree := certificatePair tree224 tree230
  let tree232 : CertifiedTree := certificateChild true tree228
  let tree233 : CertifiedTree := certificateChild true tree227
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificatePair tree232 tree234
  let tree236 : CertifiedTree := certificateChild true tree233
  let tree237 : CertifiedTree := certificatePair tree235 tree236
  let tree238 : CertifiedTree := certificatePair tree231 tree237
  let tree239 : CertifiedTree := certificateChild true tree226
  let tree240 : CertifiedTree := certificateChild false tree239
  let tree241 : CertifiedTree := certificateChild true tree239
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificateChild true tree241
  let tree244 : CertifiedTree := certificateChild false tree243
  let tree245 : CertifiedTree := certificatePair tree242 tree244
  let tree246 : CertifiedTree := certificateChild true tree243
  let tree247 : CertifiedTree := ⟨certM5D9p5bW27, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w27⟩
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificateChild false tree248
  let tree250 : CertifiedTree := certificateChild false tree249
  let tree251 : CertifiedTree := certificateChild false tree250
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificatePair tree246 tree252
  let tree254 : CertifiedTree := certificatePair tree245 tree253
  let tree255 : CertifiedTree := certificatePair tree240 tree254
  let tree256 : CertifiedTree := certificatePair tree238 tree255
  let tree257 : CertifiedTree := certificatePair tree222 tree256
  let tree258 : CertifiedTree := certificatePair tree185 tree257
  let tree259 : CertifiedTree := certificatePair tree129 tree258
  have htree : certM5D9p5W9 = tree259.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree259.2

end PinwheelDensity.ExactRange.Cover
