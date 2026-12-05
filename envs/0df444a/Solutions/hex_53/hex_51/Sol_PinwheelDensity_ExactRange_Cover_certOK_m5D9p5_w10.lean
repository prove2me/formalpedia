-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w10
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:23.252831+00:00
-- url     : https://prove2.me/submissions/dab1ff2f-2da6-4b06-9784-5884f96fe139

import Theorems.hex_15.hex_5a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w27
import Theorems.hex_12.hex_fe.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w28
import Theorems.hex_b6.hex_ae.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w29
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4c.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w10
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
    btOK certM5D9p5W10 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW27, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w27⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree3
  let tree7 : CertifiedTree := certificatePair tree5 tree6
  let tree8 : CertifiedTree := certificateChild true tree2
  let tree9 : CertifiedTree := certificatePair tree7 tree8
  let tree10 : CertifiedTree := certificateChild true tree1
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild true tree12
  let tree15 : CertifiedTree := certificateChild true tree11
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificatePair tree14 tree16
  let tree18 : CertifiedTree := certificatePair tree13 tree17
  let tree19 : CertifiedTree := certificateChild true tree15
  let tree20 : CertifiedTree := certificateChild true tree10
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree19 tree22
  let tree24 : CertifiedTree := certificateChild true tree21
  let tree25 : CertifiedTree := certificateChild true tree20
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree24 tree26
  let tree28 : CertifiedTree := certificatePair tree23 tree27
  let tree29 : CertifiedTree := certificatePair tree18 tree28
  let tree30 : CertifiedTree := certificatePair tree9 tree29
  let tree31 : CertifiedTree := certificateChild true tree25
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild true tree31
  let tree34 : CertifiedTree := certificateChild true tree0
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificatePair tree33 tree38
  let tree40 : CertifiedTree := certificatePair tree32 tree39
  let tree41 : CertifiedTree := certificateChild true tree37
  let tree42 : CertifiedTree := certificateChild true tree36
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree41 tree43
  let tree45 : CertifiedTree := certificateChild true tree42
  let tree46 : CertifiedTree := certificateChild true tree35
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificatePair tree45 tree48
  let tree50 : CertifiedTree := certificatePair tree44 tree49
  let tree51 : CertifiedTree := certificatePair tree40 tree50
  let tree52 : CertifiedTree := certificateChild true tree47
  let tree53 : CertifiedTree := certificateChild true tree46
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificateChild true tree53
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificatePair tree54 tree56
  let tree58 : CertifiedTree := certificatePair tree52 tree57
  let tree59 : CertifiedTree := certificateChild true tree55
  let tree60 : CertifiedTree := certificateChild true tree34
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificatePair tree59 tree63
  let tree65 : CertifiedTree := certificateChild true tree62
  let tree66 : CertifiedTree := certificateChild true tree61
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificatePair tree65 tree67
  let tree69 : CertifiedTree := certificatePair tree64 tree68
  let tree70 : CertifiedTree := certificatePair tree58 tree69
  let tree71 : CertifiedTree := certificatePair tree51 tree70
  let tree72 : CertifiedTree := certificatePair tree30 tree71
  let tree73 : CertifiedTree := certificateChild true tree66
  let tree74 : CertifiedTree := certificateChild true tree60
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificatePair tree73 tree75
  let tree77 : CertifiedTree := certificateChild true tree74
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild true tree77
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificatePair tree78 tree80
  let tree82 : CertifiedTree := certificateChild true tree79
  let tree83 : CertifiedTree := ⟨certM5D9p5bW28, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w28⟩
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree82 tree88
  let tree90 : CertifiedTree := certificatePair tree81 tree89
  let tree91 : CertifiedTree := certificatePair tree76 tree90
  let tree92 : CertifiedTree := certificateChild true tree87
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild true tree92
  let tree95 : CertifiedTree := certificateChild true tree86
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificatePair tree94 tree97
  let tree99 : CertifiedTree := certificatePair tree93 tree98
  let tree100 : CertifiedTree := certificateChild true tree96
  let tree101 : CertifiedTree := certificateChild true tree95
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificatePair tree100 tree102
  let tree104 : CertifiedTree := certificateChild true tree101
  let tree105 : CertifiedTree := certificateChild true tree85
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificatePair tree104 tree108
  let tree110 : CertifiedTree := certificatePair tree103 tree109
  let tree111 : CertifiedTree := certificatePair tree99 tree110
  let tree112 : CertifiedTree := certificatePair tree91 tree111
  let tree113 : CertifiedTree := certificateChild true tree107
  let tree114 : CertifiedTree := certificateChild true tree106
  let tree115 : CertifiedTree := certificatePair tree113 tree114
  let tree116 : CertifiedTree := certificateChild true tree105
  let tree117 : CertifiedTree := certificatePair tree115 tree116
  let tree118 : CertifiedTree := certificateChild true tree84
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificatePair tree117 tree119
  let tree121 : CertifiedTree := certificatePair tree112 tree120
  let tree122 : CertifiedTree := certificatePair tree72 tree121
  let tree123 : CertifiedTree := certificateChild true tree118
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild true tree125
  let tree128 : CertifiedTree := certificateChild true tree124
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificatePair tree127 tree129
  let tree131 : CertifiedTree := certificatePair tree126 tree130
  let tree132 : CertifiedTree := certificateChild true tree128
  let tree133 : CertifiedTree := certificateChild true tree123
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree132 tree135
  let tree137 : CertifiedTree := certificateChild true tree134
  let tree138 : CertifiedTree := certificateChild true tree133
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificatePair tree137 tree139
  let tree141 : CertifiedTree := certificatePair tree136 tree140
  let tree142 : CertifiedTree := certificatePair tree131 tree141
  let tree143 : CertifiedTree := certificateChild true tree138
  let tree144 : CertifiedTree := certificateChild true tree83
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild true tree147
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificatePair tree148 tree150
  let tree152 : CertifiedTree := certificatePair tree143 tree151
  let tree153 : CertifiedTree := certificateChild true tree149
  let tree154 : CertifiedTree := certificateChild true tree146
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificatePair tree153 tree156
  let tree158 : CertifiedTree := certificateChild true tree155
  let tree159 : CertifiedTree := certificateChild true tree154
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificatePair tree158 tree160
  let tree162 : CertifiedTree := certificatePair tree157 tree161
  let tree163 : CertifiedTree := certificatePair tree152 tree162
  let tree164 : CertifiedTree := certificatePair tree142 tree163
  let tree165 : CertifiedTree := certificateChild true tree159
  let tree166 : CertifiedTree := certificateChild true tree145
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree165 tree168
  let tree170 : CertifiedTree := certificateChild true tree167
  let tree171 : CertifiedTree := certificateChild true tree166
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificatePair tree170 tree172
  let tree174 : CertifiedTree := certificatePair tree169 tree173
  let tree175 : CertifiedTree := certificateChild true tree171
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild true tree175
  let tree178 : CertifiedTree := certificateChild true tree144
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificateChild false tree180
  let tree182 : CertifiedTree := certificatePair tree177 tree181
  let tree183 : CertifiedTree := certificatePair tree176 tree182
  let tree184 : CertifiedTree := certificateChild true tree180
  let tree185 : CertifiedTree := certificateChild true tree179
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificatePair tree184 tree186
  let tree188 : CertifiedTree := certificatePair tree183 tree187
  let tree189 : CertifiedTree := certificatePair tree174 tree188
  let tree190 : CertifiedTree := certificatePair tree164 tree189
  let tree191 : CertifiedTree := certificateChild true tree185
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild true tree191
  let tree194 : CertifiedTree := certificateChild true tree178
  let tree195 : CertifiedTree := certificateChild false tree194
  let tree196 : CertifiedTree := certificateChild false tree195
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificatePair tree193 tree197
  let tree199 : CertifiedTree := certificatePair tree192 tree198
  let tree200 : CertifiedTree := certificateChild true tree196
  let tree201 : CertifiedTree := certificateChild true tree195
  let tree202 : CertifiedTree := certificateChild false tree201
  let tree203 : CertifiedTree := certificatePair tree200 tree202
  let tree204 : CertifiedTree := certificateChild true tree201
  let tree205 : CertifiedTree := certificateChild true tree194
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificatePair tree204 tree207
  let tree209 : CertifiedTree := certificatePair tree203 tree208
  let tree210 : CertifiedTree := certificatePair tree199 tree209
  let tree211 : CertifiedTree := certificateChild true tree206
  let tree212 : CertifiedTree := certificateChild true tree205
  let tree213 : CertifiedTree := certificatePair tree211 tree212
  let tree214 : CertifiedTree := ⟨certM5D9p5bW29, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w29⟩
  let tree215 : CertifiedTree := certificateChild false tree214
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
  let tree227 : CertifiedTree := certificatePair tree213 tree226
  let tree228 : CertifiedTree := certificatePair tree210 tree227
  let tree229 : CertifiedTree := certificateChild true tree223
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificateChild true tree229
  let tree232 : CertifiedTree := certificateChild true tree215
  let tree233 : CertifiedTree := certificateChild false tree232
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificatePair tree231 tree234
  let tree236 : CertifiedTree := certificatePair tree230 tree235
  let tree237 : CertifiedTree := certificateChild true tree233
  let tree238 : CertifiedTree := certificateChild true tree232
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificatePair tree237 tree239
  let tree241 : CertifiedTree := certificatePair tree236 tree240
  let tree242 : CertifiedTree := certificateChild true tree238
  let tree243 : CertifiedTree := certificateChild false tree242
  let tree244 : CertifiedTree := certificateChild true tree242
  let tree245 : CertifiedTree := certificateChild true tree214
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificatePair tree244 tree248
  let tree250 : CertifiedTree := certificatePair tree243 tree249
  let tree251 : CertifiedTree := certificateChild true tree247
  let tree252 : CertifiedTree := certificateChild true tree246
  let tree253 : CertifiedTree := certificateChild false tree252
  let tree254 : CertifiedTree := certificateChild true tree252
  let tree255 : CertifiedTree := certificateChild false tree254
  let tree256 : CertifiedTree := certificatePair tree253 tree255
  let tree257 : CertifiedTree := certificatePair tree251 tree256
  let tree258 : CertifiedTree := certificatePair tree250 tree257
  let tree259 : CertifiedTree := certificatePair tree241 tree258
  let tree260 : CertifiedTree := certificatePair tree228 tree259
  let tree261 : CertifiedTree := certificatePair tree190 tree260
  let tree262 : CertifiedTree := certificatePair tree122 tree261
  have htree : certM5D9p5W10 = tree262.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree262.2

end PinwheelDensity.ExactRange.Cover
