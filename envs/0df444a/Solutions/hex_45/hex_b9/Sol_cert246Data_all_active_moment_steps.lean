-- Prove2me | solution 1 for cert246Data.all_active_moment_steps
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:29:10.086686+00:00
-- url     : https://prove2.me/submissions/cfc6b734-71d0-462a-87fa-707776a273c4

import Definitions.hex_0c.hex_18.Def_PG246_MomentLevels
import Mathlib.Tactic.IntervalCases
import Theorems.hex_74.hex_ae.Thm_cert246Data_nilStep_single_row_sound
import Theorems.hex_51.hex_e9.Thm_cert246Data_moment_rows_zero_one
import Theorems.hex_cc.hex_dc.Thm_cert246Data_moment_rows_level_2
import Theorems.hex_38.hex_06.Thm_cert246Data_moment_rows_level_3
import Theorems.hex_34.hex_f0.Thm_cert246Data_moment_rows_level_4
import Theorems.hex_6c.hex_ca.Thm_cert246Data_moment_rows_level_5
import Theorems.hex_e5.hex_9a.Thm_cert246Data_moment_rows_level_6
import Theorems.hex_7f.hex_40.Thm_cert246Data_moment_rows_level_7
import Theorems.hex_6a.hex_c1.Thm_cert246Data_moment_rows_level_8
import Theorems.hex_7c.hex_63.Thm_cert246Data_moment_rows_level_9
import Theorems.hex_69.hex_bb.Thm_cert246Data_moment_rows_level_10
import Theorems.hex_51.hex_75.Thm_cert246Data_moment_rows_level_11
import Theorems.hex_68.hex_a2.Thm_cert246Data_moment_rows_level_12
import Theorems.hex_f9.hex_47.Thm_cert246Data_moment_rows_level_13
import Theorems.hex_46.hex_51.Thm_cert246Data_moment_rows_level_14
import Theorems.hex_78.hex_3c.Thm_cert246Data_moment_rows_level_15
import Theorems.hex_b1.hex_dd.Thm_cert246Data_moment_rows_level_17
import Theorems.hex_be.hex_05.Thm_cert246Data_moment_rows_level_18
import Theorems.hex_49.hex_40.Thm_cert246Data_moment_rows_19_to_21
import Theorems.hex_0f.hex_22.Thm_cert246Data_moment_rows_last_three
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open cert246Data
private def checkRow (t : ℕ) : Prop :=
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift16 cert246Data.nilLevelPmask16 cert246Data.nilLevelWidth16 cert246Data.nilLevelMask16 cert246Data.nilLevelShift15 cert246Data.nilLevelPmask15 cert246Data.nilLevelWidth15 cert246Data.nilLevelMask15 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 16 cert246Data.nilLevelT16 cert246Data.nilLevelT15 t (t + 1) (t * (t + 1) / 2) = true
private theorem row_0 : checkRow 0 := Eq.refl true
private theorem row_1 : checkRow 1 := Eq.refl true
private theorem row_2 : checkRow 2 := Eq.refl true
private theorem row_3 : checkRow 3 := Eq.refl true
private theorem row_4 : checkRow 4 := Eq.refl true
private theorem row_5 : checkRow 5 := Eq.refl true
private theorem row_6 : checkRow 6 := Eq.refl true
private theorem row_7 : checkRow 7 := Eq.refl true
private theorem row_8 : checkRow 8 := Eq.refl true
private theorem row_9 : checkRow 9 := Eq.refl true
private theorem row_10 : checkRow 10 := Eq.refl true
private theorem row_11 : checkRow 11 := Eq.refl true
private theorem row_12 : checkRow 12 := Eq.refl true
private theorem row_13 : checkRow 13 := Eq.refl true
private theorem row_14 : checkRow 14 := Eq.refl true
private theorem row_15 : checkRow 15 := Eq.refl true
private theorem row_16 : checkRow 16 := Eq.refl true
private theorem row_17 : checkRow 17 := Eq.refl true
private theorem row_18 : checkRow 18 := Eq.refl true
private theorem row_19 : checkRow 19 := Eq.refl true
private theorem row_20 : checkRow 20 := Eq.refl true
private theorem row_21 : checkRow 21 := Eq.refl true
private theorem row_22 : checkRow 22 := Eq.refl true
private theorem row_23 : checkRow 23 := Eq.refl true
private theorem row_24 : checkRow 24 := Eq.refl true
private theorem row_25 : checkRow 25 := Eq.refl true
private theorem row_26 : checkRow 26 := Eq.refl true
private theorem row_27 : checkRow 27 := Eq.refl true
private theorem row_28 : checkRow 28 := Eq.refl true
private theorem row_29 : checkRow 29 := Eq.refl true
private theorem row_30 : checkRow 30 := Eq.refl true
private theorem row_31 : checkRow 31 := Eq.refl true
private theorem row_32 : checkRow 32 := Eq.refl true
private theorem row_33 : checkRow 33 := Eq.refl true
private theorem row_34 : checkRow 34 := Eq.refl true
private theorem row_35 : checkRow 35 := Eq.refl true
private theorem row_36 : checkRow 36 := Eq.refl true
private theorem row_37 : checkRow 37 := Eq.refl true
private theorem row_38 : checkRow 38 := Eq.refl true
private theorem row_39 : checkRow 39 := Eq.refl true
private theorem row_40 : checkRow 40 := Eq.refl true
private theorem row_41 : checkRow 41 := Eq.refl true
private theorem row_42 : checkRow 42 := Eq.refl true
private theorem row_43 : checkRow 43 := Eq.refl true
private theorem row_44 : checkRow 44 := Eq.refl true
private theorem row_45 : checkRow 45 := Eq.refl true
private theorem row_46 : checkRow 46 := Eq.refl true
private theorem row_47 : checkRow 47 := Eq.refl true
private theorem row_48 : checkRow 48 := Eq.refl true
private theorem row_49 : checkRow 49 := Eq.refl true
private theorem row_50 : checkRow 50 := Eq.refl true
private theorem row_51 : checkRow 51 := Eq.refl true
private theorem row_52 : checkRow 52 := Eq.refl true
private theorem row_53 : checkRow 53 := Eq.refl true
private theorem row_54 : checkRow 54 := Eq.refl true
private theorem row_55 : checkRow 55 := Eq.refl true
private theorem row_56 : checkRow 56 := Eq.refl true
private theorem row_57 : checkRow 57 := Eq.refl true
private theorem row_58 : checkRow 58 := Eq.refl true
private theorem row_59 : checkRow 59 := Eq.refl true
private theorem row_60 : checkRow 60 := Eq.refl true
private theorem row_61 : checkRow 61 := Eq.refl true
private theorem row_62 : checkRow 62 := Eq.refl true
private theorem row_63 : checkRow 63 := Eq.refl true
private theorem row_64 : checkRow 64 := Eq.refl true
private theorem row_65 : checkRow 65 := Eq.refl true
private theorem row_66 : checkRow 66 := Eq.refl true
private theorem row_67 : checkRow 67 := Eq.refl true
private theorem row_68 : checkRow 68 := Eq.refl true
private theorem row_69 : checkRow 69 := Eq.refl true
private theorem row_70 : checkRow 70 := Eq.refl true
private theorem row_71 : checkRow 71 := Eq.refl true
private theorem row_72 : checkRow 72 := Eq.refl true
private theorem row_73 : checkRow 73 := Eq.refl true
private theorem row_74 : checkRow 74 := Eq.refl true
private theorem row_75 : checkRow 75 := Eq.refl true
private theorem row_76 : checkRow 76 := Eq.refl true
private theorem row_77 : checkRow 77 := Eq.refl true
private theorem row_78 : checkRow 78 := Eq.refl true
private theorem row_79 : checkRow 79 := Eq.refl true
private theorem row_80 : checkRow 80 := Eq.refl true
private theorem row_81 : checkRow 81 := Eq.refl true
private theorem row_82 : checkRow 82 := Eq.refl true
private theorem row_83 : checkRow 83 := Eq.refl true
private theorem row_84 : checkRow 84 := Eq.refl true
private theorem row_85 : checkRow 85 := Eq.refl true
private theorem row_86 : checkRow 86 := Eq.refl true
private theorem row_87 : checkRow 87 := Eq.refl true
private theorem row_88 : checkRow 88 := Eq.refl true
private theorem row_89 : checkRow 89 := Eq.refl true
private theorem row_90 : checkRow 90 := Eq.refl true
private theorem row_91 : checkRow 91 := Eq.refl true
private theorem row_92 : checkRow 92 := Eq.refl true
private theorem row_93 : checkRow 93 := Eq.refl true
private theorem row_94 : checkRow 94 := Eq.refl true
private theorem row_95 : checkRow 95 := Eq.refl true
private theorem row_96 : checkRow 96 := Eq.refl true
private theorem row_97 : checkRow 97 := Eq.refl true
private theorem row_98 : checkRow 98 := Eq.refl true
private theorem row_99 : checkRow 99 := Eq.refl true
private theorem row_100 : checkRow 100 := Eq.refl true
private theorem row_101 : checkRow 101 := Eq.refl true
private theorem row_102 : checkRow 102 := Eq.refl true
private theorem row_103 : checkRow 103 := Eq.refl true
private theorem row_104 : checkRow 104 := Eq.refl true
private theorem row_105 : checkRow 105 := Eq.refl true
private theorem row_106 : checkRow 106 := Eq.refl true
private theorem row_107 : checkRow 107 := Eq.refl true
private theorem row_108 : checkRow 108 := Eq.refl true
private theorem row_109 : checkRow 109 := Eq.refl true
private theorem row_110 : checkRow 110 := Eq.refl true
private theorem row_111 : checkRow 111 := Eq.refl true
private theorem row_112 : checkRow 112 := Eq.refl true
private theorem row_113 : checkRow 113 := Eq.refl true
private theorem row_114 : checkRow 114 := Eq.refl true
private theorem row_115 : checkRow 115 := Eq.refl true
private theorem row_116 : checkRow 116 := Eq.refl true
private theorem row_117 : checkRow 117 := Eq.refl true
private theorem row_118 : checkRow 118 := Eq.refl true
private theorem row_119 : checkRow 119 := Eq.refl true
private theorem row_120 : checkRow 120 := Eq.refl true
private theorem row_121 : checkRow 121 := Eq.refl true
private theorem row_122 : checkRow 122 := Eq.refl true
private theorem row_123 : checkRow 123 := Eq.refl true
private theorem row_124 : checkRow 124 := Eq.refl true
private theorem row_125 : checkRow 125 := Eq.refl true
private theorem row_126 : checkRow 126 := Eq.refl true
private theorem row_127 : checkRow 127 := Eq.refl true
private theorem row_128 : checkRow 128 := Eq.refl true
private theorem row_129 : checkRow 129 := Eq.refl true
private theorem row_130 : checkRow 130 := Eq.refl true
private theorem row_131 : checkRow 131 := Eq.refl true
private theorem row_132 : checkRow 132 := Eq.refl true
private theorem row_133 : checkRow 133 := Eq.refl true
private theorem row_134 : checkRow 134 := Eq.refl true
private theorem row_135 : checkRow 135 := Eq.refl true
private theorem row_136 : checkRow 136 := Eq.refl true
private theorem row_137 : checkRow 137 := Eq.refl true
private theorem row_138 : checkRow 138 := Eq.refl true
private theorem row_139 : checkRow 139 := Eq.refl true
private theorem row_140 : checkRow 140 := Eq.refl true
private theorem row_141 : checkRow 141 := Eq.refl true
private theorem row_142 : checkRow 142 := Eq.refl true
private theorem row_143 : checkRow 143 := Eq.refl true
private theorem row_144 : checkRow 144 := Eq.refl true
private theorem row_145 : checkRow 145 := Eq.refl true
private theorem row_146 : checkRow 146 := Eq.refl true
private theorem row_147 : checkRow 147 := Eq.refl true
private theorem row_148 : checkRow 148 := Eq.refl true
private theorem row_149 : checkRow 149 := Eq.refl true
private theorem row_150 : checkRow 150 := Eq.refl true
private theorem row_151 : checkRow 151 := Eq.refl true
private theorem row_152 : checkRow 152 := Eq.refl true
private theorem row_153 : checkRow 153 := Eq.refl true
private theorem row_154 : checkRow 154 := Eq.refl true
private theorem row_155 : checkRow 155 := Eq.refl true
private theorem row_156 : checkRow 156 := Eq.refl true
private theorem row_157 : checkRow 157 := Eq.refl true
private theorem row_158 : checkRow 158 := Eq.refl true
private theorem row_159 : checkRow 159 := Eq.refl true
private theorem row_160 : checkRow 160 := Eq.refl true
private theorem row_161 : checkRow 161 := Eq.refl true
private theorem row_162 : checkRow 162 := Eq.refl true
private theorem row_163 : checkRow 163 := Eq.refl true
private theorem row_164 : checkRow 164 := Eq.refl true
private theorem row_165 : checkRow 165 := Eq.refl true
private theorem row_166 : checkRow 166 := Eq.refl true
private theorem row_167 : checkRow 167 := Eq.refl true
private theorem row_168 : checkRow 168 := Eq.refl true
private theorem row_169 : checkRow 169 := Eq.refl true
private theorem row_170 : checkRow 170 := Eq.refl true
private theorem row_171 : checkRow 171 := Eq.refl true
private theorem row_172 : checkRow 172 := Eq.refl true
private theorem row_173 : checkRow 173 := Eq.refl true
private theorem row_174 : checkRow 174 := Eq.refl true
private theorem row_175 : checkRow 175 := Eq.refl true
private theorem row_176 : checkRow 176 := Eq.refl true
private theorem row_177 : checkRow 177 := Eq.refl true
private theorem row_178 : checkRow 178 := Eq.refl true
private theorem row_179 : checkRow 179 := Eq.refl true
private theorem row_180 : checkRow 180 := Eq.refl true
private theorem row_181 : checkRow 181 := Eq.refl true
private theorem row_182 : checkRow 182 := Eq.refl true
private theorem row_183 : checkRow 183 := Eq.refl true
private theorem row_184 : checkRow 184 := Eq.refl true
private theorem row_185 : checkRow 185 := Eq.refl true
private theorem row_186 : checkRow 186 := Eq.refl true
private theorem row_187 : checkRow 187 := Eq.refl true
private theorem row_188 : checkRow 188 := Eq.refl true
private theorem row_189 : checkRow 189 := Eq.refl true
private theorem row_190 : checkRow 190 := Eq.refl true
private theorem row_191 : checkRow 191 := Eq.refl true
private theorem row_192 : checkRow 192 := Eq.refl true
private theorem row_193 : checkRow 193 := Eq.refl true
private theorem row_194 : checkRow 194 := Eq.refl true
private theorem row_195 : checkRow 195 := Eq.refl true
private theorem row_196 : checkRow 196 := Eq.refl true
private theorem row_197 : checkRow 197 := Eq.refl true
private theorem row_198 : checkRow 198 := Eq.refl true
private theorem row_199 : checkRow 199 := Eq.refl true
private theorem row_200 : checkRow 200 := Eq.refl true
private theorem row_201 : checkRow 201 := Eq.refl true
private theorem row_202 : checkRow 202 := Eq.refl true
private theorem row_203 : checkRow 203 := Eq.refl true
private theorem row_204 : checkRow 204 := Eq.refl true
private theorem row_205 : checkRow 205 := Eq.refl true
private theorem row_206 : checkRow 206 := Eq.refl true
private theorem row_207 : checkRow 207 := Eq.refl true
private theorem row_208 : checkRow 208 := Eq.refl true
private theorem row_209 : checkRow 209 := Eq.refl true
private theorem row_210 : checkRow 210 := Eq.refl true
private theorem row_211 : checkRow 211 := Eq.refl true
private theorem row_212 : checkRow 212 := Eq.refl true
private theorem row_213 : checkRow 213 := Eq.refl true
private theorem row_214 : checkRow 214 := Eq.refl true
private theorem row_215 : checkRow 215 := Eq.refl true
private theorem row_216 : checkRow 216 := Eq.refl true
private theorem row_217 : checkRow 217 := Eq.refl true
private theorem row_218 : checkRow 218 := Eq.refl true
private theorem row_219 : checkRow 219 := Eq.refl true
private theorem row_220 : checkRow 220 := Eq.refl true
private theorem row_221 : checkRow 221 := Eq.refl true
private theorem row_222 : checkRow 222 := Eq.refl true
private theorem row_223 : checkRow 223 := Eq.refl true
private theorem row_224 : checkRow 224 := Eq.refl true
private theorem row_225 : checkRow 225 := Eq.refl true
private theorem row_226 : checkRow 226 := Eq.refl true
private theorem row_227 : checkRow 227 := Eq.refl true
private theorem row_228 : checkRow 228 := Eq.refl true
private theorem row_229 : checkRow 229 := Eq.refl true
private theorem row_230 : checkRow 230 := Eq.refl true
private theorem row_231 : checkRow 231 := Eq.refl true
private theorem row_232 : checkRow 232 := Eq.refl true
private theorem row_233 : checkRow 233 := Eq.refl true
private theorem row_234 : checkRow 234 := Eq.refl true
private theorem row_235 : checkRow 235 := Eq.refl true
private theorem row_236 : checkRow 236 := Eq.refl true
private theorem row_237 : checkRow 237 := Eq.refl true
private theorem row_238 : checkRow 238 := Eq.refl true
private theorem row_239 : checkRow 239 := Eq.refl true
private theorem row_240 : checkRow 240 := Eq.refl true
private theorem row_241 : checkRow 241 := Eq.refl true
private theorem row_242 : checkRow 242 := Eq.refl true
private theorem row_243 : checkRow 243 := Eq.refl true
private theorem row_244 : checkRow 244 := Eq.refl true
private theorem row_245 : checkRow 245 := Eq.refl true
private theorem row_246 : checkRow 246 := Eq.refl true
private theorem row_247 : checkRow 247 := Eq.refl true
private theorem row_248 : checkRow 248 := Eq.refl true
private theorem row_249 : checkRow 249 := Eq.refl true
private theorem row_250 : checkRow 250 := Eq.refl true
private theorem row_251 : checkRow 251 := Eq.refl true
private theorem row_252 : checkRow 252 := Eq.refl true
private theorem row_253 : checkRow 253 := Eq.refl true
private theorem row_254 : checkRow 254 := Eq.refl true
private theorem row_255 : checkRow 255 := Eq.refl true
private theorem row_256 : checkRow 256 := Eq.refl true
private theorem row_257 : checkRow 257 := Eq.refl true
private theorem row_258 : checkRow 258 := Eq.refl true
private theorem row_259 : checkRow 259 := Eq.refl true
private theorem row_260 : checkRow 260 := Eq.refl true
private theorem row_261 : checkRow 261 := Eq.refl true
private theorem row_262 : checkRow 262 := Eq.refl true
private theorem row_263 : checkRow 263 := Eq.refl true
private theorem row_264 : checkRow 264 := Eq.refl true
private theorem row_265 : checkRow 265 := Eq.refl true
private theorem row_266 : checkRow 266 := Eq.refl true
private theorem row_267 : checkRow 267 := Eq.refl true
private theorem row_268 : checkRow 268 := Eq.refl true
private theorem row_269 : checkRow 269 := Eq.refl true
private theorem row_270 : checkRow 270 := Eq.refl true
private theorem row_271 : checkRow 271 := Eq.refl true
private theorem moment_rows_level_16 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift16 cert246Data.nilLevelPmask16 cert246Data.nilLevelWidth16 cert246Data.nilLevelMask16 cert246Data.nilLevelShift15 cert246Data.nilLevelPmask15 cert246Data.nilLevelWidth15 cert246Data.nilLevelMask15 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 16 cert246Data.nilLevelT16 cert246Data.nilLevelT15 t (t + 1) (t * (t + 1) / 2) = true := by
  change checkRow t
  interval_cases t
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50
  · exact row_51
  · exact row_52
  · exact row_53
  · exact row_54
  · exact row_55
  · exact row_56
  · exact row_57
  · exact row_58
  · exact row_59
  · exact row_60
  · exact row_61
  · exact row_62
  · exact row_63
  · exact row_64
  · exact row_65
  · exact row_66
  · exact row_67
  · exact row_68
  · exact row_69
  · exact row_70
  · exact row_71
  · exact row_72
  · exact row_73
  · exact row_74
  · exact row_75
  · exact row_76
  · exact row_77
  · exact row_78
  · exact row_79
  · exact row_80
  · exact row_81
  · exact row_82
  · exact row_83
  · exact row_84
  · exact row_85
  · exact row_86
  · exact row_87
  · exact row_88
  · exact row_89
  · exact row_90
  · exact row_91
  · exact row_92
  · exact row_93
  · exact row_94
  · exact row_95
  · exact row_96
  · exact row_97
  · exact row_98
  · exact row_99
  · exact row_100
  · exact row_101
  · exact row_102
  · exact row_103
  · exact row_104
  · exact row_105
  · exact row_106
  · exact row_107
  · exact row_108
  · exact row_109
  · exact row_110
  · exact row_111
  · exact row_112
  · exact row_113
  · exact row_114
  · exact row_115
  · exact row_116
  · exact row_117
  · exact row_118
  · exact row_119
  · exact row_120
  · exact row_121
  · exact row_122
  · exact row_123
  · exact row_124
  · exact row_125
  · exact row_126
  · exact row_127
  · exact row_128
  · exact row_129
  · exact row_130
  · exact row_131
  · exact row_132
  · exact row_133
  · exact row_134
  · exact row_135
  · exact row_136
  · exact row_137
  · exact row_138
  · exact row_139
  · exact row_140
  · exact row_141
  · exact row_142
  · exact row_143
  · exact row_144
  · exact row_145
  · exact row_146
  · exact row_147
  · exact row_148
  · exact row_149
  · exact row_150
  · exact row_151
  · exact row_152
  · exact row_153
  · exact row_154
  · exact row_155
  · exact row_156
  · exact row_157
  · exact row_158
  · exact row_159
  · exact row_160
  · exact row_161
  · exact row_162
  · exact row_163
  · exact row_164
  · exact row_165
  · exact row_166
  · exact row_167
  · exact row_168
  · exact row_169
  · exact row_170
  · exact row_171
  · exact row_172
  · exact row_173
  · exact row_174
  · exact row_175
  · exact row_176
  · exact row_177
  · exact row_178
  · exact row_179
  · exact row_180
  · exact row_181
  · exact row_182
  · exact row_183
  · exact row_184
  · exact row_185
  · exact row_186
  · exact row_187
  · exact row_188
  · exact row_189
  · exact row_190
  · exact row_191
  · exact row_192
  · exact row_193
  · exact row_194
  · exact row_195
  · exact row_196
  · exact row_197
  · exact row_198
  · exact row_199
  · exact row_200
  · exact row_201
  · exact row_202
  · exact row_203
  · exact row_204
  · exact row_205
  · exact row_206
  · exact row_207
  · exact row_208
  · exact row_209
  · exact row_210
  · exact row_211
  · exact row_212
  · exact row_213
  · exact row_214
  · exact row_215
  · exact row_216
  · exact row_217
  · exact row_218
  · exact row_219
  · exact row_220
  · exact row_221
  · exact row_222
  · exact row_223
  · exact row_224
  · exact row_225
  · exact row_226
  · exact row_227
  · exact row_228
  · exact row_229
  · exact row_230
  · exact row_231
  · exact row_232
  · exact row_233
  · exact row_234
  · exact row_235
  · exact row_236
  · exact row_237
  · exact row_238
  · exact row_239
  · exact row_240
  · exact row_241
  · exact row_242
  · exact row_243
  · exact row_244
  · exact row_245
  · exact row_246
  · exact row_247
  · exact row_248
  · exact row_249
  · exact row_250
  · exact row_251
  · exact row_252
  · exact row_253
  · exact row_254
  · exact row_255
  · exact row_256
  · exact row_257
  · exact row_258
  · exact row_259
  · exact row_260
  · exact row_261
  · exact row_262
  · exact row_263
  · exact row_264
  · exact row_265
  · exact row_266
  · exact row_267
  · exact row_268
  · exact row_269
  · exact row_270
  · exact row_271

theorem solution (level s t : ℕ) (hpos : 0 < level) (hl : level ≤ 24)
    (ht : t < 272) (hs : s ≤ t)
    (ha : nilActive level (sigCount (sigField sigEnc s) + sigCount (sigField sigEnc t)) = true) :
    nilLevelAt nilLevelShifts nilLevelPmasks nilLevelWidths nilLevelMasks nilLevelTrees
      level (triIdx s t) =
    nilLevelEntry sigEnc eraseEnc factT level nilLevelShifts nilLevelPmasks
      nilLevelWidths nilLevelMasks nilLevelTrees s t := by
  have check : nilStepTreesCheck (nilLevelShifts.get level) (nilLevelPmasks.get level)
      (nilLevelWidths.get level) (nilLevelMasks.get level) (nilLevelShifts.get (level-1))
      (nilLevelPmasks.get (level-1)) (nilLevelWidths.get (level-1)) (nilLevelMasks.get (level-1))
      sigEnc eraseEnc factT level (nilLevelTrees.get level) (nilLevelTrees.get (level-1))
      t (t+1) (t * (t+1) / 2) = true := by
    interval_cases level
    · exact (moment_rows_zero_one t ht).2
    · exact (moment_rows_level_2 t ht)
    · exact (moment_rows_level_3 t ht)
    · exact (moment_rows_level_4 t ht)
    · exact (moment_rows_level_5 t ht)
    · exact (moment_rows_level_6 t ht)
    · exact (moment_rows_level_7 t ht)
    · exact (moment_rows_level_8 t ht)
    · exact (moment_rows_level_9 t ht)
    · exact (moment_rows_level_10 t ht)
    · exact (moment_rows_level_11 t ht)
    · exact (moment_rows_level_12 t ht)
    · exact (moment_rows_level_13 t ht)
    · exact (moment_rows_level_14 t ht)
    · exact (moment_rows_level_15 t ht)
    · exact (moment_rows_level_16 t ht)
    · exact (moment_rows_level_17 t ht)
    · exact (moment_rows_level_18 t ht)
    · exact (moment_rows_19_to_21 t ht).1
    · exact (moment_rows_19_to_21 t ht).2.1
    · exact (moment_rows_19_to_21 t ht).2.2
    · exact (moment_rows_last_three t ht).1
    · exact (moment_rows_last_three t ht).2.1
    · exact (moment_rows_last_three t ht).2.2
  exact nilStep_single_row_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t hs check ha
