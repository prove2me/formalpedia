-- Prove2me | solution 1 for cert246Data.left_transforms_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:42.905997+00:00
-- url     : https://prove2.me/submissions/d1f73af7-7432-4507-b0a8-c253e8a2806a

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private theorem check0 : CertLhsTransformBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertLhsTransformBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertLhsTransformBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertLhsTransformBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertLhsTransformBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertLhsTransformBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertLhsTransformBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertLhsTransformBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertLhsTransformBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertLhsTransformBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertLhsTransformBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertLhsTransformBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertLhsTransformBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertLhsTransformBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertLhsTransformBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertLhsTransformBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertLhsTransformBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertLhsTransformBlockCorrect 17 := by exact Eq.refl true
private theorem check18 : CertLhsTransformBlockCorrect 18 := by exact Eq.refl true
private theorem check19 : CertLhsTransformBlockCorrect 19 := by exact Eq.refl true
private theorem check20 : CertLhsTransformBlockCorrect 20 := by exact Eq.refl true
private theorem check21 : CertLhsTransformBlockCorrect 21 := by exact Eq.refl true
private theorem check22 : CertLhsTransformBlockCorrect 22 := by exact Eq.refl true
private theorem check23 : CertLhsTransformBlockCorrect 23 := by exact Eq.refl true
private theorem check24 : CertLhsTransformBlockCorrect 24 := by exact Eq.refl true
private theorem check25 : CertLhsTransformBlockCorrect 25 := by exact Eq.refl true
private theorem check26 : CertLhsTransformBlockCorrect 26 := by exact Eq.refl true
private theorem check27 : CertLhsTransformBlockCorrect 27 := by exact Eq.refl true
private theorem check28 : CertLhsTransformBlockCorrect 28 := by exact Eq.refl true
private theorem check29 : CertLhsTransformBlockCorrect 29 := by exact Eq.refl true
private theorem check30 : CertLhsTransformBlockCorrect 30 := by exact Eq.refl true
private theorem check31 : CertLhsTransformBlockCorrect 31 := by exact Eq.refl true
private theorem check32 : CertLhsTransformBlockCorrect 32 := by exact Eq.refl true
private theorem check33 : CertLhsTransformBlockCorrect 33 := by exact Eq.refl true
private theorem check34 : CertLhsTransformBlockCorrect 34 := by exact Eq.refl true
private theorem check35 : CertLhsTransformBlockCorrect 35 := by exact Eq.refl true
private theorem check36 : CertLhsTransformBlockCorrect 36 := by exact Eq.refl true
private theorem check37 : CertLhsTransformBlockCorrect 37 := by exact Eq.refl true
private theorem check38 : CertLhsTransformBlockCorrect 38 := by exact Eq.refl true
private theorem check39 : CertLhsTransformBlockCorrect 39 := by exact Eq.refl true
private theorem check40 : CertLhsTransformBlockCorrect 40 := by exact Eq.refl true
private theorem check41 : CertLhsTransformBlockCorrect 41 := by exact Eq.refl true
private theorem check42 : CertLhsTransformBlockCorrect 42 := by exact Eq.refl true
private theorem check43 : CertLhsTransformBlockCorrect 43 := by exact Eq.refl true
private theorem check44 : CertLhsTransformBlockCorrect 44 := by exact Eq.refl true
private theorem check45 : CertLhsTransformBlockCorrect 45 := by exact Eq.refl true
private theorem check46 : CertLhsTransformBlockCorrect 46 := by exact Eq.refl true
private theorem check47 : CertLhsTransformBlockCorrect 47 := by exact Eq.refl true
private theorem check48 : CertLhsTransformBlockCorrect 48 := by exact Eq.refl true
private theorem check49 : CertLhsTransformBlockCorrect 49 := by exact Eq.refl true
private theorem check50 : CertLhsTransformBlockCorrect 50 := by exact Eq.refl true
private theorem check51 : CertLhsTransformBlockCorrect 51 := by exact Eq.refl true
private theorem check52 : CertLhsTransformBlockCorrect 52 := by exact Eq.refl true
private theorem check53 : CertLhsTransformBlockCorrect 53 := by exact Eq.refl true
private theorem check54 : CertLhsTransformBlockCorrect 54 := by exact Eq.refl true
private theorem check55 : CertLhsTransformBlockCorrect 55 := by exact Eq.refl true
private theorem check56 : CertLhsTransformBlockCorrect 56 := by exact Eq.refl true
private theorem check57 : CertLhsTransformBlockCorrect 57 := by exact Eq.refl true
private theorem check58 : CertLhsTransformBlockCorrect 58 := by exact Eq.refl true
private theorem check59 : CertLhsTransformBlockCorrect 59 := by exact Eq.refl true
private theorem check60 : CertLhsTransformBlockCorrect 60 := by exact Eq.refl true
private theorem check61 : CertLhsTransformBlockCorrect 61 := by exact Eq.refl true
private theorem check62 : CertLhsTransformBlockCorrect 62 := by exact Eq.refl true
private theorem check63 : CertLhsTransformBlockCorrect 63 := by exact Eq.refl true
private theorem check64 : CertLhsTransformBlockCorrect 64 := by exact Eq.refl true
private theorem check65 : CertLhsTransformBlockCorrect 65 := by exact Eq.refl true
private theorem check66 : CertLhsTransformBlockCorrect 66 := by exact Eq.refl true
private theorem check67 : CertLhsTransformBlockCorrect 67 := by exact Eq.refl true
private theorem check68 : CertLhsTransformBlockCorrect 68 := by exact Eq.refl true
private theorem check69 : CertLhsTransformBlockCorrect 69 := by exact Eq.refl true
private theorem check70 : CertLhsTransformBlockCorrect 70 := by exact Eq.refl true
private theorem check71 : CertLhsTransformBlockCorrect 71 := by exact Eq.refl true
private theorem check72 : CertLhsTransformBlockCorrect 72 := by exact Eq.refl true
private theorem check73 : CertLhsTransformBlockCorrect 73 := by exact Eq.refl true
private theorem check74 : CertLhsTransformBlockCorrect 74 := by exact Eq.refl true
private theorem check75 : CertLhsTransformBlockCorrect 75 := by exact Eq.refl true
private theorem check76 : CertLhsTransformBlockCorrect 76 := by exact Eq.refl true
private theorem check77 : CertLhsTransformBlockCorrect 77 := by exact Eq.refl true
private theorem check78 : CertLhsTransformBlockCorrect 78 := by exact Eq.refl true
private theorem check79 : CertLhsTransformBlockCorrect 79 := by exact Eq.refl true
private theorem check80 : CertLhsTransformBlockCorrect 80 := by exact Eq.refl true
private theorem check81 : CertLhsTransformBlockCorrect 81 := by exact Eq.refl true
private theorem check82 : CertLhsTransformBlockCorrect 82 := by exact Eq.refl true
private theorem check83 : CertLhsTransformBlockCorrect 83 := by exact Eq.refl true
private theorem check84 : CertLhsTransformBlockCorrect 84 := by exact Eq.refl true
private theorem check85 : CertLhsTransformBlockCorrect 85 := by exact Eq.refl true
private theorem check86 : CertLhsTransformBlockCorrect 86 := by exact Eq.refl true
private theorem check87 : CertLhsTransformBlockCorrect 87 := by exact Eq.refl true
private theorem check88 : CertLhsTransformBlockCorrect 88 := by exact Eq.refl true
private theorem check89 : CertLhsTransformBlockCorrect 89 := by exact Eq.refl true
private theorem check90 : CertLhsTransformBlockCorrect 90 := by exact Eq.refl true
private theorem check91 : CertLhsTransformBlockCorrect 91 := by exact Eq.refl true
private theorem check92 : CertLhsTransformBlockCorrect 92 := by exact Eq.refl true
private theorem check93 : CertLhsTransformBlockCorrect 93 := by exact Eq.refl true
private theorem check94 : CertLhsTransformBlockCorrect 94 := by exact Eq.refl true
private theorem check95 : CertLhsTransformBlockCorrect 95 := by exact Eq.refl true
private theorem check96 : CertLhsTransformBlockCorrect 96 := by exact Eq.refl true
private theorem check97 : CertLhsTransformBlockCorrect 97 := by exact Eq.refl true
private theorem check98 : CertLhsTransformBlockCorrect 98 := by exact Eq.refl true
private theorem check99 : CertLhsTransformBlockCorrect 99 := by exact Eq.refl true
private theorem check100 : CertLhsTransformBlockCorrect 100 := by exact Eq.refl true
private theorem check101 : CertLhsTransformBlockCorrect 101 := by exact Eq.refl true
private theorem check102 : CertLhsTransformBlockCorrect 102 := by exact Eq.refl true
private theorem check103 : CertLhsTransformBlockCorrect 103 := by exact Eq.refl true
private theorem check104 : CertLhsTransformBlockCorrect 104 := by exact Eq.refl true
private theorem check105 : CertLhsTransformBlockCorrect 105 := by exact Eq.refl true
private theorem check106 : CertLhsTransformBlockCorrect 106 := by exact Eq.refl true
private theorem check107 : CertLhsTransformBlockCorrect 107 := by exact Eq.refl true
private theorem check108 : CertLhsTransformBlockCorrect 108 := by exact Eq.refl true
private theorem check109 : CertLhsTransformBlockCorrect 109 := by exact Eq.refl true
private theorem check110 : CertLhsTransformBlockCorrect 110 := by exact Eq.refl true
private theorem check111 : CertLhsTransformBlockCorrect 111 := by exact Eq.refl true
private theorem check112 : CertLhsTransformBlockCorrect 112 := by exact Eq.refl true
private theorem check113 : CertLhsTransformBlockCorrect 113 := by exact Eq.refl true
private theorem check114 : CertLhsTransformBlockCorrect 114 := by exact Eq.refl true
private theorem check115 : CertLhsTransformBlockCorrect 115 := by exact Eq.refl true
private theorem check116 : CertLhsTransformBlockCorrect 116 := by exact Eq.refl true
private theorem check117 : CertLhsTransformBlockCorrect 117 := by exact Eq.refl true
private theorem check118 : CertLhsTransformBlockCorrect 118 := by exact Eq.refl true
private theorem check119 : CertLhsTransformBlockCorrect 119 := by exact Eq.refl true
private theorem check120 : CertLhsTransformBlockCorrect 120 := by exact Eq.refl true
private theorem check121 : CertLhsTransformBlockCorrect 121 := by exact Eq.refl true
private theorem check122 : CertLhsTransformBlockCorrect 122 := by exact Eq.refl true
private theorem check123 : CertLhsTransformBlockCorrect 123 := by exact Eq.refl true
private theorem check124 : CertLhsTransformBlockCorrect 124 := by exact Eq.refl true
private theorem check125 : CertLhsTransformBlockCorrect 125 := by exact Eq.refl true
private theorem check126 : CertLhsTransformBlockCorrect 126 := by exact Eq.refl true
private theorem check127 : CertLhsTransformBlockCorrect 127 := by exact Eq.refl true
private theorem check128 : CertLhsTransformBlockCorrect 128 := by exact Eq.refl true
private theorem check129 : CertLhsTransformBlockCorrect 129 := by exact Eq.refl true
private theorem check130 : CertLhsTransformBlockCorrect 130 := by exact Eq.refl true
private theorem check131 : CertLhsTransformBlockCorrect 131 := by exact Eq.refl true
private theorem check132 : CertLhsTransformBlockCorrect 132 := by exact Eq.refl true
private theorem check133 : CertLhsTransformBlockCorrect 133 := by exact Eq.refl true
private theorem check134 : CertLhsTransformBlockCorrect 134 := by exact Eq.refl true
private theorem check135 : CertLhsTransformBlockCorrect 135 := by exact Eq.refl true
private theorem check136 : CertLhsTransformBlockCorrect 136 := by exact Eq.refl true
private theorem check137 : CertLhsTransformBlockCorrect 137 := by exact Eq.refl true
private theorem check138 : CertLhsTransformBlockCorrect 138 := by exact Eq.refl true
private theorem check139 : CertLhsTransformBlockCorrect 139 := by exact Eq.refl true
private theorem check140 : CertLhsTransformBlockCorrect 140 := by exact Eq.refl true
private theorem check141 : CertLhsTransformBlockCorrect 141 := by exact Eq.refl true
private theorem check142 : CertLhsTransformBlockCorrect 142 := by exact Eq.refl true
private theorem check143 : CertLhsTransformBlockCorrect 143 := by exact Eq.refl true
private theorem check144 : CertLhsTransformBlockCorrect 144 := by exact Eq.refl true
private theorem check145 : CertLhsTransformBlockCorrect 145 := by exact Eq.refl true
private theorem check146 : CertLhsTransformBlockCorrect 146 := by exact Eq.refl true
private theorem check147 : CertLhsTransformBlockCorrect 147 := by exact Eq.refl true
private theorem check148 : CertLhsTransformBlockCorrect 148 := by exact Eq.refl true
private theorem check149 : CertLhsTransformBlockCorrect 149 := by exact Eq.refl true
private theorem check150 : CertLhsTransformBlockCorrect 150 := by exact Eq.refl true
private theorem check151 : CertLhsTransformBlockCorrect 151 := by exact Eq.refl true
private theorem check152 : CertLhsTransformBlockCorrect 152 := by exact Eq.refl true
private theorem check153 : CertLhsTransformBlockCorrect 153 := by exact Eq.refl true
private theorem check154 : CertLhsTransformBlockCorrect 154 := by exact Eq.refl true
private theorem check155 : CertLhsTransformBlockCorrect 155 := by exact Eq.refl true
private theorem check156 : CertLhsTransformBlockCorrect 156 := by exact Eq.refl true
private theorem check157 : CertLhsTransformBlockCorrect 157 := by exact Eq.refl true
private theorem check158 : CertLhsTransformBlockCorrect 158 := by exact Eq.refl true
private theorem check159 : CertLhsTransformBlockCorrect 159 := by exact Eq.refl true
private theorem check160 : CertLhsTransformBlockCorrect 160 := by exact Eq.refl true
private theorem check161 : CertLhsTransformBlockCorrect 161 := by exact Eq.refl true
private theorem check162 : CertLhsTransformBlockCorrect 162 := by exact Eq.refl true
private theorem check163 : CertLhsTransformBlockCorrect 163 := by exact Eq.refl true
private theorem check164 : CertLhsTransformBlockCorrect 164 := by exact Eq.refl true
private theorem check165 : CertLhsTransformBlockCorrect 165 := by exact Eq.refl true
private theorem check166 : CertLhsTransformBlockCorrect 166 := by exact Eq.refl true
private theorem check167 : CertLhsTransformBlockCorrect 167 := by exact Eq.refl true
private theorem check168 : CertLhsTransformBlockCorrect 168 := by exact Eq.refl true
private theorem check169 : CertLhsTransformBlockCorrect 169 := by exact Eq.refl true
private theorem check170 : CertLhsTransformBlockCorrect 170 := by exact Eq.refl true
private theorem check171 : CertLhsTransformBlockCorrect 171 := by exact Eq.refl true
private theorem check172 : CertLhsTransformBlockCorrect 172 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 173) : CertLhsTransformBlockCorrect i := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
  · exact check128
  · exact check129
  · exact check130
  · exact check131
  · exact check132
  · exact check133
  · exact check134
  · exact check135
  · exact check136
  · exact check137
  · exact check138
  · exact check139
  · exact check140
  · exact check141
  · exact check142
  · exact check143
  · exact check144
  · exact check145
  · exact check146
  · exact check147
  · exact check148
  · exact check149
  · exact check150
  · exact check151
  · exact check152
  · exact check153
  · exact check154
  · exact check155
  · exact check156
  · exact check157
  · exact check158
  · exact check159
  · exact check160
  · exact check161
  · exact check162
  · exact check163
  · exact check164
  · exact check165
  · exact check166
  · exact check167
  · exact check168
  · exact check169
  · exact check170
  · exact check171
  · exact check172
