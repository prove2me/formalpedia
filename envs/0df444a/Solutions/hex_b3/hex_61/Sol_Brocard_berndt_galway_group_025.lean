-- Prove2me | solution 1 for Brocard.berndt_galway_group_025
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-14T01:37:52.07501+00:00
-- url     : https://prove2.me/submissions/055048fa-8700-4a05-a681-6e1ad508e2f9

import Mathlib.Data.Nat.Factorial.Basic
import Theorems.hex_20.hex_4d.Thm_Brocard_berndt_galway_chunk_1113
import Theorems.hex_e7.hex_2c.Thm_Brocard_berndt_galway_chunk_1114
import Theorems.hex_9b.hex_89.Thm_Brocard_berndt_galway_chunk_1115
import Theorems.hex_26.hex_95.Thm_Brocard_berndt_galway_chunk_1116
import Theorems.hex_ae.hex_86.Thm_Brocard_berndt_galway_chunk_1117
import Theorems.hex_1e.hex_59.Thm_Brocard_berndt_galway_chunk_1118
import Theorems.hex_61.hex_21.Thm_Brocard_berndt_galway_chunk_1119
import Theorems.hex_9c.hex_9f.Thm_Brocard_berndt_galway_chunk_1120
import Theorems.hex_9a.hex_94.Thm_Brocard_berndt_galway_chunk_1121
import Theorems.hex_e2.hex_6d.Thm_Brocard_berndt_galway_chunk_1122
import Theorems.hex_91.hex_10.Thm_Brocard_berndt_galway_chunk_1123
import Theorems.hex_f9.hex_be.Thm_Brocard_berndt_galway_chunk_1124
import Theorems.hex_40.hex_1a.Thm_Brocard_berndt_galway_chunk_1125
import Theorems.hex_27.hex_80.Thm_Brocard_berndt_galway_chunk_1126
import Theorems.hex_5f.hex_2b.Thm_Brocard_berndt_galway_chunk_1127
import Theorems.hex_6d.hex_81.Thm_Brocard_berndt_galway_chunk_1128
import Theorems.hex_de.hex_d6.Thm_Brocard_berndt_galway_chunk_1129
import Theorems.hex_87.hex_48.Thm_Brocard_berndt_galway_chunk_1130
import Theorems.hex_db.hex_c1.Thm_Brocard_berndt_galway_chunk_1131
import Theorems.hex_b3.hex_08.Thm_Brocard_berndt_galway_chunk_1132
import Theorems.hex_db.hex_05.Thm_Brocard_berndt_galway_chunk_1133
import Theorems.hex_28.hex_49.Thm_Brocard_berndt_galway_chunk_1134
import Theorems.hex_60.hex_82.Thm_Brocard_berndt_galway_chunk_1135
import Theorems.hex_3a.hex_88.Thm_Brocard_berndt_galway_chunk_1136
import Theorems.hex_6f.hex_34.Thm_Brocard_berndt_galway_chunk_1137
import Theorems.hex_ba.hex_97.Thm_Brocard_berndt_galway_chunk_1138
import Theorems.hex_57.hex_f0.Thm_Brocard_berndt_galway_chunk_1139
import Theorems.hex_e7.hex_81.Thm_Brocard_berndt_galway_chunk_1140
import Theorems.hex_07.hex_33.Thm_Brocard_berndt_galway_chunk_1141
import Theorems.hex_13.hex_9a.Thm_Brocard_berndt_galway_chunk_1142
import Theorems.hex_e4.hex_3f.Thm_Brocard_berndt_galway_chunk_1143
import Theorems.hex_a0.hex_26.Thm_Brocard_berndt_galway_chunk_1144
import Theorems.hex_23.hex_6a.Thm_Brocard_berndt_galway_chunk_1145
import Theorems.hex_88.hex_d7.Thm_Brocard_berndt_galway_chunk_1146
import Theorems.hex_3b.hex_7f.Thm_Brocard_berndt_galway_chunk_1147
import Theorems.hex_0a.hex_15.Thm_Brocard_berndt_galway_chunk_1148
import Theorems.hex_5b.hex_64.Thm_Brocard_berndt_galway_chunk_1149
import Theorems.hex_27.hex_86.Thm_Brocard_berndt_galway_chunk_1150
import Theorems.hex_15.hex_e0.Thm_Brocard_berndt_galway_chunk_1151
import Theorems.hex_7f.hex_34.Thm_Brocard_berndt_galway_chunk_1152
import Theorems.hex_52.hex_4e.Thm_Brocard_berndt_galway_chunk_1153
import Theorems.hex_6f.hex_15.Thm_Brocard_berndt_galway_chunk_1154
import Theorems.hex_15.hex_e5.Thm_Brocard_berndt_galway_chunk_1155
import Theorems.hex_fd.hex_71.Thm_Brocard_berndt_galway_chunk_1156
import Theorems.hex_21.hex_d7.Thm_Brocard_berndt_galway_chunk_1157
import Theorems.hex_0a.hex_af.Thm_Brocard_berndt_galway_chunk_1158
import Theorems.hex_26.hex_b2.Thm_Brocard_berndt_galway_chunk_1159

theorem solution (n m : ℕ) (h1 : 200000000 ≤ n) (h2 : n < 208453237) (h : Nat.factorial n + 1 = m ^ 2) : False := by
  rcases Nat.lt_or_ge n 204316546 with hs0 | hs0
  · -- n < 204316546
    rcases Nat.lt_or_ge n 202158273 with hs1 | hs1
    · -- n < 202158273
      rcases Nat.lt_or_ge n 201079136 with hs2 | hs2
      · -- n < 201079136
        rcases Nat.lt_or_ge n 200539568 with hs3 | hs3
        · -- n < 200539568
          rcases Nat.lt_or_ge n 200359712 with hs4 | hs4
          · -- n < 200359712
            rcases Nat.lt_or_ge n 200179856 with hs5 | hs5
            · -- n < 200179856
              exact Brocard.berndt_galway_chunk_1113 n m (by omega) (by omega) h
            · -- n >= 200179856
              exact Brocard.berndt_galway_chunk_1114 n m (by omega) (by omega) h
          · -- n >= 200359712
            exact Brocard.berndt_galway_chunk_1115 n m (by omega) (by omega) h
        · -- n >= 200539568
          rcases Nat.lt_or_ge n 200899280 with hs4 | hs4
          · -- n < 200899280
            rcases Nat.lt_or_ge n 200719424 with hs5 | hs5
            · -- n < 200719424
              exact Brocard.berndt_galway_chunk_1116 n m (by omega) (by omega) h
            · -- n >= 200719424
              exact Brocard.berndt_galway_chunk_1117 n m (by omega) (by omega) h
          · -- n >= 200899280
            exact Brocard.berndt_galway_chunk_1118 n m (by omega) (by omega) h
      · -- n >= 201079136
        rcases Nat.lt_or_ge n 201618705 with hs3 | hs3
        · -- n < 201618705
          rcases Nat.lt_or_ge n 201438848 with hs4 | hs4
          · -- n < 201438848
            rcases Nat.lt_or_ge n 201258992 with hs5 | hs5
            · -- n < 201258992
              exact Brocard.berndt_galway_chunk_1119 n m (by omega) (by omega) h
            · -- n >= 201258992
              exact Brocard.berndt_galway_chunk_1120 n m (by omega) (by omega) h
          · -- n >= 201438848
            exact Brocard.berndt_galway_chunk_1121 n m (by omega) (by omega) h
        · -- n >= 201618705
          rcases Nat.lt_or_ge n 201978417 with hs4 | hs4
          · -- n < 201978417
            rcases Nat.lt_or_ge n 201798561 with hs5 | hs5
            · -- n < 201798561
              exact Brocard.berndt_galway_chunk_1122 n m (by omega) (by omega) h
            · -- n >= 201798561
              exact Brocard.berndt_galway_chunk_1123 n m (by omega) (by omega) h
          · -- n >= 201978417
            exact Brocard.berndt_galway_chunk_1124 n m (by omega) (by omega) h
    · -- n >= 202158273
      rcases Nat.lt_or_ge n 203237410 with hs2 | hs2
      · -- n < 203237410
        rcases Nat.lt_or_ge n 202697841 with hs3 | hs3
        · -- n < 202697841
          rcases Nat.lt_or_ge n 202517985 with hs4 | hs4
          · -- n < 202517985
            rcases Nat.lt_or_ge n 202338129 with hs5 | hs5
            · -- n < 202338129
              exact Brocard.berndt_galway_chunk_1125 n m (by omega) (by omega) h
            · -- n >= 202338129
              exact Brocard.berndt_galway_chunk_1126 n m (by omega) (by omega) h
          · -- n >= 202517985
            exact Brocard.berndt_galway_chunk_1127 n m (by omega) (by omega) h
        · -- n >= 202697841
          rcases Nat.lt_or_ge n 203057553 with hs4 | hs4
          · -- n < 203057553
            rcases Nat.lt_or_ge n 202877697 with hs5 | hs5
            · -- n < 202877697
              exact Brocard.berndt_galway_chunk_1128 n m (by omega) (by omega) h
            · -- n >= 202877697
              exact Brocard.berndt_galway_chunk_1129 n m (by omega) (by omega) h
          · -- n >= 203057553
            exact Brocard.berndt_galway_chunk_1130 n m (by omega) (by omega) h
      · -- n >= 203237410
        rcases Nat.lt_or_ge n 203776978 with hs3 | hs3
        · -- n < 203776978
          rcases Nat.lt_or_ge n 203597122 with hs4 | hs4
          · -- n < 203597122
            rcases Nat.lt_or_ge n 203417266 with hs5 | hs5
            · -- n < 203417266
              exact Brocard.berndt_galway_chunk_1131 n m (by omega) (by omega) h
            · -- n >= 203417266
              exact Brocard.berndt_galway_chunk_1132 n m (by omega) (by omega) h
          · -- n >= 203597122
            exact Brocard.berndt_galway_chunk_1133 n m (by omega) (by omega) h
        · -- n >= 203776978
          rcases Nat.lt_or_ge n 204136690 with hs4 | hs4
          · -- n < 204136690
            rcases Nat.lt_or_ge n 203956834 with hs5 | hs5
            · -- n < 203956834
              exact Brocard.berndt_galway_chunk_1134 n m (by omega) (by omega) h
            · -- n >= 203956834
              exact Brocard.berndt_galway_chunk_1135 n m (by omega) (by omega) h
          · -- n >= 204136690
            exact Brocard.berndt_galway_chunk_1136 n m (by omega) (by omega) h
  · -- n >= 204316546
    rcases Nat.lt_or_ge n 206474820 with hs1 | hs1
    · -- n < 206474820
      rcases Nat.lt_or_ge n 205395683 with hs2 | hs2
      · -- n < 205395683
        rcases Nat.lt_or_ge n 204856115 with hs3 | hs3
        · -- n < 204856115
          rcases Nat.lt_or_ge n 204676258 with hs4 | hs4
          · -- n < 204676258
            rcases Nat.lt_or_ge n 204496402 with hs5 | hs5
            · -- n < 204496402
              exact Brocard.berndt_galway_chunk_1137 n m (by omega) (by omega) h
            · -- n >= 204496402
              exact Brocard.berndt_galway_chunk_1138 n m (by omega) (by omega) h
          · -- n >= 204676258
            exact Brocard.berndt_galway_chunk_1139 n m (by omega) (by omega) h
        · -- n >= 204856115
          rcases Nat.lt_or_ge n 205215827 with hs4 | hs4
          · -- n < 205215827
            rcases Nat.lt_or_ge n 205035971 with hs5 | hs5
            · -- n < 205035971
              exact Brocard.berndt_galway_chunk_1140 n m (by omega) (by omega) h
            · -- n >= 205035971
              exact Brocard.berndt_galway_chunk_1141 n m (by omega) (by omega) h
          · -- n >= 205215827
            exact Brocard.berndt_galway_chunk_1142 n m (by omega) (by omega) h
      · -- n >= 205395683
        rcases Nat.lt_or_ge n 205935251 with hs3 | hs3
        · -- n < 205935251
          rcases Nat.lt_or_ge n 205755395 with hs4 | hs4
          · -- n < 205755395
            rcases Nat.lt_or_ge n 205575539 with hs5 | hs5
            · -- n < 205575539
              exact Brocard.berndt_galway_chunk_1143 n m (by omega) (by omega) h
            · -- n >= 205575539
              exact Brocard.berndt_galway_chunk_1144 n m (by omega) (by omega) h
          · -- n >= 205755395
            exact Brocard.berndt_galway_chunk_1145 n m (by omega) (by omega) h
        · -- n >= 205935251
          rcases Nat.lt_or_ge n 206294964 with hs4 | hs4
          · -- n < 206294964
            rcases Nat.lt_or_ge n 206115107 with hs5 | hs5
            · -- n < 206115107
              exact Brocard.berndt_galway_chunk_1146 n m (by omega) (by omega) h
            · -- n >= 206115107
              exact Brocard.berndt_galway_chunk_1147 n m (by omega) (by omega) h
          · -- n >= 206294964
            exact Brocard.berndt_galway_chunk_1148 n m (by omega) (by omega) h
    · -- n >= 206474820
      rcases Nat.lt_or_ge n 207553956 with hs2 | hs2
      · -- n < 207553956
        rcases Nat.lt_or_ge n 207014388 with hs3 | hs3
        · -- n < 207014388
          rcases Nat.lt_or_ge n 206834532 with hs4 | hs4
          · -- n < 206834532
            rcases Nat.lt_or_ge n 206654676 with hs5 | hs5
            · -- n < 206654676
              exact Brocard.berndt_galway_chunk_1149 n m (by omega) (by omega) h
            · -- n >= 206654676
              exact Brocard.berndt_galway_chunk_1150 n m (by omega) (by omega) h
          · -- n >= 206834532
            exact Brocard.berndt_galway_chunk_1151 n m (by omega) (by omega) h
        · -- n >= 207014388
          rcases Nat.lt_or_ge n 207374100 with hs4 | hs4
          · -- n < 207374100
            rcases Nat.lt_or_ge n 207194244 with hs5 | hs5
            · -- n < 207194244
              exact Brocard.berndt_galway_chunk_1152 n m (by omega) (by omega) h
            · -- n >= 207194244
              exact Brocard.berndt_galway_chunk_1153 n m (by omega) (by omega) h
          · -- n >= 207374100
            exact Brocard.berndt_galway_chunk_1154 n m (by omega) (by omega) h
      · -- n >= 207553956
        rcases Nat.lt_or_ge n 208093525 with hs3 | hs3
        · -- n < 208093525
          rcases Nat.lt_or_ge n 207913669 with hs4 | hs4
          · -- n < 207913669
            rcases Nat.lt_or_ge n 207733812 with hs5 | hs5
            · -- n < 207733812
              exact Brocard.berndt_galway_chunk_1155 n m (by omega) (by omega) h
            · -- n >= 207733812
              exact Brocard.berndt_galway_chunk_1156 n m (by omega) (by omega) h
          · -- n >= 207913669
            exact Brocard.berndt_galway_chunk_1157 n m (by omega) (by omega) h
        · -- n >= 208093525
          rcases Nat.lt_or_ge n 208273381 with hs4 | hs4
          · -- n < 208273381
            exact Brocard.berndt_galway_chunk_1158 n m (by omega) (by omega) h
          · -- n >= 208273381
            exact Brocard.berndt_galway_chunk_1159 n m (by omega) (by omega) h
