-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp024
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.055605+00:00
-- url     : https://prove2.me/submissions/c2cbee8f-86c9-4f15-ada9-455e84eaaf54

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_42.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01151
import Theorems.hex_3e.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01152
import Theorems.hex_19.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01153
import Theorems.hex_fc.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01154
import Theorems.hex_a7.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01155
import Theorems.hex_b5.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01156
import Theorems.hex_e7.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01157
import Theorems.hex_56.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01158
import Theorems.hex_4a.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01159
import Theorems.hex_b4.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01160
import Theorems.hex_c0.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01161
import Theorems.hex_b5.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01162
import Theorems.hex_fd.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01163
import Theorems.hex_46.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01164
import Theorems.hex_ff.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01165
import Theorems.hex_03.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01166
import Theorems.hex_7d.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01167
import Theorems.hex_c9.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01168
import Theorems.hex_88.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01169
import Theorems.hex_7e.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01170
import Theorems.hex_ff.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01171
import Theorems.hex_f1.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01172
import Theorems.hex_e6.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01173
import Theorems.hex_3d.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01174
import Theorems.hex_7f.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01175
import Theorems.hex_a1.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01176
import Theorems.hex_ed.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01177
import Theorems.hex_ee.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01178
import Theorems.hex_ac.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01179
import Theorems.hex_a2.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01180
import Theorems.hex_90.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01181
import Theorems.hex_cd.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01182
import Theorems.hex_c7.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01183
import Theorems.hex_19.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01184
import Theorems.hex_70.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01185
import Theorems.hex_f0.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01186
import Theorems.hex_77.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01187
import Theorems.hex_c3.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01188
import Theorems.hex_a1.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01189
import Theorems.hex_e8.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01190
import Theorems.hex_4c.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01191
import Theorems.hex_7e.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01192
import Theorems.hex_b7.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01193
import Theorems.hex_1e.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01194
import Theorems.hex_49.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01195
import Theorems.hex_23.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01196
import Theorems.hex_6f.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01197
import Theorems.hex_34.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01198
import Theorems.hex_d1.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01199
import Theorems.hex_fc.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01200

theorem solution (n : Nat)
    (hn : 147252479863 < n) (hupper : n <= 166837303537) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_156736449797 : n ≤ 156736449797 then
    if h_151730258081 : n ≤ 151730258081 then
      if h_149474446207 : n ≤ 149474446207 then
        if h_148359264541 : n ≤ 148359264541 then
          if h_147620479051 : n ≤ 147620479051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01151 n (by omega) (by omega)
          else
            if h_147989406491 : n ≤ 147989406491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01153 n (by omega) (by omega)
        else
          if h_148730055581 : n ≤ 148730055581 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01154 n (by omega) (by omega)
          else
            if h_149101782019 : n ≤ 149101782019 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01156 n (by omega) (by omega)
      else
        if h_150598089107 : n ≤ 150598089107 then
          if h_149848050491 : n ≤ 149848050491 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01157 n (by omega) (by omega)
          else
            if h_150222597331 : n ≤ 150222597331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01159 n (by omega) (by omega)
        else
          if h_150974528213 : n ≤ 150974528213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01160 n (by omega) (by omega)
          else
            if h_151351917053 : n ≤ 151351917053 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01162 n (by omega) (by omega)
    else
      if h_154020435683 : n ≤ 154020435683 then
        if h_152871018367 : n ≤ 152871018367 then
          if h_152109553699 : n ≤ 152109553699 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01163 n (by omega) (by omega)
          else
            if h_152489806289 : n ≤ 152489806289 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01165 n (by omega) (by omega)
        else
          if h_153253192361 : n ≤ 153253192361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01166 n (by omega) (by omega)
          else
            if h_153636330539 : n ≤ 153636330539 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01168 n (by omega) (by omega)
      else
        if h_155178576569 : n ≤ 155178576569 then
          if h_154405510099 : n ≤ 154405510099 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01169 n (by omega) (by omega)
          else
            if h_154791556261 : n ≤ 154791556261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01171 n (by omega) (by omega)
        else
          if h_155955549829 : n ≤ 155955549829 then
            if h_155566573621 : n ≤ 155566573621 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01173 n (by omega) (by omega)
          else
            if h_156345507709 : n ≤ 156345507709 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01174 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01175 n (by omega) (by omega)
  else
    if h_161505438673 : n ≤ 161505438673 then
      if h_159102910493 : n ≤ 159102910493 then
        if h_157915205957 : n ≤ 157915205957 then
          if h_157128378497 : n ≤ 157128378497 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01176 n (by omega) (by omega)
          else
            if h_157521296453 : n ≤ 157521296453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01178 n (by omega) (by omega)
        else
          if h_158310109849 : n ≤ 158310109849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01179 n (by omega) (by omega)
          else
            if h_158706010517 : n ≤ 158706010517 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01181 n (by omega) (by omega)
      else
        if h_160299631637 : n ≤ 160299631637 then
          if h_159500812259 : n ≤ 159500812259 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01182 n (by omega) (by omega)
          else
            if h_159899718467 : n ≤ 159899718467 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01184 n (by omega) (by omega)
        else
          if h_160700554367 : n ≤ 160700554367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01185 n (by omega) (by omega)
          else
            if h_161102489167 : n ≤ 161102489167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01187 n (by omega) (by omega)
    else
      if h_163944589183 : n ≤ 163944589183 then
        if h_162720401149 : n ≤ 162720401149 then
          if h_161909405459 : n ≤ 161909405459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01188 n (by omega) (by omega)
          else
            if h_162314392111 : n ≤ 162314392111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01190 n (by omega) (by omega)
        else
          if h_163127435299 : n ≤ 163127435299 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01191 n (by omega) (by omega)
          else
            if h_163535497043 : n ≤ 163535497043 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01193 n (by omega) (by omega)
      else
        if h_165178073603 : n ≤ 165178073603 then
          if h_164354714233 : n ≤ 164354714233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01194 n (by omega) (by omega)
          else
            if h_164765874829 : n ≤ 164765874829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01196 n (by omega) (by omega)
        else
          if h_166005596287 : n ≤ 166005596287 then
            if h_165591313213 : n ≤ 165591313213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01198 n (by omega) (by omega)
          else
            if h_166420925521 : n ≤ 166420925521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01199 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01200 n (by omega) (by omega)
