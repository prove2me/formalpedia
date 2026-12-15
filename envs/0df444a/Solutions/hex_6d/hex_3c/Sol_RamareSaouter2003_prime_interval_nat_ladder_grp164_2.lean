-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp164
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.185273+00:00
-- url     : https://prove2.me/submissions/bd3e95b6-3d11-476c-a4cc-0b9fc22e1984

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_5c.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08130
import Theorems.hex_21.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08131
import Theorems.hex_7f.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08132
import Theorems.hex_07.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08133
import Theorems.hex_ba.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08134
import Theorems.hex_36.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08135
import Theorems.hex_c3.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08136
import Theorems.hex_d5.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08137
import Theorems.hex_e3.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08138
import Theorems.hex_34.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08139
import Theorems.hex_4b.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08140
import Theorems.hex_ce.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08141
import Theorems.hex_ec.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08142
import Theorems.hex_9c.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08143
import Theorems.hex_28.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08144
import Theorems.hex_e5.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08145
import Theorems.hex_c4.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08146
import Theorems.hex_f2.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08147
import Theorems.hex_de.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08148
import Theorems.hex_20.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08149
import Theorems.hex_58.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08150
import Theorems.hex_e7.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08151
import Theorems.hex_e1.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08152
import Theorems.hex_70.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08153
import Theorems.hex_c6.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08154
import Theorems.hex_7d.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08155
import Theorems.hex_88.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08156
import Theorems.hex_c2.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08157
import Theorems.hex_1f.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08158
import Theorems.hex_93.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08159
import Theorems.hex_c8.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08160
import Theorems.hex_13.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08161
import Theorems.hex_82.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08162
import Theorems.hex_b8.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08163
import Theorems.hex_06.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08164
import Theorems.hex_54.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08165
import Theorems.hex_2a.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08166
import Theorems.hex_3b.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08167
import Theorems.hex_d5.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08168
import Theorems.hex_0a.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08169
import Theorems.hex_81.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08170
import Theorems.hex_33.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08171
import Theorems.hex_8d.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08172
import Theorems.hex_95.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08173
import Theorems.hex_69.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08174
import Theorems.hex_39.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08175
import Theorems.hex_4f.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08176
import Theorems.hex_cb.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08177
import Theorems.hex_b1.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08178

theorem solution (n : Nat)
    (hn : 21161333045580742687 < n) (hupper : n <= 23850902211042336817) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_22438493584392514729 : n ≤ 22438493584392514729 then
    if h_21790558776667921117 : n ≤ 21790558776667921117 then
      if h_21473641239654392903 : n ≤ 21473641239654392903 then
        if h_21316915325430167161 : n ≤ 21316915325430167161 then
          if h_21213067268106842819 : n ≤ 21213067268106842819 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08130 n (by omega) (by omega)
          else
            if h_21264927854333614597 : n ≤ 21264927854333614597 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08131 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08132 n (by omega) (by omega)
        else
          if h_21369029799584757733 : n ≤ 21369029799584757733 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08133 n (by omega) (by omega)
          else
            if h_21421271650232475743 : n ≤ 21421271650232475743 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08134 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08135 n (by omega) (by omega)
      else
        if h_21631519547226063841 : n ≤ 21631519547226063841 then
          if h_21526138959352300477 : n ≤ 21526138959352300477 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08136 n (by omega) (by omega)
          else
            if h_21578764971749266591 : n ≤ 21578764971749266591 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08137 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08138 n (by omega) (by omega)
        else
          if h_21684403211000465753 : n ≤ 21684403211000465753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08139 n (by omega) (by omega)
          else
            if h_21737416226898252691 : n ≤ 21737416226898252691 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08140 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08141 n (by omega) (by omega)
    else
      if h_22112153204009560429 : n ≤ 22112153204009560429 then
        if h_21950767070619409667 : n ≤ 21950767070619409667 then
          if h_21843831200465490179 : n ≤ 21843831200465490179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08142 n (by omega) (by omega)
          else
            if h_21897233782543108159 : n ≤ 21897233782543108159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08143 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08144 n (by omega) (by omega)
        else
          if h_22004431220311813667 : n ≤ 22004431220311813667 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08145 n (by omega) (by omega)
          else
            if h_22058226611994091747 : n ≤ 22058226611994091747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08146 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08147 n (by omega) (by omega)
      else
        if h_22274725830362389291 : n ≤ 22274725830362389291 then
          if h_22166211914172313927 : n ≤ 22166211914172313927 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08148 n (by omega) (by omega)
          else
            if h_22220402683796165711 : n ≤ 22220402683796165711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08149 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08150 n (by omega) (by omega)
        else
          if h_22329181548594738709 : n ≤ 22329181548594738709 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08151 n (by omega) (by omega)
          else
            if h_22383770790641627863 : n ≤ 22383770790641627863 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08153 n (by omega) (by omega)
  else
    if h_23105694261714938387 : n ≤ 23105694261714938387 then
      if h_22769649946617498697 : n ≤ 22769649946617498697 then
        if h_22603465570732118353 : n ≤ 22603465570732118353 then
          if h_22493349889273544077 : n ≤ 22493349889273544077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08154 n (by omega) (by omega)
          else
            if h_22548340490847788549 : n ≤ 22548340490847788549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08156 n (by omega) (by omega)
        else
          if h_22658725288100024119 : n ≤ 22658725288100024119 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08157 n (by omega) (by omega)
          else
            if h_22714119536707596521 : n ≤ 22714119536707596521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08159 n (by omega) (by omega)
      else
        if h_22937056916447370419 : n ≤ 22937056916447370419 then
          if h_22825316109317696333 : n ≤ 22825316109317696333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08160 n (by omega) (by omega)
          else
            if h_22881118224580977337 : n ≤ 22881118224580977337 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08162 n (by omega) (by omega)
        else
          if h_22993132367747395913 : n ≤ 22993132367747395913 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08163 n (by omega) (by omega)
          else
            if h_23049344876721580409 : n ≤ 23049344876721580409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08165 n (by omega) (by omega)
    else
      if h_23446698095757141041 : n ≤ 23446698095757141041 then
        if h_23275571617763918267 : n ≤ 23275571617763918267 then
          if h_23162181851018170097 : n ≤ 23162181851018170097 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08166 n (by omega) (by omega)
          else
            if h_23218807561833578467 : n ≤ 23218807561833578467 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08168 n (by omega) (by omega)
        else
          if h_23332474581306038983 : n ≤ 23332474581306038983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08169 n (by omega) (by omega)
          else
            if h_23389516678271005993 : n ≤ 23389516678271005993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08171 n (by omega) (by omega)
      else
        if h_23619082602937326983 : n ≤ 23619082602937326983 then
          if h_23504019331159063087 : n ≤ 23504019331159063087 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08172 n (by omega) (by omega)
          else
            if h_23561480612433936607 : n ≤ 23561480612433936607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08173 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08174 n (by omega) (by omega)
        else
          if h_23734709426749773913 : n ≤ 23734709426749773913 then
            if h_23676825435884612011 : n ≤ 23676825435884612011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08175 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08176 n (by omega) (by omega)
          else
            if h_23792734902766655989 : n ≤ 23792734902766655989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08178 n (by omega) (by omega)
