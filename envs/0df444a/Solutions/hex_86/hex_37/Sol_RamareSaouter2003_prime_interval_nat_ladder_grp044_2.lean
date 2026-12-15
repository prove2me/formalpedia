-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:24.011682+00:00
-- url     : https://prove2.me/submissions/dbb24954-9f6d-4ea0-a0d6-052ef72d1f7e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_49.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02151
import Theorems.hex_eb.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02152
import Theorems.hex_f3.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02153
import Theorems.hex_82.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02154
import Theorems.hex_1b.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02155
import Theorems.hex_48.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02156
import Theorems.hex_c1.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02157
import Theorems.hex_02.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02158
import Theorems.hex_dc.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02159
import Theorems.hex_a8.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02160
import Theorems.hex_29.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02161
import Theorems.hex_86.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02162
import Theorems.hex_85.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02163
import Theorems.hex_d4.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02164
import Theorems.hex_8d.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02165
import Theorems.hex_e5.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02166
import Theorems.hex_ad.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02167
import Theorems.hex_df.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02168
import Theorems.hex_d7.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02169
import Theorems.hex_0d.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02170
import Theorems.hex_8f.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02171
import Theorems.hex_fb.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02172
import Theorems.hex_6b.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02173
import Theorems.hex_71.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02174
import Theorems.hex_97.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02175
import Theorems.hex_2c.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02176
import Theorems.hex_e9.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02177
import Theorems.hex_ab.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02178
import Theorems.hex_50.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02179
import Theorems.hex_b4.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02180
import Theorems.hex_8c.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02181
import Theorems.hex_4a.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02182
import Theorems.hex_ea.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02183
import Theorems.hex_17.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02184
import Theorems.hex_db.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02185
import Theorems.hex_ad.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02186
import Theorems.hex_04.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02187
import Theorems.hex_2b.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02188
import Theorems.hex_d2.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02189
import Theorems.hex_4c.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02190
import Theorems.hex_1c.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02191
import Theorems.hex_45.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02192
import Theorems.hex_ee.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02193
import Theorems.hex_da.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02194
import Theorems.hex_f1.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02195
import Theorems.hex_70.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02196
import Theorems.hex_58.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02197
import Theorems.hex_21.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02198
import Theorems.hex_7a.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02199
import Theorems.hex_11.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02200

theorem solution (n : Nat)
    (hn : 1834768879973 < n) (hupper : n <= 2082320379773) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1954650948611 : n ≤ 1954650948611 then
    if h_1891370977291 : n ≤ 1891370977291 then
      if h_1862856137497 : n ≤ 1862856137497 then
        if h_1848759461959 : n ≤ 1848759461959 then
          if h_1839420668227 : n ≤ 1839420668227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02151 n (by omega) (by omega)
          else
            if h_1844084185753 : n ≤ 1844084185753 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02153 n (by omega) (by omega)
        else
          if h_1853446526167 : n ≤ 1853446526167 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02154 n (by omega) (by omega)
          else
            if h_1858145408083 : n ≤ 1858145408083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02156 n (by omega) (by omega)
      else
        if h_1877059707377 : n ≤ 1877059707377 then
          if h_1867578743999 : n ≤ 1867578743999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02157 n (by omega) (by omega)
          else
            if h_1872313257329 : n ≤ 1872313257329 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02159 n (by omega) (by omega)
        else
          if h_1881818124047 : n ≤ 1881818124047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02160 n (by omega) (by omega)
          else
            if h_1886588537341 : n ≤ 1886588537341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02162 n (by omega) (by omega)
    else
      if h_1920319871077 : n ≤ 1920319871077 then
        if h_1905790758847 : n ≤ 1905790758847 then
          if h_1896165473791 : n ≤ 1896165473791 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02163 n (by omega) (by omega)
          else
            if h_1900972057573 : n ≤ 1900972057573 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02165 n (by omega) (by omega)
        else
          if h_1910621607871 : n ≤ 1910621607871 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02166 n (by omega) (by omega)
          else
            if h_1915464635143 : n ≤ 1915464635143 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02168 n (by omega) (by omega)
      else
        if h_1934959138009 : n ≤ 1934959138009 then
          if h_1925187346457 : n ≤ 1925187346457 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02169 n (by omega) (by omega)
          else
            if h_1930067091881 : n ≤ 1930067091881 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02171 n (by omega) (by omega)
        else
          if h_1944780256213 : n ≤ 1944780256213 then
            if h_1939863515833 : n ≤ 1939863515833 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02173 n (by omega) (by omega)
          else
            if h_1949709390121 : n ≤ 1949709390121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02174 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02175 n (by omega) (by omega)
  else
    if h_2014930183571 : n ≤ 2014930183571 then
      if h_1984562965531 : n ≤ 1984562965531 then
        if h_1969550483479 : n ≤ 1969550483479 then
          if h_1959604962797 : n ≤ 1959604962797 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02176 n (by omega) (by omega)
          else
            if h_1964571463993 : n ≤ 1964571463993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02178 n (by omega) (by omega)
        else
          if h_1974542052583 : n ≤ 1974542052583 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02179 n (by omega) (by omega)
          else
            if h_1979546202791 : n ≤ 1979546202791 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02181 n (by omega) (by omega)
      else
        if h_1999689246391 : n ≤ 1999689246391 then
          if h_1989592372619 : n ≤ 1989592372619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02182 n (by omega) (by omega)
          else
            if h_1994634455651 : n ≤ 1994634455651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02184 n (by omega) (by omega)
        else
          if h_2004756776677 : n ≤ 2004756776677 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02185 n (by omega) (by omega)
          else
            if h_2009837078419 : n ≤ 2009837078419 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02187 n (by omega) (by omega)
    else
      if h_2045759491103 : n ≤ 2045759491103 then
        if h_2030286641701 : n ≤ 2030286641701 then
          if h_2020036124441 : n ≤ 2020036124441 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02188 n (by omega) (by omega)
          else
            if h_2025154933051 : n ≤ 2025154933051 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02190 n (by omega) (by omega)
        else
          if h_2035431282581 : n ≤ 2035431282581 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02191 n (by omega) (by omega)
          else
            if h_2040588888137 : n ≤ 2040588888137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02193 n (by omega) (by omega)
      else
        if h_2061349609199 : n ≤ 2061349609199 then
          if h_2050943123627 : n ≤ 2050943123627 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02194 n (by omega) (by omega)
          else
            if h_2056139818841 : n ≤ 2056139818841 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02196 n (by omega) (by omega)
        else
          if h_2071808606743 : n ≤ 2071808606743 then
            if h_2066572527529 : n ≤ 2066572527529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02198 n (by omega) (by omega)
          else
            if h_2077057879711 : n ≤ 2077057879711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02199 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02200 n (by omega) (by omega)
