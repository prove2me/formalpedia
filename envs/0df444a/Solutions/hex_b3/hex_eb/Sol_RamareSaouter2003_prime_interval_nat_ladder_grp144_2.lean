-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp144
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:19.325125+00:00
-- url     : https://prove2.me/submissions/14a51bc4-bc0e-464e-99a2-aa66fca40433

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_1f.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07150
import Theorems.hex_e7.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07151
import Theorems.hex_2c.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07152
import Theorems.hex_1c.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07153
import Theorems.hex_9f.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07154
import Theorems.hex_b2.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07155
import Theorems.hex_e2.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07156
import Theorems.hex_89.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07157
import Theorems.hex_18.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07158
import Theorems.hex_eb.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07159
import Theorems.hex_d7.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07160
import Theorems.hex_78.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07161
import Theorems.hex_78.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07162
import Theorems.hex_a3.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07163
import Theorems.hex_6f.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07164
import Theorems.hex_03.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07165
import Theorems.hex_7a.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07166
import Theorems.hex_9d.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07167
import Theorems.hex_90.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07168
import Theorems.hex_0c.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07169
import Theorems.hex_72.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07170
import Theorems.hex_b9.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07171
import Theorems.hex_d1.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07172
import Theorems.hex_fd.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07173
import Theorems.hex_58.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07174
import Theorems.hex_d8.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07175
import Theorems.hex_7e.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07176
import Theorems.hex_3a.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07177
import Theorems.hex_69.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07178
import Theorems.hex_11.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07179
import Theorems.hex_11.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07180
import Theorems.hex_91.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07181
import Theorems.hex_79.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07182
import Theorems.hex_c7.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07183
import Theorems.hex_7f.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07184
import Theorems.hex_67.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07185
import Theorems.hex_76.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07186
import Theorems.hex_9b.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07187
import Theorems.hex_d7.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07188
import Theorems.hex_f8.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07189
import Theorems.hex_57.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07190
import Theorems.hex_47.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07191
import Theorems.hex_1a.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07192
import Theorems.hex_1d.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07193
import Theorems.hex_83.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07194
import Theorems.hex_97.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07195
import Theorems.hex_d2.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07196
import Theorems.hex_95.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07197
import Theorems.hex_48.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07198

theorem solution (n : Nat)
    (hn : 1353944432269289611 < n) (hupper : n <= 1555129419536567443) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1449004642313285557 : n ≤ 1449004642313285557 then
    if h_1400668478505338629 : n ≤ 1400668478505338629 then
      if h_1377108267584432129 : n ≤ 1377108267584432129 then
        if h_1365477268026947059 : n ≤ 1365477268026947059 then
          if h_1357777839386171767 : n ≤ 1357777839386171767 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07150 n (by omega) (by omega)
          else
            if h_1361622105587387359 : n ≤ 1361622105587387359 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07151 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07152 n (by omega) (by omega)
        else
          if h_1369343288845170011 : n ≤ 1369343288845170011 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07153 n (by omega) (by omega)
          else
            if h_1373220317597059781 : n ≤ 1373220317597059781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07154 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07155 n (by omega) (by omega)
      else
        if h_1388838376436122613 : n ≤ 1388838376436122613 then
          if h_1381007281421113531 : n ≤ 1381007281421113531 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07156 n (by omega) (by omega)
          else
            if h_1384917333738562271 : n ≤ 1384917333738562271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07157 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07158 n (by omega) (by omega)
        else
          if h_1392770596832849869 : n ≤ 1392770596832849869 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07159 n (by omega) (by omega)
          else
            if h_1396713953854734859 : n ≤ 1396713953854734859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07160 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07161 n (by omega) (by omega)
    else
      if h_1424631601336671337 : n ≤ 1424631601336671337 then
        if h_1412599244278243367 : n ≤ 1412599244278243367 then
          if h_1404634173535217587 : n ≤ 1404634173535217587 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07162 n (by omega) (by omega)
          else
            if h_1408611043180340033 : n ≤ 1408611043180340033 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07163 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07164 n (by omega) (by omega)
        else
          if h_1416598677353845541 : n ≤ 1416598677353845541 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07165 n (by omega) (by omega)
          else
            if h_1420609444661188757 : n ≤ 1420609444661188757 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07166 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07167 n (by omega) (by omega)
      else
        if h_1436766460565445319 : n ≤ 1436766460565445319 then
          if h_1428665071119214213 : n ≤ 1428665071119214213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07168 n (by omega) (by omega)
          else
            if h_1432710057755333909 : n ≤ 1432710057755333909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07169 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07170 n (by omega) (by omega)
        else
          if h_1440834362254599539 : n ≤ 1440834362254599539 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07171 n (by omega) (by omega)
          else
            if h_1444913769584167499 : n ≤ 1444913769584167499 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07173 n (by omega) (by omega)
  else
    if h_1499008970861312311 : n ≤ 1499008970861312311 then
      if h_1473794788143367267 : n ≤ 1473794788143367267 then
        if h_1461347188828453799 : n ≤ 1461347188828453799 then
          if h_1453107216707317709 : n ≤ 1453107216707317709 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07174 n (by omega) (by omega)
          else
            if h_1457221368196407901 : n ≤ 1457221368196407901 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07175 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07176 n (by omega) (by omega)
        else
          if h_1465484710826191129 : n ≤ 1465484710826191129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07177 n (by omega) (by omega)
          else
            if h_1469633878773602057 : n ≤ 1469633878773602057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07178 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07179 n (by omega) (by omega)
      else
        if h_1486348441039486859 : n ≤ 1486348441039486859 then
          if h_1477967533975984397 : n ≤ 1477967533975984397 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07180 n (by omega) (by omega)
          else
            if h_1482152095198643287 : n ≤ 1482152095198643287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07181 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07182 n (by omega) (by omega)
        else
          if h_1490556640220502923 : n ≤ 1490556640220502923 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07183 n (by omega) (by omega)
          else
            if h_1494776820583418429 : n ≤ 1494776820583418429 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07184 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07185 n (by omega) (by omega)
    else
      if h_1524654535970435491 : n ≤ 1524654535970435491 then
        if h_1511777338672800347 : n ≤ 1511777338672800347 then
          if h_1503253094411570849 : n ≤ 1503253094411570849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07186 n (by omega) (by omega)
          else
            if h_1507509260955198329 : n ≤ 1507509260955198329 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07187 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07188 n (by omega) (by omega)
        else
          if h_1516057588957695617 : n ≤ 1516057588957695617 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07189 n (by omega) (by omega)
          else
            if h_1520349958918569643 : n ≤ 1520349958918569643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07190 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07191 n (by omega) (by omega)
      else
        if h_1537641405401029399 : n ≤ 1537641405401029399 then
          if h_1528971301522712419 : n ≤ 1528971301522712419 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07192 n (by omega) (by omega)
          else
            if h_1533300266797270987 : n ≤ 1533300266797270987 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07193 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07194 n (by omega) (by omega)
        else
          if h_1546360661110009807 : n ≤ 1546360661110009807 then
            if h_1541994916968289919 : n ≤ 1541994916968289919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07196 n (by omega) (by omega)
          else
            if h_1550738828156977009 : n ≤ 1550738828156977009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07198 n (by omega) (by omega)
