-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp081
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.208826+00:00
-- url     : https://prove2.me/submissions/ca8daaee-dda5-4f94-a029-aebd8e135d2f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_af.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04001
import Theorems.hex_c4.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04002
import Theorems.hex_6c.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04003
import Theorems.hex_f1.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04004
import Theorems.hex_10.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04005
import Theorems.hex_e6.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04006
import Theorems.hex_e6.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04007
import Theorems.hex_f7.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04008
import Theorems.hex_0e.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04009
import Theorems.hex_12.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04010
import Theorems.hex_d9.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04011
import Theorems.hex_85.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04012
import Theorems.hex_00.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04013
import Theorems.hex_f5.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04014
import Theorems.hex_e2.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04015
import Theorems.hex_81.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04016
import Theorems.hex_1f.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04017
import Theorems.hex_d1.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04018
import Theorems.hex_11.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04019
import Theorems.hex_fa.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04020
import Theorems.hex_88.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04021
import Theorems.hex_a9.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04022
import Theorems.hex_93.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04023
import Theorems.hex_fd.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04024
import Theorems.hex_92.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04025
import Theorems.hex_25.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04026
import Theorems.hex_6c.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04027
import Theorems.hex_02.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04028
import Theorems.hex_18.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04029
import Theorems.hex_b7.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04030
import Theorems.hex_7d.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04031
import Theorems.hex_c1.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04032
import Theorems.hex_fc.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04033
import Theorems.hex_af.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04034
import Theorems.hex_6b.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04035
import Theorems.hex_b1.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04036
import Theorems.hex_e9.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04037
import Theorems.hex_f4.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04038
import Theorems.hex_dd.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04039
import Theorems.hex_8a.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04040
import Theorems.hex_c6.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04041
import Theorems.hex_24.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04042
import Theorems.hex_c4.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04043
import Theorems.hex_9e.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04044
import Theorems.hex_f6.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04045
import Theorems.hex_04.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04046
import Theorems.hex_78.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04047
import Theorems.hex_9f.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04048
import Theorems.hex_4c.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04049
import Theorems.hex_6f.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04050

theorem solution (n : Nat)
    (hn : 184372641394199 < n) (hupper : n <= 212343815514223) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_197862475075933 : n ≤ 197862475075933 then
    if h_190731505407491 : n ≤ 190731505407491 then
      if h_187524698425847 : n ≤ 187524698425847 then
        if h_185941990024013 : n ≤ 185941990024013 then
          if h_184894584275593 : n ≤ 184894584275593 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04001 n (by omega) (by omega)
          else
            if h_185417754010001 : n ≤ 185417754010001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04003 n (by omega) (by omega)
        else
          if h_186467430185749 : n ≤ 186467430185749 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04004 n (by omega) (by omega)
          else
            if h_186995363094697 : n ≤ 186995363094697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04006 n (by omega) (by omega)
      else
        if h_189121238546407 : n ≤ 189121238546407 then
          if h_188055276299263 : n ≤ 188055276299263 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04007 n (by omega) (by omega)
          else
            if h_188587290225379 : n ≤ 188587290225379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04009 n (by omega) (by omega)
        else
          if h_189656490941179 : n ≤ 189656490941179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04010 n (by omega) (by omega)
          else
            if h_190193301710549 : n ≤ 190193301710549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04012 n (by omega) (by omega)
    else
      if h_193990012667783 : n ≤ 193990012667783 then
        if h_192354535159621 : n ≤ 192354535159621 then
          if h_191270441376277 : n ≤ 191270441376277 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04013 n (by omega) (by omega)
          else
            if h_191811856238707 : n ≤ 191811856238707 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04015 n (by omega) (by omega)
        else
          if h_192897285749143 : n ≤ 192897285749143 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04016 n (by omega) (by omega)
          else
            if h_193442582000519 : n ≤ 193442582000519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04018 n (by omega) (by omega)
      else
        if h_195639854497811 : n ≤ 195639854497811 then
          if h_194537406253963 : n ≤ 194537406253963 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04019 n (by omega) (by omega)
          else
            if h_195087808404149 : n ≤ 195087808404149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04021 n (by omega) (by omega)
        else
          if h_196748558191469 : n ≤ 196748558191469 then
            if h_196193212048261 : n ≤ 196193212048261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04023 n (by omega) (by omega)
          else
            if h_197304210342857 : n ≤ 197304210342857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04025 n (by omega) (by omega)
  else
    if h_204686148866263 : n ≤ 204686148866263 then
      if h_201246077798729 : n ≤ 201246077798729 then
        if h_199547173912351 : n ≤ 199547173912351 then
          if h_198422262393239 : n ≤ 198422262393239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04026 n (by omega) (by omega)
          else
            if h_198983939475203 : n ≤ 198983939475203 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04028 n (by omega) (by omega)
        else
          if h_200112137585603 : n ≤ 200112137585603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04029 n (by omega) (by omega)
          else
            if h_200678324442019 : n ≤ 200678324442019 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04031 n (by omega) (by omega)
      else
        if h_202958252204633 : n ≤ 202958252204633 then
          if h_201814689354197 : n ≤ 201814689354197 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04032 n (by omega) (by omega)
          else
            if h_202385412337531 : n ≤ 202385412337531 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04034 n (by omega) (by omega)
        else
          if h_203532728432491 : n ≤ 203532728432491 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04035 n (by omega) (by omega)
          else
            if h_204108331150429 : n ≤ 204108331150429 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04037 n (by omega) (by omega)
    else
      if h_208184921881771 : n ≤ 208184921881771 then
        if h_206426915140613 : n ≤ 206426915140613 then
          if h_205264008366269 : n ≤ 205264008366269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04038 n (by omega) (by omega)
          else
            if h_205844262209461 : n ≤ 205844262209461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04040 n (by omega) (by omega)
        else
          if h_207011368999217 : n ≤ 207011368999217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04041 n (by omega) (by omega)
          else
            if h_207597457638139 : n ≤ 207597457638139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04043 n (by omega) (by omega)
      else
        if h_209956641858127 : n ≤ 209956641858127 then
          if h_208773967073759 : n ≤ 208773967073759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04044 n (by omega) (by omega)
          else
            if h_209363960844793 : n ≤ 209363960844793 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04046 n (by omega) (by omega)
        else
          if h_211146783636827 : n ≤ 211146783636827 then
            if h_210550885914361 : n ≤ 210550885914361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04048 n (by omega) (by omega)
          else
            if h_211744337771269 : n ≤ 211744337771269 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04050 n (by omega) (by omega)
