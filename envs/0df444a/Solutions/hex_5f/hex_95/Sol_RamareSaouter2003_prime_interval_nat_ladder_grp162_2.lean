-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp162
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.714993+00:00
-- url     : https://prove2.me/submissions/994f2825-c8a1-4f5d-8282-f97eddec0043

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_bb.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08032
import Theorems.hex_0b.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08033
import Theorems.hex_40.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08034
import Theorems.hex_e8.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08035
import Theorems.hex_97.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08036
import Theorems.hex_bc.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08037
import Theorems.hex_53.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08038
import Theorems.hex_e2.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08039
import Theorems.hex_1d.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08040
import Theorems.hex_d7.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08041
import Theorems.hex_9d.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08042
import Theorems.hex_04.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08043
import Theorems.hex_3a.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08044
import Theorems.hex_92.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08045
import Theorems.hex_45.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08046
import Theorems.hex_76.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08047
import Theorems.hex_6c.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08048
import Theorems.hex_7a.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08049
import Theorems.hex_2a.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08050
import Theorems.hex_33.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08051
import Theorems.hex_bd.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08052
import Theorems.hex_8f.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08053
import Theorems.hex_cb.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08054
import Theorems.hex_c4.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08055
import Theorems.hex_4e.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08056
import Theorems.hex_74.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08057
import Theorems.hex_7f.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08058
import Theorems.hex_2a.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08059
import Theorems.hex_50.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08060
import Theorems.hex_96.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08061
import Theorems.hex_6e.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08062
import Theorems.hex_bd.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08063
import Theorems.hex_c8.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08064
import Theorems.hex_f5.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08065
import Theorems.hex_88.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08066
import Theorems.hex_5e.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08067
import Theorems.hex_d5.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08068
import Theorems.hex_4f.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08069
import Theorems.hex_5f.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08070
import Theorems.hex_6f.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08071
import Theorems.hex_31.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08072
import Theorems.hex_ec.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08073
import Theorems.hex_2c.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08074
import Theorems.hex_3a.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08075
import Theorems.hex_58.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08076
import Theorems.hex_8c.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08077
import Theorems.hex_62.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08078
import Theorems.hex_72.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08079
import Theorems.hex_e2.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08080

theorem solution (n : Nat)
    (hn : 16390314104476856209 < n) (hupper : n <= 18775057895451734561) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_17541080249299231333 : n ≤ 17541080249299231333 then
    if h_16955937034941535261 : n ≤ 16955937034941535261 then
      if h_16670726551096915543 : n ≤ 16670726551096915543 then
        if h_16529925481222116191 : n ≤ 16529925481222116191 then
          if h_16436719164411425713 : n ≤ 16436719164411425713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08032 n (by omega) (by omega)
          else
            if h_16483256367246992597 : n ≤ 16483256367246992597 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08034 n (by omega) (by omega)
        else
          if h_16576726640996539603 : n ≤ 16576726640996539603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08035 n (by omega) (by omega)
          else
            if h_16623660010951085243 : n ≤ 16623660010951085243 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08037 n (by omega) (by omega)
      else
        if h_16812726958504248571 : n ≤ 16812726958504248571 then
          if h_16717926468917603693 : n ≤ 16717926468917603693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08038 n (by omega) (by omega)
          else
            if h_16765259778319800197 : n ≤ 16765259778319800197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08040 n (by omega) (by omega)
        else
          if h_16860328613591938261 : n ≤ 16860328613591938261 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08041 n (by omega) (by omega)
          else
            if h_16908065177054745229 : n ≤ 16908065177054745229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08043 n (by omega) (by omega)
    else
      if h_17246027647034915017 : n ≤ 17246027647034915017 then
        if h_17100367452824070983 : n ≤ 17100367452824070983 then
          if h_17003944490025753527 : n ≤ 17003944490025753527 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08044 n (by omega) (by omega)
          else
            if h_17052087805993466011 : n ≤ 17052087805993466011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08046 n (by omega) (by omega)
        else
          if h_17148783802529316521 : n ≤ 17148783802529316521 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08047 n (by omega) (by omega)
          else
            if h_17197336921565530577 : n ≤ 17197336921565530577 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08048 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08049 n (by omega) (by omega)
      else
        if h_17392928358707030891 : n ≤ 17392928358707030891 then
          if h_17294856414282104657 : n ≤ 17294856414282104657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08050 n (by omega) (by omega)
          else
            if h_17343822881585132137 : n ≤ 17343822881585132137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08051 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08052 n (by omega) (by omega)
        else
          if h_17442172865756441639 : n ≤ 17442172865756441639 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08053 n (by omega) (by omega)
          else
            if h_17491556646881294569 : n ≤ 17491556646881294569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08054 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08055 n (by omega) (by omega)
  else
    if h_18146417021814391907 : n ≤ 18146417021814391907 then
      if h_17841181870057346309 : n ≤ 17841181870057346309 then
        if h_17690494599975654851 : n ≤ 17690494599975654851 then
          if h_17590744279224166513 : n ≤ 17590744279224166513 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08056 n (by omega) (by omega)
          else
            if h_17640548868688986959 : n ≤ 17640548868688986959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08057 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08058 n (by omega) (by omega)
        else
          if h_17740581689765322767 : n ≤ 17740581689765322767 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08059 n (by omega) (by omega)
          else
            if h_17790810656688336523 : n ≤ 17790810656688336523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08060 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08061 n (by omega) (by omega)
      else
        if h_17993151982686361487 : n ≤ 17993151982686361487 then
          if h_17891695276004247043 : n ≤ 17891695276004247043 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08062 n (by omega) (by omega)
          else
            if h_17942352073908219389 : n ≤ 17942352073908219389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08063 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08064 n (by omega) (by omega)
        else
          if h_18044096130147886787 : n ≤ 18044096130147886787 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08065 n (by omega) (by omega)
          else
            if h_18095184005651157311 : n ≤ 18095184005651157311 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08066 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08067 n (by omega) (by omega)
    else
      if h_18456874972930351487 : n ≤ 18456874972930351487 then
        if h_18300987940366322531 : n ≤ 18300987940366322531 then
          if h_18197795025849212461 : n ≤ 18197795025849212461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08068 n (by omega) (by omega)
          else
            if h_18249318556710917993 : n ≤ 18249318556710917993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08069 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08070 n (by omega) (by omega)
        else
          if h_18352803502810142789 : n ≤ 18352803502810142789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08071 n (by omega) (by omega)
          else
            if h_18404765580198457267 : n ≤ 18404765580198457267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08073 n (by omega) (by omega)
      else
        if h_18592573540188019847 : n ≤ 18592573540188019847 then
          if h_18501997443393056867 : n ≤ 18501997443393056867 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08074 n (by omega) (by omega)
          else
            if h_18547230231638446319 : n ≤ 18547230231638446319 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08075 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08076 n (by omega) (by omega)
        else
          if h_18683592793947070027 : n ≤ 18683592793947070027 then
            if h_18638027700200840381 : n ≤ 18638027700200840381 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08078 n (by omega) (by omega)
          else
            if h_18729269526919720253 : n ≤ 18729269526919720253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08079 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08080 n (by omega) (by omega)
