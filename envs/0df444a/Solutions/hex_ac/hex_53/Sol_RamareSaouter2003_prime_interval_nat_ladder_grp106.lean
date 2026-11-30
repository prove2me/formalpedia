-- Prove2me | solution 1 for RamareSaouter2003.prime_interval_nat_ladder_grp106
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-12T15:34:26.288707+00:00
-- url     : https://prove2.me/submissions/00da8e45-fd51-422a-ae02-4fe5aa2c7dfe

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_95.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05251
import Theorems.hex_5c.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05252
import Theorems.hex_d9.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05253
import Theorems.hex_1f.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05254
import Theorems.hex_72.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05255
import Theorems.hex_ef.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05256
import Theorems.hex_4e.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05257
import Theorems.hex_83.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05258
import Theorems.hex_49.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05259
import Theorems.hex_f9.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05260
import Theorems.hex_78.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05261
import Theorems.hex_32.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05262
import Theorems.hex_9c.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05263
import Theorems.hex_d8.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05264
import Theorems.hex_03.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05265
import Theorems.hex_f5.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05266
import Theorems.hex_37.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05267
import Theorems.hex_8c.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05268
import Theorems.hex_05.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05269
import Theorems.hex_46.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05270
import Theorems.hex_7e.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05271
import Theorems.hex_09.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05272
import Theorems.hex_b1.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05273
import Theorems.hex_cd.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05274
import Theorems.hex_7d.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05275
import Theorems.hex_73.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05276
import Theorems.hex_c1.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05277
import Theorems.hex_53.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05278
import Theorems.hex_ec.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05279
import Theorems.hex_1f.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05280
import Theorems.hex_6e.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05281
import Theorems.hex_f3.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05282
import Theorems.hex_e1.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05283
import Theorems.hex_e8.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05284
import Theorems.hex_d2.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05285
import Theorems.hex_94.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05286
import Theorems.hex_b2.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05287
import Theorems.hex_42.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05288
import Theorems.hex_ec.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05289
import Theorems.hex_42.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05290
import Theorems.hex_01.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05291
import Theorems.hex_b0.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05292
import Theorems.hex_d5.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05293
import Theorems.hex_a5.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05294
import Theorems.hex_94.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05295
import Theorems.hex_30.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05296
import Theorems.hex_26.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05297
import Theorems.hex_2d.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05298
import Theorems.hex_d5.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05299
import Theorems.hex_8a.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05300

theorem solution (n : Nat)
    (hn : 6309300846480967 < n) (hupper : n <= 7267171176941339) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  rcases Nat.lt_or_ge 6771332751424651 n with h2 | h2
  · -- n > 6771332751424651
    rcases Nat.lt_or_ge 7004959990161509 n with h4 | h4
    · -- n > 7004959990161509
      rcases Nat.lt_or_ge 7124779669747349 n with h6 | h6
      · -- n > 7124779669747349
        rcases Nat.lt_or_ge 7185456816488521 n with h8 | h8
        · -- n > 7185456816488521
          rcases Nat.lt_or_ge 7226195975540449 n with h10 | h10
          · -- n > 7226195975540449
            rcases Nat.lt_or_ge 7246654628343959 n with h12 | h12
            · -- n > 7246654628343959
              exact RamareSaouter2003.prime_interval_nat_ladder_c05300 n (by omega) (by omega)
            · -- n <= 7246654628343959
              exact RamareSaouter2003.prime_interval_nat_ladder_c05299 n (by omega) (by omega)
          · -- n <= 7226195975540449
            rcases Nat.lt_or_ge 7205798164920133 n with h12 | h12
            · -- n > 7205798164920133
              exact RamareSaouter2003.prime_interval_nat_ladder_c05298 n (by omega) (by omega)
            · -- n <= 7205798164920133
              exact RamareSaouter2003.prime_interval_nat_ladder_c05297 n (by omega) (by omega)
        · -- n <= 7185456816488521
          rcases Nat.lt_or_ge 7144948114751459 n with h10 | h10
          · -- n > 7144948114751459
            rcases Nat.lt_or_ge 7165170460496879 n with h12 | h12
            · -- n > 7165170460496879
              exact RamareSaouter2003.prime_interval_nat_ladder_c05296 n (by omega) (by omega)
            · -- n <= 7165170460496879
              exact RamareSaouter2003.prime_interval_nat_ladder_c05295 n (by omega) (by omega)
          · -- n <= 7144948114751459
            exact RamareSaouter2003.prime_interval_nat_ladder_c05294 n (by omega) (by omega)
      · -- n <= 7124779669747349
        rcases Nat.lt_or_ge 7064619181159831 n with h8 | h8
        · -- n > 7064619181159831
          rcases Nat.lt_or_ge 7084621050034597 n with h10 | h10
          · -- n > 7084621050034597
            rcases Nat.lt_or_ge 7104667031356547 n with h12 | h12
            · -- n > 7104667031356547
              exact RamareSaouter2003.prime_interval_nat_ladder_c05293 n (by omega) (by omega)
            · -- n <= 7104667031356547
              exact RamareSaouter2003.prime_interval_nat_ladder_c05292 n (by omega) (by omega)
          · -- n <= 7084621050034597
            exact RamareSaouter2003.prime_interval_nat_ladder_c05291 n (by omega) (by omega)
        · -- n <= 7064619181159831
          rcases Nat.lt_or_ge 7024786430383121 n with h10 | h10
          · -- n > 7024786430383121
            rcases Nat.lt_or_ge 7044674454543679 n with h12 | h12
            · -- n > 7044674454543679
              exact RamareSaouter2003.prime_interval_nat_ladder_c05290 n (by omega) (by omega)
            · -- n <= 7044674454543679
              exact RamareSaouter2003.prime_interval_nat_ladder_c05289 n (by omega) (by omega)
          · -- n <= 7024786430383121
            exact RamareSaouter2003.prime_interval_nat_ladder_c05288 n (by omega) (by omega)
    · -- n <= 7004959990161509
      rcases Nat.lt_or_ge 6887151395445193 n with h6 | h6
      · -- n > 6887151395445193
        rcases Nat.lt_or_ge 6945803303095607 n with h8 | h8
        · -- n > 6945803303095607
          rcases Nat.lt_or_ge 6965467620857807 n with h10 | h10
          · -- n > 6965467620857807
            rcases Nat.lt_or_ge 6985188986346463 n with h12 | h12
            · -- n > 6985188986346463
              exact RamareSaouter2003.prime_interval_nat_ladder_c05287 n (by omega) (by omega)
            · -- n <= 6985188986346463
              exact RamareSaouter2003.prime_interval_nat_ladder_c05286 n (by omega) (by omega)
          · -- n <= 6965467620857807
            exact RamareSaouter2003.prime_interval_nat_ladder_c05285 n (by omega) (by omega)
        · -- n <= 6945803303095607
          rcases Nat.lt_or_ge 6906645482103649 n with h10 | h10
          · -- n > 6906645482103649
            rcases Nat.lt_or_ge 6926194407003631 n with h12 | h12
            · -- n > 6926194407003631
              exact RamareSaouter2003.prime_interval_nat_ladder_c05284 n (by omega) (by omega)
            · -- n <= 6926194407003631
              exact RamareSaouter2003.prime_interval_nat_ladder_c05283 n (by omega) (by omega)
          · -- n <= 6906645482103649
            exact RamareSaouter2003.prime_interval_nat_ladder_c05282 n (by omega) (by omega)
      · -- n <= 6887151395445193
        rcases Nat.lt_or_ge 6829006013873819 n with h8 | h8
        · -- n > 6829006013873819
          rcases Nat.lt_or_ge 6848340231338681 n with h10 | h10
          · -- n > 6848340231338681
            rcases Nat.lt_or_ge 6867723322707623 n with h12 | h12
            · -- n > 6867723322707623
              exact RamareSaouter2003.prime_interval_nat_ladder_c05281 n (by omega) (by omega)
            · -- n <= 6867723322707623
              exact RamareSaouter2003.prime_interval_nat_ladder_c05280 n (by omega) (by omega)
          · -- n <= 6848340231338681
            exact RamareSaouter2003.prime_interval_nat_ladder_c05279 n (by omega) (by omega)
        · -- n <= 6829006013873819
          rcases Nat.lt_or_ge 6790503458655991 n with h10 | h10
          · -- n > 6790503458655991
            rcases Nat.lt_or_ge 6809726196523559 n with h12 | h12
            · -- n > 6809726196523559
              exact RamareSaouter2003.prime_interval_nat_ladder_c05278 n (by omega) (by omega)
            · -- n <= 6809726196523559
              exact RamareSaouter2003.prime_interval_nat_ladder_c05277 n (by omega) (by omega)
          · -- n <= 6790503458655991
            exact RamareSaouter2003.prime_interval_nat_ladder_c05276 n (by omega) (by omega)
  · -- n <= 6771332751424651
    rcases Nat.lt_or_ge 6527009459080501 n with h4 | h4
    · -- n > 6527009459080501
      rcases Nat.lt_or_ge 6638667628724569 n with h6 | h6
      · -- n > 6638667628724569
        rcases Nat.lt_or_ge 6695206295563109 n with h8 | h8
        · -- n > 6695206295563109
          rcases Nat.lt_or_ge 6733156811289751 n with h10 | h10
          · -- n > 6733156811289751
            rcases Nat.lt_or_ge 6752220202535429 n with h12 | h12
            · -- n > 6752220202535429
              exact RamareSaouter2003.prime_interval_nat_ladder_c05275 n (by omega) (by omega)
            · -- n <= 6752220202535429
              exact RamareSaouter2003.prime_interval_nat_ladder_c05274 n (by omega) (by omega)
          · -- n <= 6733156811289751
            rcases Nat.lt_or_ge 6714148065771851 n with h12 | h12
            · -- n > 6714148065771851
              exact RamareSaouter2003.prime_interval_nat_ladder_c05273 n (by omega) (by omega)
            · -- n <= 6714148065771851
              exact RamareSaouter2003.prime_interval_nat_ladder_c05272 n (by omega) (by omega)
        · -- n <= 6695206295563109
          rcases Nat.lt_or_ge 6657461591536999 n with h10 | h10
          · -- n > 6657461591536999
            rcases Nat.lt_or_ge 6676307286206861 n with h12 | h12
            · -- n > 6676307286206861
              exact RamareSaouter2003.prime_interval_nat_ladder_c05271 n (by omega) (by omega)
            · -- n <= 6676307286206861
              exact RamareSaouter2003.prime_interval_nat_ladder_c05270 n (by omega) (by omega)
          · -- n <= 6657461591536999
            exact RamareSaouter2003.prime_interval_nat_ladder_c05269 n (by omega) (by omega)
      · -- n <= 6638667628724569
        rcases Nat.lt_or_ge 6582603661406951 n with h8 | h8
        · -- n > 6582603661406951
          rcases Nat.lt_or_ge 6601239995104199 n with h10 | h10
          · -- n > 6601239995104199
            rcases Nat.lt_or_ge 6619925941691177 n with h12 | h12
            · -- n > 6619925941691177
              exact RamareSaouter2003.prime_interval_nat_ladder_c05268 n (by omega) (by omega)
            · -- n <= 6619925941691177
              exact RamareSaouter2003.prime_interval_nat_ladder_c05267 n (by omega) (by omega)
          · -- n <= 6601239995104199
            exact RamareSaouter2003.prime_interval_nat_ladder_c05266 n (by omega) (by omega)
        · -- n <= 6582603661406951
          rcases Nat.lt_or_ge 6545488991371387 n with h10 | h10
          · -- n > 6545488991371387
            rcases Nat.lt_or_ge 6564020087902579 n with h12 | h12
            · -- n > 6564020087902579
              exact RamareSaouter2003.prime_interval_nat_ladder_c05265 n (by omega) (by omega)
            · -- n <= 6564020087902579
              exact RamareSaouter2003.prime_interval_nat_ladder_c05264 n (by omega) (by omega)
          · -- n <= 6545488991371387
            exact RamareSaouter2003.prime_interval_nat_ladder_c05263 n (by omega) (by omega)
    · -- n <= 6527009459080501
      rcases Nat.lt_or_ge 6417231177506867 n with h6 | h6
      · -- n > 6417231177506867
        rcases Nat.lt_or_ge 6471886402170829 n with h8 | h8
        · -- n > 6471886402170829
          rcases Nat.lt_or_ge 6490208521584209 n with h10 | h10
          · -- n > 6490208521584209
            rcases Nat.lt_or_ge 6508583963861699 n with h12 | h12
            · -- n > 6508583963861699
              exact RamareSaouter2003.prime_interval_nat_ladder_c05262 n (by omega) (by omega)
            · -- n <= 6508583963861699
              exact RamareSaouter2003.prime_interval_nat_ladder_c05261 n (by omega) (by omega)
          · -- n <= 6490208521584209
            exact RamareSaouter2003.prime_interval_nat_ladder_c05260 n (by omega) (by omega)
        · -- n <= 6471886402170829
          rcases Nat.lt_or_ge 6435399290592109 n with h10 | h10
          · -- n > 6435399290592109
            rcases Nat.lt_or_ge 6453617820719887 n with h12 | h12
            · -- n > 6453617820719887
              exact RamareSaouter2003.prime_interval_nat_ladder_c05259 n (by omega) (by omega)
            · -- n <= 6453617820719887
              exact RamareSaouter2003.prime_interval_nat_ladder_c05258 n (by omega) (by omega)
          · -- n <= 6435399290592109
            exact RamareSaouter2003.prime_interval_nat_ladder_c05257 n (by omega) (by omega)
      · -- n <= 6417231177506867
        rcases Nat.lt_or_ge 6363036011658269 n with h8 | h8
        · -- n > 6363036011658269
          rcases Nat.lt_or_ge 6381051247185997 n with h10 | h10
          · -- n > 6381051247185997
            rcases Nat.lt_or_ge 6399116429627567 n with h12 | h12
            · -- n > 6399116429627567
              exact RamareSaouter2003.prime_interval_nat_ladder_c05256 n (by omega) (by omega)
            · -- n <= 6399116429627567
              exact RamareSaouter2003.prime_interval_nat_ladder_c05255 n (by omega) (by omega)
          · -- n <= 6381051247185997
            exact RamareSaouter2003.prime_interval_nat_ladder_c05254 n (by omega) (by omega)
        · -- n <= 6363036011658269
          rcases Nat.lt_or_ge 6327160523598389 n with h10 | h10
          · -- n > 6327160523598389
            rcases Nat.lt_or_ge 6345071410667953 n with h12 | h12
            · -- n > 6345071410667953
              exact RamareSaouter2003.prime_interval_nat_ladder_c05253 n (by omega) (by omega)
            · -- n <= 6345071410667953
              exact RamareSaouter2003.prime_interval_nat_ladder_c05252 n (by omega) (by omega)
          · -- n <= 6327160523598389
            exact RamareSaouter2003.prime_interval_nat_ladder_c05251 n (by omega) (by omega)
