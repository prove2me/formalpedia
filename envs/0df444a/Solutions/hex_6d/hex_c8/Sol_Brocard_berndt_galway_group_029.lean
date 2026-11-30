-- Prove2me | solution 1 for Brocard.berndt_galway_group_029
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-14T02:37:44.767905+00:00
-- url     : https://prove2.me/submissions/1e65fa0b-e786-477e-a28e-f31a59067cf6

import Mathlib.Data.Nat.Factorial.Basic
import Theorems.hex_58.hex_f9.Thm_Brocard_berndt_galway_chunk_1301
import Theorems.hex_a5.hex_c3.Thm_Brocard_berndt_galway_chunk_1302
import Theorems.hex_57.hex_c6.Thm_Brocard_berndt_galway_chunk_1303
import Theorems.hex_93.hex_0a.Thm_Brocard_berndt_galway_chunk_1304
import Theorems.hex_1e.hex_79.Thm_Brocard_berndt_galway_chunk_1305
import Theorems.hex_53.hex_3c.Thm_Brocard_berndt_galway_chunk_1306
import Theorems.hex_37.hex_d9.Thm_Brocard_berndt_galway_chunk_1307
import Theorems.hex_72.hex_df.Thm_Brocard_berndt_galway_chunk_1308
import Theorems.hex_33.hex_7a.Thm_Brocard_berndt_galway_chunk_1309
import Theorems.hex_fa.hex_aa.Thm_Brocard_berndt_galway_chunk_1310
import Theorems.hex_77.hex_ea.Thm_Brocard_berndt_galway_chunk_1311
import Theorems.hex_54.hex_e9.Thm_Brocard_berndt_galway_chunk_1312
import Theorems.hex_8a.hex_ea.Thm_Brocard_berndt_galway_chunk_1313
import Theorems.hex_78.hex_16.Thm_Brocard_berndt_galway_chunk_1314
import Theorems.hex_74.hex_d3.Thm_Brocard_berndt_galway_chunk_1315
import Theorems.hex_c1.hex_cd.Thm_Brocard_berndt_galway_chunk_1316
import Theorems.hex_ff.hex_01.Thm_Brocard_berndt_galway_chunk_1317
import Theorems.hex_db.hex_4a.Thm_Brocard_berndt_galway_chunk_1318
import Theorems.hex_6d.hex_dc.Thm_Brocard_berndt_galway_chunk_1319
import Theorems.hex_18.hex_f1.Thm_Brocard_berndt_galway_chunk_1320
import Theorems.hex_10.hex_6e.Thm_Brocard_berndt_galway_chunk_1321
import Theorems.hex_81.hex_6f.Thm_Brocard_berndt_galway_chunk_1322
import Theorems.hex_f1.hex_3b.Thm_Brocard_berndt_galway_chunk_1323
import Theorems.hex_bd.hex_da.Thm_Brocard_berndt_galway_chunk_1324
import Theorems.hex_e7.hex_06.Thm_Brocard_berndt_galway_chunk_1325
import Theorems.hex_6d.hex_80.Thm_Brocard_berndt_galway_chunk_1326
import Theorems.hex_6b.hex_71.Thm_Brocard_berndt_galway_chunk_1327
import Theorems.hex_b3.hex_40.Thm_Brocard_berndt_galway_chunk_1328
import Theorems.hex_a4.hex_1f.Thm_Brocard_berndt_galway_chunk_1329
import Theorems.hex_8c.hex_b0.Thm_Brocard_berndt_galway_chunk_1330
import Theorems.hex_f3.hex_b8.Thm_Brocard_berndt_galway_chunk_1331
import Theorems.hex_3b.hex_10.Thm_Brocard_berndt_galway_chunk_1332
import Theorems.hex_e5.hex_cc.Thm_Brocard_berndt_galway_chunk_1333
import Theorems.hex_29.hex_3b.Thm_Brocard_berndt_galway_chunk_1334
import Theorems.hex_f9.hex_b4.Thm_Brocard_berndt_galway_chunk_1335
import Theorems.hex_5b.hex_df.Thm_Brocard_berndt_galway_chunk_1336
import Theorems.hex_60.hex_82.Thm_Brocard_berndt_galway_chunk_1337
import Theorems.hex_bb.hex_ef.Thm_Brocard_berndt_galway_chunk_1338
import Theorems.hex_29.hex_5f.Thm_Brocard_berndt_galway_chunk_1339
import Theorems.hex_c1.hex_72.Thm_Brocard_berndt_galway_chunk_1340
import Theorems.hex_c4.hex_35.Thm_Brocard_berndt_galway_chunk_1341
import Theorems.hex_ea.hex_2a.Thm_Brocard_berndt_galway_chunk_1342
import Theorems.hex_43.hex_96.Thm_Brocard_berndt_galway_chunk_1343
import Theorems.hex_9f.hex_22.Thm_Brocard_berndt_galway_chunk_1344
import Theorems.hex_c6.hex_a0.Thm_Brocard_berndt_galway_chunk_1345
import Theorems.hex_fe.hex_00.Thm_Brocard_berndt_galway_chunk_1346

theorem solution (n m : ℕ) (h1 : 233812949 ≤ n) (h2 : n < 242086330) (h : Nat.factorial n + 1 = m ^ 2) : False := by
  rcases Nat.lt_or_ge n 237949640 with hs0 | hs0
  · -- n < 237949640
    rcases Nat.lt_or_ge n 235971223 with hs1 | hs1
    · -- n < 235971223
      rcases Nat.lt_or_ge n 234892086 with hs2 | hs2
      · -- n < 234892086
        rcases Nat.lt_or_ge n 234352517 with hs3 | hs3
        · -- n < 234352517
          rcases Nat.lt_or_ge n 234172661 with hs4 | hs4
          · -- n < 234172661
            rcases Nat.lt_or_ge n 233992805 with hs5 | hs5
            · -- n < 233992805
              exact Brocard.berndt_galway_chunk_1301 n m (by omega) (by omega) h
            · -- n >= 233992805
              exact Brocard.berndt_galway_chunk_1302 n m (by omega) (by omega) h
          · -- n >= 234172661
            exact Brocard.berndt_galway_chunk_1303 n m (by omega) (by omega) h
        · -- n >= 234352517
          rcases Nat.lt_or_ge n 234712230 with hs4 | hs4
          · -- n < 234712230
            rcases Nat.lt_or_ge n 234532374 with hs5 | hs5
            · -- n < 234532374
              exact Brocard.berndt_galway_chunk_1304 n m (by omega) (by omega) h
            · -- n >= 234532374
              exact Brocard.berndt_galway_chunk_1305 n m (by omega) (by omega) h
          · -- n >= 234712230
            exact Brocard.berndt_galway_chunk_1306 n m (by omega) (by omega) h
      · -- n >= 234892086
        rcases Nat.lt_or_ge n 235431654 with hs3 | hs3
        · -- n < 235431654
          rcases Nat.lt_or_ge n 235251798 with hs4 | hs4
          · -- n < 235251798
            rcases Nat.lt_or_ge n 235071942 with hs5 | hs5
            · -- n < 235071942
              exact Brocard.berndt_galway_chunk_1307 n m (by omega) (by omega) h
            · -- n >= 235071942
              exact Brocard.berndt_galway_chunk_1308 n m (by omega) (by omega) h
          · -- n >= 235251798
            exact Brocard.berndt_galway_chunk_1309 n m (by omega) (by omega) h
        · -- n >= 235431654
          rcases Nat.lt_or_ge n 235791366 with hs4 | hs4
          · -- n < 235791366
            rcases Nat.lt_or_ge n 235611510 with hs5 | hs5
            · -- n < 235611510
              exact Brocard.berndt_galway_chunk_1310 n m (by omega) (by omega) h
            · -- n >= 235611510
              exact Brocard.berndt_galway_chunk_1311 n m (by omega) (by omega) h
          · -- n >= 235791366
            exact Brocard.berndt_galway_chunk_1312 n m (by omega) (by omega) h
    · -- n >= 235971223
      rcases Nat.lt_or_ge n 237050359 with hs2 | hs2
      · -- n < 237050359
        rcases Nat.lt_or_ge n 236510791 with hs3 | hs3
        · -- n < 236510791
          rcases Nat.lt_or_ge n 236330935 with hs4 | hs4
          · -- n < 236330935
            rcases Nat.lt_or_ge n 236151079 with hs5 | hs5
            · -- n < 236151079
              exact Brocard.berndt_galway_chunk_1313 n m (by omega) (by omega) h
            · -- n >= 236151079
              exact Brocard.berndt_galway_chunk_1314 n m (by omega) (by omega) h
          · -- n >= 236330935
            exact Brocard.berndt_galway_chunk_1315 n m (by omega) (by omega) h
        · -- n >= 236510791
          rcases Nat.lt_or_ge n 236870503 with hs4 | hs4
          · -- n < 236870503
            rcases Nat.lt_or_ge n 236690647 with hs5 | hs5
            · -- n < 236690647
              exact Brocard.berndt_galway_chunk_1316 n m (by omega) (by omega) h
            · -- n >= 236690647
              exact Brocard.berndt_galway_chunk_1317 n m (by omega) (by omega) h
          · -- n >= 236870503
            exact Brocard.berndt_galway_chunk_1318 n m (by omega) (by omega) h
      · -- n >= 237050359
        rcases Nat.lt_or_ge n 237589928 with hs3 | hs3
        · -- n < 237589928
          rcases Nat.lt_or_ge n 237410071 with hs4 | hs4
          · -- n < 237410071
            rcases Nat.lt_or_ge n 237230215 with hs5 | hs5
            · -- n < 237230215
              exact Brocard.berndt_galway_chunk_1319 n m (by omega) (by omega) h
            · -- n >= 237230215
              exact Brocard.berndt_galway_chunk_1320 n m (by omega) (by omega) h
          · -- n >= 237410071
            exact Brocard.berndt_galway_chunk_1321 n m (by omega) (by omega) h
        · -- n >= 237589928
          rcases Nat.lt_or_ge n 237769784 with hs4 | hs4
          · -- n < 237769784
            exact Brocard.berndt_galway_chunk_1322 n m (by omega) (by omega) h
          · -- n >= 237769784
            exact Brocard.berndt_galway_chunk_1323 n m (by omega) (by omega) h
  · -- n >= 237949640
    rcases Nat.lt_or_ge n 240107913 with hs1 | hs1
    · -- n < 240107913
      rcases Nat.lt_or_ge n 239028776 with hs2 | hs2
      · -- n < 239028776
        rcases Nat.lt_or_ge n 238489208 with hs3 | hs3
        · -- n < 238489208
          rcases Nat.lt_or_ge n 238309352 with hs4 | hs4
          · -- n < 238309352
            rcases Nat.lt_or_ge n 238129496 with hs5 | hs5
            · -- n < 238129496
              exact Brocard.berndt_galway_chunk_1324 n m (by omega) (by omega) h
            · -- n >= 238129496
              exact Brocard.berndt_galway_chunk_1325 n m (by omega) (by omega) h
          · -- n >= 238309352
            exact Brocard.berndt_galway_chunk_1326 n m (by omega) (by omega) h
        · -- n >= 238489208
          rcases Nat.lt_or_ge n 238848920 with hs4 | hs4
          · -- n < 238848920
            rcases Nat.lt_or_ge n 238669064 with hs5 | hs5
            · -- n < 238669064
              exact Brocard.berndt_galway_chunk_1327 n m (by omega) (by omega) h
            · -- n >= 238669064
              exact Brocard.berndt_galway_chunk_1328 n m (by omega) (by omega) h
          · -- n >= 238848920
            exact Brocard.berndt_galway_chunk_1329 n m (by omega) (by omega) h
      · -- n >= 239028776
        rcases Nat.lt_or_ge n 239568345 with hs3 | hs3
        · -- n < 239568345
          rcases Nat.lt_or_ge n 239388489 with hs4 | hs4
          · -- n < 239388489
            rcases Nat.lt_or_ge n 239208633 with hs5 | hs5
            · -- n < 239208633
              exact Brocard.berndt_galway_chunk_1330 n m (by omega) (by omega) h
            · -- n >= 239208633
              exact Brocard.berndt_galway_chunk_1331 n m (by omega) (by omega) h
          · -- n >= 239388489
            exact Brocard.berndt_galway_chunk_1332 n m (by omega) (by omega) h
        · -- n >= 239568345
          rcases Nat.lt_or_ge n 239928057 with hs4 | hs4
          · -- n < 239928057
            rcases Nat.lt_or_ge n 239748201 with hs5 | hs5
            · -- n < 239748201
              exact Brocard.berndt_galway_chunk_1333 n m (by omega) (by omega) h
            · -- n >= 239748201
              exact Brocard.berndt_galway_chunk_1334 n m (by omega) (by omega) h
          · -- n >= 239928057
            exact Brocard.berndt_galway_chunk_1335 n m (by omega) (by omega) h
    · -- n >= 240107913
      rcases Nat.lt_or_ge n 241187050 with hs2 | hs2
      · -- n < 241187050
        rcases Nat.lt_or_ge n 240647482 with hs3 | hs3
        · -- n < 240647482
          rcases Nat.lt_or_ge n 240467625 with hs4 | hs4
          · -- n < 240467625
            rcases Nat.lt_or_ge n 240287769 with hs5 | hs5
            · -- n < 240287769
              exact Brocard.berndt_galway_chunk_1336 n m (by omega) (by omega) h
            · -- n >= 240287769
              exact Brocard.berndt_galway_chunk_1337 n m (by omega) (by omega) h
          · -- n >= 240467625
            exact Brocard.berndt_galway_chunk_1338 n m (by omega) (by omega) h
        · -- n >= 240647482
          rcases Nat.lt_or_ge n 241007194 with hs4 | hs4
          · -- n < 241007194
            rcases Nat.lt_or_ge n 240827338 with hs5 | hs5
            · -- n < 240827338
              exact Brocard.berndt_galway_chunk_1339 n m (by omega) (by omega) h
            · -- n >= 240827338
              exact Brocard.berndt_galway_chunk_1340 n m (by omega) (by omega) h
          · -- n >= 241007194
            exact Brocard.berndt_galway_chunk_1341 n m (by omega) (by omega) h
      · -- n >= 241187050
        rcases Nat.lt_or_ge n 241726618 with hs3 | hs3
        · -- n < 241726618
          rcases Nat.lt_or_ge n 241546762 with hs4 | hs4
          · -- n < 241546762
            rcases Nat.lt_or_ge n 241366906 with hs5 | hs5
            · -- n < 241366906
              exact Brocard.berndt_galway_chunk_1342 n m (by omega) (by omega) h
            · -- n >= 241366906
              exact Brocard.berndt_galway_chunk_1343 n m (by omega) (by omega) h
          · -- n >= 241546762
            exact Brocard.berndt_galway_chunk_1344 n m (by omega) (by omega) h
        · -- n >= 241726618
          rcases Nat.lt_or_ge n 241906474 with hs4 | hs4
          · -- n < 241906474
            exact Brocard.berndt_galway_chunk_1345 n m (by omega) (by omega) h
          · -- n >= 241906474
            exact Brocard.berndt_galway_chunk_1346 n m (by omega) (by omega) h
