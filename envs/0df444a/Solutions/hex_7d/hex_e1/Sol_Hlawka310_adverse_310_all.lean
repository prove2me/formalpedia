-- Prove2me | solution 1 for Hlawka310.adverse_310_all
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T22:06:58.673473+00:00
-- url     : https://prove2.me/submissions/0fd0244c-cdee-46f4-baac-156cd8c7776a

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Theorems.hex_63.hex_37.Thm_Hlawka310_collision_case_89
import Theorems.hex_25.hex_88.Thm_Hlawka310_collision_case_9
import Theorems.hex_c4.hex_97.Thm_Hlawka310_collision_cases_10_31
import Theorems.hex_8a.hex_bf.Thm_Hlawka310_collision_cases_11
import Theorems.hex_44.hex_c5.Thm_Hlawka310_collision_cases_110
import Theorems.hex_e1.hex_82.Thm_Hlawka310_collision_cases_114
import Theorems.hex_7e.hex_9f.Thm_Hlawka310_collision_cases_12
import Theorems.hex_c6.hex_e7.Thm_Hlawka310_collision_cases_13
import Theorems.hex_98.hex_b3.Thm_Hlawka310_collision_cases_133
import Theorems.hex_01.hex_2f.Thm_Hlawka310_collision_cases_137_98_32
import Theorems.hex_70.hex_a4.Thm_Hlawka310_collision_cases_14
import Theorems.hex_02.hex_8a.Thm_Hlawka310_collision_cases_17
import Theorems.hex_e9.hex_fa.Thm_Hlawka310_collision_cases_18
import Theorems.hex_9f.hex_f5.Thm_Hlawka310_collision_cases_19
import Theorems.hex_0f.hex_d2.Thm_Hlawka310_collision_cases_195
import Theorems.hex_a6.hex_89.Thm_Hlawka310_collision_cases_196
import Theorems.hex_c5.hex_cf.Thm_Hlawka310_collision_cases_197
import Theorems.hex_6c.hex_a4.Thm_Hlawka310_collision_cases_198
import Theorems.hex_f8.hex_23.Thm_Hlawka310_collision_cases_199
import Theorems.hex_b0.hex_1a.Thm_Hlawka310_collision_cases_20
import Theorems.hex_d8.hex_a9.Thm_Hlawka310_collision_cases_200
import Theorems.hex_bb.hex_0c.Thm_Hlawka310_collision_cases_203
import Theorems.hex_9f.hex_12.Thm_Hlawka310_collision_cases_204
import Theorems.hex_7f.hex_1b.Thm_Hlawka310_collision_cases_205
import Theorems.hex_54.hex_f0.Thm_Hlawka310_collision_cases_206
import Theorems.hex_ac.hex_4c.Thm_Hlawka310_collision_cases_207
import Theorems.hex_a8.hex_3b.Thm_Hlawka310_collision_cases_208
import Theorems.hex_cd.hex_6f.Thm_Hlawka310_collision_cases_209
import Theorems.hex_1f.hex_f6.Thm_Hlawka310_collision_cases_21
import Theorems.hex_f3.hex_76.Thm_Hlawka310_collision_cases_211
import Theorems.hex_0c.hex_7c.Thm_Hlawka310_collision_cases_219
import Theorems.hex_de.hex_95.Thm_Hlawka310_collision_cases_225_79_236
import Theorems.hex_6d.hex_f1.Thm_Hlawka310_collision_cases_227
import Theorems.hex_70.hex_f6.Thm_Hlawka310_collision_cases_22_47_275
import Theorems.hex_12.hex_ff.Thm_Hlawka310_collision_cases_23
import Theorems.hex_b0.hex_c1.Thm_Hlawka310_collision_cases_231
import Theorems.hex_bc.hex_fc.Thm_Hlawka310_collision_cases_232
import Theorems.hex_0a.hex_ac.Thm_Hlawka310_collision_cases_235
import Theorems.hex_ee.hex_c1.Thm_Hlawka310_collision_cases_239
import Theorems.hex_82.hex_eb.Thm_Hlawka310_collision_cases_241
import Theorems.hex_f0.hex_8a.Thm_Hlawka310_collision_cases_243
import Theorems.hex_c6.hex_ed.Thm_Hlawka310_collision_cases_25
import Theorems.hex_91.hex_9f.Thm_Hlawka310_collision_cases_251
import Theorems.hex_0d.hex_1b.Thm_Hlawka310_collision_cases_257_59
import Theorems.hex_60.hex_3c.Thm_Hlawka310_collision_cases_26
import Theorems.hex_20.hex_f0.Thm_Hlawka310_collision_cases_267_248
import Theorems.hex_a9.hex_90.Thm_Hlawka310_collision_cases_27
import Theorems.hex_ac.hex_c7.Thm_Hlawka310_collision_cases_28
import Theorems.hex_d5.hex_11.Thm_Hlawka310_collision_cases_29
import Theorems.hex_e5.hex_79.Thm_Hlawka310_collision_cases_30
import Theorems.hex_8a.hex_b1.Thm_Hlawka310_collision_cases_33
import Theorems.hex_12.hex_1e.Thm_Hlawka310_collision_cases_34
import Theorems.hex_ec.hex_70.Thm_Hlawka310_collision_cases_35
import Theorems.hex_6d.hex_27.Thm_Hlawka310_collision_cases_36
import Theorems.hex_01.hex_25.Thm_Hlawka310_collision_cases_37
import Theorems.hex_44.hex_1c.Thm_Hlawka310_collision_cases_38
import Theorems.hex_66.hex_3a.Thm_Hlawka310_collision_cases_39
import Theorems.hex_57.hex_0e.Thm_Hlawka310_collision_cases_40_268
import Theorems.hex_e2.hex_cb.Thm_Hlawka310_collision_cases_46_50_71
import Theorems.hex_3f.hex_71.Thm_Hlawka310_collision_cases_48_103
import Theorems.hex_31.hex_36.Thm_Hlawka310_collision_cases_51
import Theorems.hex_18.hex_52.Thm_Hlawka310_collision_cases_52_259
import Theorems.hex_cc.hex_7b.Thm_Hlawka310_collision_cases_54
import Theorems.hex_bc.hex_a2.Thm_Hlawka310_collision_cases_55
import Theorems.hex_df.hex_9e.Thm_Hlawka310_collision_cases_56_228_61
import Theorems.hex_64.hex_b6.Thm_Hlawka310_collision_cases_57_122_286
import Theorems.hex_da.hex_0c.Thm_Hlawka310_collision_cases_58
import Theorems.hex_75.hex_2e.Thm_Hlawka310_collision_cases_60
import Theorems.hex_fb.hex_58.Thm_Hlawka310_collision_cases_67
import Theorems.hex_1e.hex_86.Thm_Hlawka310_collision_cases_68
import Theorems.hex_70.hex_68.Thm_Hlawka310_collision_cases_73_132_212
import Theorems.hex_ff.hex_95.Thm_Hlawka310_collision_cases_90
import Theorems.hex_d0.hex_d2.Thm_Hlawka310_collision_cases_95
import Theorems.hex_0d.hex_93.Thm_Hlawka310_exclude_310_double_small
import Theorems.hex_83.hex_b2.Thm_Hlawka310_exclude_310_triple_collision
import Theorems.hex_f1.hex_94.Thm_Hlawka310_frame_310_bounds
import Theorems.hex_ea.hex_1d.Thm_Hlawka310_mixed_case_372
import Theorems.hex_39.hex_ca.Thm_Hlawka310_mixed_case_377
import Theorems.hex_c9.hex_80.Thm_Hlawka310_mixed_case_380
import Theorems.hex_a4.hex_c7.Thm_Hlawka310_mixed_case_381
import Theorems.hex_1d.hex_d9.Thm_Hlawka310_mixed_case_384
import Theorems.hex_de.hex_b7.Thm_Hlawka310_mixed_case_395
import Theorems.hex_89.hex_1b.Thm_Hlawka310_mixed_case_398
import Theorems.hex_e5.hex_d4.Thm_Hlawka310_mixed_case_403
import Theorems.hex_f2.hex_56.Thm_Hlawka310_mixed_cases_324
import Theorems.hex_c1.hex_8f.Thm_Hlawka310_mixed_cases_325
import Theorems.hex_11.hex_8a.Thm_Hlawka310_mixed_cases_326
import Theorems.hex_64.hex_3f.Thm_Hlawka310_mixed_cases_327
import Theorems.hex_87.hex_09.Thm_Hlawka310_mixed_cases_328
import Theorems.hex_41.hex_b9.Thm_Hlawka310_mixed_cases_329
import Theorems.hex_03.hex_6e.Thm_Hlawka310_mixed_cases_331
import Theorems.hex_9d.hex_58.Thm_Hlawka310_mixed_cases_332
import Theorems.hex_0f.hex_d9.Thm_Hlawka310_mixed_cases_333
import Theorems.hex_b0.hex_b7.Thm_Hlawka310_mixed_cases_334
import Theorems.hex_39.hex_78.Thm_Hlawka310_mixed_cases_335
import Theorems.hex_b7.hex_83.Thm_Hlawka310_mixed_cases_336
import Theorems.hex_7f.hex_45.Thm_Hlawka310_mixed_cases_337
import Theorems.hex_3a.hex_e6.Thm_Hlawka310_mixed_cases_338
import Theorems.hex_19.hex_1a.Thm_Hlawka310_mixed_cases_339
import Theorems.hex_91.hex_cc.Thm_Hlawka310_mixed_cases_340
import Theorems.hex_bd.hex_b6.Thm_Hlawka310_mixed_cases_341
import Theorems.hex_8d.hex_cd.Thm_Hlawka310_mixed_cases_342
import Theorems.hex_c4.hex_6b.Thm_Hlawka310_mixed_cases_343
import Theorems.hex_0d.hex_f3.Thm_Hlawka310_mixed_cases_344
import Theorems.hex_1b.hex_7e.Thm_Hlawka310_mixed_cases_345
import Theorems.hex_e4.hex_8a.Thm_Hlawka310_mixed_cases_346
import Theorems.hex_24.hex_65.Thm_Hlawka310_mixed_cases_347
import Theorems.hex_82.hex_56.Thm_Hlawka310_mixed_cases_348
import Theorems.hex_fc.hex_6f.Thm_Hlawka310_mixed_cases_349
import Theorems.hex_55.hex_f9.Thm_Hlawka310_mixed_cases_350
import Theorems.hex_89.hex_c6.Thm_Hlawka310_mixed_cases_351
import Theorems.hex_62.hex_48.Thm_Hlawka310_mixed_cases_352
import Theorems.hex_ff.hex_19.Thm_Hlawka310_mixed_cases_353
import Theorems.hex_4b.hex_60.Thm_Hlawka310_mixed_cases_354
import Theorems.hex_84.hex_22.Thm_Hlawka310_mixed_cases_355
import Theorems.hex_5e.hex_71.Thm_Hlawka310_mixed_cases_356
import Theorems.hex_45.hex_c9.Thm_Hlawka310_mixed_cases_357
import Theorems.hex_99.hex_e8.Thm_Hlawka310_mixed_cases_358
import Theorems.hex_03.hex_d9.Thm_Hlawka310_mixed_cases_359
import Theorems.hex_c7.hex_8c.Thm_Hlawka310_mixed_cases_360
import Theorems.hex_3a.hex_df.Thm_Hlawka310_mixed_cases_361
import Theorems.hex_fa.hex_9e.Thm_Hlawka310_mixed_cases_362
import Theorems.hex_8e.hex_72.Thm_Hlawka310_mixed_cases_363
import Theorems.hex_64.hex_c8.Thm_Hlawka310_mixed_cases_364
import Theorems.hex_26.hex_a8.Thm_Hlawka310_mixed_cases_365
import Theorems.hex_18.hex_53.Thm_Hlawka310_mixed_cases_366
import Theorems.hex_ed.hex_40.Thm_Hlawka310_mixed_cases_367
import Theorems.hex_7c.hex_3a.Thm_Hlawka310_mixed_cases_368
import Theorems.hex_63.hex_f8.Thm_Hlawka310_mixed_cases_369
import Theorems.hex_24.hex_7e.Thm_Hlawka310_mixed_cases_370
import Theorems.hex_1e.hex_c5.Thm_Hlawka310_mixed_cases_371
import Theorems.hex_ed.hex_fa.Thm_Hlawka310_mixed_cases_373
import Theorems.hex_50.hex_c0.Thm_Hlawka310_mixed_cases_374
import Theorems.hex_8d.hex_13.Thm_Hlawka310_mixed_cases_375
import Theorems.hex_a3.hex_45.Thm_Hlawka310_mixed_cases_376
import Theorems.hex_86.hex_1c.Thm_Hlawka310_mixed_cases_378
import Theorems.hex_db.hex_a0.Thm_Hlawka310_mixed_cases_379
import Theorems.hex_4a.hex_33.Thm_Hlawka310_mixed_cases_382
import Theorems.hex_dc.hex_4c.Thm_Hlawka310_mixed_cases_383
import Theorems.hex_0c.hex_24.Thm_Hlawka310_mixed_cases_385_404
import Theorems.hex_59.hex_4b.Thm_Hlawka310_mixed_cases_386
import Theorems.hex_5e.hex_33.Thm_Hlawka310_mixed_cases_387
import Theorems.hex_d5.hex_09.Thm_Hlawka310_mixed_cases_388
import Theorems.hex_4a.hex_c6.Thm_Hlawka310_mixed_cases_389
import Theorems.hex_f2.hex_3a.Thm_Hlawka310_mixed_cases_390
import Theorems.hex_2f.hex_b3.Thm_Hlawka310_mixed_cases_391
import Theorems.hex_77.hex_00.Thm_Hlawka310_mixed_cases_392
import Theorems.hex_7e.hex_81.Thm_Hlawka310_mixed_cases_393
import Theorems.hex_b8.hex_3f.Thm_Hlawka310_mixed_cases_394
import Theorems.hex_e3.hex_50.Thm_Hlawka310_mixed_cases_396
import Theorems.hex_ab.hex_42.Thm_Hlawka310_mixed_cases_397
import Theorems.hex_3a.hex_c4.Thm_Hlawka310_mixed_cases_399
import Theorems.hex_95.hex_71.Thm_Hlawka310_mixed_cases_400
import Theorems.hex_f5.hex_b8.Thm_Hlawka310_mixed_cases_401
import Theorems.hex_c9.hex_39.Thm_Hlawka310_mixed_cases_402
import Theorems.hex_e2.hex_29.Thm_Hlawka310_mixed_cases_405
import Theorems.hex_8c.hex_d9.Thm_Hlawka310_mixed_cases_406
import Theorems.hex_a3.hex_64.Thm_Hlawka310_mixed_cases_407
import Theorems.hex_de.hex_21.Thm_Hlawka310_mixed_cases_408
import Theorems.hex_59.hex_31.Thm_Hlawka310_signed_cases_Family323
import Theorems.hex_b2.hex_87.Thm_Hlawka310_signed_cases_Family330

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 8000
set_option maxHeartbeats 20000000
set_option Elab.async false

private theorem adverseBlock0 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨0+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 0 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 1 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 2 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 3 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 4 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 5 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 6 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 7 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 8 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_case_9 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_10_31.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_11 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_12 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_13 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_14 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 15 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 16 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_17 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_18 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_19 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock20 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨20+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.collision_cases_20 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_21 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_22_47_275.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_23 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 24 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_25 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_26 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_27 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_28 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_29 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_30 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_10_31.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_137_98_32.2.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_33 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_34 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_35 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_36 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_37 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_38 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_39 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock40 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨40+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.collision_cases_40_268.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 41 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 42 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 43 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 44 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 45 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_46_50_71.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_22_47_275.2.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_48_103.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 49 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_46_50_71.2.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_51 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_52_259.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 53 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_54 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_55 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_56_228_61.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_57_122_286.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_58 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_257_59.2 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock60 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨60+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.collision_cases_60 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_56_228_61.2.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 62 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 63 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 64 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 65 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 66 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_67 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_68 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 69 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 70 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_46_50_71.2.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 72 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_73_132_212.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 74 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 75 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 76 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 77 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 78 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_225_79_236.2.1 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock80 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨80+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 80 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 81 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 82 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 83 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 84 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 85 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 86 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 87 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 88 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_case_89 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_90 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 91 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 92 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 93 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 94 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_95 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 96 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 97 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_137_98_32.2.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 99 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock100 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨100+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 100 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 101 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 102 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_48_103.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 104 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 105 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 106 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 107 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 108 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 109 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_110 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 111 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 112 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 113 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_114 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 115 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 116 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 117 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 118 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 119 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock120 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨120+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 120 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 121 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_57_122_286.2.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 123 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 124 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 125 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 126 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 127 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 128 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 129 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 130 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 131 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_73_132_212.2.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_133 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 134 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 135 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 136 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_137_98_32.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 138 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 139 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock140 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨140+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 140 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 141 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 142 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 143 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 144 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 145 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 146 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 147 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 148 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 149 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 150 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 151 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 152 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 153 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 154 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 155 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 156 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 157 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 158 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 159 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock160 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨160+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 160 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 161 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 162 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 163 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 164 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 165 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 166 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 167 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 168 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 169 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 170 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 171 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 172 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 173 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 174 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 175 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 176 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 177 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_triple_collision p (cyclicConstant p) hL hU 178 (by decide +kernel) (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 179 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock180 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨180+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 180 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 181 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 182 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 183 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 184 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 185 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 186 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 187 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 188 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 189 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 190 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 191 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 192 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 193 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 194 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_195 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_196 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_197 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_198 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_199 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock200 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨200+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.collision_cases_200 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 201 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 202 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_203 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_204 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_205 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_206 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_207 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_208 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_209 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 210 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_211 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_73_132_212.2.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 213 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 214 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 215 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 216 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 217 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 218 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_219 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock220 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨220+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 220 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 221 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 222 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 223 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 224 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_225_79_236.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 226 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_227 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_56_228_61.2.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 229 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 230 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_231 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_232 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 233 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 234 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_235 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_225_79_236.2.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 237 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 238 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_239 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock240 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨240+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 240 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_241 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 242 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_243 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 244 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 245 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 246 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 247 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_267_248.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 249 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 250 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_251 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 252 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 253 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 254 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 255 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 256 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_257_59.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 258 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_52_259.2 p (cyclicConstant p) hL hU _ chart failure cut).elim

private theorem adverseBlock260 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨260+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 260 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 261 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 262 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 263 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 264 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 265 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 266 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_267_248.1 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_40_268.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 269 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 270 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 271 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 272 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 273 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 274 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_22_47_275.2.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 276 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 277 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 278 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 279 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock280 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨280+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 280 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 281 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 282 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 283 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 284 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 285 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.collision_cases_57_122_286.2.2 p (cyclicConstant p) hL hU _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 287 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 288 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 289 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 290 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 291 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 292 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 293 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 294 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 295 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 296 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 297 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 298 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 299 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock300 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨300+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 300 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 301 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 302 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 303 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 304 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 305 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 306 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 307 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 308 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 309 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 310 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 311 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 312 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 313 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 314 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 315 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 316 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 317 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 318 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 319 (by decide +kernel) _ chart failure cut).elim

private theorem adverseBlock320 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨320+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 320 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 321 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.exclude_310_double_small p (cyclicConstant p) hL hU 322 (by decide +kernel) _ chart failure cut).elim
  · exact (Hlawka310.signed_cases_Family323 p hL hU _ chart failure cut contact).elim
  · exact Hlawka310.mixed_cases_324 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_325 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_326 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_327 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_328 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_329 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact (Hlawka310.signed_cases_Family330 p hL hU _ chart failure cut contact).elim
  · exact Hlawka310.mixed_cases_331 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_332 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_333 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_334 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_335 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_336 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_337 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_338 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_339 p (cyclicConstant p) hL hU hK P chart failure cut minimal

private theorem adverseBlock340 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨340+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact Hlawka310.mixed_cases_340 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_341 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_342 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_343 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_344 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_345 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_346 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_347 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_348 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_349 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_350 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_351 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_352 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_353 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_354 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_355 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_356 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_357 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_358 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_359 p (cyclicConstant p) hL hU hK P chart failure cut minimal

private theorem adverseBlock360 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨360+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact Hlawka310.mixed_cases_360 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_361 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_362 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_363 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_364 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_365 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_366 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_367 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_368 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_369 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_370 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_371 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_case_372 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_373 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_374 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_375 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_376 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_case_377 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_378 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_379 p (cyclicConstant p) hL hU hK P chart failure cut minimal

private theorem adverseBlock380 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 20) : Adverse310At p (⟨380+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact Hlawka310.mixed_case_380 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_case_381 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_382 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_383 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_case_384 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_385_404.1 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_386 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_387 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_388 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_389 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_390 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_391 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_392 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_393 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_394 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_case_395 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_396 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_397 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_case_398 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_399 p (cyclicConstant p) hL hU hK P chart failure cut minimal

private theorem adverseBlock400 (p : ℝ) (hL : (31/10:ℝ)≤p) (hU : p≤16/5)
    (j : Fin 9) : Adverse310At p (⟨400+j.val,by omega⟩) := by
  have hK : frame310K p≤cyclicConstant p := (Hlawka310.frame_310_bounds p hL hU).2.1.le
  intro P chart failure cut minimal contact
  fin_cases j
  · exact Hlawka310.mixed_cases_400 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_401 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_402 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_case_403 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_385_404.2 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_405 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_406 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_407 p (cyclicConstant p) hL hU hK P chart failure cut minimal
  · exact Hlawka310.mixed_cases_408 p (cyclicConstant p) hL hU hK P chart failure cut minimal

theorem solution :
  ∀ p : ℝ, (31/10:ℝ)≤p → p≤16/5 → ∀ i : Fin 409, HlawkaSchatten.MiddlePrimal.Adverse310At p i := by
  intro p hL hU i
  by_cases range0 : i.val<20
  · let j : Fin 20 := ⟨i.val-0,by omega⟩
    have eq : (⟨0+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock0 p hL hU j
  by_cases range20 : i.val<40
  · let j : Fin 20 := ⟨i.val-20,by omega⟩
    have eq : (⟨20+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock20 p hL hU j
  by_cases range40 : i.val<60
  · let j : Fin 20 := ⟨i.val-40,by omega⟩
    have eq : (⟨40+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock40 p hL hU j
  by_cases range60 : i.val<80
  · let j : Fin 20 := ⟨i.val-60,by omega⟩
    have eq : (⟨60+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock60 p hL hU j
  by_cases range80 : i.val<100
  · let j : Fin 20 := ⟨i.val-80,by omega⟩
    have eq : (⟨80+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock80 p hL hU j
  by_cases range100 : i.val<120
  · let j : Fin 20 := ⟨i.val-100,by omega⟩
    have eq : (⟨100+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock100 p hL hU j
  by_cases range120 : i.val<140
  · let j : Fin 20 := ⟨i.val-120,by omega⟩
    have eq : (⟨120+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock120 p hL hU j
  by_cases range140 : i.val<160
  · let j : Fin 20 := ⟨i.val-140,by omega⟩
    have eq : (⟨140+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock140 p hL hU j
  by_cases range160 : i.val<180
  · let j : Fin 20 := ⟨i.val-160,by omega⟩
    have eq : (⟨160+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock160 p hL hU j
  by_cases range180 : i.val<200
  · let j : Fin 20 := ⟨i.val-180,by omega⟩
    have eq : (⟨180+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock180 p hL hU j
  by_cases range200 : i.val<220
  · let j : Fin 20 := ⟨i.val-200,by omega⟩
    have eq : (⟨200+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock200 p hL hU j
  by_cases range220 : i.val<240
  · let j : Fin 20 := ⟨i.val-220,by omega⟩
    have eq : (⟨220+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock220 p hL hU j
  by_cases range240 : i.val<260
  · let j : Fin 20 := ⟨i.val-240,by omega⟩
    have eq : (⟨240+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock240 p hL hU j
  by_cases range260 : i.val<280
  · let j : Fin 20 := ⟨i.val-260,by omega⟩
    have eq : (⟨260+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock260 p hL hU j
  by_cases range280 : i.val<300
  · let j : Fin 20 := ⟨i.val-280,by omega⟩
    have eq : (⟨280+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock280 p hL hU j
  by_cases range300 : i.val<320
  · let j : Fin 20 := ⟨i.val-300,by omega⟩
    have eq : (⟨300+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock300 p hL hU j
  by_cases range320 : i.val<340
  · let j : Fin 20 := ⟨i.val-320,by omega⟩
    have eq : (⟨320+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock320 p hL hU j
  by_cases range340 : i.val<360
  · let j : Fin 20 := ⟨i.val-340,by omega⟩
    have eq : (⟨340+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock340 p hL hU j
  by_cases range360 : i.val<380
  · let j : Fin 20 := ⟨i.val-360,by omega⟩
    have eq : (⟨360+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock360 p hL hU j
  by_cases range380 : i.val<400
  · let j : Fin 20 := ⟨i.val-380,by omega⟩
    have eq : (⟨380+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
    simpa only [eq] using adverseBlock380 p hL hU j
  let j : Fin 9 := ⟨i.val-400,by omega⟩
  have eq : (⟨400+j.val,by omega⟩ : Fin 409)=i := Fin.ext (by dsimp [j] <;> omega)
  simpa only [eq] using adverseBlock400 p hL hU j

#print axioms solution
