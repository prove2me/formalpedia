-- Prove2me | solution 1 for Hlawka290.real_three_300_to_310
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T14:19:22.074861+00:00
-- url     : https://prove2.me/submissions/20003de9-cde1-4b03-bf5d-99b1b1c7ad44

import Definitions.hex_cb.hex_67.Def_Hlawka300BridgePositiveStationaryCommon
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Definitions.hex_a8.hex_96.Def_Hlawka290RealMissionGeometry
import Theorems.hex_74.hex_84.Thm_Hlawka310_normalize_310_patterns
import Theorems.hex_5e.hex_85.Thm_Hlawka290_frame_300_bounds
import Theorems.hex_9e.hex_0c.Thm_HlawkaSchatten_LpThreshold_hlawka_holds_below
import Definitions.hex_46.hex_b9.Def_Hlawka300BridgePositiveCyclicCommon
import Theorems.hex_d9.hex_2b.Thm_Hlawka290_bridge_positive_cyclic_00_coordinate0
import Theorems.hex_89.hex_7a.Thm_Hlawka290_bridge_positive_cyclic_00_coordinate1
import Theorems.hex_31.hex_c6.Thm_Hlawka290_bridge_positive_cyclic_00_coordinate2
import Theorems.hex_43.hex_03.Thm_Hlawka290_bridge_positive_cyclic_01_coordinate0
import Theorems.hex_fb.hex_ff.Thm_Hlawka290_bridge_positive_cyclic_01_coordinate1
import Theorems.hex_3f.hex_a6.Thm_Hlawka290_bridge_positive_cyclic_01_coordinate2
import Theorems.hex_82.hex_0a.Thm_Hlawka290_bridge_positive_cyclic_02_coordinate0
import Theorems.hex_67.hex_81.Thm_Hlawka290_bridge_positive_cyclic_02_coordinate1
import Theorems.hex_92.hex_cd.Thm_Hlawka290_bridge_positive_cyclic_02_coordinate2
import Theorems.hex_48.hex_c8.Thm_Hlawka290_bridge_positive_cyclic_03_coordinate0
import Theorems.hex_52.hex_90.Thm_Hlawka290_bridge_positive_cyclic_03_coordinate1
import Theorems.hex_f4.hex_09.Thm_Hlawka290_bridge_positive_cyclic_03_coordinate2
import Theorems.hex_99.hex_9d.Thm_Hlawka290_bridge_positive_cyclic_04_coordinate0
import Theorems.hex_d4.hex_9b.Thm_Hlawka290_bridge_positive_cyclic_04_coordinate1
import Theorems.hex_04.hex_8b.Thm_Hlawka290_bridge_positive_cyclic_04_coordinate2
import Theorems.hex_da.hex_74.Thm_Hlawka290_bridge_stationary_row_floor
import Theorems.hex_87.hex_8f.Thm_Hlawka290_bridge_positive_noncyclic_box_00
import Theorems.hex_6c.hex_18.Thm_Hlawka290_bridge_positive_noncyclic_box_01
import Theorems.hex_f6.hex_80.Thm_Hlawka290_bridge_positive_noncyclic_box_02
import Theorems.hex_09.hex_76.Thm_Hlawka290_bridge_positive_noncyclic_box_03
import Theorems.hex_b7.hex_d7.Thm_Hlawka290_bridge_positive_noncyclic_box_04
import Theorems.hex_fd.hex_29.Thm_Hlawka290_bridge_positive_noncyclic_box_05
import Theorems.hex_51.hex_61.Thm_Hlawka290_bridge_positive_noncyclic_box_06
import Theorems.hex_c1.hex_01.Thm_Hlawka290_bridge_positive_noncyclic_box_07
import Theorems.hex_35.hex_b8.Thm_Hlawka290_bridge_positive_noncyclic_box_08
import Theorems.hex_9e.hex_43.Thm_Hlawka290_bridge_positive_noncyclic_box_09
import Theorems.hex_dc.hex_59.Thm_Hlawka290_bridge_moving_contact_00
import Theorems.hex_99.hex_c4.Thm_Hlawka290_bridge_moving_contact_01
import Theorems.hex_db.hex_08.Thm_Hlawka290_bridge_moving_contact_02
import Theorems.hex_36.hex_20.Thm_Hlawka290_bridge_moving_contact_03
import Theorems.hex_af.hex_d0.Thm_Hlawka290_bridge_moving_contact_04
import Theorems.hex_57.hex_ec.Thm_Hlawka290_bridge_moving_contact_05
import Theorems.hex_e4.hex_33.Thm_Hlawka290_bridge_moving_contact_06
import Theorems.hex_d8.hex_f6.Thm_Hlawka290_bridge_moving_contact_07
import Theorems.hex_68.hex_03.Thm_Hlawka290_bridge_moving_contact_08
import Theorems.hex_e3.hex_07.Thm_Hlawka290_bridge_moving_contact_09
import Theorems.hex_0f.hex_87.Thm_Hlawka290_bridge_moving_contact_10
import Theorems.hex_91.hex_d6.Thm_Hlawka290_bridge_moving_contact_11
import Theorems.hex_30.hex_e6.Thm_Hlawka290_bridge_moving_contact_12
import Theorems.hex_4a.hex_22.Thm_Hlawka290_bridge_moving_contact_13
import Theorems.hex_ae.hex_71.Thm_Hlawka290_bridge_moving_contact_14
import Theorems.hex_9f.hex_89.Thm_Hlawka290_bridge_moving_contact_15
import Theorems.hex_f5.hex_c5.Thm_Hlawka290_bridge_moving_contact_16
import Theorems.hex_ab.hex_7d.Thm_Hlawka290_bridge_moving_contact_17
import Theorems.hex_86.hex_6f.Thm_Hlawka290_bridge_moving_contact_18
import Theorems.hex_89.hex_eb.Thm_Hlawka290_bridge_moving_contact_19
import Theorems.hex_15.hex_b1.Thm_Hlawka290_bridge_moving_contact_20
import Theorems.hex_a9.hex_c7.Thm_Hlawka290_bridge_moving_contact_21
import Theorems.hex_f3.hex_77.Thm_Hlawka290_bridge_moving_contact_22
import Theorems.hex_56.hex_f8.Thm_Hlawka290_bridge_moving_contact_23
import Theorems.hex_ea.hex_13.Thm_Hlawka290_bridge_moving_contact_24
import Theorems.hex_c8.hex_f6.Thm_Hlawka290_bridge_adverse_067
import Theorems.hex_04.hex_bf.Thm_Hlawka290_bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178
import Theorems.hex_58.hex_3f.Thm_Hlawka290_bridge_adverse_triple_compact_41_64_127_150_152_173
import Theorems.hex_29.hex_ae.Thm_Hlawka290_bridge_adverse_triple_split_105
import Theorems.hex_10.hex_8d.Thm_Hlawka290_bridge_adverse_triple_split_5
import Theorems.hex_aa.hex_45.Thm_Hlawka290_bridge_adverse_triple_split_83
import Theorems.hex_82.hex_e4.Thm_Hlawka290_bridge_adverse_triple_split_85_106
import Theorems.hex_d5.hex_62.Thm_Hlawka290_bridge_adverse_triple_split_hard
import Theorems.hex_25.hex_a8.Thm_Hlawka290_bridge_adverse_triple_wide20
import Theorems.hex_9c.hex_fc.Thm_Hlawka290_bridge_double_small_100_144_160_186
import Theorems.hex_39.hex_9e.Thm_Hlawka290_bridge_double_small_101_254_255_256_291_307
import Theorems.hex_ac.hex_b8.Thm_Hlawka290_bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135
import Theorems.hex_c4.hex_b0.Thm_Hlawka290_bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161
import Theorems.hex_f1.hex_2d.Thm_Hlawka290_bridge_double_small_142_145_163_164_167_168
import Theorems.hex_1e.hex_1c.Thm_Hlawka290_bridge_double_small_15_16_24_49_53_69
import Theorems.hex_be.hex_9e.Thm_Hlawka290_bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187
import Theorems.hex_a1.hex_b1.Thm_Hlawka290_bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271
import Theorems.hex_77.hex_ae.Thm_Hlawka290_bridge_double_small_194_262_299_314_315_322
import Theorems.hex_3a.hex_1c.Thm_Hlawka290_bridge_double_small_201_202_210_213_215_220
import Theorems.hex_3d.hex_33.Thm_Hlawka290_bridge_double_small_214_217_218_246_249_250
import Theorems.hex_a1.hex_28.Thm_Hlawka290_bridge_double_small_222_223_224_226_229_230
import Theorems.hex_fe.hex_92.Thm_Hlawka290_bridge_double_small_233_234_238_240_242_244
import Theorems.hex_06.hex_07.Thm_Hlawka290_bridge_double_small_247_252_253_258_260_277
import Theorems.hex_4f.hex_1e.Thm_Hlawka290_bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292
import Theorems.hex_0b.hex_ab.Thm_Hlawka290_bridge_double_small_283_284_285_297
import Theorems.hex_68.hex_c7.Thm_Hlawka290_bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309
import Theorems.hex_ec.hex_05.Thm_Hlawka290_bridge_double_small_310_311_312_313_316_317_318_319_320_321
import Theorems.hex_bf.hex_ce.Thm_Hlawka290_bridge_double_small_70_82_245
import Theorems.hex_fd.hex_0b.Thm_Hlawka290_bridge_double_small_72_74_75_77_80_81
import Theorems.hex_0e.hex_c9.Thm_Hlawka290_bridge_double_small_76_78_99_157_182_190
import Theorems.hex_dd.hex_94.Thm_Hlawka290_bridge_double_small_91_92_94_102_115_303
import Theorems.hex_ce.hex_25.Thm_Hlawka290_bridge_double_small_93_96_97_104_111_136
import Theorems.hex_90.hex_06.Thm_Hlawka290_bridge_double_small_split8_0_118_216_221_237
import Theorems.hex_c1.hex_33.Thm_Hlawka290_bridge_double_small_split8_0_261_276_278_304
import Theorems.hex_ff.hex_2b.Thm_Hlawka290_bridge_double_small_split8_1
import Theorems.hex_b6.hex_30.Thm_Hlawka290_bridge_interpolated_10_204_207_326_335_400
import Theorems.hex_41.hex_ec.Thm_Hlawka290_bridge_interpolated_11_17_275
import Theorems.hex_10.hex_d7.Thm_Hlawka290_bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387
import Theorems.hex_ec.hex_ed.Thm_Hlawka290_bridge_interpolated_12_50_133_203
import Theorems.hex_71.hex_bc.Thm_Hlawka290_bridge_interpolated_13_30_361
import Theorems.hex_ff.hex_66.Thm_Hlawka290_bridge_interpolated_14_195_198
import Theorems.hex_24.hex_09.Thm_Hlawka290_bridge_interpolated_18_20_375
import Theorems.hex_45.hex_91.Thm_Hlawka290_bridge_interpolated_199_232_327_331_370
import Theorems.hex_f1.hex_e8.Thm_Hlawka290_bridge_interpolated_19_35
import Theorems.hex_ca.hex_d8.Thm_Hlawka290_bridge_interpolated_22_63_86_197_200_235_324_336
import Theorems.hex_65.hex_74.Thm_Hlawka290_bridge_interpolated_23_28_205_325
import Theorems.hex_c0.hex_a7.Thm_Hlawka290_bridge_interpolated_25_60_268
import Theorems.hex_10.hex_af.Thm_Hlawka290_bridge_interpolated_26_39_236
import Theorems.hex_9e.hex_93.Thm_Hlawka290_bridge_interpolated_27_37_286
import Theorems.hex_ac.hex_83.Thm_Hlawka290_bridge_interpolated_29_38
import Theorems.hex_eb.hex_c4.Thm_Hlawka290_bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393
import Theorems.hex_23.hex_9e.Thm_Hlawka290_bridge_interpolated_323_330_334
import Theorems.hex_80.hex_74.Thm_Hlawka290_bridge_interpolated_33_57
import Theorems.hex_62.hex_b9.Thm_Hlawka290_bridge_interpolated_34_36
import Theorems.hex_08.hex_9a.Thm_Hlawka290_bridge_interpolated_40_55_196
import Theorems.hex_29.hex_4a.Thm_Hlawka290_bridge_interpolated_4_59_84_211
import Theorems.hex_ee.hex_ce.Thm_Hlawka290_bridge_interpolated_54_227
import Theorems.hex_ac.hex_2f.Thm_Hlawka290_bridge_interpolated_58_231
import Theorems.hex_9c.hex_77.Thm_Hlawka290_bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406
import Theorems.hex_a0.hex_33.Thm_Hlawka290_bridge_interpolated_9_21_243
import Theorems.hex_2f.hex_0d.Thm_Hlawka290_bridge_mixed_first_ten_00
import Theorems.hex_5e.hex_70.Thm_Hlawka290_bridge_mixed_first_ten_01
import Theorems.hex_d6.hex_99.Thm_Hlawka290_bridge_mixed_first_ten_02
import Theorems.hex_91.hex_06.Thm_Hlawka290_bridge_mixed_first_ten_03
import Theorems.hex_1b.hex_f5.Thm_Hlawka290_bridge_mixed_first_ten_04
import Theorems.hex_ad.hex_6e.Thm_Hlawka290_bridge_mixed_scoped_329_332_333_337_151d50_76d25
import Theorems.hex_c3.hex_9e.Thm_Hlawka290_bridge_mixed_scoped_329_332_333_337_153d50_77d25
import Theorems.hex_91.hex_6e.Thm_Hlawka290_bridge_mixed_scoped_329_332_333_337_3d1_151d50
import Theorems.hex_c8.hex_a9.Thm_Hlawka290_bridge_mixed_scoped_329_332_333_337_76d25_153d50
import Theorems.hex_13.hex_0b.Thm_Hlawka290_bridge_mixed_scoped_329_332_333_337_77d25_31d10
import Theorems.hex_0d.hex_2e.Thm_Hlawka290_bridge_mixed_scoped_340_343_3d1_61d20
import Theorems.hex_79.hex_85.Thm_Hlawka290_bridge_mixed_scoped_340_343_61d20_31d10
import Theorems.hex_12.hex_3c.Thm_Hlawka290_bridge_mixed_scoped_341_121d40_61d20
import Theorems.hex_75.hex_9e.Thm_Hlawka290_bridge_mixed_scoped_341_123d40_31d10
import Theorems.hex_4d.hex_8a.Thm_Hlawka290_bridge_mixed_scoped_341_3d1_121d40
import Theorems.hex_1f.hex_8e.Thm_Hlawka290_bridge_mixed_scoped_341_61d20_123d40
import Theorems.hex_22.hex_4f.Thm_Hlawka290_bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25
import Theorems.hex_35.hex_91.Thm_Hlawka290_bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25
import Theorems.hex_20.hex_8a.Thm_Hlawka290_bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50
import Theorems.hex_c2.hex_dc.Thm_Hlawka290_bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50
import Theorems.hex_02.hex_08.Thm_Hlawka290_bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10
import Theorems.hex_ec.hex_d3.Thm_Hlawka290_bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20
import Theorems.hex_91.hex_98.Thm_Hlawka290_bridge_mixed_scoped_344_345_350_351_356_357_3d1_151d50
import Theorems.hex_f6.hex_bd.Thm_Hlawka290_bridge_mixed_scoped_344_345_350_351_356_357_61d20_77d25
import Theorems.hex_ed.hex_0e.Thm_Hlawka290_bridge_mixed_scoped_344_345_350_351_356_357_77d25_31d10
import Theorems.hex_c3.hex_a6.Thm_Hlawka290_bridge_mixed_scoped_347_352_3d1_61d20
import Theorems.hex_c1.hex_9e.Thm_Hlawka290_bridge_mixed_scoped_347_352_61d20_31d10
import Theorems.hex_50.hex_c4.Thm_Hlawka290_bridge_mixed_scoped_358_366_3d1_61d20
import Theorems.hex_30.hex_b6.Thm_Hlawka290_bridge_mixed_scoped_358_366_61d20_31d10
import Theorems.hex_98.hex_99.Thm_Hlawka290_bridge_mixed_scoped_374_378_382_407_408_3d1_76d25
import Theorems.hex_5c.hex_fa.Thm_Hlawka290_bridge_mixed_scoped_374_378_382_407_408_76d25_31d10
import Theorems.hex_6a.hex_20.Thm_Hlawka290_bridge_mixed_scoped_379_383_3d1_61d20
import Theorems.hex_fb.hex_d5.Thm_Hlawka290_bridge_mixed_scoped_379_383_61d20_31d10
import Theorems.hex_e4.hex_50.Thm_Hlawka290_bridge_mixed_scoped_388_391_3d1_61d20
import Theorems.hex_a6.hex_22.Thm_Hlawka290_bridge_mixed_scoped_388_391_61d20_31d10
import Theorems.hex_4e.hex_18.Thm_Hlawka290_bridge_mixed_scoped_394_401_405_3d1_61d20
import Theorems.hex_59.hex_36.Thm_Hlawka290_bridge_mixed_scoped_394_401_405_61d20_31d10
import Theorems.hex_8d.hex_f9.Thm_Hlawka290_bridge_mixed_scoped_396_402_3d1_61d20
import Theorems.hex_a7.hex_31.Thm_Hlawka290_bridge_mixed_scoped_396_402_61d20_31d10
import Theorems.hex_d4.hex_d6.Thm_Hlawka290_bridge_mixed_scoped_397_399_3d1_61d20
import Theorems.hex_bf.hex_8b.Thm_Hlawka290_bridge_mixed_scoped_397_399_61d20_31d10
import Theorems.hex_ad.hex_84.Thm_Hlawka290_bridge_pair_103
import Theorems.hex_e5.hex_9e.Thm_Hlawka290_bridge_pair_206
import Theorems.hex_f5.hex_d1.Thm_Hlawka290_bridge_pair_208
import Theorems.hex_2b.hex_32.Thm_Hlawka290_bridge_pair_209
import Theorems.hex_e7.hex_56.Thm_Hlawka290_bridge_pair_239
import Theorems.hex_c7.hex_18.Thm_Hlawka290_bridge_pair_241
import Theorems.hex_1e.hex_61.Thm_Hlawka290_bridge_pair_248
import Theorems.hex_bf.hex_e1.Thm_Hlawka290_bridge_pair_251
import Theorems.hex_4d.hex_ef.Thm_Hlawka290_bridge_pair_257
import Theorems.hex_85.hex_8a.Thm_Hlawka290_bridge_pair_46
import Theorems.hex_0d.hex_45.Thm_Hlawka290_bridge_pair_48
import Theorems.hex_8f.hex_9e.Thm_Hlawka290_bridge_pair_51
import Theorems.hex_45.hex_6e.Thm_Hlawka290_bridge_pair_52
import Theorems.hex_22.hex_86.Thm_Hlawka290_bridge_pair_68_219
import Theorems.hex_ec.hex_9d.Thm_Hlawka290_bridge_pair_71
import Theorems.hex_d8.hex_25.Thm_Hlawka290_bridge_pair_90
import Theorems.hex_bd.hex_5b.Thm_Hlawka290_bridge_pair_95

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

section

variable (frameLower : ∀ {p : ℝ}, (29/10:ℝ) ≤ p → p ≤ 3 →
  1 < lower290K p ∧ lower290K p < cyclicConstant p ∧ 0 < lower290Q p ∧ lower290Q p < 1 ∧
    scalarEnvelope p (lower290Q p) < cyclicConstant p ∧ (34233/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1)
variable (frameBridge : ∀ {p : ℝ}, 3 ≤ p → p ≤ 31/10 →
  1 < lower300K p ∧ lower300K p < cyclicConstant p ∧ 0 < lower300Q p ∧ lower300Q p < 1 ∧
    scalarEnvelope p (lower300Q p) < cyclicConstant p ∧ ((693361/1000000:ℚ):ℝ)*(3:ℝ)^(1/p) ≤ 1)
variable (contactBridge : ∀ {p : ℝ}, 3 ≤ p → p ≤ (31/10:ℝ) →
  ∀ X : Triple, ClosedCyclicBox (6827/10000) (104073/100000) (41/50) (59/50) X →
    averageOffDiagonal X = 1 → 0 ≤ tripleDeficit p (cyclicConstant p) X)

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]













/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))











end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6












end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6







end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4


theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩











theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide



end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false




theorem row_code_surj (o : Fin 3 → Fin 3) (s : Fin 3 → Bool) (ho : Function.Bijective o) :
    ∃ a : Fin 48, (fun i => rowOrder a i) = o ∧ rowSign a = s := by
  revert o s
  decide




























































theorem normalize_pattern (a b : Fin 48) :
    goodPattern (startPattern a b) ∨
      ∃ (r : Fin 6) (i : Fin 409), moved a b r = representativePattern i :=
  Hlawka310.normalize_310_patterns a b


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000


theorem tripleDeficit_transform (p K : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Matrix3) : tripleDeficit p K (transform r c s X)=tripleDeficit p K X := by
  have form (R : Matrix3) : tripleDeficit p K R=(2*K-1)*(∑ i,lpNorm p (R i))-
      K*(∑ i,lpNorm p (pair R i))+lpNorm p (total R) := by
    rw [tripleDeficit,HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    simp only [HlawkaSchatten.tripleGap,HlawkaSchatten.pairGapSum,HlawkaSchatten.pairGap,
      total_eq,pair0,pair1,pair2,Fin.sum_univ_three]
    ring
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  have hr (i : Fin 3) : lpNorm p (transform r c s X i)=lpNorm p (X (r i)) := norm_transform p c s _
  rw [form,form,ht]
  simp only [hp,hr,Equiv.sum_comp r (fun i => lpNorm p (X i)),
    Equiv.sum_comp r (fun i => lpNorm p (pair X i))]










theorem positive_chart_eight_orders {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) :
    ∃ b : Fin 3 → Bool, o = fun i =>
      ![if b 0 then ![0,2,1] else ![0,1,2],
        if b 1 then ![1,2,0] else ![1,0,2],
        if b 2 then ![2,1,0] else ![2,0,1]] i := by
  rcases permutation_main_0 (o 0) (hY.1.permutation 0) (hY.2 0) with h₀ | h₀ <;>
    rcases permutation_main_1 (o 1) (hY.1.permutation 1) (hY.2 1) with h₁ | h₁ <;>
    rcases permutation_main_2 (o 2) (hY.1.permutation 2) (hY.2 2) with h₂ | h₂
  · exact ⟨![false,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,true],by funext i; fin_cases i <;> assumption⟩


end HlawkaSchatten.MiddlePrimal
end

section

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal







































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



include frameLower in
theorem frame290_affine_bounds {p : ℝ} (ha : (29/10:ℝ)≤p) (hb : p≤3) :
    1<lower290K p ∧ lower290K p<cyclicConstant p ∧ 0<lower290Q p ∧ lower290Q p<1 ∧
    scalarEnvelope p (lower290Q p)<cyclicConstant p ∧ (34233/50000:ℝ)*(3:ℝ)^(1/p)≤1 :=
  frameLower ha hb



end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000






private noncomputable def pairOrbitSigned (P : PairSignMatrix) (s : Fin 3 → Fin 3 → Bool) :
    PairSignMatrix := fun i j => if s i j then P i j else -P i j

private theorem pairOrbitSigned_sameAbs (P : PairSignMatrix) (s : Fin 3 → Fin 3 → Bool) :
    pairOrbitSameAbs (pairOrbitSigned P s) P := by
  intro i j
  cases h : s i j <;> simp [pairOrbitSigned,h]

private theorem pairOrbitSigned_of_sameAbs {P Q : PairSignMatrix} (h : pairOrbitSameAbs Q P) :
    ∃ s : Fin 3 → Fin 3 → Bool, pairOrbitSigned P s=Q := by
  classical
  refine ⟨fun i j => decide (P i j=Q i j),?_⟩
  funext i j
  rcases abs_eq_abs.mp (h i j) with heq | heq
  · simp [pairOrbitSigned,heq]
  · by_cases h' : P i j=Q i j
    · simp [pairOrbitSigned,h']
    · simp [pairOrbitSigned,heq]

theorem pair_orbit_exists_minimum (p C : ℝ) (P : PairSignMatrix) :
    ∃ Q : PairSignMatrix, pairOrbitSameAbs Q P ∧
      ∀ R, pairOrbitSameAbs R P → pairOrbitCost p C Q≤pairOrbitCost p C R := by
  classical
  let cost (s : Fin 3 → Fin 3 → Bool) := pairOrbitCost p C (pairOrbitSigned P s)
  obtain ⟨s,_,h⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  refine ⟨pairOrbitSigned P s,pairOrbitSigned_sameAbs P s,?_⟩
  intro R hR
  obtain ⟨t,rfl⟩ := pairOrbitSigned_of_sameAbs hR
  exact h t (Finset.mem_univ t)

private noncomputable def pairOrbitFlipRow (P : PairSignMatrix) (i : Fin 3) : PairSignMatrix :=
  fun j => if j=i then -P j else P j

private theorem pairOrbitFlipRow_sameAbs (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitSameAbs (pairOrbitFlipRow P i) P := by
  intro j k
  by_cases h : j=i
  · simp [pairOrbitFlipRow,h]
  · simp [pairOrbitFlipRow,h]

private theorem pairOrbitFlipRow_cost (p C : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitCost p C (pairOrbitFlipRow P i)-pairOrbitCost p C P =
      (C-1)*(lpNorm p (pairOrbitTotal P)-lpNorm p (pairOrbitRow P i)) := by
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have total : pairOrbitTotal (pairOrbitFlipRow P i)=pairOrbitRow P i := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row0 : pairOrbitRow (pairOrbitFlipRow P i) 0=
      if i=0 then pairOrbitTotal P else if i=1 then -pairOrbitRow P 2 else -pairOrbitRow P 1 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row1 : pairOrbitRow (pairOrbitFlipRow P i) 1=
      if i=0 then -pairOrbitRow P 2 else if i=1 then pairOrbitTotal P else -pairOrbitRow P 0 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row2 : pairOrbitRow (pairOrbitFlipRow P i) 2=
      if i=0 then -pairOrbitRow P 1 else if i=1 then -pairOrbitRow P 0 else pairOrbitTotal P := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  unfold pairOrbitCost
  rw [total,row0,row1,row2]
  rcases iCases with rfl | rfl | rfl <;> norm_num [lpNorm_neg,Fin.ext_iff] <;> ring

theorem pair_orbit_minimum_total_largest {p C : ℝ} (hC : 1<C) {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (i : Fin 3) : lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  have h := sub_nonneg.mpr (minimal _ (pairOrbitFlipRow_sameAbs P i))
  rw [pairOrbitFlipRow_cost] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hC))

private theorem pairOrbit_norm_eq {p : ℝ} {P Q : PairSignMatrix}
    (h : pairOrbitSameAbs P Q) (i : Fin 3) : lpNorm p (P i)=lpNorm p (Q i) := by
  unfold lpNorm
  simp only [Real.norm_eq_abs,h i]


/-- A genuine negative triple can be replaced by an absolute-pair sign minimum. -/
theorem physical_failure_pair_orbit {p K : ℝ} (hK : 1<K) (x y z : Fin 3 → ℝ)
    (hbad : hlawkaDeficit p K x y z<0) :
    ∃ P : PairSignMatrix, hlawkaDeficit p K (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)<0 ∧
      (∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) ∧
      ∀ i, lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  let A : PairSignMatrix := ![y+z,x+z,x+y]
  obtain ⟨P,hAbs,hmin⟩ := pair_orbit_exists_minimum p (2*K-1) A
  have hm : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q := by
    intro Q hQ
    exact hmin Q (fun i j => (hQ i j).trans (hAbs i j))
  refine ⟨P,?_,hm,pair_orbit_minimum_total_largest (by linarith only [hK]) hm⟩
  have ha0 : pairOrbitRow A 0=x := by ext j; simp [A,pairOrbitRow,pairOrbitTotal,smul_eq_mul]; ring
  have ha1 : pairOrbitRow A 1=y := by ext j; simp [A,pairOrbitRow,pairOrbitTotal,smul_eq_mul]; ring
  have ha2 : pairOrbitRow A 2=z := by ext j; simp [A,pairOrbitRow,pairOrbitTotal,smul_eq_mul]; ring
  have h := pair_orbit_cost_eq_deficit (p := p) (K := K) A
  rw [ha0,ha1,ha2] at h
  rw [pair_orbit_cost_eq_deficit,pairOrbit_norm_eq hAbs 0,pairOrbit_norm_eq hAbs 1,
    pairOrbit_norm_eq hAbs 2]
  rw [h] at hbad
  exact (sub_le_sub_right (hmin A (fun _ _ => rfl)) _).trans_lt hbad


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false








end HlawkaSchatten.DiagonalConstruction
end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false


private theorem pairOrbitMass_continuous {p : ℝ} (hp : 0<p) : Continuous (pairOrbitMass p) := by
  unfold pairOrbitMass
  exact continuous_finsetSum _ (fun i _ ↦ (continuous_lpNorm hp).comp (continuous_apply i))

private theorem pairOrbitCost_continuous {p : ℝ} (hp : 0<p) (C : ℝ) :
    Continuous (pairOrbitCost p C) := by
  have c (i : Fin 3) : Continuous (fun P : PairSignMatrix ↦ P i) := continuous_apply i
  have total : Continuous pairOrbitTotal := by
    unfold pairOrbitTotal
    have half : Continuous (fun _ : PairSignMatrix ↦ (1/2:ℝ)) := continuous_const
    exact half.smul (((c 0).add (c 1)).add (c 2))
  have row (i : Fin 3) : Continuous (fun P : PairSignMatrix ↦ lpNorm p (pairOrbitRow P i)) :=
    (continuous_lpNorm hp).comp (total.sub (c i))
  unfold pairOrbitCost
  exact (continuous_const.mul (((row 0).add (row 1)).add (row 2))).add ((continuous_lpNorm hp).comp total)


private theorem pairOrbitMass_nonneg (p : ℝ) (P : PairSignMatrix) : 0≤pairOrbitMass p P :=
  Finset.sum_nonneg (fun i _ ↦ lpNorm_nonneg p (P i))

private theorem pairOrbitMass_sameAbs {p : ℝ} {P Q : PairSignMatrix} (h : pairOrbitSameAbs Q P) :
    pairOrbitMass p Q=pairOrbitMass p P := by
  unfold pairOrbitMass
  apply Finset.sum_congr rfl
  intro i _
  unfold lpNorm
  simp only [Real.norm_eq_abs, h i]

private theorem pairOrbitMass_compact {p : ℝ} (hp : 1≤p) :
    IsCompact {P : PairSignMatrix | pairOrbitMass p P=1} := by
  have closed : IsClosed {P : PairSignMatrix | pairOrbitMass p P=1} :=
    isClosed_eq (pairOrbitMass_continuous (zero_lt_one.trans_le hp)) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (-1:PairSignMatrix)) (b := 1)) closed ?_
  intro P hP
  have coord (i j : Fin 3) : |P i j|≤1 := by
    have h := norm_apply_le_lpNorm hp (P i) j
    rw [Real.norm_eq_abs] at h
    have single : lpNorm p (P i)≤pairOrbitMass p P :=
      Finset.single_le_sum (fun l _ ↦ lpNorm_nonneg p (P l)) (Finset.mem_univ i)
    exact h.trans (single.trans_eq hP)
  exact ⟨fun i j ↦ (abs_le.mp (coord i j)).1,fun i j ↦ (abs_le.mp (coord i j)).2⟩

private theorem pairOrbitCost_nonneg {p K : ℝ} (hK : 1<K) (P : PairSignMatrix) :
    0≤pairOrbitCost p (2*K-1) P := by
  unfold pairOrbitCost
  exact add_nonneg (mul_nonneg (by linarith only [hK])
    (add_nonneg (add_nonneg (lpNorm_nonneg _ _) (lpNorm_nonneg _ _)) (lpNorm_nonneg _ _)))
    (lpNorm_nonneg _ _)

/-- A failure has a pair-mass minimizer. The ambient deficit with the optimal pair coefficient is
nonnegative everywhere and zero at this minimizer. -/
theorem exists_global_pair_minimum {p K : ℝ} (hp : 1≤p) (hK : 1<K) (x y z : Fin 3 → ℝ)
    (failure : hlawkaDeficit p K x y z<0) :
    ∃ (κ : ℝ) (P : PairSignMatrix), pairOrbitMass p P=1 ∧ κ<K ∧
      pairOrbitCost p (2*K-1) P=κ ∧
      (∀ Q,κ*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q) ∧
      (∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) ∧
      (∀ i,lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P)) := by
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨A,hA,_,_⟩ := physical_failure_pair_orbit hK x y z failure
  rw [pair_orbit_cost_eq_deficit] at hA
  have hA' : pairOrbitCost p (2*K-1) A<K*pairOrbitMass p A := by
    simpa only [pairOrbitMass,Fin.sum_univ_three,sub_neg] using hA
  have mass : 0<pairOrbitMass p A := by
    by_contra! fail
    have eq := le_antisymm fail (pairOrbitMass_nonneg p A)
    rw [eq,mul_zero] at hA'
    exact (not_lt_of_ge (pairOrbitCost_nonneg hK A)) hA'
  let u := (pairOrbitMass p A)⁻¹ • A
  have uMass : pairOrbitMass p u=1 := by
    dsimp only [u]
    rw [pairOrbitMass_smul hp₀,abs_of_nonneg (inv_nonneg.mpr mass.le),inv_mul_cancel₀ mass.ne']
  have uCost : pairOrbitCost p (2*K-1) u<K := by
    dsimp only [u]
    rw [pairOrbitCost_smul hp₀,abs_of_nonneg (inv_nonneg.mpr mass.le),inv_mul_eq_div]
    exact (div_lt_iff₀ mass).2 hA'
  obtain ⟨P,Pmass,hP⟩ := (pairOrbitMass_compact hp).exists_isMinOn
    ⟨u,uMass⟩ (pairOrbitCost_continuous hp₀ (2*K-1)).continuousOn
  have best := isMinOn_iff.mp hP
  have all (Q : PairSignMatrix) : pairOrbitCost p (2*K-1) P*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q := by
    have m := pairOrbitMass_nonneg p Q
    rcases eq_or_lt_of_le m with eq | pos
    · rw [←eq,mul_zero]
      exact pairOrbitCost_nonneg hK Q
    · have normal : pairOrbitMass p ((pairOrbitMass p Q)⁻¹ • Q)=1 := by
        rw [pairOrbitMass_smul hp₀,abs_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
      have least := best _ normal
      change pairOrbitCost p (2*K-1) P≤
        pairOrbitCost p (2*K-1) ((pairOrbitMass p Q)⁻¹ • Q) at least
      rw [pairOrbitCost_smul hp₀,abs_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_eq_div] at least
      exact (le_div_iff₀ pos).1 least
  have signMinimum (Q : PairSignMatrix) (hQ : pairOrbitSameAbs Q P) :
      pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q := by
    have le := all Q
    rwa [pairOrbitMass_sameAbs hQ,show pairOrbitMass p P=1 from Pmass,mul_one] at le
  exact ⟨_,P,Pmass,(best u uMass).trans_lt uCost,rfl,all,signMinimum,
    pair_orbit_minimum_total_largest (by linarith only [hK]) signMinimum⟩




end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false






end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem pairOrbitTotal_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (P : PairSignMatrix) :
    pairOrbitTotal (transform r c s P)=fun j => signValue (s j)*pairOrbitTotal P (c j) := by
  ext j
  have h := Equiv.sum_comp r (fun i => P i (c j))
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at h
  simp only [pairOrbitTotal,transform,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [←mul_add,←mul_add,h]
  ring

theorem pairOrbitRow_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (P : PairSignMatrix) :
    pairOrbitRow (transform r c s P)=transform r c s (pairOrbitRow P) := by
  ext i j
  simp only [pairOrbitRow,pairOrbitTotal_transform,transform,Pi.sub_apply]
  ring

theorem pairOrbitCost_transform (p C : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (P : PairSignMatrix) : pairOrbitCost p C (transform r c s P)=pairOrbitCost p C P := by
  have hRow (i : Fin 3) : lpNorm p (transform r c s (pairOrbitRow P) i)=lpNorm p (pairOrbitRow P (r i)) :=
    norm_transform p c s _
  have h := Equiv.sum_comp r (fun i => lpNorm p (pairOrbitRow P i))
  simp only [Fin.sum_univ_three] at h
  simp only [pairOrbitCost,pairOrbitRow_transform,pairOrbitTotal_transform,hRow,norm_transform]
  rw [h]




end HlawkaSchatten.MiddlePrimal
end

section
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the original LICENSE.
Adapted from savarin/hlawka-schatten at commit 79aa498bfcf7b22bd91d771fb32ec278e2d4704b.
The source proof bodies are in Basic, WeightedConvex, ScalarBregman,
ScalarBounds, and ScalarEnvelope. This local namespace keeps the public
declaration mirrors intact.
-/

open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.StockEnvelope

section Norm
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]










end Norm


private theorem weighted_jensen {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (x y : ℝ) :
    (a + b) * f ((a * x + b * y) / (a + b)) ≤ a * f x + b * f y := by
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ y)
    (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (show a / (a + b) + b / (a + b) = 1 by field_simp)
  simp only [smul_eq_mul] at h
  have he : a / (a + b) * x + b / (a + b) * y =
      (a * x + b * y) / (a + b) := by ring
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left h hab.le
  have h1 : (a + b) * (a / (a + b)) = a := mul_div_cancel₀ a hab.ne'
  have h2 : (a + b) * (b / (a + b)) = b := mul_div_cancel₀ b hab.ne'
  simpa only [mul_add, ← mul_assoc, h1, h2] using hm

private theorem convex_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x z u : ℝ} (hxz : x < z) (hxu : x ≤ u) (huz : u ≤ z) :
    (z - x) * f u ≤ (z - u) * f x + (u - x) * f z := by
  have h := weighted_jensen hf (sub_nonneg.mpr huz) (sub_nonneg.mpr hxu)
    (by linarith : 0 < (z - u) + (u - x)) x z
  have he : ((z - u) * x + (u - x) * z) / ((z - u) + (u - x)) = u := by
    apply (div_eq_iff (by linarith : (z - u) + (u - x) ≠ 0)).mpr
    ring
  rw [he] at h
  convert h using 1
  ring

private theorem two_chords {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x z u v A B a b : ℝ} (hxz : x < z)
    (hxu : x ≤ u) (huz : u ≤ z) (hxv : x ≤ v) (hvz : v ≤ z)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmass : A + B = a + b) (hmoment : A * u + B * v = a * x + b * z) :
    A * f u + B * f v ≤ a * f x + b * f z := by
  have hu := mul_le_mul_of_nonneg_left (convex_chord hf hxz hxu huz) hA
  have hv := mul_le_mul_of_nonneg_left (convex_chord hf hxz hxv hvz) hB
  have hleft : A * (z - u) + B * (z - v) = (z - x) * a := by
    linear_combination z * hmass - hmoment
  have hright : A * (u - x) + B * (v - x) = (z - x) * b := by
    linear_combination hmoment - x * hmass
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hxz)).mp
  calc
    (z - x) * (A * f u + B * f v) ≤
        (A * (z - u) + B * (z - v)) * f x +
          (A * (u - x) + B * (v - x)) * f z := by nlinarith
    _ = (z - x) * (a * f x + b * f z) := by rw [hleft, hright]; ring



private theorem weighted_convex_ordered {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hxy : x ≤ y) (hyz : y ≤ z) :
    weightedPairs f a b c x y z ≤ weightedTotal f a b c x y z := by
  have hab : 0 < a + b := add_pos ha hb
  have hac : 0 < a + c := add_pos ha hc
  have hbc : 0 < b + c := add_pos hb hc
  have hS : 0 < a + b + c := add_pos hab hc
  let m := (a * x + b * y + c * z) / (a + b + c)
  have hm : (a + b + c) * m = a * x + b * y + c * z := by
    dsimp [m]
    field_simp
  have hxz := hxy.trans hyz
  rcases eq_or_lt_of_le hxz with heq | hlt
  · have hyeq : y = z := le_antisymm hyz (heq ▸ hxy)
    subst x
    subst y
    have hmean (A B : ℝ) (hAB : 0 < A + B) :
        (A * z + B * z) / (A + B) = z := by
      apply (div_eq_iff hAB.ne').mpr
      ring
    simp only [weightedPairs, weightedTotal, hmean a b hab, hmean a c hac,
      hmean b c hbc]
    have hall : (a * z + b * z + c * z) / (a + b + c) = z := by
      apply (div_eq_iff hS.ne').mpr
      ring
    rw [hall]
    ring_nf
    rfl
  have hxm : x < m := by
    apply (lt_div_iff₀ hS).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hxy), mul_pos hc (sub_pos.mpr hlt)]
  have hmz : m < z := by
    apply (div_lt_iff₀ hS).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hyz), mul_pos ha (sub_pos.mpr hlt)]
  by_cases hym : y ≤ m
  · have hmv : m ≤ (a * x + c * z) / (a + c) := by
      apply (le_div_iff₀ hac).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hym)]
    have hvz : (a * x + c * z) / (a + c) ≤ z := by
      apply (div_le_iff₀ hac).mpr
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxz)]
    have hmw : m ≤ (b * y + c * z) / (b + c) := by
      apply (le_div_iff₀ hbc).mpr
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxm.le)]
    have hwz : (b * y + c * z) / (b + c) ≤ z := by
      apply (div_le_iff₀ hbc).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hyz)]
    have htwo := two_chords hf hmz hmv hvz hmw hwz hac.le hbc.le
      (show (a + c) + (b + c) = (a + b + c) + c by ring)
      (show (a + c) * ((a * x + c * z) / (a + c)) +
        (b + c) * ((b * y + c * z) / (b + c)) =
          (a + b + c) * m + c * z by
        rw [mul_div_cancel₀ _ hac.ne', mul_div_cancel₀ _ hbc.ne', hm]
        ring)
    have hone := weighted_jensen hf ha.le hb.le hab x y
    dsimp only [weightedPairs, weightedTotal]
    change _ ≤ a * f x + b * f y + c * f z + (a + b + c) * f m
    linarith
  · have hmy : m ≤ y := le_of_not_ge hym
    have hxu : x ≤ (a * x + b * y) / (a + b) := by
      apply (le_div_iff₀ hab).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hxy)]
    have hum : (a * x + b * y) / (a + b) ≤ m := by
      apply (div_le_iff₀ hab).mpr
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hmz.le)]
    have hxv : x ≤ (a * x + c * z) / (a + c) := by
      apply (le_div_iff₀ hac).mpr
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hxz)]
    have hvm : (a * x + c * z) / (a + c) ≤ m := by
      apply (div_le_iff₀ hac).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hmy)]
    have htwo := two_chords hf hxm hxu hum hxv hvm hab.le hac.le
      (show (a + b) + (a + c) = a + (a + b + c) by ring)
      (show (a + b) * ((a * x + b * y) / (a + b)) +
        (a + c) * ((a * x + c * z) / (a + c)) =
          a * x + (a + b + c) * m by
        rw [mul_div_cancel₀ _ hab.ne', mul_div_cancel₀ _ hac.ne', hm]
        ring)
    have hone := weighted_jensen hf hb.le hc.le hbc y z
    dsimp only [weightedPairs, weightedTotal]
    change _ ≤ a * f x + b * f y + c * f z + (a + b + c) * f m
    linarith

private theorem weightedPairs_swap12 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedPairs f a b c x y z = weightedPairs f b a c y x z := by
  unfold weightedPairs
  ac_rfl

private theorem weightedPairs_swap23 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedPairs f a b c x y z = weightedPairs f a c b x z y := by
  unfold weightedPairs
  ac_rfl

private theorem weightedTotal_swap12 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedTotal f a b c x y z = weightedTotal f b a c y x z := by
  unfold weightedTotal
  ac_rfl

private theorem weightedTotal_swap23 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedTotal f a b c x y z = weightedTotal f a c b x z y := by
  unfold weightedTotal
  ac_rfl


section Weighted



variable {ι : Type*} [Fintype ι]




end Weighted








end HlawkaSchatten.MiddlePrimal.StockEnvelope

end

section

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem normalized_failure_total_lt_q_stock {p K q : ℝ} {ι : Type*} [Fintype ι]
    (hp : 1<p) (hK : 1≤K) (hq₀ : 0<q) (hq₁ : q<1)
    (hEnvelope : scalarEnvelope p q<K) (x y z : ι→ℝ)
    (hS : lpNorm p x+lpNorm p y+lpNorm p z=1)
    (hf : hlawkaDeficit p K x y z<0) : lpNorm p (x+y+z)<q := by
  have hp₀ := zero_lt_one.trans hp
  have hK₀ : 0≤K := zero_le_one.trans hK
  obtain ⟨hx,hy,hz⟩ := Failure.failure_ne_zero hp.le hK x y z hf
  have hT₀ := StockEnvelope.lpNorm_nonneg p (x+y+z)
  have hT₁ := Failure.normalized_failure_total_lt_one hp.le hK₀ x y z hS hf
  have hP := StockEnvelope.normalized_pair_sum_le hp x y z hx hy hz hS
  have hden := StockEnvelope.scalarEnvelope_denominator_pos hp₀ hT₀ hT₁
  have hgap : 2*(1-scalarEnvelopeRoot p (lpNorm p (x+y+z)))≤pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum,pairGap]
    linarith only [hS,hP]
  have hf' := hf
  rw [hlawkaDeficit_eq,tripleGap,hS] at hf'
  have pay := mul_le_mul_of_nonneg_left hgap hK₀
  have hratio : K<scalarEnvelope p (lpNorm p (x+y+z)) := by
    unfold scalarEnvelope
    apply (lt_div_iff₀ hden).mpr
    linarith only [pay,hf']
  by_contra! fail
  have comp := StockEnvelope.antitoneOn_scalarEnvelope hp.le
    (show q∈Set.Ico 0 1 from ⟨hq₀.le,hq₁⟩)
    (show lpNorm p (x+y+z)∈Set.Ico 0 1 from ⟨hT₀,hT₁⟩) fail
  linarith only [hratio,comp,hEnvelope]




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem pairOrbitMass_transform (p : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (P : PairSignMatrix) : pairOrbitMass p (transform r c s P)=pairOrbitMass p P := by
  unfold pairOrbitMass
  calc
    _=∑ i,lpNorm p (P (r i)) := Finset.sum_congr rfl (fun i _ ↦ norm_transform p c s (P (r i)))
    _=_ := Equiv.sum_comp r (fun i : Fin 3 ↦ lpNorm p (P i))

theorem pairOrbit_minimum_transform {p K κ : ℝ} {P : PairSignMatrix}
    (cost : pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    pairOrbitCost p (2*K-1) (transform r c s P)=κ*pairOrbitMass p (transform r c s P) := by
  rw [pairOrbitCost_transform,pairOrbitMass_transform,cost]

theorem exists_normalized_global_pair_minimum {p K : ℝ} (hp : 1<p) (hK : 1<K)
    (x y z : Fin 3 → ℝ) (failure : hlawkaDeficit p K x y z<0) :
    ∃ (κ : ℝ) (P : PairSignMatrix), κ<K ∧ 0<pairOrbitMass p P ∧
      (∑ i,lpNorm p (pairOrbitRow P i))=3 ∧
      tripleDeficit p K (pairOrbitRow P)<0 ∧
      pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P ∧
      (∀ Q,κ*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q) ∧
      (∀ i,lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P)) := by
  obtain ⟨κ,P,mass,smaller,cost,hGlobal,_,largest⟩ := exists_global_pair_minimum hp.le hK x y z failure
  have hp₀ := zero_lt_one.trans hp
  have mass_expansion (A : PairSignMatrix) :
      pairOrbitMass p A=lpNorm p (A 0)+lpNorm p (A 1)+lpNorm p (A 2) := by
    simp only [pairOrbitMass,Fin.sum_univ_three]
  have negative : hlawkaDeficit p K (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)<0 := by
    rw [pair_orbit_cost_eq_deficit,cost,←mass_expansion,mass,mul_one]
    exact sub_neg.mpr smaller
  let S := ∑ i, lpNorm p (pairOrbitRow P i)
  have hS : 0<S := by
    by_contra! fail
    have vanish (i : Fin 3) : pairOrbitRow P i=0 := by
      by_contra nonzero
      exact not_lt_of_ge ((Finset.single_le_sum
        (f := fun j => lpNorm p (pairOrbitRow P j))
        (fun j _ => lpNorm_nonneg p (pairOrbitRow P j)) (Finset.mem_univ i)).trans fail) (lpNorm_pos hp₀ nonzero)
    simpa only [vanish,hlawkaDeficit,zero_add,lpNorm_zero hp₀,mul_zero,sub_zero,lt_self_iff_false] using negative
  let c := (3:ℝ)/S
  have hc : 0<c := div_pos (by norm_num) hS
  let R := c • P
  have positive : 0<pairOrbitMass p R := by
    dsimp only [R]
    rw [pairOrbitMass_smul hp₀,abs_of_pos hc,mass,mul_one]
    exact hc
  have sum : (∑ i,lpNorm p (pairOrbitRow R i))=3 := by
    dsimp only [R]
    simp only [pairOrbitRow_smul,lpNorm_smul hp₀,abs_of_pos hc,←Finset.mul_sum]
    change c*S=3
    dsimp only [c]
    field_simp [hS.ne']
  have equality : pairOrbitCost p (2*K-1) R=κ*pairOrbitMass p R := by
    dsimp only [R]
    rw [pairOrbitCost_smul hp₀,pairOrbitMass_smul hp₀,cost,mass,mul_one,mul_comm]
  refine ⟨κ,R,smaller,positive,sum,?_,equality,hGlobal,?_⟩
  · change hlawkaDeficit p K (pairOrbitRow R 0) (pairOrbitRow R 1) (pairOrbitRow R 2)<0
    rw [pair_orbit_cost_eq_deficit,equality,←mass_expansion]
    exact sub_neg.mpr (mul_lt_mul_of_pos_right smaller positive)
  · intro i
    dsimp only [R]
    rw [pairOrbitRow_smul,pairOrbitTotal_smul,lpNorm_smul hp₀,lpNorm_smul hp₀]
    exact mul_le_mul_of_nonneg_left (largest i) (abs_nonneg _)

theorem exists_ordered_global_pair_minimum {p K k q d : ℝ} (hp : 1<p) (hK : 1<K) (hk : k≤K)
    (hq₀ : 0<q) (hq₁ : q<1) (hEnv : scalarEnvelope p q<K)
    (hd : 0≤d) (hD : d*(3:ℝ)^(1/p)≤1) (x y z : Fin 3 → ℝ)
    (hFail : hlawkaDeficit p K x y z<0) :
    ∃ (κ : ℝ) (P : PairSignMatrix) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool),
      κ<K ∧ 0<pairOrbitMass p P ∧ OrderedChart p k (3*q) d (pairOrbitRow P) o s ∧
      tripleDeficit p K (pairOrbitRow P)<0 ∧ pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P ∧
      ∀ Q,κ*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q := by
  obtain ⟨κ,P,smaller,positive,sum,negative,equality,hGlobal,largest⟩ :=
    exists_normalized_global_pair_minimum hp hK x y z hFail
  let X := pairOrbitRow P
  have cap := total_cap_of_normalized_failure_stock hp hK.le hq₀ hq₁ hEnv (X := X) sum negative
  have total : 1≤lpNorm p (pairOrbitTotal P) := by
    have H := add_le_add (add_le_add (largest 0) (largest 1)) (largest 2)
    rw [Fin.sum_univ_three] at sum
    linarith only [H,sum]
  have traded : K*pairGapSum (lpNorm p) (X 0) (X 1) (X 2)+lpNorm p (X 0+X 1+X 2)<3 := by
    have n := negative
    change hlawkaDeficit p K (X 0) (X 1) (X 2)<0 at n
    have sum3 : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
      simpa only [X,Fin.sum_univ_three] using sum
    rw [hlawkaDeficit_eq,tripleGap,sum3] at n
    linarith only [n]
  have frame : RawFrame p k (3*q) X := by
    refine ⟨sum,?_,?_,cap,?_⟩
    · rw [show HlawkaSchatten.DiagonalCutoff6.total X=pairOrbitTotal P from pairOrbit_total_eq P]
      exact largest
    · rw [show HlawkaSchatten.DiagonalCutoff6.total X=pairOrbitTotal P from pairOrbit_total_eq P]
      exact total
    · rw [Fin.sum_univ_three,total_eq,pair0,pair1,pair2]
      have weak := mul_le_mul_of_nonneg_right hk (pairGapSum_nonneg hp.le (X 0) (X 1) (X 2))
      have gap : k*pairGapSum (lpNorm p) (X 0) (X 1) (X 2)+lpNorm p (X 0+X 1+X 2)<3 := by
        linarith only [weak,traded]
      have sum3 : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
        simpa only [X,Fin.sum_univ_three] using sum
      dsimp only [pairGapSum,pairGap] at gap
      nlinarith only [gap,congrArg (fun s : ℝ => k*s) sum3]
  obtain ⟨o,s,chart⟩ := exists_ordered_chart (zero_lt_one.trans hp) hd hD X frame
  exact ⟨κ,P,o,s,smaller,positive,chart,negative,equality,hGlobal⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

open scoped BigOperators



set_option autoImplicit false

include frameBridge in
theorem frame300_affine_bounds {p : ℝ} (hL : 3≤p) (hU : p≤31/10) :
    1<lower300K p ∧ lower300K p<cyclicConstant p ∧ 0<lower300Q p ∧ lower300Q p<1 ∧
    scalarEnvelope p (lower300Q p)<cyclicConstant p ∧ ((693361/1000000:ℚ):ℝ)*(3:ℝ)^(1/p)≤1 :=
  frameBridge hL hU




end HlawkaSchatten.MiddlePrimal
end

section

open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

include contactBridge in
theorem moving300TubeExact {p : ℝ} (ha : 3≤p) (hb : p≤(31/10:ℝ))
    (X : Triple) (box : ClosedCyclicBox (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) X)
    (mean : averageOffDiagonal X=1) : 0≤tripleDeficit p (cyclicConstant p) X :=
  contactBridge ha hb X box mean


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal


theorem deficit_nonnegative_of_relative_strong_mean_box {p K m strong ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0 < m) (hs : 0<averageOffDiagonal Y)
    (hDiag : ∀ i, -u*averageOffDiagonal Y ≤ m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y ≤ m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (hStrong : m*averageDiagonal Y≤ -strong*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      averageDiagonal X≤ -strong → 0≤tripleDeficit p K X) :
    0≤tripleDeficit p K Y := by
  let c := m / averageOffDiagonal Y
  have hc : 0<c := div_pos hm hs
  have hY : ClosedCyclicBox ell u v w (c • Y) := by
    intro i j
    have coord : (c • Y) i j = (m*Y i j)/averageOffDiagonal Y := by
      simp only [Pi.smul_apply,smul_eq_mul,c]
      ring
    rw [coord]
    by_cases he : i=j
    · subst j
      simp only [if_pos rfl, dif_pos rfl]
      exact ⟨(le_div_iff₀ hs).2 (hDiag i).1,(div_le_iff₀ hs).2 (hDiag i).2⟩
    · simp only [if_neg he]
      exact ⟨(le_div_iff₀ hs).2 (hOff i j he).1,(div_le_iff₀ hs).2 (hOff i j he).2⟩
  have hMean : averageOffDiagonal (c • Y)=m := by
    have he : averageOffDiagonal (c • Y)=c*averageOffDiagonal Y := by
      simp only [averageOffDiagonal,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    dsimp only [c]
    field_simp
  have hNormalizedStrong : averageDiagonal (c • Y)≤ -strong := by
    have he : averageDiagonal (c • Y)=(m*averageDiagonal Y)/averageOffDiagonal Y := by
      simp only [averageDiagonal,Pi.smul_apply,smul_eq_mul,c]
      ring
    rw [he]
    exact (div_le_iff₀ hs).2 hStrong
  have H := box (c • Y) hY hMean hNormalizedStrong
  simp only [tripleDeficit,Pi.smul_apply,HlawkaSchatten.DiagonalFailureBundle.Failure.hlawkaDeficit_smul hp,
    abs_of_pos hc] at H
  exact nonneg_of_mul_nonneg_right H hc



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

theorem deficit_nonnegative_of_normalized_relative_box {p K m ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0 < m) (hs : 0<averageOffDiagonal Y)
    (hDiag : ∀ i, -u*averageOffDiagonal Y ≤ m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y ≤ m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p K X) : 0≤tripleDeficit p K Y := by
  have mean : m*averageDiagonal Y≤ -ell*averageOffDiagonal Y := by
    unfold averageDiagonal
    linarith only [(hDiag 0).2, (hDiag 1).2, (hDiag 2).2]
  exact deficit_nonnegative_of_relative_strong_mean_box hp hm hs hDiag hOff mean
    (fun X hX hMean _ => box X hX hMean)

theorem deficit_nonnegative_of_normalized_relative_box_of_ne_zero {p K m ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0 < m) (hw : v<w) (hY : Y≠0)
    (hDiag : ∀ i, -u*averageOffDiagonal Y ≤ m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y ≤ m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p K X) : 0≤tripleDeficit p K Y := by
  have h01 := hOff 0 1 (by decide)
  have hProd : 0≤(w-v)*averageOffDiagonal Y := by linarith only [h01.1,h01.2]
  have hs : 0≤averageOffDiagonal Y := nonneg_of_mul_nonneg_right hProd (sub_pos.mpr hw)
  have hpos : 0<averageOffDiagonal Y := by
    refine lt_of_le_of_ne hs fun heq => hY ?_
    have zeroMean : averageOffDiagonal Y=0 := heq.symm
    ext i j
    change Y i j=0
    by_cases hij : i=j
    · subst j
      have H := hDiag i
      simp only [zeroMean,mul_zero] at H
      exact (mul_eq_zero.mp (le_antisymm H.2 H.1)).resolve_left hm.ne'
    · have H := hOff i j hij
      simp only [zeroMean,mul_zero] at H
      exact (mul_eq_zero.mp (le_antisymm H.2 H.1)).resolve_left hm.ne'
  exact deficit_nonnegative_of_normalized_relative_box hp hm hpos hDiag hOff box



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private def orderBits (b : Fin 3 → Bool) : Fin 3 → Fin 3 → Fin 3 :=
  ![if b 0 then ![0,2,1] else ![0,1,2],
    if b 1 then ![1,2,0] else ![1,0,2],
    if b 2 then ![2,1,0] else ![2,0,1]]

private theorem orderBits_representative (b : Fin 3 → Bool) :
    ∃ r : Fin 6, ∃ c : Bool,
      (fun i j => (permutation3 r).symm (orderBits b (permutation3 r i) j))=positive310Order c := by
  revert b
  decide +kernel

/-- Every positive ordering is a simultaneous relabeling of one of the two checked classes. -/
theorem positive310Order_representative {p k A d : ℝ} {Y : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} (chart : PositiveOrdered p k A d Y o) :
    ∃ (r : Equiv.Perm (Fin 3)) (c : Bool),
      PositiveOrdered p k A d (transform r r (fun _ => true) Y) (positive310Order c) := by
  obtain ⟨b,eq⟩ := positive_chart_eight_orders chart
  change o=orderBits b at eq
  obtain ⟨r,c,move⟩ := orderBits_representative b
  have checked := positive_chart_conjugate chart (permutation3 r)
  rw [eq,move] at checked
  exact ⟨permutation3 r,c,checked⟩




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


theorem relative310Box_conjugate_iff {m ell u v w : ℝ} (Y : Matrix3) (r : Equiv.Perm (Fin 3)) :
    RelativeCyclicBox m ell u v w (transform r r (fun _ => true) Y) ↔ RelativeCyclicBox m ell u v w Y := by
  constructor
  · intro bounds i j
    have H := bounds (r.symm i) (r.symm j)
    simpa only [transform,signValue,if_true,one_mul,Equiv.apply_symm_apply,r.symm.injective.eq_iff,
      averageOffDiagonal_transform] using H
  · intro bounds i j
    have H := bounds (r i) (r j)
    simpa only [transform,signValue,if_true,one_mul,r.injective.eq_iff,
      averageOffDiagonal_transform] using H


theorem relative310Box.sound {p K m ell u v w : ℝ} {Y : Matrix3} (hp : 0<p) (hm : 0 < m) (hw : v<w)
    (hY : Y≠0) (bound : RelativeCyclicBox m ell u v w Y)
    (finish : ∀ X : Triple,ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p K X) : 0≤tripleDeficit p K Y := by
  refine deficit_nonnegative_of_normalized_relative_box_of_ne_zero hp hm hw hY ?_ ?_ finish
  · intro i
    simpa only [if_true] using bound i i
  · intro i j neq
    simpa only [if_neg neq] using bound i j


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000



private theorem GlobalPairFailure.transform {p K κ : ℝ} {P : PairSignMatrix}
    (failure : GlobalPairFailure p K κ P) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    GlobalPairFailure p K κ (transform r c s P) := by
  refine ⟨?_, ?_, pairOrbit_minimum_transform failure.cost r c s, failure.minimum⟩
  · simpa only [pairOrbitMass_transform] using failure.mass
  · simpa only [pairOrbitRow_transform, tripleDeficit_transform] using failure.negative

private theorem global_pair_failure_representative {p K κ k A d : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d (pairOrbitRow P) orders signs)
    (failure : GlobalPairFailure p K κ P) :
    (∃ R o, PositiveOrdered p k A d (pairOrbitRow R) o ∧ GlobalPairFailure p K κ R) ∨
      ∃ (i : Fin 409) (R : PairSignMatrix), GlobalPairFailure p K κ R ∧
        OrderedChart p k A d (pairOrbitRow R) (representativePattern i).1 (representativePattern i).2 := by
  let e := Equiv.refl (Fin 3)
  let c := Equiv.ofBijective (orders 0) (chart.permutation 0)
  let s (j : Fin 3) := signs 0 (c j)
  let U := transform e c s P
  let o (i j : Fin 3) := c.symm (orders i j)
  let g (i j : Fin 3) := signs i (c j) == s j
  have hU : OrderedChart p k A d (pairOrbitRow U) o g := by
    change OrderedChart p k A d (pairOrbitRow (transform e c s P)) o g
    rw [pairOrbitRow_transform]
    exact orderedChart_transform chart e c s
  have initial := failure.transform e c s
  have ho₀ (j : Fin 3) : o 0 j=j := c.symm_apply_apply j
  have hg₀ (j : Fin 3) : g 0 j=true := by simp [g,s]
  obtain ⟨a,ho₁,hg₁⟩ := row_code_surj (o 1) (g 1) (hU.permutation 1)
  obtain ⟨b,ho₂,hg₂⟩ := row_code_surj (o 2) (g 2) (hU.permutation 2)
  have hor : o=(startPattern a b).1 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowOrder,permutation3] using ho₀ j
    · exact congrFun ho₁.symm j
    · exact congrFun ho₂.symm j
  have hsign : g=(startPattern a b).2 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowSign] using hg₀ j
    · exact congrFun hg₁.symm j
    · exact congrFun hg₂.symm j
  rcases normalize_pattern a b with good | ⟨r,i,hr⟩
  · have hg (i j : Fin 3) : g i j=true := by rw [hsign]; exact good.2 i j
    have hi : Function.Injective (fun i => o i 0) := by rw [hor]; exact good.1
    let c' := Equiv.ofBijective (fun i => o i 0) hi.bijective_of_finite
    let o' (i j : Fin 3) := c'.symm (o i j)
    let R := transform e c' (fun _ => true) U
    left
    refine ⟨R,o',⟨?_,fun i => c'.symm_apply_apply i⟩,initial.transform e c' (fun _ => true)⟩
    change OrderedChart p k A d (pairOrbitRow (transform e c' (fun _ => true) U)) o' (fun _ _ => true)
    rw [pairOrbitRow_transform]
    simpa only [e,o',Equiv.refl_apply,hg,beq_self_eq_true] using orderedChart_transform hU e c' (fun _ => true)
  · let r' := permutation3 r
    let c' := rowOrder (![0,a,b] (r' 0))
    let s' (j : Fin 3) := (startPattern a b).2 (r' 0) (c' j)
    let R := transform r' c' s' U
    have h : OrderedChart p k A d (pairOrbitRow U) (startPattern a b).1 (startPattern a b).2 := by
      rwa [←hor,←hsign]
    have movedChart : OrderedChart p k A d (transform r' c' s' (pairOrbitRow U))
        (moved a b r).1 (moved a b r).2 := orderedChart_transform h r' c' s'
    right
    refine ⟨i,R,initial.transform r' c' s',?_⟩
    change OrderedChart p k A d (pairOrbitRow (transform r' c' s' U)) _ _
    rwa [pairOrbitRow_transform,←hr]

theorem real_three_of_global_pair_certificates {p k q d ell u v w : ℝ}
    (hp : 1<p) (hk : 1<k) (hkK : k≤cyclicConstant p) (hq₀ : 0<q) (hq₁ : q<1)
    (hEnv : scalarEnvelope p q<cyclicConstant p) (hd : 0≤d) (hdRoot : d*(3:ℝ)^(1/p)≤1)
    (hw : v<w)
    (adverse : ∀ (i : Fin 409) (κ : ℝ) (P : PairSignMatrix), κ<cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      OrderedChart p k (3*q) d (pairOrbitRow P) (representativePattern i).1
        (representativePattern i).2 → False)
    (localize : ∀ (κ : ℝ) (P : PairSignMatrix) (o : Fin 3 → Fin 3 → Fin 3), κ<cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P → PositiveOrdered p k (3*q) d (pairOrbitRow P) o →
      RelativeCyclicBox 1 ell u v w (pairOrbitRow P))
    (contact : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=1 →
      0≤tripleDeficit p (cyclicConstant p) X) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro x y z
  by_contra! failure
  have negative : hlawkaDeficit p (cyclicConstant p) x y z<0 := by
    rw [hlawkaDeficit_eq]
    exact sub_neg.mpr failure
  obtain ⟨κ,P,o,s,hκ,mass,chart,fail,cost,minimum⟩ :=
    exists_ordered_global_pair_minimum hp (hk.trans_le hkK) hkK hq₀ hq₁ hEnv hd hdRoot x y z negative
  rcases global_pair_failure_representative chart ⟨mass,fail,cost,minimum⟩ with good | bad
  · obtain ⟨R,o',positive,state⟩ := good
    have nonzero : pairOrbitRow R ≠ 0 := by
      intro eq
      have sum := positive.1.raw.sum
      simp [eq,lpNorm_zero (zero_lt_one.trans hp)] at sum
    exact not_lt_of_ge (relative310Box.sound (zero_lt_one.trans hp) zero_lt_one hw nonzero
      (localize κ R o' hκ state positive) contact) state.negative
  · obtain ⟨i,R,state,ordered⟩ := bad
    exact adverse i κ R hκ state ordered

theorem stationary_positive_box_of_canonical {p K κ k A d m ell u v w : ℝ}
    {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3}
    (chart : PositiveOrdered p k A d (pairOrbitRow P) o)
    (state : GlobalPairFailure p K κ P)
    (localize : ∀ c R, GlobalPairFailure p K κ R →
      PositiveOrdered p k A d (pairOrbitRow R) (positive310Order c) →
      RelativeCyclicBox m ell u v w (pairOrbitRow R)) :
    RelativeCyclicBox m ell u v w (pairOrbitRow P) := by
  obtain ⟨r,c,transformed⟩ := positive310Order_representative chart
  let R := transform r r (fun _ ↦ true) P
  have canonical : PositiveOrdered p k A d (pairOrbitRow R) (positive310Order c) := by
    dsimp only [R]
    rwa [pairOrbitRow_transform]
  have box := localize c R (state.transform r r (fun _ ↦ true)) canonical
  change RelativeCyclicBox m ell u v w (pairOrbitRow (transform r r (fun _ ↦ true) P)) at box
  rw [pairOrbitRow_transform] at box
  exact (relative310Box_conjugate_iff (pairOrbitRow P) r).1 box




include frameBridge contactBridge in
theorem real_three_300_of_global_pair_certificates {p : ℝ} (hL : 3≤p) (hU : p≤31/10)
    (adverse : ∀ (i : Fin 409) (κ : ℝ) (P : PairSignMatrix), κ<cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P)
        (representativePattern i).1 (representativePattern i).2 → False)
    (localize : ∀ (cyclic : Bool) (κ : ℝ) (P : PairSignMatrix), κ<cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      PositiveOrdered p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P)
        (positive310Order cyclic) →
      RelativeCyclicBox 1 (6827/10000) (104073/100000) (41/50) (59/50) (pairOrbitRow P)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  obtain ⟨hk,hK,hq₀,hq₁,hEnv,hdRoot⟩ := frame300_affine_bounds frameBridge hL hU
  have hdRoot' : (693361/1000000:ℝ)*(3:ℝ)^(1/p)≤1 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hdRoot
  exact real_three_of_global_pair_certificates (by linarith only [hL]) hk hK.le hq₀ hq₁ hEnv
    (by norm_num) hdRoot' (by norm_num) adverse
    (fun κ _ _ hκ state chart ↦ stationary_positive_box_of_canonical chart state
      (fun c R ↦ localize c κ R hκ)) (moving300TubeExact contactBridge hL hU)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

include frameLower in
theorem real_three_290_of_global_pair_certificates {p : ℝ} (hL : (29/10:ℝ)≤p) (hU : p≤3)
    (adverse : ∀ (i : Fin 409) (κ : ℝ) (P : PairSignMatrix), κ<cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      OrderedChart p (lower290K p) (3*lower290Q p) (34233/50000) (pairOrbitRow P)
        (representativePattern i).1 (representativePattern i).2 → False)
    (localize : ∀ (cyclic : Bool) (κ : ℝ) (P : PairSignMatrix), κ<cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      PositiveOrdered p (lower290K p) (3*lower290Q p) (34233/50000) (pairOrbitRow P)
        (positive310Order cyclic) →
      RelativeCyclicBox 1 (71339/100000) (4271/4000) (41/50) (59/50) (pairOrbitRow P))
    (contact : ∀ X : Triple, ClosedCyclicBox (71339/100000) (4271/4000) (41/50) (59/50) X →
      averageOffDiagonal X=1 → 0≤tripleDeficit p (cyclicConstant p) X) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  obtain ⟨hk,hK,hq₀,hq₁,hEnv,hdRoot⟩ := frame290_affine_bounds frameLower hL hU
  exact real_three_of_global_pair_certificates (by linarith only [hL]) hk hK.le hq₀ hq₁ hEnv
    (by norm_num) hdRoot (by norm_num) adverse
    (fun κ _ _ hκ state chart ↦ stationary_positive_box_of_canonical chart state
      (fun c R ↦ localize c κ R hκ)) contact


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

include frameLower frameBridge contactBridge in
theorem real_three_290_to_310_of_certificates
    (lowerAdverse : ∀ p : ℝ, (29/10 : ℝ) ≤ p → p ≤ 3 →
      ∀ (i : Fin 409) (κ : ℝ) (P : PairSignMatrix), κ < cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      OrderedChart p (lower290K p) (3*lower290Q p) (34233/50000) (pairOrbitRow P)
        (representativePattern i).1 (representativePattern i).2 → False)
    (upperAdverse : ∀ p : ℝ, 3 ≤ p → p ≤ 31/10 →
      ∀ (i : Fin 409) (κ : ℝ) (P : PairSignMatrix), κ < cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P)
        (representativePattern i).1 (representativePattern i).2 → False)
    (lowerPositive : ∀ p : ℝ, (29/10 : ℝ) ≤ p → p ≤ 3 →
      ∀ (cyclic : Bool) (κ : ℝ) (P : PairSignMatrix), κ < cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      PositiveOrdered p (lower290K p) (3*lower290Q p) (34233/50000)
        (pairOrbitRow P) (positive310Order cyclic) →
      RelativeCyclicBox 1 (71339/100000) (4271/4000) (41/50) (59/50) (pairOrbitRow P))
    (upperPositive : ∀ p : ℝ, 3 ≤ p → p ≤ 31/10 →
      ∀ (cyclic : Bool) (κ : ℝ) (P : PairSignMatrix), κ < cyclicConstant p →
      GlobalPairFailure p (cyclicConstant p) κ P →
      PositiveOrdered p (lower300K p) (3*lower300Q p) (693361/1000000)
        (pairOrbitRow P) (positive310Order cyclic) →
      RelativeCyclicBox 1 (6827/10000) (104073/100000) (41/50) (59/50) (pairOrbitRow P))
    (lowerContact : ∀ p : ℝ, (29/10 : ℝ) ≤ p → p ≤ 3 →
      ∀ X : Triple, ClosedCyclicBox (71339/100000) (4271/4000) (41/50) (59/50) X →
      averageOffDiagonal X = 1 → 0 ≤ tripleDeficit p (cyclicConstant p) X) :
    ∀ p : ℝ, (29/10 : ℝ) ≤ p → p ≤ 31/10 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p lower upper
  rcases le_or_gt p 3 with left | right
  · exact real_three_290_of_global_pair_certificates frameLower lower left
      (lowerAdverse p lower left) (lowerPositive p lower left) (lowerContact p lower left)
  · exact real_three_300_of_global_pair_certificates frameBridge contactBridge right.le upper
      (upperAdverse p right.le upper) (upperPositive p right.le upper)


end HlawkaSchatten.MiddlePrimal
end

end


open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem bridge_ordinary_anchor_below_activation :
    (5419/2000 : ℝ) < Real.log 3 / Real.log (3/2) := by
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3/2))).2
  have integers : (3 : ℕ)^3419 < 2^5419 := by decide +kernel
  have powers : (3 : ℝ)^3419 < 2^5419 := by exact_mod_cast integers
  have bound : (3/2 : ℝ)^5419 < (3 : ℝ)^2000 := by
    rw [div_pow, div_lt_iff₀ (by positivity), show (5419 : ℕ) = 3419 + 2000 by decide, pow_add]
    simpa only [mul_comm ((3 : ℝ)^2000)] using
      mul_lt_mul_of_pos_right powers (by positivity : 0 < (3 : ℝ)^2000)
  have h := Real.log_lt_log (show 0 < (3/2 : ℝ)^5419 by positivity) bound
  rw [Real.log_pow, Real.log_pow] at h
  linarith only [h]

private theorem noncyclicConfinement {p κ : ℝ} {P : PairSignMatrix}
    (lo : 3 ≤ p) (hi : p ≤ (31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3 → ℝ) → ℝ) 1)
    (hκ : κ ≤ cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : PositiveOrdered p (lower300K p) (3 * lower300Q p) (693361/1000000) (pairOrbitRow P) (positive310Order false)) :
    RelativeCyclicBox 1 (6827/10000) (104073/100000) (41/50) (59/50) (pairOrbitRow P) := by
  rcases le_or_gt p (301/100 : ℝ) with h0 | h0
  · exact Hlawka290.bridge_positive_noncyclic_box_00 lo h0 ordinary hκ failure chart
  rcases le_or_gt p (151/50 : ℝ) with h1 | h1
  · exact Hlawka290.bridge_positive_noncyclic_box_01 h0.le h1 ordinary hκ failure chart
  rcases le_or_gt p (303/100 : ℝ) with h2 | h2
  · exact Hlawka290.bridge_positive_noncyclic_box_02 h1.le h2 ordinary hκ failure chart
  rcases le_or_gt p (76/25 : ℝ) with h3 | h3
  · exact Hlawka290.bridge_positive_noncyclic_box_03 h2.le h3 ordinary hκ failure chart
  rcases le_or_gt p (61/20 : ℝ) with h4 | h4
  · exact Hlawka290.bridge_positive_noncyclic_box_04 h3.le h4 ordinary hκ failure chart
  rcases le_or_gt p (153/50 : ℝ) with h5 | h5
  · exact Hlawka290.bridge_positive_noncyclic_box_05 h4.le h5 ordinary hκ failure chart
  rcases le_or_gt p (307/100 : ℝ) with h6 | h6
  · exact Hlawka290.bridge_positive_noncyclic_box_06 h5.le h6 ordinary hκ failure chart
  rcases le_or_gt p (77/25 : ℝ) with h7 | h7
  · exact Hlawka290.bridge_positive_noncyclic_box_07 h6.le h7 ordinary hκ failure chart
  rcases le_or_gt p (309/100 : ℝ) with h8 | h8
  · exact Hlawka290.bridge_positive_noncyclic_box_08 h7.le h8 ordinary hκ failure chart
  exact Hlawka290.bridge_positive_noncyclic_box_09 h8.le hi ordinary hκ failure chart

private theorem cyclicConfinement {p κ : ℝ} {P : PairSignMatrix}
    (ha : 3 ≤ p) (hb : p ≤ (31/10 : ℝ))
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : PositiveOrdered p (lower300K p) (3 * lower300Q p) (693361/1000000)
      (pairOrbitRow P) (positive310Order true)) :
    RelativeCyclicBox 1 (6827/10000) (104073/100000) (41/50) (59/50) (pairOrbitRow P) := by
  have floor (i : Fin 3) : (27/1000 : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
      lpNorm p (pairOrbitRow P i) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (lpNorm_nonneg p _)).trans
      (Hlawka290.bridge_stationary_row_floor ha hb state chart.1 i)
  rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
  · apply positive310CyclicBox_of_row_floor chart floor
    intro Y cyc floorY j
    fin_cases j
    · simpa using Hlawka290.bridge_positive_cyclic_00_coordinate0 ha hi0 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_00_coordinate1 ha hi0 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_00_coordinate2 ha hi0 cyc floorY
  rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
  · apply positive310CyclicBox_of_row_floor chart floor
    intro Y cyc floorY j
    fin_cases j
    · simpa using Hlawka290.bridge_positive_cyclic_01_coordinate0 lo0.le hi1 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_01_coordinate1 lo0.le hi1 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_01_coordinate2 lo0.le hi1 cyc floorY
  rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
  · apply positive310CyclicBox_of_row_floor chart floor
    intro Y cyc floorY j
    fin_cases j
    · simpa using Hlawka290.bridge_positive_cyclic_02_coordinate0 lo1.le hi2 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_02_coordinate1 lo1.le hi2 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_02_coordinate2 lo1.le hi2 cyc floorY
  rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
  · apply positive310CyclicBox_of_row_floor chart floor
    intro Y cyc floorY j
    fin_cases j
    · simpa using Hlawka290.bridge_positive_cyclic_03_coordinate0 lo2.le hi3 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_03_coordinate1 lo2.le hi3 cyc floorY
    · simpa using Hlawka290.bridge_positive_cyclic_03_coordinate2 lo2.le hi3 cyc floorY
  apply positive310CyclicBox_of_row_floor chart floor
  intro Y cyc floorY j
  fin_cases j
  · simpa using Hlawka290.bridge_positive_cyclic_04_coordinate0 lo3.le hb cyc floorY
  · simpa using Hlawka290.bridge_positive_cyclic_04_coordinate1 lo3.le hb cyc floorY
  · simpa using Hlawka290.bridge_positive_cyclic_04_coordinate2 lo3.le hb cyc floorY

private theorem bridgePositiveConfinement :
    ∀ p : ℝ, 3 ≤ p → p ≤ (31/10 : ℝ) → Lower300PositiveAt p := by
  intro p ha hb c κ P hκ failure chart
  cases c
  · have ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3 → ℝ) → ℝ) 1 :=
      HlawkaSchatten.LpThreshold.hlawka_holds_below (5419/2000 : ℝ) (by norm_num)
        bridge_ordinary_anchor_below_activation.le 3
    exact noncyclicConfinement ha hb ordinary hκ.le failure chart
  · exact cyclicConfinement ha hb failure chart
end

section
private theorem bridgeContact : ∀ p : ℝ, 3 ≤ p → p ≤ 31/10 → ∀ X : Triple,
    ClosedCyclicBox (6827/10000) (104073/100000) (41/50) (59/50) X →
    averageOffDiagonal X = 1 → 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  intro p ha hb X box mean
  rcases le_or_gt p (381/125 : ℝ) with left12 | right12
  ·
    rcases le_or_gt p (378/125 : ℝ) with left6 | right6
    ·
      rcases le_or_gt p (753/250 : ℝ) with left3 | right3
      ·
        rcases le_or_gt p (751/250 : ℝ) with left1 | right1
        ·
          exact Hlawka290.bridge_moving_contact_00 (by simpa using ha) (by simpa using left1) X box mean
        ·
          rcases le_or_gt p (376/125 : ℝ) with left2 | right2
          ·
            exact Hlawka290.bridge_moving_contact_01 (by simpa using right1.le) (by simpa using left2) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_02 (by simpa using right2.le) (by simpa using left3) X box mean
      ·
        rcases le_or_gt p (377/125 : ℝ) with left4 | right4
        ·
          exact Hlawka290.bridge_moving_contact_03 (by simpa using right3.le) (by simpa using left4) X box mean
        ·
          rcases le_or_gt p (151/50 : ℝ) with left5 | right5
          ·
            exact Hlawka290.bridge_moving_contact_04 (by simpa using right4.le) (by simpa using left5) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_05 (by simpa using right5.le) (by simpa using left6) X box mean
    ·
      rcases le_or_gt p (759/250 : ℝ) with left9 | right9
      ·
        rcases le_or_gt p (757/250 : ℝ) with left7 | right7
        ·
          exact Hlawka290.bridge_moving_contact_06 (by simpa using right6.le) (by simpa using left7) X box mean
        ·
          rcases le_or_gt p (379/125 : ℝ) with left8 | right8
          ·
            exact Hlawka290.bridge_moving_contact_07 (by simpa using right7.le) (by simpa using left8) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_08 (by simpa using right8.le) (by simpa using left9) X box mean
      ·
        rcases le_or_gt p (76/25 : ℝ) with left10 | right10
        ·
          exact Hlawka290.bridge_moving_contact_09 (by simpa using right9.le) (by simpa using left10) X box mean
        ·
          rcases le_or_gt p (761/250 : ℝ) with left11 | right11
          ·
            exact Hlawka290.bridge_moving_contact_10 (by simpa using right10.le) (by simpa using left11) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_11 (by simpa using right11.le) (by simpa using left12) X box mean
  ·
    rcases le_or_gt p (384/125 : ℝ) with left18 | right18
    ·
      rcases le_or_gt p (153/50 : ℝ) with left15 | right15
      ·
        rcases le_or_gt p (763/250 : ℝ) with left13 | right13
        ·
          exact Hlawka290.bridge_moving_contact_12 (by simpa using right12.le) (by simpa using left13) X box mean
        ·
          rcases le_or_gt p (382/125 : ℝ) with left14 | right14
          ·
            exact Hlawka290.bridge_moving_contact_13 (by simpa using right13.le) (by simpa using left14) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_14 (by simpa using right14.le) (by simpa using left15) X box mean
      ·
        rcases le_or_gt p (383/125 : ℝ) with left16 | right16
        ·
          exact Hlawka290.bridge_moving_contact_15 (by simpa using right15.le) (by simpa using left16) X box mean
        ·
          rcases le_or_gt p (767/250 : ℝ) with left17 | right17
          ·
            exact Hlawka290.bridge_moving_contact_16 (by simpa using right16.le) (by simpa using left17) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_17 (by simpa using right17.le) (by simpa using left18) X box mean
    ·
      rcases le_or_gt p (771/250 : ℝ) with left21 | right21
      ·
        rcases le_or_gt p (769/250 : ℝ) with left19 | right19
        ·
          exact Hlawka290.bridge_moving_contact_18 (by simpa using right18.le) (by simpa using left19) X box mean
        ·
          rcases le_or_gt p (77/25 : ℝ) with left20 | right20
          ·
            exact Hlawka290.bridge_moving_contact_19 (by simpa using right19.le) (by simpa using left20) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_20 (by simpa using right20.le) (by simpa using left21) X box mean
      ·
        rcases le_or_gt p (773/250 : ℝ) with left23 | right23
        ·
          rcases le_or_gt p (386/125 : ℝ) with left22 | right22
          ·
            exact Hlawka290.bridge_moving_contact_21 (by simpa using right21.le) (by simpa using left22) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_22 (by simpa using right22.le) (by simpa using left23) X box mean
        ·
          rcases le_or_gt p (387/125 : ℝ) with left24 | right24
          ·
            exact Hlawka290.bridge_moving_contact_23 (by simpa using right23.le) (by simpa using left24) X box mean
          ·
            exact Hlawka290.bridge_moving_contact_24 (by simpa using right24.le) (by simpa using hb) X box mean
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000



private def bridgeIndex {lo hi : Nat} (limit : hi ≤ 409) (j : Fin (hi-lo)) : Fin 409 :=
  ⟨lo+j.val,Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' j.isLt) limit⟩

private def bridgeBlockSize (b : Fin 26) : Nat := min 16 (409-16*b.val)

private def bridgeTableIndex (b : Fin 26) (j : Fin (bridgeBlockSize b)) : Fin 409 :=
  ⟨16*b.val+j.val,Nat.add_lt_of_lt_sub' (Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ _))⟩

private theorem bridgeCoveredOfTable {P : Fin 409 → Prop}
    (table : ∀ b : Fin 26, ∀ j : Fin (bridgeBlockSize b), P (bridgeTableIndex b j)) (i : Fin 409) : P i := by
  let b : Fin 26 := ⟨i.val/16,(Nat.div_lt_iff_lt_mul (by decide : 0<(16:Nat))).2
    (Nat.lt_of_lt_of_le i.isLt (by decide : (409:Nat)≤26*16))⟩
  have lo : i.val%16 < 409-16*b.val := by
    apply Nat.lt_sub_of_add_lt
    rw [Nat.add_comm]
    change 16*(i.val/16)+i.val%16<409
    rw [Nat.div_add_mod]
    exact i.isLt
  let j : Fin (bridgeBlockSize b) := ⟨i.val%16,(Nat.lt_min).2 ⟨Nat.mod_lt _ (by decide),lo⟩⟩
  have equal : bridgeTableIndex b j = i := Fin.ext (Nat.div_add_mod i.val 16)
  exact equal ▸ table b j


private theorem bridgeAdverseBlock0 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 0) (hi := 16) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (0 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (1 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_split_hard p ha hb (0 : Fin 5)
  ·
    exact Hlawka290.bridge_adverse_triple_split_hard p ha hb (1 : Fin 5)
  ·
    exact Hlawka290.bridge_interpolated_4_59_84_211 p ha hb (0 : Fin 4)
  ·
    exact Hlawka290.bridge_adverse_triple_split_5 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (2 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (3 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (4 : Fin 11)
  ·
    exact Hlawka290.bridge_interpolated_9_21_243 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_10_204_207_326_335_400 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_11_17_275 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_12_50_133_203 p ha hb (0 : Fin 4)
  ·
    exact Hlawka290.bridge_interpolated_13_30_361 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_14_195_198 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_double_small_15_16_24_49_53_69 p ha hb (0 : Fin 6)

private theorem bridgeAdverseBlock16 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 16) (hi := 32) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_15_16_24_49_53_69 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_11_17_275 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_18_20_375 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_19_35 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_18_20_375 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_9_21_243 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (0 : Fin 8)
  ·
    exact Hlawka290.bridge_interpolated_23_28_205_325 p ha hb (0 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_15_16_24_49_53_69 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_25_60_268 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_26_39_236 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_27_37_286 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_23_28_205_325 p ha hb (1 : Fin 4)
  ·
    exact Hlawka290.bridge_interpolated_29_38 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_13_30_361 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (0 : Fin 14)

private theorem bridgeAdverseBlock32 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 32) (hi := 48) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (1 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_33_57 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_34_36 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_19_35 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_34_36 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_27_37_286 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_29_38 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_26_39_236 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_40_55_196 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_41_64_127_150_152_173 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_adverse_triple_split_hard p ha hb (2 : Fin 5)
  ·
    exact Hlawka290.bridge_adverse_triple_split_hard p ha hb (3 : Fin 5)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (5 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (6 : Fin 11)
  ·
    exact Hlawka290.bridge_pair_46 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (2 : Fin 14)

private theorem bridgeAdverseBlock48 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 48) (hi := 64) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_pair_48 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_15_16_24_49_53_69 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_12_50_133_203 p ha hb (1 : Fin 4)
  ·
    exact Hlawka290.bridge_pair_51 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_pair_52 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_15_16_24_49_53_69 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_54_227 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_40_55_196 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (3 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_33_57 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_58_231 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_4_59_84_211 p ha hb (1 : Fin 4)
  ·
    exact Hlawka290.bridge_interpolated_25_60_268 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (4 : Fin 14)
  ·
    exact Hlawka290.bridge_adverse_triple_split_hard p ha hb (4 : Fin 5)
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (1 : Fin 8)

private theorem bridgeAdverseBlock64 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 64) (hi := 80) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_adverse_triple_compact_41_64_127_150_152_173 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (0 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (1 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_067 p ha hb
  ·
    exact Hlawka290.bridge_pair_68_219 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_double_small_15_16_24_49_53_69 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_70_82_245 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_pair_71 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_72_74_75_77_80_81 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (0 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_72_74_75_77_80_81 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_72_74_75_77_80_81 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_76_78_99_157_182_190 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_72_74_75_77_80_81 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_76_78_99_157_182_190 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (1 : Fin 14)

private theorem bridgeAdverseBlock80 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 80) (hi := 96) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_72_74_75_77_80_81 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_72_74_75_77_80_81 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_70_82_245 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_adverse_triple_split_83 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_interpolated_4_59_84_211 p ha hb (2 : Fin 4)
  ·
    exact Hlawka290.bridge_adverse_triple_split_85_106 p ha hb (0 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (2 : Fin 8)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (2 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (3 : Fin 20)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (5 : Fin 14)
  ·
    exact Hlawka290.bridge_pair_90 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_91_92_94_102_115_303 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_91_92_94_102_115_303 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_93_96_97_104_111_136 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_91_92_94_102_115_303 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_95 p ha hb (0 : Fin 1)

private theorem bridgeAdverseBlock96 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 96) (hi := 112) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_93_96_97_104_111_136 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_93_96_97_104_111_136 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (6 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_76_78_99_157_182_190 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_100_144_160_186 p ha hb (0 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_101_254_255_256_291_307 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_91_92_94_102_115_303 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_103 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_93_96_97_104_111_136 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_adverse_triple_split_105 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_adverse_triple_split_85_106 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (4 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (5 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (6 : Fin 20)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (7 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_93_96_97_104_111_136 p ha hb (4 : Fin 6)

private theorem bridgeAdverseBlock112 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 112) (hi := 128) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (0 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (1 : Fin 12)
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (2 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_91_92_94_102_115_303 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (2 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (3 : Fin 12)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_118_216_221_237 p ha hi0 (0 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (0 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (4 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (5 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (6 : Fin 12)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (0 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (7 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (8 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (9 : Fin 12)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (7 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_41_64_127_150_152_173 p ha hb (2 : Fin 6)

private theorem bridgeAdverseBlock128 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 128) (hi := 144) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (7 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (8 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (8 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (9 : Fin 20)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (1 : Fin 12)
  ·
    exact Hlawka290.bridge_interpolated_12_50_133_203 p ha hb (2 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (10 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135 p ha hb (11 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_93_96_97_104_111_136 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (2 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (0 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (1 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (2 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (3 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_142_145_163_164_167_168 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (4 : Fin 12)

private theorem bridgeAdverseBlock144 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 144) (hi := 160) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_100_144_160_186 p ha hb (1 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_142_145_163_164_167_168 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (5 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (6 : Fin 12)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (10 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (11 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_41_64_127_150_152_173 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (12 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_41_64_127_150_152_173 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (13 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (14 : Fin 20)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (7 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (8 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_76_78_99_157_182_190 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (9 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (10 : Fin 12)

private theorem bridgeAdverseBlock160 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 160) (hi := 176) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_100_144_160_186 p ha hb (2 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161 p ha hb (11 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (0 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_142_145_163_164_167_168 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_142_145_163_164_167_168 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (1 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (2 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_142_145_163_164_167_168 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_142_145_163_164_167_168 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (3 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (4 : Fin 12)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (15 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (16 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_41_64_127_150_152_173 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (9 : Fin 11)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (17 : Fin 20)

private theorem bridgeAdverseBlock176 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 176) (hi := 192) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (18 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_wide20 p ha hb (19 : Fin 20)
  ·
    exact Hlawka290.bridge_adverse_triple_compact_0_1_6_7_8_44_45_126_130_174_178 p ha hb (10 : Fin 11)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (5 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (6 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (7 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_76_78_99_157_182_190 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (8 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (9 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (10 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_100_144_160_186 p ha hb (3 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_162_165_166_169_170_179_180_181_183_184_185_187 p ha hb (11 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (0 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (1 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_76_78_99_157_182_190 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (2 : Fin 12)

private theorem bridgeAdverseBlock192 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 192) (hi := 208) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (3 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (4 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_194_262_299_314_315_322 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_14_195_198 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_40_55_196 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (3 : Fin 8)
  ·
    exact Hlawka290.bridge_interpolated_14_195_198 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_199_232_327_331_370 p ha hb (0 : Fin 5)
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (4 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_201_202_210_213_215_220 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_201_202_210_213_215_220 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_12_50_133_203 p ha hb (3 : Fin 4)
  ·
    exact Hlawka290.bridge_interpolated_10_204_207_326_335_400 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_23_28_205_325 p ha hb (2 : Fin 4)
  ·
    exact Hlawka290.bridge_pair_206 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_interpolated_10_204_207_326_335_400 p ha hb (2 : Fin 6)

private theorem bridgeAdverseBlock208 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 208) (hi := 224) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_pair_208 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_pair_209 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_201_202_210_213_215_220 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_4_59_84_211 p ha hb (3 : Fin 4)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (8 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_201_202_210_213_215_220 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_214_217_218_246_249_250 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_201_202_210_213_215_220 p ha hb (4 : Fin 6)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_118_216_221_237 p ha hi0 (1 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (1 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_214_217_218_246_249_250 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_214_217_218_246_249_250 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_68_219 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_double_small_201_202_210_213_215_220 p ha hb (5 : Fin 6)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_118_216_221_237 p ha hi0 (2 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (2 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_222_223_224_226_229_230 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_222_223_224_226_229_230 p ha hb (1 : Fin 6)

private theorem bridgeAdverseBlock224 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 224) (hi := 240) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_222_223_224_226_229_230 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (9 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_222_223_224_226_229_230 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_54_227 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (3 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_222_223_224_226_229_230 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_222_223_224_226_229_230 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_58_231 p ha hb (1 : Fin 2)
  ·
    exact Hlawka290.bridge_interpolated_199_232_327_331_370 p ha hb (1 : Fin 5)
  ·
    exact Hlawka290.bridge_double_small_233_234_238_240_242_244 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_233_234_238_240_242_244 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (5 : Fin 8)
  ·
    exact Hlawka290.bridge_interpolated_26_39_236 p ha hb (2 : Fin 3)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_118_216_221_237 p ha hi0 (3 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (3 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_233_234_238_240_242_244 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_239 p ha hb (0 : Fin 1)

private theorem bridgeAdverseBlock240 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 240) (hi := 256) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_233_234_238_240_242_244 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_241 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_233_234_238_240_242_244 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_9_21_243 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_double_small_233_234_238_240_242_244 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_70_82_245 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_double_small_214_217_218_246_249_250 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_247_252_253_258_260_277 p ha hb (0 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_248 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_214_217_218_246_249_250 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_214_217_218_246_249_250 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_251 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_247_252_253_258_260_277 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_247_252_253_258_260_277 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_101_254_255_256_291_307 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_101_254_255_256_291_307 p ha hb (2 : Fin 6)

private theorem bridgeAdverseBlock256 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 256) (hi := 272) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_101_254_255_256_291_307 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_pair_257 p ha hb (0 : Fin 1)
  ·
    exact Hlawka290.bridge_double_small_247_252_253_258_260_277 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (4 : Fin 14)
  ·
    exact Hlawka290.bridge_double_small_247_252_253_258_260_277 p ha hb (4 : Fin 6)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_261_276_278_304 p ha hi0 (0 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (4 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_194_262_299_314_315_322 p ha hb (1 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (5 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (6 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (7 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (8 : Fin 12)
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (5 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_25_60_268 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (9 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (10 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271 p ha hb (11 : Fin 12)

private theorem bridgeAdverseBlock272 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 272) (hi := 288) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (0 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (1 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (2 : Fin 12)
  ·
    exact Hlawka290.bridge_interpolated_11_17_275 p ha hb (2 : Fin 3)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_261_276_278_304 p ha hi0 (1 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (5 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_247_252_253_258_260_277 p ha hb (5 : Fin 6)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_261_276_278_304 p ha hi0 (2 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (6 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (3 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (4 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (5 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (6 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_283_284_285_297 p ha hb (0 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_283_284_285_297 p ha hb (1 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_283_284_285_297 p ha hb (2 : Fin 4)
  ·
    exact Hlawka290.bridge_interpolated_27_37_286 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (7 : Fin 12)

private theorem bridgeAdverseBlock288 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 288) (hi := 304) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (8 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (9 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (10 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_101_254_255_256_291_307 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292 p ha hb (11 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (0 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (1 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (2 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (3 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_283_284_285_297 p ha hb (3 : Fin 4)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (4 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_194_262_299_314_315_322 p ha hb (2 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (5 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (6 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (7 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_91_92_94_102_115_303 p ha hb (5 : Fin 6)

private theorem bridgeAdverseBlock304 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 304) (hi := 320) (by decide) j) := by
  fin_cases j
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_double_small_split8_0_261_276_278_304 p ha hi0 (3 : Fin 4)
    exact Hlawka290.bridge_double_small_split8_1 p lo0.le hb (7 : Fin 8)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (8 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (9 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_101_254_255_256_291_307 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (10 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309 p ha hb (11 : Fin 12)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (0 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (1 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (2 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (3 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_194_262_299_314_315_322 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_194_262_299_314_315_322 p ha hb (4 : Fin 6)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (4 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (5 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (6 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (7 : Fin 10)

private theorem bridgeAdverseBlock320 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 320) (hi := 336) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (8 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321 p ha hb (9 : Fin 10)
  ·
    exact Hlawka290.bridge_double_small_194_262_299_314_315_322 p ha hb (5 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_323_330_334 p ha hb (0 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (6 : Fin 8)
  ·
    exact Hlawka290.bridge_interpolated_23_28_205_325 p ha hb (3 : Fin 4)
  ·
    exact Hlawka290.bridge_interpolated_10_204_207_326_335_400 p ha hb (3 : Fin 6)
  ·
    exact Hlawka290.bridge_interpolated_199_232_327_331_370 p ha hb (2 : Fin 5)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (10 : Fin 14)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_3d1_151d50 p ha hi0 (0 : Fin 4) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_151d50_76d25 p lo0.le hi1 (0 : Fin 4) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_76d25_153d50 p lo1.le hi2 (0 : Fin 4) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_153d50_77d25 p lo2.le hi3 (0 : Fin 4) ordinary
    exact Hlawka290.bridge_mixed_scoped_329_332_333_337_77d25_31d10 p lo3.le hb (0 : Fin 4) ordinary
  ·
    exact Hlawka290.bridge_interpolated_323_330_334 p ha hb (1 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_199_232_327_331_370 p ha hb (3 : Fin 5)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_3d1_151d50 p ha hi0 (1 : Fin 4) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_151d50_76d25 p lo0.le hi1 (1 : Fin 4) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_76d25_153d50 p lo1.le hi2 (1 : Fin 4) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_153d50_77d25 p lo2.le hi3 (1 : Fin 4) ordinary
    exact Hlawka290.bridge_mixed_scoped_329_332_333_337_77d25_31d10 p lo3.le hb (1 : Fin 4) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_3d1_151d50 p ha hi0 (2 : Fin 4) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_151d50_76d25 p lo0.le hi1 (2 : Fin 4) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_76d25_153d50 p lo1.le hi2 (2 : Fin 4) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_153d50_77d25 p lo2.le hi3 (2 : Fin 4) ordinary
    exact Hlawka290.bridge_mixed_scoped_329_332_333_337_77d25_31d10 p lo3.le hb (2 : Fin 4) ordinary
  ·
    exact Hlawka290.bridge_interpolated_323_330_334 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_10_204_207_326_335_400 p ha hb (4 : Fin 6)

private theorem bridgeAdverseBlock336 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 336) (hi := 352) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_interpolated_22_63_86_197_200_235_324_336 p ha hb (7 : Fin 8)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_3d1_151d50 p ha hi0 (3 : Fin 4) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_151d50_76d25 p lo0.le hi1 (3 : Fin 4) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_76d25_153d50 p lo1.le hi2 (3 : Fin 4) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_329_332_333_337_153d50_77d25 p lo2.le hi3 (3 : Fin 4) ordinary
    exact Hlawka290.bridge_mixed_scoped_329_332_333_337_77d25_31d10 p lo3.le hb (3 : Fin 4) ordinary
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (6 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (7 : Fin 14)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_340_343_3d1_61d20 p ha hi0 (0 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_340_343_61d20_31d10 p lo0.le hb (0 : Fin 2) ordinary
  ·
    rcases le_or_gt p (121/40 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_341_3d1_121d40 p ha hi0 (0 : Fin 1) ordinary
    rcases le_or_gt p (61/20 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_341_121d40_61d20 p lo0.le hi1 (0 : Fin 1) ordinary
    rcases le_or_gt p (123/40 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_341_61d20_123d40 p lo1.le hi2 (0 : Fin 1) ordinary
    exact Hlawka290.bridge_mixed_scoped_341_123d40_31d10 p lo2.le hb (0 : Fin 1) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (0 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (0 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (0 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (0 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (0 : Fin 8) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_340_343_3d1_61d20 p ha hi0 (1 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_340_343_61d20_31d10 p lo0.le hb (1 : Fin 2) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_3d1_151d50 p ha hi0 (0 : Fin 6) ordinary
    rcases le_or_gt p (61/20 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20 p lo0.le hi1 (0 : Fin 6) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_61d20_77d25 p lo1.le hi2 (0 : Fin 6) ordinary
    exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_77d25_31d10 p lo2.le hb (0 : Fin 6) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_3d1_151d50 p ha hi0 (1 : Fin 6) ordinary
    rcases le_or_gt p (61/20 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20 p lo0.le hi1 (1 : Fin 6) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_61d20_77d25 p lo1.le hi2 (1 : Fin 6) ordinary
    exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_77d25_31d10 p lo2.le hb (1 : Fin 6) ordinary
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (3 : Fin 12)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_347_352_3d1_61d20 p ha hi0 (0 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_347_352_61d20_31d10 p lo0.le hb (0 : Fin 2) ordinary
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (8 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (4 : Fin 12)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_3d1_151d50 p ha hi0 (2 : Fin 6) ordinary
    rcases le_or_gt p (61/20 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20 p lo0.le hi1 (2 : Fin 6) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_61d20_77d25 p lo1.le hi2 (2 : Fin 6) ordinary
    exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_77d25_31d10 p lo2.le hb (2 : Fin 6) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_3d1_151d50 p ha hi0 (3 : Fin 6) ordinary
    rcases le_or_gt p (61/20 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20 p lo0.le hi1 (3 : Fin 6) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_61d20_77d25 p lo1.le hi2 (3 : Fin 6) ordinary
    exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_77d25_31d10 p lo2.le hb (3 : Fin 6) ordinary

private theorem bridgeAdverseBlock352 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 352) (hi := 368) (by decide) j) := by
  fin_cases j
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_347_352_3d1_61d20 p ha hi0 (1 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_347_352_61d20_31d10 p lo0.le hb (1 : Fin 2) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (1 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (1 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (1 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (1 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (1 : Fin 8) ordinary
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (5 : Fin 12)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (6 : Fin 12)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_3d1_151d50 p ha hi0 (4 : Fin 6) ordinary
    rcases le_or_gt p (61/20 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20 p lo0.le hi1 (4 : Fin 6) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_61d20_77d25 p lo1.le hi2 (4 : Fin 6) ordinary
    exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_77d25_31d10 p lo2.le hb (4 : Fin 6) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_3d1_151d50 p ha hi0 (5 : Fin 6) ordinary
    rcases le_or_gt p (61/20 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20 p lo0.le hi1 (5 : Fin 6) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_61d20_77d25 p lo1.le hi2 (5 : Fin 6) ordinary
    exact Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_77d25_31d10 p lo2.le hb (5 : Fin 6) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_358_366_3d1_61d20 p ha hi0 (0 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_358_366_61d20_31d10 p lo0.le hb (0 : Fin 2) ordinary
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (9 : Fin 14)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (2 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (2 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (2 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (2 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (2 : Fin 8) ordinary
  ·
    exact Hlawka290.bridge_interpolated_13_30_361 p ha hb (2 : Fin 3)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (7 : Fin 12)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (3 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (3 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (3 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (3 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (3 : Fin 8) ordinary
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (8 : Fin 12)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (4 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (4 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (4 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (4 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (4 : Fin 8) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_358_366_3d1_61d20 p ha hi0 (1 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_358_366_61d20_31d10 p lo0.le hb (1 : Fin 2) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (5 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (5 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (5 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (5 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (5 : Fin 8) ordinary

private theorem bridgeAdverseBlock368 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 368) (hi := 384) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (10 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (9 : Fin 12)
  ·
    exact Hlawka290.bridge_interpolated_199_232_327_331_370 p ha hb (4 : Fin 5)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (10 : Fin 12)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (6 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (6 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (6 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (6 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (6 : Fin 8) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_3d1_151d50 p ha hi0 (7 : Fin 8) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_151d50_76d25 p lo0.le hi1 (7 : Fin 8) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_76d25_153d50 p lo1.le hi2 (7 : Fin 8) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_153d50_77d25 p lo2.le hi3 (7 : Fin 8) ordinary
    exact Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10 p lo3.le hb (7 : Fin 8) ordinary
  ·
    rcases le_or_gt p (76/25 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_3d1_76d25 p ha hi0 (0 : Fin 5) ordinary
    exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_76d25_31d10 p lo0.le hb (0 : Fin 5) ordinary
  ·
    exact Hlawka290.bridge_interpolated_18_20_375 p ha hb (2 : Fin 3)
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (0 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (0 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (0 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (0 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (0 : Fin 10) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (1 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (1 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (1 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (1 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (1 : Fin 10) ordinary
  ·
    rcases le_or_gt p (76/25 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_3d1_76d25 p ha hi0 (1 : Fin 5) ordinary
    exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_76d25_31d10 p lo0.le hb (1 : Fin 5) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_379_383_3d1_61d20 p ha hi0 (0 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_379_383_61d20_31d10 p lo0.le hb (0 : Fin 2) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (2 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (2 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (2 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (2 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (2 : Fin 10) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (3 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (3 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (3 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (3 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (3 : Fin 10) ordinary
  ·
    rcases le_or_gt p (76/25 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_3d1_76d25 p ha hi0 (2 : Fin 5) ordinary
    exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_76d25_31d10 p lo0.le hb (2 : Fin 5) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_379_383_3d1_61d20 p ha hi0 (1 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_379_383_61d20_31d10 p lo0.le hb (1 : Fin 2) ordinary

private theorem bridgeAdverseBlock384 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 16) :
    Lower300Adverse p (bridgeIndex (lo := 384) (hi := 400) (by decide) j) := by
  fin_cases j
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (4 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (4 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (4 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (4 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (4 : Fin 10) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (5 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (5 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (5 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (5 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (5 : Fin 10) ordinary
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (11 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_122_132_137_346_349_354_355_362_364_369_371_387 p ha hb (11 : Fin 12)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_388_391_3d1_61d20 p ha hi0 (0 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_388_391_61d20_31d10 p lo0.le hb (0 : Fin 2) ordinary
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (11 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (12 : Fin 14)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_388_391_3d1_61d20 p ha hi0 (1 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_388_391_61d20_31d10 p lo0.le hb (1 : Fin 2) ordinary
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (12 : Fin 14)
  ·
    exact Hlawka290.bridge_interpolated_31_32_47_56_61_89_98_110_212_225_328_386_390_393 p ha hb (13 : Fin 14)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_394_401_405_3d1_61d20 p ha hi0 (0 : Fin 3) ordinary
    exact Hlawka290.bridge_mixed_scoped_394_401_405_61d20_31d10 p lo0.le hb (0 : Fin 3) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (6 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (6 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (6 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (6 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (6 : Fin 10) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_396_402_3d1_61d20 p ha hi0 (0 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_396_402_61d20_31d10 p lo0.le hb (0 : Fin 2) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_397_399_3d1_61d20 p ha hi0 (0 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_397_399_61d20_31d10 p lo0.le hb (0 : Fin 2) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (7 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (7 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (7 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (7 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (7 : Fin 10) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_397_399_3d1_61d20 p ha hi0 (1 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_397_399_61d20_31d10 p lo0.le hb (1 : Fin 2) ordinary

private theorem bridgeAdverseBlock400 (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (j : Fin 9) :
    Lower300Adverse p (bridgeIndex (lo := 400) (hi := 409) (by decide) j) := by
  fin_cases j
  ·
    exact Hlawka290.bridge_interpolated_10_204_207_326_335_400 p ha hb (5 : Fin 6)
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_394_401_405_3d1_61d20 p ha hi0 (1 : Fin 3) ordinary
    exact Hlawka290.bridge_mixed_scoped_394_401_405_61d20_31d10 p lo0.le hb (1 : Fin 3) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_396_402_3d1_61d20 p ha hi0 (1 : Fin 2) ordinary
    exact Hlawka290.bridge_mixed_scoped_396_402_61d20_31d10 p lo0.le hb (1 : Fin 2) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (8 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (8 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (8 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (8 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (8 : Fin 10) ordinary
  ·
    rcases le_or_gt p (151/50 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_first_ten_00 p ha hi0 (9 : Fin 10) ordinary
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact Hlawka290.bridge_mixed_first_ten_01 p lo0.le hi1 (9 : Fin 10) ordinary
    rcases le_or_gt p (153/50 : ℝ) with hi2 | lo2
    · exact Hlawka290.bridge_mixed_first_ten_02 p lo1.le hi2 (9 : Fin 10) ordinary
    rcases le_or_gt p (77/25 : ℝ) with hi3 | lo3
    · exact Hlawka290.bridge_mixed_first_ten_03 p lo2.le hi3 (9 : Fin 10) ordinary
    exact Hlawka290.bridge_mixed_first_ten_04 p lo3.le hb (9 : Fin 10) ordinary
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_394_401_405_3d1_61d20 p ha hi0 (2 : Fin 3) ordinary
    exact Hlawka290.bridge_mixed_scoped_394_401_405_61d20_31d10 p lo0.le hb (2 : Fin 3) ordinary
  ·
    exact Hlawka290.bridge_interpolated_73_79_114_228_259_267_338_339_348_359_368_389_392_406 p ha hb (13 : Fin 14)
  ·
    rcases le_or_gt p (76/25 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_3d1_76d25 p ha hi0 (3 : Fin 5) ordinary
    exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_76d25_31d10 p lo0.le hb (3 : Fin 5) ordinary
  ·
    rcases le_or_gt p (76/25 : ℝ) with hi0 | lo0
    · exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_3d1_76d25 p ha hi0 (4 : Fin 5) ordinary
    exact Hlawka290.bridge_mixed_scoped_374_378_382_407_408_76d25_31d10 p lo0.le hb (4 : Fin 5) ordinary

private theorem bridgeAdverseAll (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) (i : Fin 409) : Lower300Adverse p i := by
  refine bridgeCoveredOfTable (P := Lower300Adverse p) ?_ i
  intro b j
  fin_cases b
  · exact bridgeAdverseBlock0 p ha hb ordinary j
  · exact bridgeAdverseBlock16 p ha hb ordinary j
  · exact bridgeAdverseBlock32 p ha hb ordinary j
  · exact bridgeAdverseBlock48 p ha hb ordinary j
  · exact bridgeAdverseBlock64 p ha hb ordinary j
  · exact bridgeAdverseBlock80 p ha hb ordinary j
  · exact bridgeAdverseBlock96 p ha hb ordinary j
  · exact bridgeAdverseBlock112 p ha hb ordinary j
  · exact bridgeAdverseBlock128 p ha hb ordinary j
  · exact bridgeAdverseBlock144 p ha hb ordinary j
  · exact bridgeAdverseBlock160 p ha hb ordinary j
  · exact bridgeAdverseBlock176 p ha hb ordinary j
  · exact bridgeAdverseBlock192 p ha hb ordinary j
  · exact bridgeAdverseBlock208 p ha hb ordinary j
  · exact bridgeAdverseBlock224 p ha hb ordinary j
  · exact bridgeAdverseBlock240 p ha hb ordinary j
  · exact bridgeAdverseBlock256 p ha hb ordinary j
  · exact bridgeAdverseBlock272 p ha hb ordinary j
  · exact bridgeAdverseBlock288 p ha hb ordinary j
  · exact bridgeAdverseBlock304 p ha hb ordinary j
  · exact bridgeAdverseBlock320 p ha hb ordinary j
  · exact bridgeAdverseBlock336 p ha hb ordinary j
  · exact bridgeAdverseBlock352 p ha hb ordinary j
  · exact bridgeAdverseBlock368 p ha hb ordinary j
  · exact bridgeAdverseBlock384 p ha hb ordinary j
  · exact bridgeAdverseBlock400 p ha hb ordinary j
end

theorem solution : ∀ p : ℝ, 3 ≤ p → p ≤ 31/10 →
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p ha hb
  have ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1 :=
    HlawkaSchatten.LpThreshold.hlawka_holds_below (5419/2000) (by norm_num)
      bridge_ordinary_anchor_below_activation.le 3
  exact real_three_300_of_global_pair_certificates
    (fun {q} lo hi => Hlawka290.frame_300_bounds q lo hi)
    (fun {q} lo hi => bridgeContact q lo hi)
    ha hb (bridgeAdverseAll p ha hb ordinary) (bridgePositiveConfinement p ha hb)

#print axioms solution
