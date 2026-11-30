-- Prove2me | solution 1 for HlawkaLower.criticalCornerPowers
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:51:12.301134+00:00
-- url     : https://prove2.me/submissions/8b3f567a-0bfe-4f9d-86f4-b37035de4312

import Definitions.hex_df.hex_82.Def_Hlawka350ReplayCore

open HlawkaSchatten.Threshold

set_option Elab.async false

private theorem valid000 : (powerIntervalFromScaled (1/2:ℚ) (3333333333331,3333333333358)).Valid (1/2:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid001 : (powerIntervalFromScaled (1:ℚ) (10000000000000,10000000000000)).Valid (1:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid002 : (powerIntervalFromScaled (0:ℚ) (0,0)).Valid (0:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid003 : (powerIntervalFromScaled (1/4:ℚ) (1111111111109,1111111111128)).Valid (1/4:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid004 : (powerIntervalFromScaled (2:ℚ) (13333333333327,13333333333429)).Valid (2:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid005 : (powerIntervalFromScaled (1/8:ℚ) (370370370368,370370370380)).Valid (1/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid006 : (powerIntervalFromScaled (1:ℚ) (10000000000000,10000000000000)).Valid (1:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid007 : (powerIntervalFromScaled (16:ℚ) (31604938271561,31604938272498)).Valid (16:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid008 : (powerIntervalFromScaled (1/32:ℚ) (41152263373,41152263377)).Valid (1/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid009 : (powerIntervalFromScaled (32/31:ℚ) (10132640982837,10132640982843)).Valid (32/31:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid010 : (powerIntervalFromScaled (1/16:ℚ) (123456790122,123456790128)).Valid (1/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid011 : (powerIntervalFromScaled (32/19:ℚ) (12415464895829,12415464895901)).Valid (32/19:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid012 : (powerIntervalFromScaled (4:ℚ) (17777777777764,17777777778030)).Valid (4:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid013 : (powerIntervalFromScaled (8:ℚ) (23703703703678,23703703704207)).Valid (8:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid014 : (powerIntervalFromScaled (4/3:ℚ) (11268192582103,11268192582140)).Valid (4/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid015 : (powerIntervalFromScaled (16/13:ℚ) (10900004648503,10900004648531)).Valid (16/13:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid016 : (powerIntervalFromScaled (16/3:ℚ) (20032342368170,20032342368531)).Valid (16/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid017 : (powerIntervalFromScaled (32/3:ℚ) (26709789824219,26709789824896)).Valid (32/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid018 : (powerIntervalFromScaled (16/5:ℚ) (16205266733024,16205266733228)).Valid (16/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid019 : (powerIntervalFromScaled (32/23:ℚ) (11469000384071,11469000384114)).Valid (32/23:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid020 : (powerIntervalFromScaled (32:ℚ) (42139917695400,42139917696960)).Valid (32:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid021 : (powerIntervalFromScaled (8/5:ℚ) (12153950049772,12153950049836)).Valid (8/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid022 : (powerIntervalFromScaled (1/64:ℚ) (13717421123,13717421127)).Valid (1/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid023 : (powerIntervalFromScaled (16/15:ℚ) (10271478734561,10271478734571)).Valid (16/15:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid024 : (powerIntervalFromScaled (16/7:ℚ) (14093133609405,14093133609532)).Valid (16/7:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid025 : (powerIntervalFromScaled (32/29:ℚ) (10417024247062,10417024247076)).Valid (32/29:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid026 : (powerIntervalFromScaled (32/7:ℚ) (18790844812534,18790844812842)).Valid (32/7:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid027 : (powerIntervalFromScaled (8/3:ℚ) (15024256776133,15024256776293)).Valid (8/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid028 : (powerIntervalFromScaled (8/7:ℚ) (10569850207057,10569850207075)).Valid (8/7:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid029 : (powerIntervalFromScaled (32/11:ℚ) (15576743454422,15576743454603)).Valid (32/11:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid030 : (powerIntervalFromScaled (32/27:ℚ) (10730600979586,10730600979609)).Valid (32/27:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid031 : (powerIntervalFromScaled (3/4:ℚ) (6338358327432,6338358327455)).Valid (3/4:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid032 : (powerIntervalFromScaled (32/21:ℚ) (11910310769712,11910310769768)).Valid (32/21:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid033 : (powerIntervalFromScaled (32/5:ℚ) (21607022310692,21607022311122)).Valid (32/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid034 : (powerIntervalFromScaled (32/25:ℚ) (11078887635931,11078887635963)).Valid (32/25:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid035 : (powerIntervalFromScaled (16/11:ℚ) (11682557590820,11682557590870)).Valid (16/11:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid036 : (powerIntervalFromScaled (16/9:ℚ) (12697216406738,12697216406818)).Valid (16/9:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid037 : (powerIntervalFromScaled (32/15:ℚ) (13695304979411,13695304979524)).Valid (32/15:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid038 : (powerIntervalFromScaled (1/128:ℚ) (4572473707,4572473710)).Valid (1/128:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid039 : (powerIntervalFromScaled (3/8:ℚ) (2112786109142,2112786109167)).Valid (3/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid040 : (powerIntervalFromScaled (3/16:ℚ) (704262036380,704262036395)).Valid (3/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid041 : (powerIntervalFromScaled (32/13:ℚ) (14533339531334,14533339531476)).Valid (32/13:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid042 : (powerIntervalFromScaled (1/2:ℚ) (7499999999946,7500000000004)).Valid (1/2:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid043 : (powerIntervalFromScaled (26005/33554432:ℚ) (117400024,117400027)).Valid (26005/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid044 : (powerIntervalFromScaled (5/8:ℚ) (4747636738191,4747636738218)).Valid (5/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid045 : (powerIntervalFromScaled (67082859/33554432:ℚ) (29981576675795,29981576676020)).Valid (67082859/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid046 : (powerIntervalFromScaled (32/17:ℚ) (13002032273991,13002032274081)).Valid (32/17:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid047 : (powerIntervalFromScaled (32/9:ℚ) (16929621875645,16929621875877)).Valid (32/9:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid048 : (powerIntervalFromScaled (3/32:ℚ) (234754012125,234754012134)).Valid (3/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid049 : (powerIntervalFromScaled (8/9:ℚ) (9522912305044,9522912305059)).Valid (8/9:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid050 : (powerIntervalFromScaled (16/17:ℚ) (9751524205490,9751524205499)).Valid (16/17:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid051 : (powerIntervalFromScaled (64:ℚ) (56186556927182,56186556929676)).Valid (64:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid052 : (powerIntervalFromScaled (7/8:ℚ) (8092541564778,8092541564792)).Valid (7/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid053 : (powerIntervalFromScaled (16/19:ℚ) (9311598671857,9311598671877)).Valid (16/19:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid054 : (powerIntervalFromScaled (32/33:ℚ) (9873098158866,9873098158873)).Valid (32/33:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid055 : (powerIntervalFromScaled (16/21:ℚ) (8932733077260,8932733077289)).Valid (16/21:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid056 : (powerIntervalFromScaled (13/16:ℚ) (7195706193738,7195706193757)).Valid (13/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid057 : (powerIntervalFromScaled (11/16:ℚ) (5521833861285,5521833861310)).Valid (11/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid058 : (powerIntervalFromScaled (3/64:ℚ) (78251337374,78251337380)).Valid (3/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid059 : (powerIntervalFromScaled (5/16:ℚ) (1582545579396,1582545579418)).Valid (5/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid060 : (powerIntervalFromScaled (32/37:ℚ) (9415234931445,9415234931463)).Valid (32/37:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid061 : (powerIntervalFromScaled (32/35:ℚ) (9634907358756,9634907358768)).Valid (32/35:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid062 : (powerIntervalFromScaled (1/256:ℚ) (1524157901,1524157904)).Valid (1/256:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid063 : (powerIntervalFromScaled (15/16:ℚ) (9027666856548,9027666856557)).Valid (15/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid064 : (powerIntervalFromScaled (32/39:ℚ) (9211751364371,9211751364394)).Valid (32/39:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid065 : (powerIntervalFromScaled (9/16:ℚ) (4017478628693,4017478628721)).Valid (9/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid066 : (powerIntervalFromScaled (128:ℚ) (74915409236218,74915409240096)).Valid (128:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid067 : (powerIntervalFromScaled (32/45:ℚ) (8680575036273,8680575036307)).Valid (32/45:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid068 : (powerIntervalFromScaled (64/3:ℚ) (35613053098947,35613053100112)).Valid (64/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid069 : (powerIntervalFromScaled (5/32:ℚ) (527515193131,527515193144)).Valid (5/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid070 : (powerIntervalFromScaled (16/23:ℚ) (8601750288023,8601750288059)).Valid (16/23:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid071 : (powerIntervalFromScaled (32/41:ℚ) (9022521056363,9022521056390)).Valid (32/41:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid072 : (powerIntervalFromScaled (4/5:ℚ) (9115462537310,9115462537334)).Valid (4/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid073 : (powerIntervalFromScaled (8/11:ℚ) (8761918193088,8761918193121)).Valid (8/11:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid074 : (powerIntervalFromScaled (5/64:ℚ) (175838397709,175838397717)).Valid (5/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid075 : (powerIntervalFromScaled (30120655/33554432:ℚ) (8427296470972,8427296470985)).Valid (30120655/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid076 : (powerIntervalFromScaled (36988209/33554432:ℚ) (11669847216345,11669847216360)).Valid (36988209/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid077 : (powerIntervalFromScaled (7/16:ℚ) (2697513854924,2697513854951)).Valid (7/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid078 : (powerIntervalFromScaled (7/32:ℚ) (899171284973,899171284991)).Valid (7/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid079 : (powerIntervalFromScaled (14527789/33554432:ℚ) (2653299648944,2653299648971)).Valid (14527789/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid080 : (powerIntervalFromScaled (19026643/33554432:ℚ) (4068971986210,4068971986238)).Valid (19026643/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid081 : (powerIntervalFromScaled (3/128:ℚ) (26083779124,26083779128)).Valid (3/128:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid082 : (powerIntervalFromScaled (48082221/33554432:ℚ) (17685853683624,17685853683695)).Valid (48082221/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid083 : (powerIntervalFromScaled (5/128:ℚ) (58612799235,58612799240)).Valid (5/128:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid084 : (powerIntervalFromScaled (2/3:ℚ) (8451144436543,8451144436583)).Valid (2/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid085 : (powerIntervalFromScaled (32/61:ℚ) (7650940999994,7650941000050)).Valid (32/61:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid086 : (powerIntervalFromScaled (1824337/16777216:ℚ) (296965932046,296965932056)).Valid (1824337/16777216:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid087 : (powerIntervalFromScaled (24071101/33554432:ℚ) (5906944904800,5906944904824)).Valid (24071101/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid088 : (powerIntervalFromScaled (31730095/16777216:ℚ) (27456217857121,27456217857310)).Valid (31730095/16777216:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid089 : (powerIntervalFromScaled (43037763/33554432:ℚ) (14836591054297,14836591054340)).Valid (43037763/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid090 : (powerIntervalFromScaled (1/512:ℚ) (508052633,508052636)).Valid (1/512:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid091 : (powerIntervalFromScaled (22034301/33554432:ℚ) (5134588294944,5134588294970)).Valid (22034301/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid092 : (powerIntervalFromScaled (25/32:ℚ) (6762016379352,6762016379372)).Valid (25/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid093 : (powerIntervalFromScaled (28297347/33554432:ℚ) (7633191601609,7633191601626)).Valid (28297347/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid094 : (powerIntervalFromScaled (38811517/33554432:ℚ) (12594665310052,12594665310074)).Valid (38811517/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid095 : (powerIntervalFromScaled (32/55:ℚ) (7986893704408,7986893704457)).Valid (32/55:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) := by
  decide +kernel

private theorem valid096 : (powerIntervalFromScaled (23/32:ℚ) (5924903518724,5924903518747)).Valid (23/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

private theorem valid097 : (powerIntervalFromScaled (7/64:ℚ) (299723761657,299723761667)).Valid (7/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) := by
  decide +kernel

theorem solution :
    (
    (powerIntervalFromScaled (1/2:ℚ) (3333333333331,3333333333358)).Valid (1/2:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (1:ℚ) (10000000000000,10000000000000)).Valid (1:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (0:ℚ) (0,0)).Valid (0:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (1/4:ℚ) (1111111111109,1111111111128)).Valid (1/4:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (2:ℚ) (13333333333327,13333333333429)).Valid (2:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1/8:ℚ) (370370370368,370370370380)).Valid (1/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (1:ℚ) (10000000000000,10000000000000)).Valid (1:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (16:ℚ) (31604938271561,31604938272498)).Valid (16:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1/32:ℚ) (41152263373,41152263377)).Valid (1/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (32/31:ℚ) (10132640982837,10132640982843)).Valid (32/31:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1/16:ℚ) (123456790122,123456790128)).Valid (1/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (32/19:ℚ) (12415464895829,12415464895901)).Valid (32/19:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (4:ℚ) (17777777777764,17777777778030)).Valid (4:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (8:ℚ) (23703703703678,23703703704207)).Valid (8:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (4/3:ℚ) (11268192582103,11268192582140)).Valid (4/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (16/13:ℚ) (10900004648503,10900004648531)).Valid (16/13:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ))) ∧
    (
    (powerIntervalFromScaled (16/3:ℚ) (20032342368170,20032342368531)).Valid (16/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/3:ℚ) (26709789824219,26709789824896)).Valid (32/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (16/5:ℚ) (16205266733024,16205266733228)).Valid (16/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/23:ℚ) (11469000384071,11469000384114)).Valid (32/23:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32:ℚ) (42139917695400,42139917696960)).Valid (32:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (8/5:ℚ) (12153950049772,12153950049836)).Valid (8/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1/64:ℚ) (13717421123,13717421127)).Valid (1/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (16/15:ℚ) (10271478734561,10271478734571)).Valid (16/15:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (16/7:ℚ) (14093133609405,14093133609532)).Valid (16/7:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/29:ℚ) (10417024247062,10417024247076)).Valid (32/29:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/7:ℚ) (18790844812534,18790844812842)).Valid (32/7:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (8/3:ℚ) (15024256776133,15024256776293)).Valid (8/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (8/7:ℚ) (10569850207057,10569850207075)).Valid (8/7:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/11:ℚ) (15576743454422,15576743454603)).Valid (32/11:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/27:ℚ) (10730600979586,10730600979609)).Valid (32/27:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (3/4:ℚ) (6338358327432,6338358327455)).Valid (3/4:ℚ) (780239/492276:ℚ) (301994/190537:ℚ)) ∧
    (
    (powerIntervalFromScaled (32/21:ℚ) (11910310769712,11910310769768)).Valid (32/21:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/5:ℚ) (21607022310692,21607022311122)).Valid (32/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/25:ℚ) (11078887635931,11078887635963)).Valid (32/25:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (16/11:ℚ) (11682557590820,11682557590870)).Valid (16/11:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (16/9:ℚ) (12697216406738,12697216406818)).Valid (16/9:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/15:ℚ) (13695304979411,13695304979524)).Valid (32/15:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1/128:ℚ) (4572473707,4572473710)).Valid (1/128:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (3/8:ℚ) (2112786109142,2112786109167)).Valid (3/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (3/16:ℚ) (704262036380,704262036395)).Valid (3/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (32/13:ℚ) (14533339531334,14533339531476)).Valid (32/13:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1/2:ℚ) (7499999999946,7500000000004)).Valid (1/2:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (26005/33554432:ℚ) (117400024,117400027)).Valid (26005/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (5/8:ℚ) (4747636738191,4747636738218)).Valid (5/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (67082859/33554432:ℚ) (29981576675795,29981576676020)).Valid (67082859/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (32/17:ℚ) (13002032273991,13002032274081)).Valid (32/17:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/9:ℚ) (16929621875645,16929621875877)).Valid (32/9:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ))) ∧
    (
    (powerIntervalFromScaled (3/32:ℚ) (234754012125,234754012134)).Valid (3/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (8/9:ℚ) (9522912305044,9522912305059)).Valid (8/9:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (16/17:ℚ) (9751524205490,9751524205499)).Valid (16/17:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (64:ℚ) (56186556927182,56186556929676)).Valid (64:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (7/8:ℚ) (8092541564778,8092541564792)).Valid (7/8:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (16/19:ℚ) (9311598671857,9311598671877)).Valid (16/19:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/33:ℚ) (9873098158866,9873098158873)).Valid (32/33:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (16/21:ℚ) (8932733077260,8932733077289)).Valid (16/21:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (13/16:ℚ) (7195706193738,7195706193757)).Valid (13/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (11/16:ℚ) (5521833861285,5521833861310)).Valid (11/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (3/64:ℚ) (78251337374,78251337380)).Valid (3/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (5/16:ℚ) (1582545579396,1582545579418)).Valid (5/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (32/37:ℚ) (9415234931445,9415234931463)).Valid (32/37:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/35:ℚ) (9634907358756,9634907358768)).Valid (32/35:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1/256:ℚ) (1524157901,1524157904)).Valid (1/256:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (15/16:ℚ) (9027666856548,9027666856557)).Valid (15/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ)) ∧
    (
    (powerIntervalFromScaled (32/39:ℚ) (9211751364371,9211751364394)).Valid (32/39:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (9/16:ℚ) (4017478628693,4017478628721)).Valid (9/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (128:ℚ) (74915409236218,74915409240096)).Valid (128:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/45:ℚ) (8680575036273,8680575036307)).Valid (32/45:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (64/3:ℚ) (35613053098947,35613053100112)).Valid (64/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (5/32:ℚ) (527515193131,527515193144)).Valid (5/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (16/23:ℚ) (8601750288023,8601750288059)).Valid (16/23:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/41:ℚ) (9022521056363,9022521056390)).Valid (32/41:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (4/5:ℚ) (9115462537310,9115462537334)).Valid (4/5:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (8/11:ℚ) (8761918193088,8761918193121)).Valid (8/11:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (5/64:ℚ) (175838397709,175838397717)).Valid (5/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (30120655/33554432:ℚ) (8427296470972,8427296470985)).Valid (30120655/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (36988209/33554432:ℚ) (11669847216345,11669847216360)).Valid (36988209/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (7/16:ℚ) (2697513854924,2697513854951)).Valid (7/16:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (7/32:ℚ) (899171284973,899171284991)).Valid (7/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (14527789/33554432:ℚ) (2653299648944,2653299648971)).Valid (14527789/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ)) ∧
    (
    (powerIntervalFromScaled (19026643/33554432:ℚ) (4068971986210,4068971986238)).Valid (19026643/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (3/128:ℚ) (26083779124,26083779128)).Valid (3/128:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (48082221/33554432:ℚ) (17685853683624,17685853683695)).Valid (48082221/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (5/128:ℚ) (58612799235,58612799240)).Valid (5/128:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (2/3:ℚ) (8451144436543,8451144436583)).Valid (2/3:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (32/61:ℚ) (7650940999994,7650941000050)).Valid (32/61:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ)) ∧
    (powerIntervalFromScaled (1824337/16777216:ℚ) (296965932046,296965932056)).Valid (1824337/16777216:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (24071101/33554432:ℚ) (5906944904800,5906944904824)).Valid (24071101/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (31730095/16777216:ℚ) (27456217857121,27456217857310)).Valid (31730095/16777216:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (43037763/33554432:ℚ) (14836591054297,14836591054340)).Valid (43037763/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (1/512:ℚ) (508052633,508052636)).Valid (1/512:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (22034301/33554432:ℚ) (5134588294944,5134588294970)).Valid (22034301/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (25/32:ℚ) (6762016379352,6762016379372)).Valid (25/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (28297347/33554432:ℚ) (7633191601609,7633191601626)).Valid (28297347/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (38811517/33554432:ℚ) (12594665310052,12594665310074)).Valid (38811517/33554432:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (32/55:ℚ) (7986893704408,7986893704457)).Valid (32/55:ℚ) (2-(301994/190537:ℚ)) (2-(780239/492276:ℚ))) ∧
    (
    (powerIntervalFromScaled (23/32:ℚ) (5924903518724,5924903518747)).Valid (23/32:ℚ) (780239/492276:ℚ) (301994/190537:ℚ) ∧
    (powerIntervalFromScaled (7/64:ℚ) (299723761657,299723761667)).Valid (7/64:ℚ) (780239/492276:ℚ) (301994/190537:ℚ)) :=
  ⟨⟨valid000, valid001, valid002, valid003, valid004, valid005, valid006, valid007, valid008, valid009, valid010, valid011, valid012, valid013, valid014, valid015⟩,
   ⟨valid016, valid017, valid018, valid019, valid020, valid021, valid022, valid023, valid024, valid025, valid026, valid027, valid028, valid029, valid030, valid031⟩,
   ⟨valid032, valid033, valid034, valid035, valid036, valid037, valid038, valid039, valid040, valid041, valid042, valid043, valid044, valid045, valid046, valid047⟩,
   ⟨valid048, valid049, valid050, valid051, valid052, valid053, valid054, valid055, valid056, valid057, valid058, valid059, valid060, valid061, valid062, valid063⟩,
   ⟨valid064, valid065, valid066, valid067, valid068, valid069, valid070, valid071, valid072, valid073, valid074, valid075, valid076, valid077, valid078, valid079⟩,
   ⟨valid080, valid081, valid082, valid083, valid084, valid085, valid086, valid087, valid088, valid089, valid090, valid091, valid092, valid093, valid094, valid095⟩,
   ⟨valid096, valid097⟩⟩

#print axioms solution
