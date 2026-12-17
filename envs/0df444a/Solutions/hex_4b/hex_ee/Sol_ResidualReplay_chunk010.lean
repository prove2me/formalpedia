-- Prove2me | solution 1 for ResidualReplay.chunk010
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:19:16.069964+00:00
-- url     : https://prove2.me/submissions/f1186be0-1e9e-40eb-9936-d1a42eba3a6c

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r51597 : OptReplay.Span certDb 51597 51598 :=
  OptReplay.advanceRup certDb 51597 [(48431,354), (673,299), (17734,512)] (by decide +kernel)
private theorem r51598 : OptReplay.Span certDb 51598 51599 :=
  OptReplay.advanceRup certDb 51598 [(1252,86), (37117,95), (50344,7), (1249,78), (44870,71), (38550,102), (44485,111), (20453,31), (8901,230), (50354,159), (1237,512)] (by decide +kernel)
private theorem r51599 : OptReplay.Span certDb 51599 51600 :=
  OptReplay.advanceRup certDb 51599 [(29601,30), (46591,70), (34277,118), (50000,512)] (by decide +kernel)
private theorem r51600 : OptReplay.Span certDb 51600 51601 :=
  OptReplay.advanceRup certDb 51600 [(832,213), (50447,215), (863,239), (1252,86), (45485,110), (35467,512)] (by decide +kernel)
private theorem r51601 : OptReplay.Span certDb 51601 51602 :=
  OptReplay.advanceRup certDb 51601 [(45999,247), (41285,198), (40029,159), (40799,255), (40803,512)] (by decide +kernel)
private theorem r51602 : OptReplay.Span certDb 51602 51603 :=
  OptReplay.advanceRup certDb 51602 [(45001,255), (1246,190), (1237,30), (41279,230), (40357,111), (41485,119), (1261,238), (34277,71), (5794,223), (5785,167), (8898,512)] (by decide +kernel)
private theorem r51603 : OptReplay.Span certDb 51603 51604 :=
  OptReplay.advanceRup certDb 51603 [(827,237), (1261,238), (5656,205), (33109,148), (5677,197), (5659,157), (831,165), (46756,247), (36486,207), (49488,231), (1249,78), (8901,70), (44870,512)] (by decide +kernel)
private theorem r51604 : OptReplay.Span certDb 51604 51605 :=
  OptReplay.advanceRup certDb 51604 [(49956,7), (24308,14), (32569,512)] (by decide +kernel)
private theorem r51605 : OptReplay.Span certDb 51605 51606 :=
  OptReplay.advanceRup certDb 51605 [(41460,395), (1257,98), (21382,410), (24390,59), (43593,18), (31259,499), (27809,107), (1263,114), (22980,66), (37129,512)] (by decide +kernel)
private theorem r51606 : OptReplay.Span certDb 51606 51607 :=
  OptReplay.advanceRup certDb 51606 [(827,237), (778,253), (830,181), (832,213), (38839,172), (5656,205), (33109,148), (5677,197), (5659,157), (1114,111), (41797,119), (39588,31), (51604,55), (1261,238), (1237,158), (51603,191), (8886,150), (50447,215), (5820,207), (51598,512)] (by decide +kernel)
private theorem r51607 : OptReplay.Span certDb 51607 51608 :=
  OptReplay.advanceRup certDb 51607 [(50447,215), (1252,86), (51598,206), (37117,95), (47105,512)] (by decide +kernel)
private theorem r51608 : OptReplay.Span certDb 51608 51609 :=
  OptReplay.advanceRup certDb 51608 [(1201,39), (1200,47), (45662,127), (37117,95), (16477,110), (20160,512)] (by decide +kernel)
private theorem r51609 : OptReplay.Span certDb 51609 51610 :=
  OptReplay.advanceRup certDb 51609 [(28468,257), (32268,377), (31210,305), (618,329), (21378,258), (21379,306), (25638,512)] (by decide +kernel)
private theorem r51610 : OptReplay.Span certDb 51610 51611 :=
  OptReplay.advanceRup certDb 51610 [(593,287), (587,335), (14028,512)] (by decide +kernel)
private theorem r51611 : OptReplay.Span certDb 51611 51612 :=
  OptReplay.advanceRup certDb 51611 [(1249,206), (34996,512)] (by decide +kernel)
private theorem r51612 : OptReplay.Span certDb 51612 51613 :=
  OptReplay.advanceRup certDb 51612 [(44870,71), (1252,214), (47530,118), (51587,223), (7272,6), (51591,247), (43582,31), (8904,126), (6325,39), (31792,95), (48816,238), (34721,103), (41949,111), (1057,47), (50115,512)] (by decide +kernel)
private theorem r51613 : OptReplay.Span certDb 51613 51614 :=
  OptReplay.advanceRup certDb 51613 [(5659,157), (37117,95), (50344,7), (37002,119), (44485,111), (20453,31), (51603,159), (1237,512)] (by decide +kernel)
private theorem r51614 : OptReplay.Span certDb 51614 51615 :=
  OptReplay.advanceRup certDb 51614 [(51606,23), (33109,148), (5677,197), (832,213), (834,141), (831,165), (778,253), (827,237), (44870,71), (51613,87), (1252,214), (47530,118), (51587,223), (7272,6), (51612,54), (51591,247), (8904,126), (23800,512)] (by decide +kernel)
private theorem r51615 : OptReplay.Span certDb 51615 51616 :=
  OptReplay.advanceRup certDb 51615 [(46099,19), (26203,107), (44255,98), (23247,58), (24390,512)] (by decide +kernel)
private theorem r51616 : OptReplay.Span certDb 51616 51617 :=
  OptReplay.advanceRup certDb 51616 [(16942,507), (34747,467), (37179,402), (26809,443), (25713,482), (2593,419), (1251,82), (46975,499), (46977,512)] (by decide +kernel)
private theorem r51617 : OptReplay.Span certDb 51617 51618 :=
  OptReplay.advanceRup certDb 51617 [(28486,451), (37706,11), (23374,35), (8880,90), (21945,83), (27307,59), (1251,466), (51580,19), (45050,426), (27415,512)] (by decide +kernel)
private theorem r51618 : OptReplay.Span certDb 51618 51619 :=
  OptReplay.advanceRup certDb 51618 [(28486,451), (47037,411), (1236,26), (51617,115), (48865,443), (1245,58), (27307,91), (41936,11), (27812,512)] (by decide +kernel)
private theorem r51619 : OptReplay.Span certDb 51619 51620 :=
  OptReplay.advanceRup certDb 51619 [(47181,150), (50447,215), (51607,159), (7425,254), (1237,30), (50397,175), (34111,55), (8894,512)] (by decide +kernel)
private theorem r51620 : OptReplay.Span certDb 51620 51621 :=
  OptReplay.advanceRup certDb 51620 [(44485,87), (49865,118), (43689,207), (44845,151), (51590,512)] (by decide +kernel)
private theorem r51621 : OptReplay.Span certDb 51621 51622 :=
  OptReplay.advanceRup certDb 51621 [(43689,207), (35056,512)] (by decide +kernel)
private theorem r51622 : OptReplay.Span certDb 51622 51623 :=
  OptReplay.advanceRup certDb 51622 [(51606,23), (827,237), (778,253), (830,181), (832,213), (38839,172), (5656,205), (33109,148), (5677,197), (5659,157), (44870,71), (51614,191), (51620,111), (51621,86), (1168,55), (37002,119), (46591,31), (51596,150), (1237,158), (51607,512)] (by decide +kernel)
private theorem r51623 : OptReplay.Span certDb 51623 51624 :=
  OptReplay.advanceRup certDb 51623 [(832,213), (778,253), (5656,205), (51622,79), (1249,206), (43689,86), (33109,148), (5680,189), (827,237), (1261,238), (51599,151), (858,175), (35742,255), (51608,55), (16477,46), (34206,30), (45453,102), (44785,512)] (by decide +kernel)
private theorem r51624 : OptReplay.Span certDb 51624 51625 :=
  OptReplay.advanceRup certDb 51624 [(391,303), (377,375), (3297,295), (7305,298), (47120,512)] (by decide +kernel)
private theorem r51625 : OptReplay.Span certDb 51625 51626 :=
  OptReplay.advanceRup certDb 51625 [(652,339), (35318,275), (7512,370), (7470,272), (41978,355), (3684,353), (7518,512)] (by decide +kernel)
private theorem r51626 : OptReplay.Span certDb 51626 51627 :=
  OptReplay.advanceRup certDb 51626 [(832,213), (827,237), (778,253), (830,181), (38839,172), (45662,87), (1252,214), (50447,151), (5659,157), (51538,190), (51614,512)] (by decide +kernel)
private theorem r51627 : OptReplay.Span certDb 51627 51628 :=
  OptReplay.advanceRup certDb 51627 [(827,237), (778,253), (830,181), (832,213), (38839,172), (5656,205), (1249,206), (17230,110), (43689,126), (49950,512)] (by decide +kernel)
private theorem r51628 : OptReplay.Span certDb 51628 51629 :=
  OptReplay.advanceRup certDb 51628 [(33109,148), (5680,189), (1246,190), (827,237), (778,253), (830,181), (832,213), (38839,172), (5656,205), (5677,197), (5659,157), (51600,151), (51601,214), (49928,175), (51602,158), (6102,207), (923,223), (50238,143), (1249,78), (41292,166), (35813,87), (40102,119), (43686,126), (49111,71), (45665,111), (22860,512)] (by decide +kernel)
private theorem r51629 : OptReplay.Span certDb 51629 51630 :=
  OptReplay.advanceRup certDb 51629 [(48412,99), (37780,11), (41926,115), (46598,107), (7279,512)] (by decide +kernel)
private theorem r51630 : OptReplay.Span certDb 51630 51631 :=
  OptReplay.advanceRup certDb 51630 [(28486,451), (25628,459), (26495,474), (51618,512)] (by decide +kernel)
private theorem r51631 : OptReplay.Span certDb 51631 51632 :=
  OptReplay.advanceRup certDb 51631 [(42970,14), (31019,512)] (by decide +kernel)
private theorem r51632 : OptReplay.Span certDb 51632 51633 :=
  OptReplay.advanceRup certDb 51632 [(832,213), (1169,79), (1172,55), (1249,206), (7288,30), (43577,247), (36486,239), (44785,103), (45485,110), (51631,512)] (by decide +kernel)
private theorem r51633 : OptReplay.Span certDb 51633 51634 :=
  OptReplay.advanceRup certDb 51633 [(51628,23), (33109,148), (5680,189), (1246,190), (832,213), (831,165), (778,253), (1252,214), (51627,78), (51591,247), (51587,223), (8904,512)] (by decide +kernel)
private theorem r51634 : OptReplay.Span certDb 51634 51635 :=
  OptReplay.advanceRup certDb 51634 [(40781,315), (38848,337), (38849,313), (7500,512)] (by decide +kernel)
private theorem r51635 : OptReplay.Span certDb 51635 51636 :=
  OptReplay.advanceRup certDb 51635 [(1401,501), (16942,507), (24390,91), (1206,51), (1124,107), (34528,115), (27812,10), (28449,67), (38171,512)] (by decide +kernel)
private theorem r51636 : OptReplay.Span certDb 51636 51637 :=
  OptReplay.advanceRup certDb 51636 [(1257,98), (48746,11), (24387,90), (51605,512)] (by decide +kernel)
private theorem r51637 : OptReplay.Span certDb 51637 51638 :=
  OptReplay.advanceRup certDb 51637 [(1401,501), (16942,507), (1257,98), (46260,35), (51636,58), (24390,91), (1124,107), (34528,115), (51635,458), (26565,19), (27802,512)] (by decide +kernel)
private theorem r51638 : OptReplay.Span certDb 51638 51639 :=
  OptReplay.advanceRup certDb 51638 [(46979,413), (16942,507), (27944,411), (24205,419), (51616,475), (25628,499), (1236,26), (26802,442), (35098,512)] (by decide +kernel)
private theorem r51639 : OptReplay.Span certDb 51639 51640 :=
  OptReplay.advanceRup certDb 51639 [(24390,99), (34519,512)] (by decide +kernel)
private theorem r51640 : OptReplay.Span certDb 51640 51641 :=
  OptReplay.advanceRup certDb 51640 [(427,379), (652,339), (7516,344), (7512,370), (30923,305), (4062,307), (21379,512)] (by decide +kernel)
private theorem r51641 : OptReplay.Span certDb 51641 51642 :=
  OptReplay.advanceRup certDb 51641 [(7470,272), (7451,322), (36309,329), (37925,331), (7508,512)] (by decide +kernel)
private theorem r51642 : OptReplay.Span certDb 51642 51643 :=
  OptReplay.advanceRup certDb 51642 [(5656,205), (37698,127), (33606,79), (51633,86), (1249,206), (29251,38), (39666,512)] (by decide +kernel)
private theorem r51643 : OptReplay.Span certDb 51643 51644 :=
  OptReplay.advanceRup certDb 51643 [(711,291), (20117,512)] (by decide +kernel)
private theorem r51644 : OptReplay.Span certDb 51644 51645 :=
  OptReplay.advanceRup certDb 51644 [(5912,185), (879,193), (7404,440), (7408,448), (35186,512)] (by decide +kernel)
private theorem r51645 : OptReplay.Span certDb 51645 51646 :=
  OptReplay.advanceRup certDb 51645 [(7376,408), (296,433), (3084,441), (2951,401), (16682,512)] (by decide +kernel)
private theorem r51646 : OptReplay.Span certDb 51646 51647 :=
  OptReplay.advanceRup certDb 51646 [(27583,413), (41592,512)] (by decide +kernel)
private theorem r51647 : OptReplay.Span certDb 51647 51648 :=
  OptReplay.advanceRup certDb 51647 [(47035,475), (1233,18), (1254,90), (7035,512)] (by decide +kernel)
private theorem r51648 : OptReplay.Span certDb 51648 51649 :=
  OptReplay.advanceRup certDb 51648 [(7476,282), (21389,274), (3612,512)] (by decide +kernel)
private theorem r51649 : OptReplay.Span certDb 51649 51650 :=
  OptReplay.advanceRup certDb 51649 [(51525,275), (23668,512)] (by decide +kernel)
private theorem r51650 : OptReplay.Span certDb 51650 51651 :=
  OptReplay.advanceRup certDb 51650 [(28426,419), (99,499), (47734,512)] (by decide +kernel)
private theorem r51651 : OptReplay.Span certDb 51651 51652 :=
  OptReplay.advanceRup certDb 51651 [(38458,287), (3277,359), (7377,158), (7431,230), (49488,512)] (by decide +kernel)
private theorem r51652 : OptReplay.Span certDb 51652 51653 :=
  OptReplay.advanceRup certDb 51652 [(45001,215), (49275,206), (5359,231), (40516,30), (774,159), (40538,7), (40536,512)] (by decide +kernel)
private theorem r51653 : OptReplay.Span certDb 51653 51654 :=
  OptReplay.advanceRup certDb 51653 [(4092,369), (4473,337), (40825,512)] (by decide +kernel)
private theorem r51654 : OptReplay.Span certDb 51654 51655 :=
  OptReplay.advanceRup certDb 51654 [(45061,355), (5231,323), (21313,330), (21388,282), (48339,512)] (by decide +kernel)
private theorem r51655 : OptReplay.Span certDb 51655 51656 :=
  OptReplay.advanceRup certDb 51655 [(48300,297), (716,273), (7391,302), (7370,278), (40051,512)] (by decide +kernel)
private theorem r51656 : OptReplay.Span certDb 51656 51657 :=
  OptReplay.advanceRup certDb 51656 [(720,287), (3337,303), (7377,280), (7391,296), (21890,512)] (by decide +kernel)
private theorem r51657 : OptReplay.Span certDb 51657 51658 :=
  OptReplay.advanceRup certDb 51657 [(34562,321), (7409,326), (51655,305), (41271,310), (51656,279), (7370,272), (753,281), (5283,297), (7377,286), (7391,302), (3336,512)] (by decide +kernel)
private theorem r51658 : OptReplay.Span certDb 51658 51659 :=
  OptReplay.advanceRup certDb 51658 [(41623,175), (7439,374), (7391,302), (3843,512)] (by decide +kernel)
private theorem r51659 : OptReplay.Span certDb 51659 51660 :=
  OptReplay.advanceRup certDb 51659 [(43577,207), (33357,239), (44692,70), (1249,78), (45485,110), (1108,512)] (by decide +kernel)
private theorem r51660 : OptReplay.Span certDb 51660 51661 :=
  OptReplay.advanceRup certDb 51660 [(46969,429), (1419,501), (1515,453), (46979,468), (28594,492), (50232,505), (7408,448), (51595,392), (34004,512)] (by decide +kernel)
private theorem r51661 : OptReplay.Span certDb 51661 51662 :=
  OptReplay.advanceRup certDb 51661 [(45711,389), (46969,429), (7346,384), (51660,413), (7376,408), (371,393), (13993,416), (33529,449), (32157,473), (7408,452), (46680,433), (18479,437), (7400,512)] (by decide +kernel)
private theorem r51662 : OptReplay.Span certDb 51662 51663 :=
  OptReplay.advanceRup certDb 51662 [(41716,453), (46090,437), (38361,477), (7408,448), (7400,432), (49094,393), (34685,512)] (by decide +kernel)
private theorem r51663 : OptReplay.Span certDb 51663 51664 :=
  OptReplay.advanceRup certDb 51663 [(51662,389), (7532,428), (7346,384), (28038,461), (50359,457), (7415,512)] (by decide +kernel)
private theorem r51664 : OptReplay.Span certDb 51664 51665 :=
  OptReplay.advanceRup certDb 51664 [(51661,421), (7380,416), (51663,409), (7376,412), (38172,461), (27583,437), (35,389), (7415,456), (7400,432), (7346,384), (3088,512)] (by decide +kernel)
private theorem r51665 : OptReplay.Span certDb 51665 51666 :=
  OptReplay.advanceRup certDb 51665 [(7532,428), (7346,384), (33529,449), (27460,400), (7408,452), (40362,497), (19094,441), (1748,433), (41721,493), (34779,500), (14039,476), (7400,436), (23576,512)] (by decide +kernel)
private theorem r51666 : OptReplay.Span certDb 51666 51667 :=
  OptReplay.advanceRup certDb 51666 [(7442,504), (51665,388), (40406,493), (44143,429), (47441,453), (43988,449), (7408,512)] (by decide +kernel)
private theorem r51667 : OptReplay.Span certDb 51667 51668 :=
  OptReplay.advanceRup certDb 51667 [(7442,504), (7380,416), (51666,413), (7376,408), (24397,385), (1736,449), (1749,425), (1753,393), (7346,388), (7408,452), (16633,428), (40786,512)] (by decide +kernel)
private theorem r51668 : OptReplay.Span certDb 51668 51669 :=
  OptReplay.advanceRup certDb 51668 [(46489,405), (362,393), (27460,400), (50227,452), (1748,433), (3121,437), (7400,512)] (by decide +kernel)
private theorem r51669 : OptReplay.Span certDb 51669 51670 :=
  OptReplay.advanceRup certDb 51669 [(45711,389), (7346,384), (7442,504), (51668,417), (45601,401), (46489,405), (66,465), (34711,445), (41721,493), (3121,437), (26175,469), (49994,461), (7400,432), (16634,448), (7415,456), (33524,512)] (by decide +kernel)
private theorem r51670 : OptReplay.Span certDb 51670 51671 :=
  OptReplay.advanceRup certDb 51670 [(51664,509), (7442,504), (51667,420), (45711,389), (7346,384), (24397,409), (7376,412), (46489,405), (51669,453), (7533,468), (7408,448), (40348,492), (33731,457), (50232,428), (7415,460), (31435,512)] (by decide +kernel)
private theorem r51671 : OptReplay.Span certDb 51671 51672 :=
  OptReplay.advanceRup certDb 51671 [(45711,389), (36904,485), (35687,405), (49960,453), (19952,445), (225,477), (7346,384), (50229,512)] (by decide +kernel)
private theorem r51672 : OptReplay.Span certDb 51672 51673 :=
  OptReplay.advanceRup certDb 51672 [(33529,449), (7408,452), (49948,512)] (by decide +kernel)
private theorem r51673 : OptReplay.Span certDb 51673 51674 :=
  OptReplay.advanceRup certDb 51673 [(7442,504), (51671,421), (7380,416), (51672,385), (7346,388), (46013,460), (352,429), (21492,453), (43988,449), (7408,512)] (by decide +kernel)
private theorem r51674 : OptReplay.Span certDb 51674 51675 :=
  OptReplay.advanceRup certDb 51674 [(51670,396), (51673,508), (49975,421), (31434,413), (40558,477), (38382,389), (7380,416), (7376,408), (7346,384), (204,481), (50359,457), (33529,449), (49071,489), (7566,512)] (by decide +kernel)
private theorem r51675 : OptReplay.Span certDb 51675 51676 :=
  OptReplay.advanceRup certDb 51675 [(779,253), (832,213), (834,141), (827,237), (830,181), (831,165), (33109,148), (5659,157), (5658,189), (5657,197), (5656,205), (47058,133), (51674,512)] (by decide +kernel)
private theorem r51676 : OptReplay.Span certDb 51676 51677 :=
  OptReplay.advanceRup certDb 51676 [(49975,421), (31434,413), (28004,429), (38382,389), (7376,408), (45575,405), (48453,401), (7369,512)] (by decide +kernel)
private theorem r51677 : OptReplay.Span certDb 51677 51678 :=
  OptReplay.advanceRup certDb 51677 [(1736,449), (68,441), (7408,452), (14039,476), (39768,512)] (by decide +kernel)
private theorem r51678 : OptReplay.Span certDb 51678 51679 :=
  OptReplay.advanceRup certDb 51678 [(40435,473), (13997,480), (44742,449), (49342,425), (1678,465), (14060,512)] (by decide +kernel)
private theorem r51679 : OptReplay.Span certDb 51679 51680 :=
  OptReplay.advanceRup certDb 51679 [(7380,416), (51677,409), (7376,412), (290,461), (27576,437), (51678,388), (368,512)] (by decide +kernel)
private theorem r51680 : OptReplay.Span certDb 51680 51681 :=
  OptReplay.advanceRup certDb 51680 [(7355,132), (48832,149), (51676,509), (7442,504), (51679,420), (36904,485), (49960,453), (19952,445), (350,429), (7408,448), (41753,493), (7563,512)] (by decide +kernel)
private theorem r51681 : OptReplay.Span certDb 51681 51682 :=
  OptReplay.advanceRup certDb 51681 [(41753,493), (7563,444), (45496,501), (22497,413), (24954,512)] (by decide +kernel)
private theorem r51682 : OptReplay.Span certDb 51682 51683 :=
  OptReplay.advanceRup certDb 51682 [(7442,504), (51681,428), (341,437), (31435,461), (7415,456), (24984,465), (1725,425), (14060,512)] (by decide +kernel)
private theorem r51683 : OptReplay.Span certDb 51683 51684 :=
  OptReplay.advanceRup certDb 51683 [(36884,409), (1681,481), (13997,512)] (by decide +kernel)
private theorem r51684 : OptReplay.Span certDb 51684 51685 :=
  OptReplay.advanceRup certDb 51684 [(7415,456), (51683,425), (14060,464), (1679,481), (1711,409), (13997,512)] (by decide +kernel)
private theorem r51685 : OptReplay.Span certDb 51685 51686 :=
  OptReplay.advanceRup certDb 51685 [(7442,504), (45711,389), (51682,449), (7408,452), (182,485), (41591,412), (46489,405), (3121,437), (7369,400), (51684,460), (49994,492), (139,512)] (by decide +kernel)
private theorem r51686 : OptReplay.Span certDb 51686 51687 :=
  OptReplay.advanceRup certDb 51686 [(218,477), (139,493), (26557,405), (14039,440), (41743,428), (7369,400), (41934,409), (1687,481), (40786,389), (13997,512)] (by decide +kernel)
private theorem r51687 : OptReplay.Span certDb 51687 51688 :=
  OptReplay.advanceRup certDb 51687 [(7415,456), (47651,400), (51684,436), (47487,477), (14039,440), (41934,409), (1687,481), (13997,512)] (by decide +kernel)
private theorem r51688 : OptReplay.Span certDb 51688 51689 :=
  OptReplay.advanceRup certDb 51688 [(51687,388), (44830,429), (262,469), (47491,437), (7562,512)] (by decide +kernel)
private theorem r51689 : OptReplay.Span certDb 51689 51690 :=
  OptReplay.advanceRup certDb 51689 [(7408,452), (51686,461), (51688,512)] (by decide +kernel)
private theorem r51690 : OptReplay.Span certDb 51690 51691 :=
  OptReplay.advanceRup certDb 51690 [(7355,132), (48832,149), (7442,504), (51685,421), (7380,416), (51689,448), (44742,481), (1736,409), (1734,425), (13997,388), (7376,412), (7390,428), (44143,512)] (by decide +kernel)
private theorem r51691 : OptReplay.Span certDb 51691 51692 :=
  OptReplay.advanceRup certDb 51691 [(1736,409), (1714,465), (1734,425), (7376,412), (38172,461), (27583,437), (14060,512)] (by decide +kernel)
private theorem r51692 : OptReplay.Span certDb 51692 51693 :=
  OptReplay.advanceRup certDb 51692 [(33529,385), (44742,481), (51691,505), (7528,408), (3150,401), (3075,457), (7369,404), (7415,460), (45575,428), (28038,512)] (by decide +kernel)
private theorem r51693 : OptReplay.Span certDb 51693 51694 :=
  OptReplay.advanceRup certDb 51693 [(40784,493), (7380,416), (51692,449), (7408,452), (38608,477), (41716,389), (47571,405), (14039,440), (48943,412), (7369,400), (337,425), (2966,465), (38172,461), (27583,437), (14060,512)] (by decide +kernel)
private theorem r51694 : OptReplay.Span certDb 51694 51695 :=
  OptReplay.advanceRup certDb 51694 [(46969,429), (7390,424), (45711,389), (7408,452), (1515,413), (7376,408), (18479,437), (48453,401), (23626,441), (14034,512)] (by decide +kernel)
private theorem r51695 : OptReplay.Span certDb 51695 51696 :=
  OptReplay.advanceRup certDb 51695 [(14034,440), (40484,417), (3140,393), (13993,512)] (by decide +kernel)
private theorem r51696 : OptReplay.Span certDb 51696 51697 :=
  OptReplay.advanceRup certDb 51696 [(337,417), (3140,393), (13993,512)] (by decide +kernel)
private theorem r51697 : OptReplay.Span certDb 51697 51698 :=
  OptReplay.advanceRup certDb 51697 [(13993,392), (16688,472), (248,512)] (by decide +kernel)
private theorem r51698 : OptReplay.Span certDb 51698 51699 :=
  OptReplay.advanceRup certDb 51698 [(46969,429), (45711,389), (7369,404), (46489,413), (44147,460), (7376,408), (51695,436), (24320,477), (18479,453), (1401,501), (324,445), (51696,441), (51697,416), (2959,465), (1749,505), (14079,512)] (by decide +kernel)
private theorem r51699 : OptReplay.Span certDb 51699 51700 :=
  OptReplay.advanceRup certDb 51699 [(51675,229), (779,253), (832,213), (834,141), (7355,132), (48832,149), (47068,197), (7374,180), (5681,173), (5673,205), (837,165), (51680,397), (51690,508), (51693,420), (45711,389), (46969,429), (7390,424), (51694,448), (51698,400), (3148,417), (3149,393), (13993,512)] (by decide +kernel)
private theorem r51700 : OptReplay.Span certDb 51700 51701 :=
  OptReplay.advanceRup certDb 51700 [(7396,172), (50447,215), (44857,247), (863,239), (1252,86), (7425,222), (1261,110), (47710,103), (45662,127), (45690,207), (36782,7), (922,167), (1249,78), (7273,30), (50319,512)] (by decide +kernel)
private theorem r51701 : OptReplay.Span certDb 51701 51702 :=
  OptReplay.advanceRup certDb 51701 [(779,253), (832,213), (1261,110), (47710,103), (35467,87), (44284,71), (40357,31), (45665,127), (7273,6), (8904,222), (50373,512)] (by decide +kernel)
private theorem r51702 : OptReplay.Span certDb 51702 51703 :=
  OptReplay.advanceRup certDb 51702 [(41623,175), (7391,302), (663,335), (41299,262), (49291,376), (51658,368), (5289,287), (49484,273), (24840,512)] (by decide +kernel)
private theorem r51703 : OptReplay.Span certDb 51703 51704 :=
  OptReplay.advanceRup certDb 51703 [(1234,22), (51652,255), (41623,175), (7391,302), (663,335), (51701,238), (36486,207), (37182,223), (860,199), (7416,328), (51702,256), (34915,321), (41338,377), (7409,326), (7443,382), (40051,279), (3292,351), (3225,375), (7370,272), (7427,344), (7439,368), (4120,512)] (by decide +kernel)
private theorem r51704 : OptReplay.Span certDb 51704 51705 :=
  OptReplay.advanceRup certDb 51704 [(46912,159), (36831,87), (49047,215), (1252,512)] (by decide +kernel)
private theorem r51705 : OptReplay.Span certDb 51705 51706 :=
  OptReplay.advanceRup certDb 51705 [(445,377), (737,289), (7443,382), (7381,294), (49832,279), (51657,313), (457,375), (7370,272), (34306,369), (7439,512)] (by decide +kernel)
private theorem r51706 : OptReplay.Span certDb 51706 51707 :=
  OptReplay.advanceRup certDb 51706 [(7443,382), (49305,328), (3322,335), (49291,512)] (by decide +kernel)
private theorem r51707 : OptReplay.Span certDb 51707 51708 :=
  OptReplay.advanceRup certDb 51707 [(860,199), (37182,223), (36486,207), (41623,175), (7350,224), (7349,208), (33274,167), (51705,257), (41299,262), (51706,376), (49518,273), (441,337), (7370,278), (7448,320), (720,287), (27624,375), (682,327), (5096,335), (49273,289), (49906,512)] (by decide +kernel)
private theorem r51708 : OptReplay.Span certDb 51708 51709 :=
  OptReplay.advanceRup certDb 51708 [(41299,262), (51706,376), (49518,273), (441,337), (32297,345), (7370,278), (7448,320), (7427,350), (5096,335), (44813,512)] (by decide +kernel)
private theorem r51709 : OptReplay.Span certDb 51709 51710 :=
  OptReplay.advanceRup certDb 51709 [(832,213), (51675,229), (929,205), (5682,181), (5640,237), (7396,172), (17266,165), (51652,255), (51700,151), (5683,149), (1234,22), (51704,247), (41623,175), (51701,238), (36486,207), (41269,214), (860,199), (37182,223), (51703,296), (51707,158), (49488,231), (50238,143), (51708,256), (445,377), (7443,382), (49832,279), (7370,272), (5283,313), (50453,329), (34306,369), (7416,334), (7439,374), (3214,512)] (by decide +kernel)
private theorem r51710 : OptReplay.Span certDb 51710 51711 :=
  OptReplay.advanceRup certDb 51710 [(24055,329), (445,377), (42072,321), (37446,360), (7443,382), (7409,326), (4091,369), (36025,375), (7439,512)] (by decide +kernel)
private theorem r51711 : OptReplay.Span certDb 51711 51712 :=
  OptReplay.advanceRup certDb 51711 [(3288,351), (35988,327), (7427,344), (7409,320), (29511,512)] (by decide +kernel)
private theorem r51712 : OptReplay.Span certDb 51712 51713 :=
  OptReplay.advanceRup certDb 51712 [(24055,329), (7416,334), (51710,257), (41299,262), (51711,383), (7443,376), (30923,345), (49042,273), (7427,350), (7370,278), (4767,512)] (by decide +kernel)
private theorem r51713 : OptReplay.Span certDb 51713 51714 :=
  OptReplay.advanceRup certDb 51713 [(41299,262), (391,383), (729,271), (7443,376), (30923,345), (7427,350), (4765,335), (34506,327), (7416,328), (7409,320), (28524,512)] (by decide +kernel)
private theorem r51714 : OptReplay.Span certDb 51714 51715 :=
  OptReplay.advanceRup certDb 51714 [(51675,229), (832,213), (5682,181), (929,205), (7396,172), (17266,165), (5640,237), (5683,149), (51652,255), (51700,151), (1234,22), (51704,247), (41623,175), (51701,238), (36486,207), (37182,223), (860,199), (51709,311), (41271,304), (51712,297), (7391,302), (51713,256), (34915,321), (41338,377), (7409,326), (7443,382), (20197,319), (40051,279), (7370,272), (35986,335), (36309,329), (7416,512)] (by decide +kernel)
private theorem r51715 : OptReplay.Span certDb 51715 51716 :=
  OptReplay.advanceRup certDb 51715 [(7409,326), (23500,343), (23290,279), (7416,328), (36069,337), (36309,273), (7370,150), (41302,214), (50447,512)] (by decide +kernel)
private theorem r51716 : OptReplay.Span certDb 51716 51717 :=
  OptReplay.advanceRup certDb 51716 [(7409,326), (779,253), (832,213), (1249,78), (51715,334), (37331,287), (38222,303), (7391,174), (49928,215), (1252,86), (35813,23), (38550,102), (44485,111), (47714,512)] (by decide +kernel)
private theorem r51717 : OptReplay.Span certDb 51717 51718 :=
  OptReplay.advanceRup certDb 51717 [(33742,231), (1258,102), (47712,79), (47711,512)] (by decide +kernel)
private theorem r51718 : OptReplay.Span certDb 51718 51719 :=
  OptReplay.advanceRup certDb 51718 [(35985,377), (7443,382), (34915,321), (35987,263), (51716,512)] (by decide +kernel)
private theorem r51719 : OptReplay.Span certDb 51719 51720 :=
  OptReplay.advanceRup certDb 51719 [(856,231), (861,151), (1258,102), (1234,22), (6856,95), (40326,119), (44231,512)] (by decide +kernel)
private theorem r51720 : OptReplay.Span certDb 51720 51721 :=
  OptReplay.advanceRup certDb 51720 [(1246,62), (779,253), (832,213), (1106,111), (6856,95), (6878,39), (47714,22), (42059,512)] (by decide +kernel)
private theorem r51721 : OptReplay.Span certDb 51721 51722 :=
  OptReplay.advanceRup certDb 51721 [(51718,257), (51713,512)] (by decide +kernel)
private theorem r51722 : OptReplay.Span certDb 51722 51723 :=
  OptReplay.advanceRup certDb 51722 [(51721,254), (49275,512)] (by decide +kernel)
private theorem r51723 : OptReplay.Span certDb 51723 51724 :=
  OptReplay.advanceRup certDb 51723 [(1246,62), (17266,165), (779,253), (832,213), (51717,207), (1249,78), (51719,199), (51720,103), (1258,230), (38550,87), (1252,214), (49928,175), (5776,223), (7391,302), (51722,512)] (by decide +kernel)
private theorem r51724 : OptReplay.Span certDb 51724 51725 :=
  OptReplay.advanceRup certDb 51724 [(832,213), (5682,181), (929,205), (7396,172), (17266,165), (5640,237), (5683,149), (47593,133), (779,253), (834,141), (44913,127), (1261,110), (44249,150), (45839,79), (47013,119), (1114,23), (49959,143), (50447,215), (1249,206), (1252,86), (36832,247), (37117,95), (50344,7), (16464,14), (47105,159), (8877,230), (36463,102), (47719,512)] (by decide +kernel)
private theorem r51725 : OptReplay.Span certDb 51725 51726 :=
  OptReplay.advanceRup certDb 51725 [(17266,165), (832,213), (779,253), (51717,207), (1249,78), (51720,103), (1258,230), (1246,62), (38550,87), (1252,214), (5776,223), (50447,151), (33743,247), (51719,199), (49275,255), (41271,304), (51723,296), (51712,512)] (by decide +kernel)
private theorem r51726 : OptReplay.Span certDb 51726 51727 :=
  OptReplay.advanceRup certDb 51726 [(49275,255), (24055,329), (7416,334), (51710,257), (41299,262), (51706,376), (5096,279), (49518,273), (7370,512)] (by decide +kernel)
private theorem r51727 : OptReplay.Span certDb 51727 51728 :=
  OptReplay.advanceRup certDb 51727 [(51726,305), (49275,255), (41299,262), (51706,376), (49518,273), (40665,329), (7370,278), (7416,334), (5096,512)] (by decide +kernel)
private theorem r51728 : OptReplay.Span certDb 51728 51729 :=
  OptReplay.advanceRup certDb 51728 [(49275,255), (51727,256), (445,377), (7443,382), (49832,279), (7370,272), (5283,313), (50453,329), (34306,369), (7416,334), (7439,374), (3214,512)] (by decide +kernel)
private theorem r51729 : OptReplay.Span certDb 51729 51730 :=
  OptReplay.advanceRup certDb 51729 [(7391,302), (663,335), (34915,321), (41338,377), (7409,326), (7443,382), (40051,279), (3336,287), (7370,272), (36491,512)] (by decide +kernel)
private theorem r51730 : OptReplay.Span certDb 51730 51731 :=
  OptReplay.advanceRup certDb 51730 [(51675,229), (779,253), (832,213), (51699,156), (929,205), (5682,181), (5683,149), (5640,237), (7396,172), (17266,165), (51714,191), (1246,62), (51724,238), (51717,207), (49275,255), (1249,78), (51719,199), (51720,103), (1258,230), (38550,87), (33743,247), (1252,214), (49928,175), (50447,151), (44242,166), (5776,223), (51725,310), (44230,143), (51728,297), (7391,302), (663,335), (7416,328), (51729,257), (41299,262), (49291,376), (5291,279), (5289,287), (3843,375), (7370,272), (7439,368), (49484,512)] (by decide +kernel)
private theorem r51731 : OptReplay.Span certDb 51731 51732 :=
  OptReplay.advanceRup certDb 51731 [(1234,22), (39588,31), (51604,55), (8886,512)] (by decide +kernel)
private theorem r51732 : OptReplay.Span certDb 51732 51733 :=
  OptReplay.advanceRup certDb 51732 [(1114,111), (39588,31), (51604,55), (1237,158), (40017,102), (5793,231), (34982,71), (8901,512)] (by decide +kernel)
private theorem r51733 : OptReplay.Span certDb 51733 51734 :=
  OptReplay.advanceRup certDb 51733 [(5827,175), (48744,126), (1243,46), (1057,512)] (by decide +kernel)
private theorem r51734 : OptReplay.Span certDb 51734 51735 :=
  OptReplay.advanceRup certDb 51734 [(49275,255), (814,247), (51732,23), (51733,159), (1237,30), (41279,230), (34111,55), (50006,215), (5792,167), (1252,86), (8895,102), (6505,119), (39339,512)] (by decide +kernel)
private theorem r51735 : OptReplay.Span certDb 51735 51736 :=
  OptReplay.advanceRup certDb 51735 [(5638,237), (5679,173), (931,197), (934,157), (5678,181), (5680,149), (832,213), (51734,151), (1234,22), (51731,190), (1114,111), (39588,31), (51604,55), (33357,247), (1237,158), (44195,102), (49488,231), (34982,71), (8901,512)] (by decide +kernel)
private theorem r51736 : OptReplay.Span certDb 51736 51737 :=
  OptReplay.advanceRup certDb 51736 [(8901,110), (7300,94), (42023,87), (48362,512)] (by decide +kernel)
private theorem r51737 : OptReplay.Span certDb 51737 51738 :=
  OptReplay.advanceRup certDb 51737 [(25983,119), (44771,512)] (by decide +kernel)
private theorem r51738 : OptReplay.Span certDb 51738 51739 :=
  OptReplay.advanceRup certDb 51738 [(862,175), (863,151), (1243,46), (1234,22), (49952,39), (47548,15), (1240,166), (5785,231), (1258,102), (51736,70), (1170,87), (48360,95), (51036,127), (45621,55), (51737,30), (39253,512)] (by decide +kernel)
private theorem r51739 : OptReplay.Span certDb 51739 51740 :=
  OptReplay.advanceRup certDb 51739 [(49275,255), (1258,102), (41279,158), (49476,39), (35107,111), (1052,127), (1135,7), (7309,46), (37949,87), (48537,150), (34074,512)] (by decide +kernel)
private theorem r51740 : OptReplay.Span certDb 51740 51741 :=
  OptReplay.advanceRup certDb 51740 [(1052,127), (1135,7), (33967,86), (37949,512)] (by decide +kernel)
private theorem r51741 : OptReplay.Span certDb 51741 51742 :=
  OptReplay.advanceRup certDb 51741 [(33743,247), (5792,151), (5789,175), (5778,223), (49808,47), (1243,512)] (by decide +kernel)
private theorem r51742 : OptReplay.Span certDb 51742 51743 :=
  OptReplay.advanceRup certDb 51742 [(719,295), (5289,287), (49015,327), (3843,375), (7381,288), (7409,320), (49273,512)] (by decide +kernel)
private theorem r51743 : OptReplay.Span certDb 51743 51744 :=
  OptReplay.advanceRup certDb 51743 [(3716,321), (37503,369), (7409,326), (7439,374), (33942,512)] (by decide +kernel)
private theorem r51744 : OptReplay.Span certDb 51744 51745 :=
  OptReplay.advanceRup certDb 51744 [(41299,262), (51743,281), (7377,286), (392,383), (34707,327), (43595,271), (5293,295), (41301,264), (23732,337), (720,279), (41290,512)] (by decide +kernel)
private theorem r51745 : OptReplay.Span certDb 51745 51746 :=
  OptReplay.advanceRup certDb 51745 [(51744,273), (19323,337), (7448,320), (32257,512)] (by decide +kernel)
private theorem r51746 : OptReplay.Span certDb 51746 51747 :=
  OptReplay.advanceRup certDb 51746 [(41299,262), (7349,208), (51742,303), (51745,329), (7416,334), (664,287), (5094,295), (40745,271), (7377,280), (7381,288), (41301,264), (26664,345), (44221,320), (3726,512)] (by decide +kernel)
private theorem r51747 : OptReplay.Span certDb 51747 51748 :=
  OptReplay.advanceRup certDb 51747 [(49275,255), (7350,224), (41299,262), (51746,377), (7443,382), (49305,328), (3227,375), (7439,368), (41725,273), (24840,512)] (by decide +kernel)
private theorem r51748 : OptReplay.Span certDb 51748 51749 :=
  OptReplay.advanceRup certDb 51748 [(49275,255), (7443,382), (38708,270), (681,295), (33942,375), (49305,328), (3300,351), (7381,288), (14081,336), (38038,512)] (by decide +kernel)
private theorem r51749 : OptReplay.Span certDb 51749 51750 :=
  OptReplay.advanceRup certDb 51749 [(38038,337), (33969,281), (14081,350), (7377,286), (33723,512)] (by decide +kernel)
private theorem r51750 : OptReplay.Span certDb 51750 51751 :=
  OptReplay.advanceRup certDb 51750 [(7439,368), (36496,312), (51749,289), (7381,294), (43888,264), (3293,351), (48451,337), (14081,512)] (by decide +kernel)
private theorem r51751 : OptReplay.Span certDb 51751 51752 :=
  OptReplay.advanceRup certDb 51751 [(3226,287), (3225,303), (27882,351), (45691,295), (7377,280), (14040,312), (7381,288), (5285,512)] (by decide +kernel)
private theorem r51752 : OptReplay.Span certDb 51752 51753 :=
  OptReplay.advanceRup certDb 51752 [(49275,255), (7443,382), (38708,270), (51748,263), (51751,375), (7439,368), (51750,329), (23662,337), (7416,334), (14081,350), (3286,512)] (by decide +kernel)
private theorem r51753 : OptReplay.Span certDb 51753 51754 :=
  OptReplay.advanceRup certDb 51753 [(51747,256), (34915,321), (7409,326), (51752,376), (446,281), (26552,337), (7377,286), (720,279), (34707,263), (32561,295), (38460,343), (34499,351), (7381,288), (41302,272), (14040,312), (5287,512)] (by decide +kernel)
private theorem r51754 : OptReplay.Span certDb 51754 51755 :=
  OptReplay.advanceRup certDb 51754 [(445,377), (737,289), (738,265), (7443,382), (7381,294), (43894,279), (17507,271), (3339,263), (3338,287), (47677,335), (32388,326), (38708,512)] (by decide +kernel)
private theorem r51755 : OptReplay.Span certDb 51755 51756 :=
  OptReplay.advanceRup certDb 51755 [(49275,255), (7443,382), (49305,328), (3339,295), (392,287), (539,361), (7381,288), (7377,280), (24162,512)] (by decide +kernel)
private theorem r51756 : OptReplay.Span certDb 51756 51757 :=
  OptReplay.advanceRup certDb 51756 [(49275,255), (51753,296), (51754,257), (41299,262), (51755,376), (49518,273), (441,337), (7448,320), (32257,329), (7416,334), (5096,279), (40745,271), (47755,367), (41290,326), (45789,512)] (by decide +kernel)
private theorem r51757 : OptReplay.Span certDb 51757 51758 :=
  OptReplay.advanceRup certDb 51757 [(41974,320), (30923,345), (681,327), (5102,287), (45590,351), (7377,280), (444,313), (3629,369), (3726,289), (40616,337), (7439,374), (16691,318), (41290,278), (23822,512)] (by decide +kernel)
private theorem r51758 : OptReplay.Span certDb 51758 51759 :=
  OptReplay.advanceRup certDb 51758 [(7416,334), (27347,264), (41974,320), (51757,295), (7381,288), (3621,369), (3726,281), (3708,337), (7439,374), (7377,286), (3830,279), (36312,327), (41290,512)] (by decide +kernel)
private theorem r51759 : OptReplay.Span certDb 51759 51760 :=
  OptReplay.advanceRup certDb 51759 [(51758,328), (28524,321), (36069,337), (7409,326), (50087,313), (46619,271), (34506,351), (681,295), (14040,512)] (by decide +kernel)
private theorem r51760 : OptReplay.Span certDb 51760 51761 :=
  OptReplay.advanceRup certDb 51760 [(49275,255), (41299,262), (51759,377), (7443,382), (35988,327), (7409,320), (49299,337), (43897,279), (41290,512)] (by decide +kernel)
private theorem r51761 : OptReplay.Span certDb 51761 51762 :=
  OptReplay.advanceRup certDb 51761 [(7409,326), (23500,343), (20197,319), (35986,335), (41302,272), (7416,328), (36309,512)] (by decide +kernel)
private theorem r51762 : OptReplay.Span certDb 51762 51763 :=
  OptReplay.advanceRup certDb 51762 [(7409,326), (49275,255), (51761,278), (40658,287), (47952,351), (17624,375), (14081,512)] (by decide +kernel)
private theorem r51763 : OptReplay.Span certDb 51763 51764 :=
  OptReplay.advanceRup certDb 51763 [(49275,255), (51739,230), (856,199), (33743,247), (51740,103), (51741,167), (7389,222), (37408,143), (5776,215), (5779,159), (51756,311), (41271,304), (51760,256), (35987,263), (35985,377), (42072,321), (7443,382), (51762,336), (5063,289), (5065,281), (497,369), (7381,294), (7377,286), (7439,374), (3231,512)] (by decide +kernel)
private theorem r51764 : OptReplay.Span certDb 51764 51765 :=
  OptReplay.advanceRup certDb 51764 [(834,141), (33228,46), (5793,151), (49813,215), (48582,512)] (by decide +kernel)
private theorem r51765 : OptReplay.Span certDb 51765 51766 :=
  OptReplay.advanceRup certDb 51765 [(41269,174), (48582,150), (35772,512)] (by decide +kernel)
private theorem r51766 : OptReplay.Span certDb 51766 51767 :=
  OptReplay.advanceRup certDb 51766 [(45691,295), (377,351), (36025,335), (7427,344), (14040,312), (7416,328), (4122,369), (20216,512)] (by decide +kernel)
private theorem r51767 : OptReplay.Span certDb 51767 51768 :=
  OptReplay.advanceRup certDb 51767 [(41271,304), (49275,255), (41338,377), (42072,321), (7443,382), (7409,326), (44410,271), (51766,375), (38709,334), (37256,303), (51710,297), (7391,512)] (by decide +kernel)
private theorem r51768 : OptReplay.Span certDb 51768 51769 :=
  OptReplay.advanceRup certDb 51768 [(49275,255), (41271,304), (51767,257), (41299,262), (51713,303), (7391,296), (24055,329), (725,289), (7416,334), (51711,383), (7443,376), (30923,345), (3732,281), (7427,350), (22758,353), (18545,369), (43599,295), (4512,359), (35920,512)] (by decide +kernel)
private theorem r51769 : OptReplay.Span certDb 51769 51770 :=
  OptReplay.advanceRup certDb 51769 [(663,303), (3792,375), (7391,296), (7439,368), (31114,264), (4164,512)] (by decide +kernel)
private theorem r51770 : OptReplay.Span certDb 51770 51771 :=
  OptReplay.advanceRup certDb 51770 [(41299,262), (30923,345), (7427,350), (40019,366), (51769,335), (7416,328), (44813,321), (39847,265), (36069,337), (7448,272), (39842,369), (49483,375), (7439,512)] (by decide +kernel)
private theorem r51771 : OptReplay.Span certDb 51771 51772 :=
  OptReplay.advanceRup certDb 51771 [(49518,297), (7391,302), (5289,287), (3843,375), (49484,369), (7439,512)] (by decide +kernel)
private theorem r51772 : OptReplay.Span certDb 51772 51773 :=
  OptReplay.advanceRup certDb 51772 [(41299,262), (51770,305), (51771,273), (32297,345), (26532,329), (7427,350), (7416,334), (663,303), (5094,295), (3792,375), (7391,296), (41268,352), (22758,512)] (by decide +kernel)
private theorem r51773 : OptReplay.Span certDb 51773 51774 :=
  OptReplay.advanceRup certDb 51773 [(49275,255), (41299,262), (51772,377), (7443,382), (49305,328), (391,303), (3227,375), (3339,295), (44661,305), (7391,296), (41268,352), (7439,368), (29729,344), (32660,512)] (by decide +kernel)
private theorem r51774 : OptReplay.Span certDb 51774 51775 :=
  OptReplay.advanceRup certDb 51774 [(738,265), (39996,345), (51610,351), (7427,512)] (by decide +kernel)
private theorem r51775 : OptReplay.Span certDb 51775 51776 :=
  OptReplay.advanceRup certDb 51775 [(29419,321), (7409,326), (38708,270), (51774,297), (7391,302), (719,295), (3292,351), (41268,352), (7427,344), (39287,512)] (by decide +kernel)
private theorem r51776 : OptReplay.Span certDb 51776 51777 :=
  OptReplay.advanceRup certDb 51776 [(49832,279), (7439,368), (51775,329), (7416,334), (36493,353), (47677,295), (41268,512)] (by decide +kernel)
private theorem r51777 : OptReplay.Span certDb 51777 51778 :=
  OptReplay.advanceRup certDb 51777 [(3225,303), (26669,367), (22245,351), (3214,335), (7391,296), (7427,344), (7416,328), (32516,512)] (by decide +kernel)
private theorem r51778 : OptReplay.Span certDb 51778 51779 :=
  OptReplay.advanceRup certDb 51778 [(49275,255), (51730,188), (5638,237), (5679,173), (931,197), (934,157), (933,165), (5678,181), (5680,149), (51675,229), (779,253), (832,213), (834,141), (51735,63), (51738,191), (51763,31), (1237,158), (51764,231), (1258,102), (51765,214), (49928,175), (1243,46), (48537,150), (49959,143), (861,199), (814,247), (5807,223), (51768,310), (51773,256), (41338,377), (7443,382), (51777,375), (7439,368), (51776,304), (4167,281), (25752,265), (18545,297), (7391,302), (663,335), (3336,287), (7416,328), (14028,344), (4118,512)] (by decide +kernel)
private theorem r51779 : OptReplay.Span certDb 51779 51780 :=
  OptReplay.advanceRup certDb 51779 [(5638,237), (832,213), (48998,215), (1252,86), (45662,127), (49959,143), (933,165), (51373,198), (7368,158), (988,191), (6194,167), (5953,231), (33923,46), (1240,38), (1258,102), (34845,512)] (by decide +kernel)
private theorem r51780 : OptReplay.Span certDb 51780 51781 :=
  OptReplay.advanceRup certDb 51780 [(934,157), (45485,110), (832,213), (48998,215), (1252,86), (35467,23), (5638,237), (45662,127), (49959,143), (5678,181), (5679,173), (7396,204), (5680,149), (779,253), (834,141), (988,191), (5604,247), (6193,167), (33923,46), (37313,15), (35587,119), (16464,512)] (by decide +kernel)
private theorem r51781 : OptReplay.Span certDb 51781 51782 :=
  OptReplay.advanceRup certDb 51781 [(819,167), (49959,143), (25752,265), (43888,288), (5063,337), (51749,329), (14081,350), (48636,512)] (by decide +kernel)
private theorem r51782 : OptReplay.Span certDb 51782 51783 :=
  OptReplay.advanceRup certDb 51782 [(34915,321), (7416,334), (7503,360), (7489,336), (50247,345), (48636,351), (5093,295), (4473,313), (50425,512)] (by decide +kernel)
private theorem r51783 : OptReplay.Span certDb 51783 51784 :=
  OptReplay.advanceRup certDb 51783 [(38708,270), (49275,255), (819,167), (49959,143), (51754,297), (34915,321), (51748,263), (51781,305), (51782,328), (49931,312), (51749,289), (7381,294), (43888,264), (3293,351), (48451,337), (14081,512)] (by decide +kernel)
private theorem r51784 : OptReplay.Span certDb 51784 51785 :=
  OptReplay.advanceRup certDb 51784 [(49275,255), (819,167), (49959,143), (51754,297), (34915,321), (7409,326), (37133,353), (38708,270), (51783,376), (48788,265), (446,281), (26552,337), (7377,286), (720,279), (34707,263), (32561,295), (38460,343), (593,351), (43888,288), (41302,272), (14040,312), (5287,512)] (by decide +kernel)
private theorem r51785 : OptReplay.Span certDb 51785 51786 :=
  OptReplay.advanceRup certDb 51785 [(819,167), (49959,143), (49275,255), (51754,297), (34915,321), (7409,326), (51784,383), (7443,376), (45557,271), (446,281), (7377,286), (720,279), (38454,367), (7468,512)] (by decide +kernel)
private theorem r51786 : OptReplay.Span certDb 51786 51787 :=
  OptReplay.advanceRup certDb 51786 [(49275,255), (7443,376), (39045,287), (49015,303), (7377,280), (42786,366), (444,313), (505,335), (14055,360), (7416,328), (42727,512)] (by decide +kernel)
private theorem r51787 : OptReplay.Span certDb 51787 51788 :=
  OptReplay.advanceRup certDb 51787 [(3716,329), (44876,337), (7416,334), (47755,512)] (by decide +kernel)
private theorem r51788 : OptReplay.Span certDb 51788 51789 :=
  OptReplay.advanceRup certDb 51788 [(49275,255), (7443,376), (51786,327), (7409,320), (40540,366), (51787,281), (7377,286), (720,279), (664,335), (41290,336), (7416,328), (32084,512)] (by decide +kernel)
private theorem r51789 : OptReplay.Span certDb 51789 51790 :=
  OptReplay.advanceRup certDb 51789 [(819,167), (48998,215), (49959,143), (51785,257), (41299,262), (51788,382), (391,303), (3322,335), (3339,295), (392,287), (7416,328), (7381,288), (7377,280), (678,265), (45520,369), (47762,321), (37259,313), (24277,297), (14040,350), (41301,270), (3300,512)] (by decide +kernel)
private theorem r51790 : OptReplay.Span certDb 51790 51791 :=
  OptReplay.advanceRup certDb 51790 [(3227,383), (33942,327), (3845,287), (7443,376), (7409,320), (7377,280), (3726,512)] (by decide +kernel)
private theorem r51791 : OptReplay.Span certDb 51791 51792 :=
  OptReplay.advanceRup certDb 51791 [(48998,215), (41269,174), (51779,222), (51780,199), (934,157), (45485,110), (832,213), (1252,86), (35467,23), (5638,237), (45662,127), (49959,143), (49275,255), (5679,173), (5678,181), (5680,149), (779,253), (834,141), (33923,46), (37313,15), (6481,119), (1172,55), (42023,38), (50839,103), (16464,246), (40017,159), (819,167), (51789,374), (450,359), (457,295), (7381,288), (51790,263), (41299,256), (693,321), (7409,326), (51751,383), (3822,335), (31892,367), (45557,271), (7443,376), (31878,351), (3729,313), (14040,512)] (by decide +kernel)
private theorem r51792 : OptReplay.Span certDb 51792 51793 :=
  OptReplay.advanceRup certDb 51792 [(44857,247), (1002,167), (923,159), (1240,38), (1237,30), (36429,95), (37699,103), (8895,54), (33951,15), (37406,119), (33373,512)] (by decide +kernel)
private theorem r51793 : OptReplay.Span certDb 51793 51794 :=
  OptReplay.advanceRup certDb 51793 [(49275,255), (35987,263), (42072,321), (35985,377), (7409,326), (7443,382), (45691,295), (51762,336), (7381,288), (5063,512)] (by decide +kernel)
private theorem r51794 : OptReplay.Span certDb 51794 51795 :=
  OptReplay.advanceRup certDb 51794 [(35988,327), (392,287), (3235,279), (7409,320), (41290,336), (7377,280), (5052,512)] (by decide +kernel)
private theorem r51795 : OptReplay.Span certDb 51795 51796 :=
  OptReplay.advanceRup certDb 51795 [(5052,281), (5054,289), (23737,313), (7377,286), (7381,294), (14055,302), (5098,512)] (by decide +kernel)
private theorem r51796 : OptReplay.Span certDb 51796 51797 :=
  OptReplay.advanceRup certDb 51796 [(25261,287), (3848,303), (7377,280), (14055,312), (715,512)] (by decide +kernel)
private theorem r51797 : OptReplay.Span certDb 51797 51798 :=
  OptReplay.advanceRup certDb 51797 [(49275,255), (7443,376), (36555,361), (30923,345), (28524,329), (7416,334), (27347,264), (51795,337), (41290,326), (681,295), (36312,287), (7381,288), (7377,280), (31225,512)] (by decide +kernel)
private theorem r51798 : OptReplay.Span certDb 51798 51799 :=
  OptReplay.advanceRup certDb 51798 [(49275,255), (51793,257), (41299,262), (51794,383), (7443,376), (36555,361), (51796,279), (51797,321), (7409,326), (50087,313), (31869,351), (681,295), (14040,512)] (by decide +kernel)
private theorem r51799 : OptReplay.Span certDb 51799 51800 :=
  OptReplay.advanceRup certDb 51799 [(28524,329), (7416,334), (51797,278), (22527,512)] (by decide +kernel)
private theorem r51800 : OptReplay.Span certDb 51800 51801 :=
  OptReplay.advanceRup certDb 51800 [(51798,375), (49275,255), (41299,262), (40474,327), (7409,320), (44802,345), (28524,329), (7416,334), (51799,382), (392,287), (36020,343), (3288,351), (3249,367), (7377,280), (48663,319), (715,313), (5052,337), (31225,289), (16691,512)] (by decide +kernel)
private theorem r51801 : OptReplay.Span certDb 51801 51802 :=
  OptReplay.advanceRup certDb 51801 [(51730,188), (934,157), (51778,239), (45485,110), (49275,255), (5638,237), (5679,173), (933,165), (5678,181), (5680,149), (51675,229), (779,253), (832,213), (834,141), (49959,143), (48998,215), (1252,86), (41269,174), (45662,127), (35467,23), (51779,222), (51780,199), (51792,191), (33923,46), (37313,15), (51791,311), (6481,119), (1172,55), (42023,38), (50839,103), (41271,304), (16464,246), (40017,159), (819,167), (51798,375), (51800,256), (35987,263), (25752,265), (42072,321), (35985,377), (7409,326), (7443,382), (51781,271), (51762,336), (38709,334), (5063,289), (37256,303), (13994,512)] (by decide +kernel)
private theorem r51802 : OptReplay.Span certDb 51802 51803 :=
  OptReplay.advanceRup certDb 51802 [(51730,188), (934,157), (5680,149), (832,213), (51778,239), (45485,110), (51801,151), (1234,22), (40357,31), (35467,87), (1237,158), (1252,214), (44934,512)] (by decide +kernel)
private theorem r51803 : OptReplay.Span certDb 51803 51804 :=
  OptReplay.advanceRup certDb 51803 [(1234,22), (46165,247), (40357,31), (47181,190), (33090,159), (1237,512)] (by decide +kernel)
private theorem r51804 : OptReplay.Span certDb 51804 51805 :=
  OptReplay.advanceRup certDb 51804 [(45814,215), (40463,103), (1258,230), (38621,55), (5949,191), (46163,247), (888,199), (33178,223), (7389,166), (40465,174), (23606,512)] (by decide +kernel)
private theorem r51805 : OptReplay.Span certDb 51805 51806 :=
  OptReplay.advanceRup certDb 51805 [(5679,173), (934,157), (5678,181), (5680,149), (832,213), (45485,110), (51803,150), (45814,215), (1252,86), (51804,31), (1237,158), (47678,39), (6162,175), (42023,47), (1243,512)] (by decide +kernel)
private theorem r51806 : OptReplay.Span certDb 51806 51807 :=
  OptReplay.advanceRup certDb 51806 [(832,213), (779,253), (51675,229), (51730,188), (5680,149), (5678,181), (934,157), (5679,173), (51802,206), (51805,238), (858,175), (33742,231), (45880,247), (1243,46), (1258,102), (36486,191), (44785,31), (34845,39), (1237,158), (5820,151), (1234,22), (8886,54), (47548,15), (27462,87), (37782,127), (43689,512)] (by decide +kernel)
private theorem r51807 : OptReplay.Span certDb 51807 51808 :=
  OptReplay.advanceRup certDb 51807 [(41338,377), (42072,321), (4167,281), (7443,382), (7409,326), (18545,297), (40051,303), (7391,512)] (by decide +kernel)
private theorem r51808 : OptReplay.Span certDb 51808 51809 :=
  OptReplay.advanceRup certDb 51808 [(41271,304), (31091,273), (497,337), (7370,278), (51807,257), (41299,262), (7448,320), (25388,287), (4155,313), (14036,512)] (by decide +kernel)
private theorem r51809 : OptReplay.Span certDb 51809 51810 :=
  OptReplay.advanceRup certDb 51809 [(377,383), (3803,303), (3806,279), (7443,376), (7391,296), (7370,272), (49042,512)] (by decide +kernel)
private theorem r51810 : OptReplay.Span certDb 51810 51811 :=
  OptReplay.advanceRup certDb 51810 [(51809,351), (7427,344), (30923,377), (31210,321), (7443,382), (7409,326), (35988,512)] (by decide +kernel)
private theorem r51811 : OptReplay.Span certDb 51811 51812 :=
  OptReplay.advanceRup certDb 51811 [(41271,304), (51808,369), (7439,374), (51810,263), (41299,256), (41338,377), (42072,321), (7443,382), (7409,326), (377,351), (51655,313), (45691,295), (14040,512)] (by decide +kernel)
private theorem r51812 : OptReplay.Span certDb 51812 51813 :=
  OptReplay.advanceRup certDb 51812 [(41338,377), (26490,321), (7443,382), (377,351), (49823,313), (14040,512)] (by decide +kernel)
private theorem r51813 : OptReplay.Span certDb 51813 51814 :=
  OptReplay.advanceRup certDb 51813 [(27624,279), (450,359), (457,295), (7370,272), (51812,257), (41299,262), (3227,383), (51771,377), (7443,512)] (by decide +kernel)
private theorem r51814 : OptReplay.Span certDb 51814 51815 :=
  OptReplay.advanceRup certDb 51814 [(33742,231), (857,199), (51243,166), (45880,247), (42061,223), (858,175), (51771,273), (431,345), (429,361), (7370,278), (720,287), (5291,303), (5096,335), (45818,512)] (by decide +kernel)
private theorem r51815 : OptReplay.Span certDb 51815 51816 :=
  OptReplay.advanceRup certDb 51815 [(45880,247), (7439,368), (35742,255), (36486,191), (859,143), (42061,223), (33742,231), (858,175), (51814,377), (7443,382), (3339,295), (3340,279), (391,303), (3322,335), (3330,319), (392,287), (7370,272), (7391,296), (31091,305), (502,265), (41268,352), (14028,344), (4109,313), (4128,281), (41287,512)] (by decide +kernel)
private theorem r51816 : OptReplay.Span certDb 51816 51817 :=
  OptReplay.advanceRup certDb 51816 [(45880,247), (36486,191), (859,143), (42061,223), (33742,231), (858,175), (857,199), (35742,255), (51811,310), (51813,375), (7439,368), (51815,263), (41299,256), (41338,377), (7443,382), (49832,279), (7370,272), (31091,305), (34306,312), (51775,329), (50174,512)] (by decide +kernel)
private theorem r51817 : OptReplay.Span certDb 51817 51818 :=
  OptReplay.advanceRup certDb 51817 [(31091,305), (34306,312), (51775,329), (50174,512)] (by decide +kernel)
private theorem r51818 : OptReplay.Span certDb 51818 51819 :=
  OptReplay.advanceRup certDb 51818 [(51817,273), (34562,321), (50174,328), (7409,326), (40471,263), (51775,304), (24055,297), (39847,265), (36069,337), (41302,342), (499,289), (48724,512)] (by decide +kernel)
private theorem r51819 : OptReplay.Span certDb 51819 51820 :=
  OptReplay.advanceRup certDb 51819 [(42072,321), (4167,281), (7409,326), (40471,263), (7377,286), (41302,342), (32561,295), (38460,512)] (by decide +kernel)
private theorem r51820 : OptReplay.Span certDb 51820 51821 :=
  OptReplay.advanceRup certDb 51820 [(7439,368), (49832,279), (51817,273), (51818,313), (36496,329), (39962,337), (36493,353), (51819,305), (43901,351), (7471,280), (7489,296), (7427,344), (45740,360), (23884,512)] (by decide +kernel)
private theorem r51821 : OptReplay.Span certDb 51821 51822 :=
  OptReplay.advanceRup certDb 51821 [(47029,265), (7471,280), (41268,294), (42334,345), (32038,366), (7427,350), (4204,335), (4785,287), (14028,512)] (by decide +kernel)
private theorem r51822 : OptReplay.Span certDb 51822 51823 :=
  OptReplay.advanceRup certDb 51822 [(36496,329), (39962,337), (36493,353), (51821,304), (42072,321), (4167,281), (7409,326), (40471,263), (13998,512)] (by decide +kernel)
private theorem r51823 : OptReplay.Span certDb 51823 51824 :=
  OptReplay.advanceRup certDb 51823 [(7409,326), (40471,263), (45557,271), (24432,359), (7459,286), (41727,367), (720,279), (7468,512)] (by decide +kernel)
private theorem r51824 : OptReplay.Span certDb 51824 51825 :=
  OptReplay.advanceRup certDb 51824 [(7439,368), (51820,383), (51823,320), (26490,273), (34562,313), (51822,512)] (by decide +kernel)
private theorem r51825 : OptReplay.Span certDb 51825 51826 :=
  OptReplay.advanceRup certDb 51825 [(39045,287), (49015,303), (681,295), (7377,280), (42786,366), (7391,296), (45932,345), (505,335), (14028,264), (38614,353), (4164,305), (41268,512)] (by decide +kernel)
private theorem r51826 : OptReplay.Span certDb 51826 51827 :=
  OptReplay.advanceRup certDb 51826 [(719,303), (5295,279), (5094,335), (7391,296), (41290,336), (35379,512)] (by decide +kernel)
private theorem r51827 : OptReplay.Span certDb 51827 51828 :=
  OptReplay.advanceRup certDb 51827 [(23531,337), (38614,334), (47755,512)] (by decide +kernel)
private theorem r51828 : OptReplay.Span certDb 51828 51829 :=
  OptReplay.advanceRup certDb 51828 [(40540,366), (7377,280), (51826,295), (45932,345), (51827,353), (41268,304), (497,337), (3629,377), (25755,265), (47755,335), (14028,512)] (by decide +kernel)
private theorem r51829 : OptReplay.Span certDb 51829 51830 :=
  OptReplay.advanceRup certDb 51829 [(720,279), (5289,303), (5293,295), (41290,336), (7391,296), (4136,265), (32183,353), (659,305), (41268,512)] (by decide +kernel)
private theorem r51830 : OptReplay.Span certDb 51830 51831 :=
  OptReplay.advanceRup certDb 51830 [(51823,320), (51825,327), (51829,287), (7377,280), (51826,295), (51828,312), (715,305), (4163,265), (40830,296), (4721,353), (41268,512)] (by decide +kernel)
private theorem r51831 : OptReplay.Span certDb 51831 51832 :=
  OptReplay.advanceRup certDb 51831 [(7439,368), (51824,257), (41299,262), (51830,382), (3340,279), (3339,295), (391,303), (3322,335), (392,287), (7391,296), (7377,280), (35379,337), (23610,320), (45932,345), (41290,326), (7427,350), (38708,270), (3300,512)] (by decide +kernel)
private theorem r51832 : OptReplay.Span certDb 51832 51833 :=
  OptReplay.advanceRup certDb 51832 [(27624,279), (41299,262), (3843,303), (33942,327), (3845,287), (7391,296), (7409,320), (41290,336), (28574,345), (35379,334), (7427,350), (3792,512)] (by decide +kernel)
private theorem r51833 : OptReplay.Span certDb 51833 51834 :=
  OptReplay.advanceRup certDb 51833 [(28492,265), (28468,345), (7427,350), (3802,287), (3792,335), (14028,512)] (by decide +kernel)
private theorem r51834 : OptReplay.Span certDb 51834 51835 :=
  OptReplay.advanceRup certDb 51834 [(51243,166), (51831,374), (27624,279), (457,295), (51832,256), (51833,321), (7409,326), (33942,263), (31892,367), (28356,343), (22245,351), (7427,344), (50422,312), (24790,265), (36802,337), (4927,273), (41302,512)] (by decide +kernel)
private theorem r51835 : OptReplay.Span certDb 51835 51836 :=
  OptReplay.advanceRup certDb 51835 [(41271,304), (42072,321), (7409,326), (4927,273), (4925,297), (41302,342), (14064,334), (46590,512)] (by decide +kernel)
private theorem r51836 : OptReplay.Span certDb 51836 51837 :=
  OptReplay.advanceRup certDb 51836 [(41271,304), (45691,383), (32189,286), (46588,335), (40462,281), (40457,353), (13998,512)] (by decide +kernel)
private theorem r51837 : OptReplay.Span certDb 51837 51838 :=
  OptReplay.advanceRup certDb 51837 [(41271,304), (42072,321), (7409,326), (25752,265), (51243,166), (51836,295), (50422,312), (624,281), (4727,353), (4122,369), (7377,286), (13998,382), (20216,329), (3233,279), (32178,337), (51835,512)] (by decide +kernel)
private theorem r51838 : OptReplay.Span certDb 51838 51839 :=
  OptReplay.advanceRup certDb 51838 [(41271,304), (42072,321), (7409,326), (51243,166), (51837,262), (681,295), (24431,359), (50422,312), (4727,353), (714,289), (4122,369), (35920,512)] (by decide +kernel)
private theorem r51839 : OptReplay.Span certDb 51839 51840 :=
  OptReplay.advanceRup certDb 51839 [(41271,304), (377,383), (38692,335), (31869,263), (40462,281), (40457,353), (13998,512)] (by decide +kernel)
private theorem r51840 : OptReplay.Span certDb 51840 51841 :=
  OptReplay.advanceRup certDb 51840 [(41271,304), (41338,377), (42072,321), (7409,326), (51839,351), (7427,344), (51838,512)] (by decide +kernel)
private theorem r51841 : OptReplay.Span certDb 51841 51842 :=
  OptReplay.advanceRup certDb 51841 [(7409,326), (31869,351), (681,295), (7427,344), (50422,312), (36803,265), (50195,512)] (by decide +kernel)
private theorem r51842 : OptReplay.Span certDb 51842 51843 :=
  OptReplay.advanceRup certDb 51842 [(41271,304), (51243,166), (51840,257), (41299,262), (51841,320), (31210,345), (7427,350), (48692,336), (3803,303), (659,297), (7391,512)] (by decide +kernel)
private theorem r51843 : OptReplay.Span certDb 51843 51844 :=
  OptReplay.advanceRup certDb 51843 [(41271,304), (497,337), (41299,262), (29502,345), (40474,327), (7427,350), (41290,278), (3299,383), (25388,287), (22527,335), (14028,264), (14064,296), (4164,512)] (by decide +kernel)
private theorem r51844 : OptReplay.Span certDb 51844 51845 :=
  OptReplay.advanceRup certDb 51844 [(857,199), (858,175), (33742,231), (42061,223), (859,143), (45880,247), (36486,191), (51816,150), (45814,215), (5820,159), (51834,311), (41271,304), (51842,375), (7439,368), (51843,256), (42072,321), (34854,353), (4167,281), (7409,326), (40471,263), (7377,286), (13998,382), (36031,335), (37334,343), (40808,271), (40672,303), (36223,351), (34977,512)] (by decide +kernel)
private theorem r51845 : OptReplay.Span certDb 51845 51846 :=
  OptReplay.advanceRup certDb 51845 [(46969,429), (358,385), (3149,401), (2837,473), (2663,481), (7369,404), (7426,476), (46489,413), (44147,460), (23690,485), (7376,408), (16645,504), (1751,512)] (by decide +kernel)
private theorem r51846 : OptReplay.Span certDb 51846 51847 :=
  OptReplay.advanceRup certDb 51846 [(46969,429), (51845,393), (13993,416), (34685,433), (244,473), (7400,436), (7426,476), (24320,512)] (by decide +kernel)
private theorem r51847 : OptReplay.Span certDb 51847 51848 :=
  OptReplay.advanceRup certDb 51847 [(46177,389), (46969,429), (7390,424), (51846,449), (7408,452), (1515,413), (18479,437), (47489,433), (7400,512)] (by decide +kernel)
private theorem r51848 : OptReplay.Span certDb 51848 51849 :=
  OptReplay.advanceRup certDb 51848 [(38608,477), (1514,405), (7426,472), (7369,400), (41581,384), (38516,488), (2428,512)] (by decide +kernel)
private theorem r51849 : OptReplay.Span certDb 51849 51850 :=
  OptReplay.advanceRup certDb 51849 [(46177,389), (51847,421), (7380,416), (7532,428), (32,445), (51646,437), (7400,432), (51848,453), (7555,476), (7408,448), (29,413), (34685,392), (7376,408), (3151,512)] (by decide +kernel)
private theorem r51850 : OptReplay.Span certDb 51850 51851 :=
  OptReplay.advanceRup certDb 51850 [(44742,481), (40437,389), (1736,409), (13997,512)] (by decide +kernel)
private theorem r51851 : OptReplay.Span certDb 51851 51852 :=
  OptReplay.advanceRup certDb 51851 [(40435,473), (7532,428), (7426,476), (41757,437), (7400,432), (201,481), (38893,393), (24844,465), (13997,408), (40699,400), (346,512)] (by decide +kernel)
private theorem r51852 : OptReplay.Span certDb 51852 51853 :=
  OptReplay.advanceRup certDb 51852 [(51851,388), (46176,457), (38501,477), (30697,473), (7426,512)] (by decide +kernel)
private theorem r51853 : OptReplay.Span certDb 51853 51854 :=
  OptReplay.advanceRup certDb 51853 [(7380,416), (51850,449), (7408,452), (51852,512)] (by decide +kernel)
private theorem r51854 : OptReplay.Span certDb 51854 51855 :=
  OptReplay.advanceRup certDb 51854 [(45711,389), (40443,385), (7408,452), (222,477), (182,485), (7426,472), (41591,412), (62,465), (40435,417), (19480,457), (31043,393), (3121,437), (7527,400), (7400,432), (40719,512)] (by decide +kernel)
private theorem r51855 : OptReplay.Span certDb 51855 51856 :=
  OptReplay.advanceRup certDb 51855 [(51849,509), (7442,504), (51853,420), (51854,448), (51681,428), (341,437), (40787,477), (40157,405), (7400,432), (7426,472), (7369,400), (2836,512)] (by decide +kernel)
private theorem r51856 : OptReplay.Span certDb 51856 51857 :=
  OptReplay.advanceRup certDb 51856 [(35687,405), (350,429), (51854,448), (7369,400), (7390,424), (1735,512)] (by decide +kernel)
private theorem r51857 : OptReplay.Span certDb 51857 51858 :=
  OptReplay.advanceRup certDb 51857 [(51855,396), (51676,509), (7442,504), (51856,421), (7380,416), (51850,449), (7408,452), (39768,477), (21492,461), (7426,472), (46013,389), (40435,512)] (by decide +kernel)
private theorem r51858 : OptReplay.Span certDb 51858 51859 :=
  OptReplay.advanceRup certDb 51858 [(49939,141), (51857,512)] (by decide +kernel)
private theorem r51859 : OptReplay.Span certDb 51859 51860 :=
  OptReplay.advanceRup certDb 51859 [(51672,385), (21492,461), (7346,388), (46013,512)] (by decide +kernel)
private theorem r51860 : OptReplay.Span certDb 51860 51861 :=
  OptReplay.advanceRup certDb 51860 [(46176,457), (38501,477), (30697,473), (7426,512)] (by decide +kernel)
private theorem r51861 : OptReplay.Span certDb 51861 51862 :=
  OptReplay.advanceRup certDb 51861 [(7442,504), (7408,452), (51859,397), (51860,389), (7346,384), (37474,489), (24397,409), (27460,400), (7376,412), (23194,433), (35702,473), (27538,405), (7400,436), (7426,476), (43724,512)] (by decide +kernel)
private theorem r51862 : OptReplay.Span certDb 51862 51863 :=
  OptReplay.advanceRup certDb 51862 [(7442,504), (7380,416), (51861,448), (33529,385), (40437,389), (7346,512)] (by decide +kernel)
private theorem r51863 : OptReplay.Span certDb 51863 51864 :=
  OptReplay.advanceRup certDb 51863 [(7442,504), (51862,420), (45711,389), (34323,477), (24190,437), (7346,384), (7426,472), (7400,432), (35701,425), (38516,488), (46970,404), (50233,512)] (by decide +kernel)
private theorem r51864 : OptReplay.Span certDb 51864 51865 :=
  OptReplay.advanceRup certDb 51864 [(46969,429), (49995,404), (7390,424), (46489,413), (7376,408), (48281,448), (47486,433), (35905,473), (44721,485), (7400,436), (7426,476), (22266,512)] (by decide +kernel)
private theorem r51865 : OptReplay.Span certDb 51865 51866 :=
  OptReplay.advanceRup certDb 51865 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (780,253), (835,181), (47538,197), (33076,165), (5643,237), (5688,173), (51858,228), (40560,133), (5660,205), (49172,493), (51863,508), (46177,389), (7346,384), (51864,421), (7380,416), (33529,449), (357,425), (7408,452), (7390,428), (38608,477), (7426,472), (44161,512)] (by decide +kernel)
private theorem r51866 : OptReplay.Span certDb 51866 51867 :=
  OptReplay.advanceRup certDb 51866 [(34619,119), (827,237), (5668,173), (35220,141), (1261,110), (47605,512)] (by decide +kernel)
private theorem r51867 : OptReplay.Span certDb 51867 51868 :=
  OptReplay.advanceRup certDb 51867 [(7354,132), (1255,94), (51866,229), (1258,102), (48310,22), (36355,111), (1261,236), (47770,173), (50024,141), (51857,512)] (by decide +kernel)
private theorem r51868 : OptReplay.Span certDb 51868 51869 :=
  OptReplay.advanceRup certDb 51868 [(51867,252), (777,237), (33855,204), (44738,173), (1261,110), (1243,46), (42023,512)] (by decide +kernel)
private theorem r51869 : OptReplay.Span certDb 51869 51870 :=
  OptReplay.advanceRup certDb 51869 [(37318,205), (36353,172), (36905,512)] (by decide +kernel)
private theorem r51870 : OptReplay.Span certDb 51870 51871 :=
  OptReplay.advanceRup certDb 51870 [(1255,94), (34619,119), (51869,197), (7354,132), (51868,164), (1032,141), (5405,253), (1008,173), (5651,237), (47605,111), (1261,512)] (by decide +kernel)
private theorem r51871 : OptReplay.Span certDb 51871 51872 :=
  OptReplay.advanceRup certDb 51871 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (41267,166), (48533,254), (40509,191), (1255,94), (46560,15), (51865,213), (1252,86), (34619,119), (34527,39), (51870,180), (1004,173), (5404,253), (48965,141), (50153,237), (47605,111), (1261,512)] (by decide +kernel)
private theorem r51872 : OptReplay.Span certDb 51872 51873 :=
  OptReplay.advanceRup certDb 51872 [(1246,62), (7374,180), (37117,87), (835,213), (1252,512)] (by decide +kernel)
private theorem r51873 : OptReplay.Span certDb 51873 51874 :=
  OptReplay.advanceRup certDb 51873 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (41267,166), (48533,254), (40509,191), (1255,94), (51872,188), (51865,213), (51871,30), (1252,86), (33939,7), (20164,38), (45000,111), (45684,512)] (by decide +kernel)
private theorem r51874 : OptReplay.Span certDb 51874 51875 :=
  OptReplay.advanceRup certDb 51874 [(5652,237), (35394,111), (1261,512)] (by decide +kernel)
private theorem r51875 : OptReplay.Span certDb 51875 51876 :=
  OptReplay.advanceRup certDb 51875 [(41267,166), (48533,254), (40509,191), (1255,94), (51874,189), (40444,119), (1246,62), (50119,79), (37117,87), (35269,512)] (by decide +kernel)
private theorem r51876 : OptReplay.Span certDb 51876 51877 :=
  OptReplay.advanceRup certDb 51876 [(41267,166), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (1255,94), (51844,239), (48533,254), (40509,191), (51875,157), (51873,148), (47012,213), (828,237), (32948,229), (50209,204), (47502,165), (1261,110), (1258,102), (50210,253), (36355,23), (48310,512)] (by decide +kernel)
private theorem r51877 : OptReplay.Span certDb 51877 51878 :=
  OptReplay.advanceRup certDb 51877 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (51876,214), (45001,255), (44934,159), (41279,512)] (by decide +kernel)
private theorem r51878 : OptReplay.Span certDb 51878 51879 :=
  OptReplay.advanceRup certDb 51878 [(828,237), (43544,157), (48351,204), (1261,110), (1237,30), (47757,127), (49055,512)] (by decide +kernel)
private theorem r51879 : OptReplay.Span certDb 51879 51880 :=
  OptReplay.advanceRup certDb 51879 [(1234,22), (35810,39), (46560,15), (1237,30), (51803,111), (20164,87), (50915,103), (6998,71), (7321,512)] (by decide +kernel)
private theorem r51880 : OptReplay.Span certDb 51880 51881 :=
  OptReplay.advanceRup certDb 51880 [(47571,405), (7426,472), (7369,400), (26481,449), (44818,497), (14039,440), (19094,512)] (by decide +kernel)
private theorem r51881 : OptReplay.Span certDb 51881 51882 :=
  OptReplay.advanceRup certDb 51881 [(7346,384), (51880,476), (38608,453), (21449,461), (27,469), (40558,397), (29,413), (25138,404), (1482,437), (7408,448), (7562,428), (44146,512)] (by decide +kernel)
private theorem r51882 : OptReplay.Span certDb 51882 51883 :=
  OptReplay.advanceRup certDb 51882 [(222,453), (24320,437), (7408,448), (14034,400), (26481,512)] (by decide +kernel)
private theorem r51883 : OptReplay.Span certDb 51883 51884 :=
  OptReplay.advanceRup certDb 51883 [(46177,389), (7346,384), (51881,420), (46969,429), (49995,404), (7390,424), (46489,413), (39799,441), (51882,477), (7426,472), (38346,497), (32096,409), (25788,449), (7408,452), (3122,437), (7400,432), (14034,400), (23194,488), (23749,512)] (by decide +kernel)
private theorem r51884 : OptReplay.Span certDb 51884 51885 :=
  OptReplay.advanceRup certDb 51884 [(45711,389), (34323,477), (24190,437), (7346,384), (7426,472), (7400,432), (35701,425), (39226,457), (7390,428), (7415,460), (31435,512)] (by decide +kernel)
private theorem r51885 : OptReplay.Span certDb 51885 51886 :=
  OptReplay.advanceRup certDb 51885 [(7426,472), (7572,500), (35702,401), (31062,405), (7369,512)] (by decide +kernel)
private theorem r51886 : OptReplay.Span certDb 51886 51887 :=
  OptReplay.advanceRup certDb 51886 [(51884,421), (7346,384), (35701,425), (61,481), (7390,428), (44145,469), (51885,476), (41755,432), (1748,401), (1635,497), (39227,457), (7369,404), (24071,441), (7415,460), (27357,437), (40120,413), (14034,512)] (by decide +kernel)
private theorem r51887 : OptReplay.Span certDb 51887 51888 :=
  OptReplay.advanceRup certDb 51887 [(35701,425), (7390,428), (3166,405), (40786,453), (7369,400), (7408,448), (26481,512)] (by decide +kernel)
private theorem r51888 : OptReplay.Span certDb 51888 51889 :=
  OptReplay.advanceRup certDb 51888 [(3166,405), (49345,477), (40786,453), (7369,400), (7426,472), (7408,448), (1699,512)] (by decide +kernel)
private theorem r51889 : OptReplay.Span certDb 51889 51890 :=
  OptReplay.advanceRup certDb 51889 [(831,229), (837,181), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (51806,221), (1261,236), (51367,197), (5655,173), (49172,493), (51883,509), (7442,504), (51886,388), (41729,444), (51888,429), (7390,424), (41743,453), (7408,448), (1734,417), (1725,457), (1698,473), (1684,481), (49370,477), (7426,512)] (by decide +kernel)
private theorem r51890 : OptReplay.Span certDb 51890 51891 :=
  OptReplay.advanceRup certDb 51890 [(51877,230), (890,159), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (1255,94), (51844,239), (45001,255), (45814,151), (5939,167), (7399,190), (46185,79), (51878,149), (1234,22), (35810,39), (1240,164), (51879,156), (39311,205), (5705,133), (5701,189), (5411,253), (51889,110), (46559,71), (36355,212), (1114,63), (33078,512)] (by decide +kernel)
private theorem r51891 : OptReplay.Span certDb 51891 51892 :=
  OptReplay.advanceRup certDb 51891 [(37117,87), (1252,212), (835,181), (48823,143), (41292,166), (46560,15), (51304,172), (8894,54), (23559,119), (5644,237), (50236,141), (51604,23), (16464,512)] (by decide +kernel)
private theorem r51892 : OptReplay.Span certDb 51892 51893 :=
  OptReplay.advanceRup certDb 51892 [(1246,62), (51872,156), (37117,87), (26696,71), (51891,78), (45839,111), (50119,118), (6856,103), (50971,46), (41631,512)] (by decide +kernel)
private theorem r51893 : OptReplay.Span certDb 51893 51894 :=
  OptReplay.advanceRup certDb 51893 [(1148,31), (44991,512)] (by decide +kernel)
private theorem r51894 : OptReplay.Span certDb 51894 51895 :=
  OptReplay.advanceRup certDb 51894 [(33812,237), (1261,110), (47568,181), (1255,94), (46560,15), (1237,156), (7273,6), (5690,213), (50878,86), (38393,119), (7396,172), (36355,23), (50236,141), (16464,512)] (by decide +kernel)
private theorem r51895 : OptReplay.Span certDb 51895 51896 :=
  OptReplay.advanceRup certDb 51895 [(1252,212), (50878,157), (51865,512)] (by decide +kernel)
private theorem r51896 : OptReplay.Span certDb 51896 51897 :=
  OptReplay.advanceRup certDb 51896 [(51877,230), (5949,191), (51890,215), (7425,254), (48823,143), (890,159), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (1255,94), (51844,239), (51892,188), (33812,237), (47568,181), (1261,110), (51893,79), (8894,54), (35910,103), (49950,127), (51895,86), (6711,47), (38621,31), (1243,172), (51894,252), (791,512)] (by decide +kernel)
private theorem r51897 : OptReplay.Span certDb 51897 51898 :=
  OptReplay.advanceRup certDb 51897 [(1255,94), (46560,15), (5685,213), (42775,237), (982,141), (5400,253), (35264,86), (36355,23), (34619,119), (16464,512)] (by decide +kernel)
private theorem r51898 : OptReplay.Span certDb 51898 51899 :=
  OptReplay.advanceRup certDb 51898 [(48823,143), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (1255,94), (51844,239), (49950,127), (51897,157), (1237,30), (51872,188), (37795,103), (51895,86), (48494,6), (33939,512)] (by decide +kernel)
private theorem r51899 : OptReplay.Span certDb 51899 51900 :=
  OptReplay.advanceRup certDb 51899 [(869,173), (866,229), (868,197), (5641,213), (870,141), (42775,157), (5645,181), (5646,165), (777,253), (51857,512)] (by decide +kernel)
private theorem r51900 : OptReplay.Span certDb 51900 51901 :=
  OptReplay.advanceRup certDb 51900 [(51877,230), (5949,191), (51890,215), (890,159), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (1255,94), (51844,239), (51896,204), (51899,237), (1261,110), (51893,79), (51898,512)] (by decide +kernel)
private theorem r51901 : OptReplay.Span certDb 51901 51902 :=
  OptReplay.advanceRup certDb 51901 [(47012,213), (828,237), (43544,157), (1252,86), (1261,110), (1237,30), (1145,79), (33939,7), (37795,103), (48494,512)] (by decide +kernel)
private theorem r51902 : OptReplay.Span certDb 51902 51903 :=
  OptReplay.advanceRup certDb 51902 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (51806,221), (1255,94), (51877,230), (890,159), (51890,215), (51901,149), (888,199), (41285,150), (51900,512)] (by decide +kernel)
private theorem r51903 : OptReplay.Span certDb 51903 51904 :=
  OptReplay.advanceRup certDb 51903 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (51902,222), (49853,255), (45690,191), (7399,512)] (by decide +kernel)
private theorem r51904 : OptReplay.Span certDb 51904 51905 :=
  OptReplay.advanceRup certDb 51904 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (51806,221), (51903,246), (43577,191), (46163,231), (43521,254), (40725,215), (33863,223), (50224,199), (5326,159), (40800,150), (1255,94), (7389,166), (50398,110), (51901,149), (46175,63), (46165,23), (1246,188), (41949,127), (35896,79), (46174,87), (1252,212), (35269,157), (51865,512)] (by decide +kernel)
private theorem r51905 : OptReplay.Span certDb 51905 51906 :=
  OptReplay.advanceRup certDb 51905 [(51904,174), (49928,215), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (50397,255), (40422,167), (40418,191), (7389,198), (6153,151), (7425,246), (51806,221), (1255,94), (1234,22), (46165,111), (46155,212), (36034,87), (1261,236), (780,253), (835,181), (46154,173), (33854,197), (5641,205), (44799,156), (827,229), (5643,189), (47592,133), (49172,493), (51883,509), (7442,504), (51886,388), (41729,444), (51888,429), (7390,424), (41743,453), (7408,448), (1734,417), (1725,457), (1698,473), (1684,481), (49370,477), (7426,512)] (by decide +kernel)
private theorem r51906 : OptReplay.Span certDb 51906 51907 :=
  OptReplay.advanceRup certDb 51906 [(51904,174), (49928,215), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (50397,255), (40422,167), (40418,191), (51806,221), (7389,198), (7425,246), (6153,151), (51905,148), (47012,213), (48351,204), (45968,172), (5696,512)] (by decide +kernel)
private theorem r51907 : OptReplay.Span certDb 51907 51908 :=
  OptReplay.advanceRup certDb 51907 [(828,237), (1261,110), (918,159), (1237,30), (35944,103), (45492,54), (38621,512)] (by decide +kernel)
private theorem r51908 : OptReplay.Span certDb 51908 51909 :=
  OptReplay.advanceRup certDb 51908 [(47012,213), (828,237), (1252,86), (1261,110), (51907,156), (1009,189), (43539,78), (1246,62), (45839,512)] (by decide +kernel)
private theorem r51909 : OptReplay.Span certDb 51909 51910 :=
  OptReplay.advanceRup certDb 51909 [(44689,253), (37100,512)] (by decide +kernel)
private theorem r51910 : OptReplay.Span certDb 51910 51911 :=
  OptReplay.advanceRup certDb 51910 [(35701,385), (67,441), (59,489), (34723,465), (14054,428), (3166,405), (40786,453), (14004,512)] (by decide +kernel)
private theorem r51911 : OptReplay.Span certDb 51911 51912 :=
  OptReplay.advanceRup certDb 51911 [(3166,405), (49345,477), (40786,453), (7369,400), (7426,472), (36903,512)] (by decide +kernel)
private theorem r51912 : OptReplay.Span certDb 51912 51913 :=
  OptReplay.advanceRup certDb 51912 [(7369,400), (36903,473), (7426,476), (43724,437), (7400,432), (1748,385), (280,465), (14004,512)] (by decide +kernel)
private theorem r51913 : OptReplay.Span certDb 51913 51914 :=
  OptReplay.advanceRup certDb 51913 [(45711,421), (48897,477), (36510,460), (367,413), (27357,437), (7426,472), (7400,432), (27486,481), (39226,457), (41711,441), (50018,401), (14034,512)] (by decide +kernel)
private theorem r51914 : OptReplay.Span certDb 51914 51915 :=
  OptReplay.advanceRup certDb 51914 [(41729,444), (51910,425), (51911,429), (51913,405), (7369,400), (51912,452), (221,477), (46176,457), (7426,472), (50018,480), (27486,512)] (by decide +kernel)
private theorem r51915 : OptReplay.Span certDb 51915 51916 :=
  OptReplay.advanceRup certDb 51915 [(32579,501), (49552,512)] (by decide +kernel)
private theorem r51916 : OptReplay.Span certDb 51916 51917 :=
  OptReplay.advanceRup certDb 51916 [(7442,504), (54,497), (1679,465), (16729,512)] (by decide +kernel)
private theorem r51917 : OptReplay.Span certDb 51917 51918 :=
  OptReplay.advanceRup certDb 51917 [(7442,504), (45711,421), (51914,492), (44719,429), (40406,413), (40785,405), (7369,400), (51915,453), (44782,460), (36903,473), (7426,476), (17093,436), (23832,501), (23507,469), (51916,481), (14037,432), (123,497), (280,465), (16729,512)] (by decide +kernel)
private theorem r51918 : OptReplay.Span certDb 51918 51919 :=
  OptReplay.advanceRup certDb 51918 [(7369,400), (7533,468), (26481,449), (45601,416), (44145,429), (37474,489), (45020,441), (14054,512)] (by decide +kernel)
private theorem r51919 : OptReplay.Span certDb 51919 51920 :=
  OptReplay.advanceRup certDb 51919 [(1748,401), (39227,457), (1635,497), (7415,460), (24071,441), (40120,413), (23455,437), (14034,512)] (by decide +kernel)
private theorem r51920 : OptReplay.Span certDb 51920 51921 :=
  OptReplay.advanceRup certDb 51920 [(61,481), (51919,433), (7400,436), (23455,461), (26247,501), (41585,421), (14037,512)] (by decide +kernel)
private theorem r51921 : OptReplay.Span certDb 51921 51922 :=
  OptReplay.advanceRup certDb 51921 [(7442,504), (51917,389), (7346,384), (51920,405), (7369,400), (51918,452), (35702,473), (1748,433), (41721,493), (7426,476), (7400,436), (43724,512)] (by decide +kernel)
private theorem r51922 : OptReplay.Span certDb 51922 51923 :=
  OptReplay.advanceRup certDb 51922 [(38608,477), (47528,469), (41716,389), (7426,472), (7346,384), (44161,429), (31200,497), (35702,401), (46979,413), (24071,441), (7369,404), (14034,436), (45575,420), (3122,512)] (by decide +kernel)
private theorem r51923 : OptReplay.Span certDb 51923 51924 :=
  OptReplay.advanceRup certDb 51923 [(7439,368), (14081,336), (494,512)] (by decide +kernel)
private theorem r51924 : OptReplay.Span certDb 51924 51925 :=
  OptReplay.advanceRup certDb 51924 [(7381,288), (14040,312), (5285,281), (38043,337), (3729,377), (714,305), (7377,286), (14081,374), (7443,382), (41271,310), (3226,512)] (by decide +kernel)
private theorem r51925 : OptReplay.Span certDb 51925 51926 :=
  OptReplay.advanceRup certDb 51925 [(45691,383), (457,311), (7443,376), (41271,304), (35985,512)] (by decide +kernel)
private theorem r51926 : OptReplay.Span certDb 51926 51927 :=
  OptReplay.advanceRup certDb 51926 [(7443,376), (32189,286), (35985,305), (32561,311), (41271,512)] (by decide +kernel)
private theorem r51927 : OptReplay.Span certDb 51927 51928 :=
  OptReplay.advanceRup certDb 51927 [(7409,326), (51924,294), (681,263), (51925,375), (7439,368), (51926,382), (39279,279), (38539,303), (42028,287), (47452,281), (7377,512)] (by decide +kernel)
private theorem r51928 : OptReplay.Span certDb 51928 51929 :=
  OptReplay.advanceRup certDb 51928 [(34915,296), (42072,305), (51754,311), (41271,512)] (by decide +kernel)
private theorem r51929 : OptReplay.Span certDb 51929 51930 :=
  OptReplay.advanceRup certDb 51929 [(51928,321), (7409,326), (51924,294), (51927,334), (681,263), (46588,287), (51925,375), (37256,303), (7377,280), (7439,368), (47452,512)] (by decide +kernel)
private theorem r51930 : OptReplay.Span certDb 51930 51931 :=
  OptReplay.advanceRup certDb 51930 [(7377,280), (32190,375), (47454,369), (7439,512)] (by decide +kernel)
private theorem r51931 : OptReplay.Span certDb 51931 51932 :=
  OptReplay.advanceRup certDb 51931 [(51928,321), (7409,326), (51929,350), (589,295), (7381,288), (51930,286), (36223,374), (3802,311), (33723,383), (41271,304), (7443,376), (35985,512)] (by decide +kernel)
private theorem r51932 : OptReplay.Span certDb 51932 51933 :=
  OptReplay.advanceRup certDb 51932 [(41299,262), (7409,326), (681,295), (31869,375), (32420,271), (7381,288), (7439,368), (40474,310), (36223,287), (26790,265), (49015,303), (7377,280), (41301,296), (23610,512)] (by decide +kernel)
private theorem r51933 : OptReplay.Span certDb 51933 51934 :=
  OptReplay.advanceRup certDb 51933 [(31869,375), (32420,271), (7439,368), (45477,383), (3621,377), (7443,512)] (by decide +kernel)
private theorem r51934 : OptReplay.Span certDb 51934 51935 :=
  OptReplay.advanceRup certDb 51934 [(7381,288), (622,345), (41299,262), (499,305), (3621,377), (26790,265), (41271,310), (7443,382), (47418,279), (3300,271), (23502,303), (41290,336), (41301,296), (18171,360), (50426,512)] (by decide +kernel)
private theorem r51935 : OptReplay.Span certDb 51935 51936 :=
  OptReplay.advanceRup certDb 51935 [(51932,320), (41299,262), (7381,288), (51933,327), (51934,369), (7439,374), (377,383), (51790,311), (48692,336), (7443,376), (41271,304), (3708,512)] (by decide +kernel)
private theorem r51936 : OptReplay.Span certDb 51936 51937 :=
  OptReplay.advanceRup certDb 51936 [(41299,262), (51935,294), (45590,310), (3297,383), (589,327), (4792,279), (457,375), (7443,376), (41290,336), (7439,368), (31122,512)] (by decide +kernel)
private theorem r51937 : OptReplay.Span certDb 51937 51938 :=
  OptReplay.advanceRup certDb 51937 [(681,327), (7409,320), (7439,368), (34848,319), (499,289), (4155,313), (16691,512)] (by decide +kernel)
private theorem r51938 : OptReplay.Span certDb 51938 51939 :=
  OptReplay.advanceRup certDb 51938 [(41299,262), (681,327), (27463,311), (7409,320), (44802,345), (41271,304), (51937,374), (3851,279), (3850,287), (41290,336), (7377,280), (5052,512)] (by decide +kernel)
private theorem r51939 : OptReplay.Span certDb 51939 51940 :=
  OptReplay.advanceRup certDb 51939 [(7409,320), (40822,313), (51790,311), (41271,304), (51794,383), (7443,376), (34481,361), (3708,337), (48960,279), (41290,512)] (by decide +kernel)
private theorem r51940 : OptReplay.Span certDb 51940 51941 :=
  OptReplay.advanceRup certDb 51940 [(7487,318), (51939,375), (7439,368), (499,305), (41271,310), (40540,366), (42173,512)] (by decide +kernel)
private theorem r51941 : OptReplay.Span certDb 51941 51942 :=
  OptReplay.advanceRup certDb 51941 [(7439,368), (39045,287), (17288,313), (7377,280), (14040,320), (3726,377), (14081,336), (18171,360), (4077,512)] (by decide +kernel)
private theorem r51942 : OptReplay.Span certDb 51942 51943 :=
  OptReplay.advanceRup certDb 51942 [(423,339), (38928,323), (51643,275), (7451,512)] (by decide +kernel)
private theorem r51943 : OptReplay.Span certDb 51943 51944 :=
  OptReplay.advanceRup certDb 51943 [(41754,259), (1245,58), (7500,314), (51942,299), (7488,426), (27415,467), (1251,82), (7510,338), (24803,19), (3579,275), (7286,512)] (by decide +kernel)
private theorem r51944 : OptReplay.Span certDb 51944 51945 :=
  OptReplay.advanceRup certDb 51944 [(31654,114), (27415,467), (42742,402), (39800,459), (38360,419), (46540,395), (1251,82), (332,411), (22942,499), (21384,482), (21306,59), (36966,26), (7541,474), (51617,512)] (by decide +kernel)
private theorem r51945 : OptReplay.Span certDb 51945 51946 :=
  OptReplay.advanceRup certDb 51945 [(41778,469), (66,465), (35701,425), (46690,493), (51646,429), (324,445), (1482,477), (1469,485), (45575,420), (44147,460), (7426,472), (49975,397), (1401,501), (31200,497), (35702,401), (35703,488), (19377,123), (24071,441), (34995,457), (7345,378), (51943,442), (31654,114), (51944,427), (1242,42), (7488,298), (51637,482), (25944,83), (51638,459), (47363,331), (7508,512)] (by decide +kernel)
private theorem r51946 : OptReplay.Span certDb 51946 51947 :=
  OptReplay.advanceRup certDb 51946 [(7400,432), (1748,401), (39227,457), (1635,497), (7415,460), (24071,441), (38172,413), (14034,512)] (by decide +kernel)
private theorem r51947 : OptReplay.Span certDb 51947 51948 :=
  OptReplay.advanceRup certDb 51947 [(51946,436), (46690,493), (51945,405), (51912,512)] (by decide +kernel)
private theorem r51948 : OptReplay.Span certDb 51948 51949 :=
  OptReplay.advanceRup certDb 51948 [(51922,453), (51947,385), (7346,388), (44148,405), (35093,493), (51912,512)] (by decide +kernel)
private theorem r51949 : OptReplay.Span certDb 51949 51950 :=
  OptReplay.advanceRup certDb 51949 [(7346,388), (41716,453), (46090,437), (14004,464), (7400,432), (280,512)] (by decide +kernel)
private theorem r51950 : OptReplay.Span certDb 51950 51951 :=
  OptReplay.advanceRup certDb 51950 [(27380,393), (27696,465), (16942,507), (45711,421), (26100,469), (35,413), (46090,437), (39782,444), (38361,477), (46011,460), (37934,500), (28000,429), (35093,493), (38382,397), (7400,432), (49053,123), (7426,472), (50419,475), (21284,499), (23194,488), (123,497), (7345,378), (23750,417), (7522,370), (7571,466), (23749,425), (32583,267), (27415,427), (21386,290), (7488,298), (23668,274), (4066,512)] (by decide +kernel)
private theorem r51951 : OptReplay.Span certDb 51951 51952 :=
  OptReplay.advanceRup certDb 51951 [(27,477), (47527,512)] (by decide +kernel)
private theorem r51952 : OptReplay.Span certDb 51952 51953 :=
  OptReplay.advanceRup certDb 51952 [(51950,389), (7533,512)] (by decide +kernel)
private theorem r51953 : OptReplay.Span certDb 51953 51954 :=
  OptReplay.advanceRup certDb 51953 [(7369,400), (51949,384), (27696,465), (51951,469), (51952,452), (38608,477), (7426,472), (14079,500), (39209,457), (42928,461), (7415,512)] (by decide +kernel)
private theorem r51954 : OptReplay.Span certDb 51954 51955 :=
  OptReplay.advanceRup certDb 51954 [(38608,477), (31448,493), (1407,501), (1516,413), (7426,472), (47571,420), (14079,464), (3122,437), (27696,401), (2628,481), (7400,432), (14034,440), (23589,512)] (by decide +kernel)
private theorem r51955 : OptReplay.Span certDb 51955 51956 :=
  OptReplay.advanceRup certDb 51955 [(40733,445), (1469,485), (41778,469), (46690,493), (44147,460), (1401,501), (19377,123), (40161,397), (45575,420), (427,259), (51942,315), (7500,442), (31654,114), (51944,427), (1242,42), (51637,482), (25944,83), (51638,459), (47363,331), (7508,512)] (by decide +kernel)
private theorem r51956 : OptReplay.Span certDb 51956 51957 :=
  OptReplay.advanceRup certDb 51956 [(44148,389), (7346,384), (281,425), (41778,469), (7426,472), (44161,429), (2628,481), (2820,417), (31148,457), (117,497), (46979,413), (45575,420), (44147,460), (40161,397), (7550,432), (23589,441), (14034,436), (46690,493), (40733,445), (1469,485), (1401,501), (19377,123), (7345,378), (51955,299), (7488,426), (48747,82), (27415,467), (51944,443), (46540,395), (1245,58), (7500,314), (38611,115), (24803,19), (1263,498), (7286,274), (51630,483), (3549,355), (7518,512)] (by decide +kernel)
private theorem r51957 : OptReplay.Span certDb 51957 51958 :=
  OptReplay.advanceRup certDb 51957 [(44148,389), (7346,384), (51956,476), (29,413), (1482,437), (7400,432), (14034,440), (2963,512)] (by decide +kernel)
private theorem r51958 : OptReplay.Span certDb 51958 51959 :=
  OptReplay.advanceRup certDb 51958 [(27415,467), (27734,443), (1251,82), (7510,338), (1245,58), (49097,123), (27746,91), (7345,378), (7333,346), (25298,512)] (by decide +kernel)
private theorem r51959 : OptReplay.Span certDb 51959 51960 :=
  OptReplay.advanceRup certDb 51959 [(34866,425), (34930,393), (29,413), (41578,445), (34305,493), (20,501), (16942,507), (45315,417), (23728,457), (7415,460), (28038,429), (21449,420), (20469,485), (39230,75), (7324,330), (51958,427), (37976,466), (7488,298), (39243,91), (673,267), (647,339), (7333,346), (21386,290), (4864,259), (25780,354), (36320,274), (23804,512)] (by decide +kernel)
private theorem r51960 : OptReplay.Span certDb 51960 51961 :=
  OptReplay.advanceRup certDb 51960 [(44148,389), (41778,469), (16942,507), (20,501), (34305,493), (41578,445), (29,413), (1482,437), (7400,432), (14034,440), (34930,393), (34866,425), (19457,449), (36503,481), (51959,489), (22557,473), (7566,456), (14024,460), (3088,417), (28038,429), (21449,420), (20469,485), (51958,427), (39230,75), (37976,466), (7488,298), (7324,330), (39243,91), (673,267), (647,339), (7333,346), (21386,290), (4864,259), (25780,354), (36320,274), (23804,512)] (by decide +kernel)
private theorem r51961 : OptReplay.Span certDb 51961 51962 :=
  OptReplay.advanceRup certDb 51961 [(44148,389), (7346,384), (51954,453), (41778,469), (16942,507), (34737,55), (51957,465), (51960,477), (7426,472), (14079,500), (44161,429), (86,493), (34702,420), (21284,499), (27374,485), (1419,413), (98,397), (1961,445), (44147,460), (27344,451), (37384,418), (1401,437), (44154,11), (44156,459), (7400,432), (14034,440), (44149,90), (38516,488), (34866,425), (19457,449), (2060,497), (44155,75), (7522,370), (7324,330), (44157,59), (49293,466), (1245,442), (27415,427), (234,475), (32613,403), (7488,298), (44864,347), (7470,274), (647,339), (47324,379), (4044,323), (33527,512)] (by decide +kernel)
private theorem r51962 : OptReplay.Span certDb 51962 51963 :=
  OptReplay.advanceRup certDb 51962 [(44148,389), (7346,384), (27696,465), (41778,469), (16942,507), (7426,472), (14079,500), (44161,429), (39209,457), (86,493), (34702,420), (21284,499), (27374,485), (1419,413), (98,397), (1961,445), (44147,460), (27344,451), (37384,418), (1401,437), (44154,11), (44156,459), (7400,432), (44149,90), (7508,330), (23194,488), (123,497), (44155,75), (23749,425), (7522,370), (44157,59), (1245,442), (38360,427), (234,475), (7488,298), (647,339), (47324,379), (14128,512)] (by decide +kernel)
private theorem r51963 : OptReplay.Span certDb 51963 51964 :=
  OptReplay.advanceRup certDb 51963 [(51904,174), (49928,215), (1252,86), (35467,23), (38355,127), (882,193), (800,249), (884,169), (885,145), (7349,208), (5898,217), (5910,177), (5713,241), (5907,201), (7362,136), (7350,224), (47525,161), (48822,143), (40418,191), (51844,239), (50397,255), (40422,167), (51906,222), (5601,247), (918,159), (917,199), (51931,257), (41299,262), (51806,221), (36048,150), (51908,149), (1246,62), (37117,95), (45839,79), (47013,119), (42887,205), (51909,141), (16464,14), (36463,102), (34737,55), (47710,164), (837,181), (831,229), (5705,133), (5411,253), (7413,196), (51921,508), (16942,507), (51936,351), (51938,295), (7381,288), (51940,326), (631,343), (682,279), (51941,374), (40423,383), (51790,311), (42884,304), (7443,376), (499,369), (725,297), (714,313), (48256,353), (36555,361), (30923,345), (3708,337), (14040,320), (14055,302), (28524,329), (5249,273), (44131,286), (36312,335), (51948,505), (51953,404), (41778,469), (44148,389), (7346,384), (51954,453), (51961,400), (27696,465), (27380,393), (51962,476), (20,501), (34305,493), (41578,445), (29,413), (1482,437), (50370,460), (7400,432), (28038,429), (21449,420), (23194,488), (20469,485), (51958,427), (39230,75), (34794,472), (2428,417), (23749,425), (37976,466), (7488,298), (7324,330), (39243,91), (673,267), (647,339), (7333,346), (21386,290), (4864,259), (25780,354), (36320,274), (23804,512)] (by decide +kernel)
private theorem r51964 : OptReplay.Span certDb 51964 51965 :=
  OptReplay.advanceRup certDb 51964 [(5701,165), (1006,181), (5669,229), (1240,38), (47678,30), (37699,103), (39666,55), (33178,512)] (by decide +kernel)
private theorem r51965 : OptReplay.Span certDb 51965 51966 :=
  OptReplay.advanceRup certDb 51965 [(51904,174), (49928,215), (1252,86), (38355,127), (51906,222), (5601,247), (36048,150), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51844,239), (50397,255), (40422,167), (40418,191), (51806,221), (51964,189), (1246,62), (51963,236), (37117,95), (45839,79), (44270,47), (42775,205), (777,253), (35020,172), (50344,7), (30903,38), (17620,165), (47710,103), (47678,30), (39666,55), (17519,512)] (by decide +kernel)
private theorem r51966 : OptReplay.Span certDb 51966 51967 :=
  OptReplay.advanceRup certDb 51966 [(41778,469), (1529,429), (46979,512)] (by decide +kernel)
private theorem r51967 : OptReplay.Span certDb 51967 51968 :=
  OptReplay.advanceRup certDb 51967 [(41778,469), (7390,424), (281,465), (48281,448), (32096,496), (35905,473), (49308,436), (7426,476), (1482,512)] (by decide +kernel)
private theorem r51968 : OptReplay.Span certDb 51968 51969 :=
  OptReplay.advanceRup certDb 51968 [(44148,389), (7346,384), (51966,413), (7376,408), (51967,428), (40157,421), (28038,461), (7380,416), (7415,456), (50359,512)] (by decide +kernel)
private theorem r51969 : OptReplay.Span certDb 51969 51970 :=
  OptReplay.advanceRup certDb 51969 [(7346,388), (45711,421), (41716,453), (38361,477), (7380,416), (14004,464), (7426,472), (2819,512)] (by decide +kernel)
private theorem r51970 : OptReplay.Span certDb 51970 51971 :=
  OptReplay.advanceRup certDb 51970 [(51968,405), (7369,400), (51969,384), (370,409), (7376,412), (29,477), (38172,461), (7426,472), (7415,456), (39209,512)] (by decide +kernel)
private theorem r51971 : OptReplay.Span certDb 51971 51972 :=
  OptReplay.advanceRup certDb 51971 [(7415,460), (34599,417), (42327,441), (7380,420), (45711,389), (31435,429), (13997,480), (14054,488), (2417,512)] (by decide +kernel)
private theorem r51972 : OptReplay.Span certDb 51972 51973 :=
  OptReplay.advanceRup certDb 51972 [(40354,173), (27696,465), (51971,456), (39209,473), (7426,476), (44119,437), (35907,461), (22433,485), (14060,424), (49003,389), (43654,512)] (by decide +kernel)
private theorem r51973 : OptReplay.Span certDb 51973 51974 :=
  OptReplay.advanceRup certDb 51973 [(40354,173), (7376,412), (51972,385), (7346,388), (45711,421), (44143,429), (40406,493), (47441,453), (7380,416), (7390,424), (14004,464), (2974,512)] (by decide +kernel)
private theorem r51974 : OptReplay.Span certDb 51974 51975 :=
  OptReplay.advanceRup certDb 51974 [(40354,173), (51970,509), (7369,400), (51973,408), (370,385), (7346,388), (45711,421), (7380,416), (3212,425), (2856,473), (7390,428), (7426,476), (49345,512)] (by decide +kernel)
private theorem r51975 : OptReplay.Span certDb 51975 51976 :=
  OptReplay.advanceRup certDb 51975 [(45711,421), (367,413), (40162,429), (7380,416), (35182,477), (7390,424), (2854,473), (7426,512)] (by decide +kernel)
private theorem r51976 : OptReplay.Span certDb 51976 51977 :=
  OptReplay.advanceRup certDb 51976 [(43654,457), (357,417), (7415,460), (7380,420), (24097,476), (17797,512)] (by decide +kernel)
private theorem r51977 : OptReplay.Span certDb 51977 51978 :=
  OptReplay.advanceRup certDb 51977 [(40354,173), (51975,389), (7346,384), (370,401), (51976,425), (7390,428), (40157,421), (7380,416), (50359,457), (7415,460), (42328,441), (40120,413), (23455,437), (14034,512)] (by decide +kernel)
private theorem r51978 : OptReplay.Span certDb 51978 51979 :=
  OptReplay.advanceRup certDb 51978 [(51977,409), (7376,412), (46489,421), (367,389), (7380,416), (7346,384), (13997,480), (48799,512)] (by decide +kernel)
private theorem r51979 : OptReplay.Span certDb 51979 51980 :=
  OptReplay.advanceRup certDb 51979 [(1252,86), (1237,30), (37795,103), (38621,55), (35467,23), (38355,127), (1246,62), (51872,95), (7374,180), (45839,79), (47013,119), (44270,47), (45066,15), (830,229), (837,165), (42887,205), (33858,237), (7387,196), (40354,173), (45660,252), (50151,133), (51970,509), (51974,404), (51978,512)] (by decide +kernel)
private theorem r51980 : OptReplay.Span certDb 51980 51981 :=
  OptReplay.advanceRup certDb 51980 [(33812,237), (47568,181), (7396,172), (8895,228), (5668,512)] (by decide +kernel)
private theorem r51981 : OptReplay.Span certDb 51981 51982 :=
  OptReplay.advanceRup certDb 51981 [(35467,23), (44270,63), (51631,512)] (by decide +kernel)
private theorem r51982 : OptReplay.Span certDb 51982 51983 :=
  OptReplay.advanceRup certDb 51982 [(51904,174), (49928,215), (1252,86), (882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (51844,239), (40418,191), (50397,255), (40422,167), (51906,222), (5601,247), (36048,150), (51908,149), (918,159), (38355,127), (51965,157), (1237,30), (37795,103), (38621,55), (51979,188), (51980,204), (51981,47), (33418,181), (8895,228), (778,253), (5668,173), (8889,512)] (by decide +kernel)
private theorem r51983 : OptReplay.Span certDb 51983 51984 :=
  OptReplay.advanceRup certDb 51983 [(51920,388), (35701,425), (45711,421), (40162,429), (51913,512)] (by decide +kernel)
private theorem r51984 : OptReplay.Span certDb 51984 51985 :=
  OptReplay.advanceRup certDb 51984 [(7442,504), (51983,385), (7346,388), (45711,421), (367,413), (40162,429), (7380,416), (35182,477), (51913,424), (1691,481), (7426,472), (37386,512)] (by decide +kernel)
private theorem r51985 : OptReplay.Span certDb 51985 51986 :=
  OptReplay.advanceRup certDb 51985 [(51966,413), (40784,493), (7380,416), (45575,428), (47571,476), (362,393), (28038,461), (41571,473), (14024,512)] (by decide +kernel)
private theorem r51986 : OptReplay.Span certDb 51986 51987 :=
  OptReplay.advanceRup certDb 51986 [(357,425), (48799,481), (33529,449), (7400,432), (51946,505), (31809,465), (3088,457), (50412,401), (7566,488), (14034,440), (45315,512)] (by decide +kernel)
private theorem r51987 : OptReplay.Span certDb 51987 51988 :=
  OptReplay.advanceRup certDb 51987 [(44148,389), (7346,384), (51966,413), (51986,436), (1482,477), (1401,501), (7426,472), (49796,505), (2820,465), (14079,512)] (by decide +kernel)
private theorem r51988 : OptReplay.Span certDb 51988 51989 :=
  OptReplay.advanceRup certDb 51988 [(51984,508), (44148,389), (51966,413), (7346,384), (51985,420), (46969,429), (49975,397), (36913,460), (51987,417), (13993,392), (371,409), (27380,401), (39767,441), (14034,436), (7546,432), (1482,477), (1401,501), (7426,472), (49796,505), (37919,465), (14079,512)] (by decide +kernel)
private theorem r51989 : OptReplay.Span certDb 51989 51990 :=
  OptReplay.advanceRup certDb 51989 [(7380,420), (13993,428), (46969,512)] (by decide +kernel)
private theorem r51990 : OptReplay.Span certDb 51990 51991 :=
  OptReplay.advanceRup certDb 51990 [(7369,400), (51949,384), (51922,453), (51912,492), (51946,436), (46690,512)] (by decide +kernel)
private theorem r51991 : OptReplay.Span certDb 51991 51992 :=
  OptReplay.advanceRup certDb 51991 [(27696,465), (357,425), (50412,512)] (by decide +kernel)
private theorem r51992 : OptReplay.Span certDb 51992 51993 :=
  OptReplay.advanceRup certDb 51992 [(7369,400), (51949,384), (27380,393), (51990,505), (51991,417), (7380,420), (51989,388), (45711,512)] (by decide +kernel)
private theorem r51993 : OptReplay.Span certDb 51993 51994 :=
  OptReplay.advanceRup certDb 51993 [(26481,449), (27380,393), (61,481), (45601,416), (35702,473), (1748,433), (45020,441), (37474,489), (7426,476), (7400,436), (50223,461), (44119,413), (14024,512)] (by decide +kernel)
private theorem r51994 : OptReplay.Span certDb 51994 51995 :=
  OptReplay.advanceRup certDb 51994 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (51844,239), (51904,174), (49928,215), (40418,191), (50397,255), (40422,167), (51906,222), (5601,247), (36048,150), (51908,149), (51982,111), (1261,236), (829,141), (827,229), (777,253), (51899,205), (33812,189), (7366,156), (47592,133), (5654,181), (35951,196), (5649,165), (51988,405), (7369,400), (51992,509), (7442,504), (51993,385), (7346,388), (45711,421), (7380,416), (51860,453), (14004,464), (51912,492), (34723,425), (1724,393), (44719,429), (41723,397), (16633,512)] (by decide +kernel)
private theorem r51995 : OptReplay.Span certDb 51995 51996 :=
  OptReplay.advanceRup certDb 51995 [(780,253), (5642,197), (5644,173), (41702,493), (7408,448), (41729,444), (1734,425), (51888,429), (7390,512)] (by decide +kernel)
private theorem r51996 : OptReplay.Span certDb 51996 51997 :=
  OptReplay.advanceRup certDb 51996 [(835,181), (7374,156), (5663,229), (780,253), (1261,110), (7397,172), (49939,141), (1114,23), (47013,119), (5691,165), (16464,14), (1240,38), (47710,103), (21520,512)] (by decide +kernel)
private theorem r51997 : OptReplay.Span certDb 51997 51998 :=
  OptReplay.advanceRup certDb 51997 [(780,253), (7442,504), (835,181), (1246,62), (7374,156), (51996,236), (47592,133), (7346,388), (51860,453), (51995,512)] (by decide +kernel)
private theorem r51998 : OptReplay.Span certDb 51998 51999 :=
  OptReplay.advanceRup certDb 51998 [(51865,156), (5690,512)] (by decide +kernel)
private theorem r51999 : OptReplay.Span certDb 51999 52000 :=
  OptReplay.advanceRup certDb 51999 [(780,253), (7442,504), (835,181), (7374,156), (5685,205), (1246,62), (51996,236), (47592,133), (5644,173), (5642,197), (41702,493), (5663,229), (51997,417), (7346,388), (41729,444), (51888,429), (7390,424), (41743,453), (7408,448), (1725,457), (1698,473), (1684,481), (7426,476), (49370,512)] (by decide +kernel)
private theorem r52000 : OptReplay.Span certDb 52000 52001 :=
  OptReplay.advanceRup certDb 52000 [(780,253), (835,181), (7374,156), (5685,205), (1246,62), (51996,236), (47592,133), (5644,173), (51806,221), (5642,197), (41702,493), (5663,229), (7362,136), (7442,504), (51999,384), (51886,388), (41729,444), (51887,512)] (by decide +kernel)
private theorem r52001 : OptReplay.Span certDb 52001 52002 :=
  OptReplay.advanceRup certDb 52001 [(882,193), (885,145), (800,249), (884,169), (7349,208), (5907,201), (5898,217), (5910,177), (5713,241), (7362,136), (7350,224), (47525,161), (51806,221), (51844,239), (51904,174), (48822,143), (49928,215), (40418,191), (50397,255), (40422,167), (51906,222), (5601,247), (36048,150), (51908,149), (51994,212), (780,253), (835,181), (51998,189), (1246,62), (7374,156), (5685,205), (51996,236), (5642,197), (5644,173), (47592,133), (41702,493), (52000,508), (51883,512)] (by decide +kernel)
private theorem r52002 : OptReplay.Span certDb 52002 52003 :=
  OptReplay.advanceRup certDb 52002 [(1261,110), (45839,63), (1106,103), (1108,71), (43588,15), (1246,190), (1258,230), (22850,94), (1145,87), (37786,39), (6716,23), (6473,119), (36829,215), (17250,247), (16464,142), (48823,512)] (by decide +kernel)
private theorem r52003 : OptReplay.Span certDb 52003 52004 :=
  OptReplay.advanceRup certDb 52003 [(1249,78), (49275,255), (1106,103), (1108,71), (1258,230), (47715,31), (856,199), (34017,247), (47727,87), (45665,127), (7273,6), (49401,23), (44452,39), (36829,215), (41315,512)] (by decide +kernel)
private theorem r52004 : OptReplay.Span certDb 52004 52005 :=
  OptReplay.advanceRup certDb 52004 [(49275,255), (41269,174), (862,191), (1246,62), (48582,150), (51765,230), (33743,247), (41335,23), (37145,87), (51719,199), (47530,118), (5793,159), (41315,38), (1090,15), (47637,95), (8882,512)] (by decide +kernel)
private theorem r52005 : OptReplay.Span certDb 52005 52006 :=
  OptReplay.advanceRup certDb 52005 [(7391,302), (49275,255), (7443,382), (391,263), (49040,319), (41299,256), (34915,321), (7409,326), (40051,279), (36668,359), (7370,272), (36576,335), (49823,313), (7416,328), (34306,369), (36309,305), (20215,512)] (by decide +kernel)
private theorem r52006 : OptReplay.Span certDb 52006 52007 :=
  OptReplay.advanceRup certDb 52006 [(49275,255), (24055,329), (51710,335), (7416,512)] (by decide +kernel)
private theorem r52007 : OptReplay.Span certDb 52007 52008 :=
  OptReplay.advanceRup certDb 52007 [(1004,173), (5699,197), (50153,237), (1243,46), (8901,110), (1109,512)] (by decide +kernel)
private theorem r52008 : OptReplay.Span certDb 52008 52009 :=
  OptReplay.advanceRup certDb 52008 [(40102,119), (49111,71), (1243,46), (7160,31), (1185,55), (1109,111), (8886,156), (8901,196), (39208,512)] (by decide +kernel)
private theorem r52009 : OptReplay.Span certDb 52009 52010 :=
  OptReplay.advanceRup certDb 52009 [(45711,389), (24320,477), (1401,501), (14079,512)] (by decide +kernel)
private theorem r52010 : OptReplay.Span certDb 52010 52011 :=
  OptReplay.advanceRup certDb 52010 [(20469,485), (41578,445), (20,501), (16942,507), (32645,466), (25963,427), (39243,91), (39244,512)] (by decide +kernel)
private theorem r52011 : OptReplay.Span certDb 52011 52012 :=
  OptReplay.advanceRup certDb 52011 [(45711,389), (46969,429), (20469,485), (16942,507), (49975,397), (46979,413), (36913,460), (34305,493), (20,501), (39230,75), (41578,445), (28338,114), (41576,19), (52010,419), (37270,491), (1260,106), (41577,66), (36817,99), (23669,59), (26333,123), (37808,3), (45104,11), (6585,83), (49124,42), (7270,26), (34791,467), (23970,512)] (by decide +kernel)
private theorem r52012 : OptReplay.Span certDb 52012 52013 :=
  OptReplay.advanceRup certDb 52012 [(7380,420), (45601,401), (45711,389), (7369,404), (41778,469), (46489,413), (35687,397), (31661,500), (36913,460), (24164,512)] (by decide +kernel)
private theorem r52013 : OptReplay.Span certDb 52013 52014 :=
  OptReplay.advanceRup certDb 52013 [(34723,425), (62,473), (66,385), (7426,476), (7346,388), (46217,397), (49345,429), (45711,421), (16633,392), (7380,416), (1721,512)] (by decide +kernel)
private theorem r52014 : OptReplay.Span certDb 52014 52015 :=
  OptReplay.advanceRup certDb 52014 [(7346,388), (45711,421), (38501,453), (49345,429), (14004,404), (48897,512)] (by decide +kernel)
private theorem r52015 : OptReplay.Span certDb 52015 52016 :=
  OptReplay.advanceRup certDb 52015 [(50442,102), (50443,39), (50445,95), (41563,512)] (by decide +kernel)
private theorem r52016 : OptReplay.Span certDb 52016 52017 :=
  OptReplay.advanceRup certDb 52016 [(392,287), (3322,335), (46959,512)] (by decide +kernel)
private theorem r52017 : OptReplay.Span certDb 52017 52018 :=
  OptReplay.advanceRup certDb 52017 [(49275,255), (41299,262), (51706,512)] (by decide +kernel)
private theorem r52018 : OptReplay.Span certDb 52018 52019 :=
  OptReplay.advanceRup certDb 52018 [(7387,196), (50032,181), (45807,157), (7374,512)] (by decide +kernel)
private theorem r52019 : OptReplay.Span certDb 52019 52020 :=
  OptReplay.advanceRup certDb 52019 [(45662,127), (1167,71), (1145,95), (37002,119), (37145,63), (42109,512)] (by decide +kernel)
private theorem r52020 : OptReplay.Span certDb 52020 52021 :=
  OptReplay.advanceRup certDb 52020 [(34685,392), (33818,512)] (by decide +kernel)
private theorem r52021 : OptReplay.Span certDb 52021 52022 :=
  OptReplay.advanceRup certDb 52021 [(1249,78), (828,237), (48351,150), (43535,165), (50447,215), (52019,87), (1252,512)] (by decide +kernel)
private theorem r52022 : OptReplay.Span certDb 52022 52023 :=
  OptReplay.advanceRup certDb 52022 [(50369,141), (39814,228), (35004,148), (5987,512)] (by decide +kernel)
private theorem r52023 : OptReplay.Span certDb 52023 52024 :=
  OptReplay.advanceRup certDb 52023 [(41778,469), (40157,429), (31661,500), (20274,493), (37303,445), (7563,512)] (by decide +kernel)
private theorem r52024 : OptReplay.Span certDb 52024 52025 :=
  OptReplay.advanceRup certDb 52024 [(306,389), (36060,501), (7346,384), (7438,496), (27460,400), (40362,512)] (by decide +kernel)
private theorem r52025 : OptReplay.Span certDb 52025 52026 :=
  OptReplay.advanceRup certDb 52025 [(40381,441), (22865,489), (14054,512)] (by decide +kernel)
private theorem r52026 : OptReplay.Span certDb 52026 52027 :=
  OptReplay.advanceRup certDb 52026 [(37002,119), (35813,23), (43696,247), (1264,512)] (by decide +kernel)
private theorem r52027 : OptReplay.Span certDb 52027 52028 :=
  OptReplay.advanceRup certDb 52027 [(1246,190), (44883,30), (37182,223), (33605,127), (8904,512)] (by decide +kernel)
private theorem r52028 : OptReplay.Span certDb 52028 52029 :=
  OptReplay.advanceRup certDb 52028 [(5794,191), (36751,158), (48534,512)] (by decide +kernel)
private theorem r52029 : OptReplay.Span certDb 52029 52030 :=
  OptReplay.advanceRup certDb 52029 [(1234,148), (43566,220), (5432,253), (5993,157), (1252,214), (52027,62), (44870,71), (7272,6), (52028,223), (8904,126), (23800,55), (33605,31), (51538,190), (35024,95), (1050,111), (1057,47), (1046,103), (50115,512)] (by decide +kernel)
private theorem r52030 : OptReplay.Span certDb 52030 52031 :=
  OptReplay.advanceRup certDb 52030 [(1261,110), (6473,95), (39295,512)] (by decide +kernel)
private theorem r52031 : OptReplay.Span certDb 52031 52032 :=
  OptReplay.advanceRup certDb 52031 [(1249,78), (1264,118), (52030,238), (7413,228), (1252,214), (50012,151), (51584,172), (1234,148), (43566,220), (51582,141), (51562,181), (5990,189), (5432,253), (52029,38), (36983,512)] (by decide +kernel)
private theorem r52032 : OptReplay.Span certDb 52032 52033 :=
  OptReplay.advanceRup certDb 52032 [(36429,95), (37054,103), (1088,55), (50068,127), (49464,47), (22561,15), (42189,71), (47633,111), (34137,30), (7272,6), (34831,512)] (by decide +kernel)
private theorem r52033 : OptReplay.Span certDb 52033 52034 :=
  OptReplay.advanceRup certDb 52033 [(1240,166), (44870,63), (1128,103), (23457,55), (34020,512)] (by decide +kernel)
private theorem r52034 : OptReplay.Span certDb 52034 52035 :=
  OptReplay.advanceRup certDb 52034 [(47012,213), (1252,214), (50012,151), (874,237), (45994,228), (43566,220), (1264,118), (50243,222), (52030,238), (52032,39), (51587,191), (5776,231), (44138,95), (52033,71), (7272,6), (7300,62), (8901,110), (34916,31), (6489,55), (33431,512)] (by decide +kernel)
private theorem r52035 : OptReplay.Span certDb 52035 52036 :=
  OptReplay.advanceRup certDb 52035 [(49193,118), (36983,512)] (by decide +kernel)
private theorem r52036 : OptReplay.Span certDb 52036 52037 :=
  OptReplay.advanceRup certDb 52036 [(45662,87), (33605,38), (50068,512)] (by decide +kernel)
private theorem r52037 : OptReplay.Span certDb 52037 52038 :=
  OptReplay.advanceRup certDb 52037 [(443,297), (434,361), (1241,300), (1259,364), (521,512)] (by decide +kernel)
private theorem r52038 : OptReplay.Span certDb 52038 52039 :=
  OptReplay.advanceRup certDb 52038 [(40825,336), (4899,345), (37729,281), (736,265), (39862,512)] (by decide +kernel)
private theorem r52039 : OptReplay.Span certDb 52039 52040 :=
  OptReplay.advanceRup certDb 52039 [(25204,277), (31953,301), (49442,381), (7495,316), (8875,260), (4832,512)] (by decide +kernel)
private theorem r52040 : OptReplay.Span certDb 52040 52041 :=
  OptReplay.advanceRup certDb 52040 [(18308,276), (395,381), (3916,261), (8875,512)] (by decide +kernel)
private theorem r52041 : OptReplay.Span certDb 52041 52042 :=
  OptReplay.advanceRup certDb 52041 [(31926,337), (443,377), (46789,512)] (by decide +kernel)
private theorem r52042 : OptReplay.Span certDb 52042 52043 :=
  OptReplay.advanceRup certDb 52042 [(41589,193), (48787,161), (7383,512)] (by decide +kernel)
private theorem r52043 : OptReplay.Span certDb 52043 52044 :=
  OptReplay.advanceRup certDb 52043 [(40784,509), (41723,389), (27629,477), (40275,404), (36550,512)] (by decide +kernel)
private theorem r52044 : OptReplay.Span certDb 52044 52045 :=
  OptReplay.advanceRup certDb 52044 [(516,333), (26076,260), (19257,512)] (by decide +kernel)
private theorem r52045 : OptReplay.Span certDb 52045 52046 :=
  OptReplay.advanceRup certDb 52045 [(7370,150), (41281,158), (5634,512)] (by decide +kernel)
private theorem r52046 : OptReplay.Span certDb 52046 52047 :=
  OptReplay.advanceRup certDb 52046 [(460,279), (454,351), (26876,343), (7487,294), (7458,262), (739,512)] (by decide +kernel)
private theorem r52047 : OptReplay.Span certDb 52047 52048 :=
  OptReplay.advanceRup certDb 52047 [(25287,398), (31276,512)] (by decide +kernel)
private theorem r52048 : OptReplay.Span certDb 52048 52049 :=
  OptReplay.advanceRup certDb 52048 [(47528,509), (47445,493), (34711,445), (26175,512)] (by decide +kernel)
private theorem r52049 : OptReplay.Span certDb 52049 52050 :=
  OptReplay.advanceRup certDb 52049 [(40417,225), (47776,249), (38542,153), (7350,512)] (by decide +kernel)
private theorem r52050 : OptReplay.Span certDb 52050 52051 :=
  OptReplay.advanceRup certDb 52050 [(799,225), (5507,153), (41282,512)] (by decide +kernel)
private theorem r52051 : OptReplay.Span certDb 52051 52052 :=
  OptReplay.advanceRup certDb 52051 [(7443,248), (52050,512)] (by decide +kernel)
private theorem r52052 : OptReplay.Span certDb 52052 52053 :=
  OptReplay.advanceRup certDb 52052 [(5500,249), (971,169), (14055,512)] (by decide +kernel)
private theorem r52053 : OptReplay.Span certDb 52053 52054 :=
  OptReplay.advanceRup certDb 52053 [(5893,225), (5918,193), (7431,352), (7409,320), (23531,512)] (by decide +kernel)
private theorem r52054 : OptReplay.Span certDb 52054 52055 :=
  OptReplay.advanceRup certDb 52054 [(45001,215), (50224,199), (41285,150), (49275,206), (40393,143), (47459,175), (41292,512)] (by decide +kernel)
private theorem r52055 : OptReplay.Span certDb 52055 52056 :=
  OptReplay.advanceRup certDb 52055 [(7431,224), (41268,240), (844,512)] (by decide +kernel)
private theorem r52056 : OptReplay.Span certDb 52056 52057 :=
  OptReplay.advanceRup certDb 52056 [(11066,1), (31501,25), (11065,9), (37500,512)] (by decide +kernel)
private theorem r52057 : OptReplay.Span certDb 52057 52058 :=
  OptReplay.advanceRup certDb 52057 [(26835,365), (23513,301), (7495,512)] (by decide +kernel)
private theorem r52058 : OptReplay.Span certDb 52058 52059 :=
  OptReplay.advanceRup certDb 52058 [(52048,469), (34711,445), (45711,389), (3122,405), (3121,413), (49772,493), (49995,509), (36866,512)] (by decide +kernel)
private theorem r52059 : OptReplay.Span certDb 52059 52060 :=
  OptReplay.advanceRup certDb 52059 [(765,239), (50397,512)] (by decide +kernel)
private theorem r52060 : OptReplay.Span certDb 52060 52061 :=
  OptReplay.advanceRup certDb 52060 [(4288,365), (23514,512)] (by decide +kernel)
private theorem r52061 : OptReplay.Span certDb 52061 52062 :=
  OptReplay.advanceRup certDb 52061 [(490,273), (36677,321), (494,337), (23884,297), (45073,257), (7448,512)] (by decide +kernel)
private theorem r52062 : OptReplay.Span certDb 52062 52063 :=
  OptReplay.advanceRup certDb 52062 [(170,463), (2707,479), (2512,399), (7573,510), (24275,512)] (by decide +kernel)
private theorem r52063 : OptReplay.Span certDb 52063 52064 :=
  OptReplay.advanceRup certDb 52063 [(5733,169), (5730,209), (7391,174), (7420,214), (49928,512)] (by decide +kernel)
private theorem r52064 : OptReplay.Span certDb 52064 52065 :=
  OptReplay.advanceRup certDb 52064 [(44738,173), (780,213), (14060,512)] (by decide +kernel)
private theorem r52065 : OptReplay.Span certDb 52065 52066 :=
  OptReplay.advanceRup certDb 52065 [(40443,385), (13997,480), (7527,400), (1690,512)] (by decide +kernel)
private theorem r52066 : OptReplay.Span certDb 52066 52067 :=
  OptReplay.advanceRup certDb 52066 [(48942,497), (19329,489), (7526,424), (40274,441), (24310,512)] (by decide +kernel)
private theorem r52067 : OptReplay.Span certDb 52067 52068 :=
  OptReplay.advanceRup certDb 52067 [(979,173), (5692,197), (7408,192), (48896,137), (838,149), (33417,141), (7359,512)] (by decide +kernel)
private theorem r52068 : OptReplay.Span certDb 52068 52069 :=
  OptReplay.advanceRup certDb 52068 [(1737,401), (7369,148), (47012,213), (48832,133), (44009,512)] (by decide +kernel)
private theorem r52069 : OptReplay.Span certDb 52069 52070 :=
  OptReplay.advanceRup certDb 52069 [(48832,149), (51567,244), (7374,156), (5705,512)] (by decide +kernel)
private theorem r52070 : OptReplay.Span certDb 52070 52071 :=
  OptReplay.advanceRup certDb 52070 [(837,245), (48832,149), (1032,141), (48907,157), (7365,236), (7366,204), (5871,512)] (by decide +kernel)
private theorem r52071 : OptReplay.Span certDb 52071 52072 :=
  OptReplay.advanceRup certDb 52071 [(45711,421), (49345,477), (352,397), (40162,405), (7426,472), (7359,392), (7369,400), (31043,448), (2841,512)] (by decide +kernel)
private theorem r52072 : OptReplay.Span certDb 52072 52073 :=
  OptReplay.advanceRup certDb 52072 [(35702,401), (35703,488), (13995,448), (1646,512)] (by decide +kernel)
private theorem r52073 : OptReplay.Span certDb 52073 52074 :=
  OptReplay.advanceRup certDb 52073 [(42167,173), (6174,189), (48917,212), (7397,252), (51553,512)] (by decide +kernel)
private theorem r52074 : OptReplay.Span certDb 52074 52075 :=
  OptReplay.advanceRup certDb 52074 [(46560,95), (34737,55), (38968,47), (1255,222), (32894,512)] (by decide +kernel)
private theorem r52075 : OptReplay.Span certDb 52075 52076 :=
  OptReplay.advanceRup certDb 52075 [(5568,191), (49070,159), (41280,512)] (by decide +kernel)
private theorem r52076 : OptReplay.Span certDb 52076 52077 :=
  OptReplay.advanceRup certDb 52076 [(49928,175), (44242,166), (44971,230), (44230,512)] (by decide +kernel)
private theorem r52077 : OptReplay.Span certDb 52077 52078 :=
  OptReplay.advanceRup certDb 52077 [(48538,505), (2396,481), (246,409), (2060,497), (7528,384), (14022,392), (33988,465), (31707,512)] (by decide +kernel)
private theorem r52078 : OptReplay.Span certDb 52078 52079 :=
  OptReplay.advanceRup certDb 52078 [(7527,400), (7558,432), (123,512)] (by decide +kernel)
private theorem r52079 : OptReplay.Span certDb 52079 52080 :=
  OptReplay.advanceRup certDb 52079 [(41914,145), (47469,137), (41917,161), (14002,512)] (by decide +kernel)
private theorem r52080 : OptReplay.Span certDb 52080 52081 :=
  OptReplay.advanceRup certDb 52080 [(50410,161), (1044,137), (14002,512)] (by decide +kernel)
private theorem r52081 : OptReplay.Span certDb 52081 52082 :=
  OptReplay.advanceRup certDb 52081 [(37002,87), (40102,23), (1252,214), (1234,150), (50012,512)] (by decide +kernel)
private theorem r52082 : OptReplay.Span certDb 52082 52083 :=
  OptReplay.advanceRup certDb 52082 [(41778,469), (148,491), (48452,493), (2761,453), (29,509), (224,445), (1260,106), (27683,500), (46570,512)] (by decide +kernel)
private theorem r52083 : OptReplay.Span certDb 52083 52084 :=
  OptReplay.advanceRup certDb 52083 [(787,189), (36449,237), (788,157), (7374,180), (7365,140), (48543,87), (44743,173), (5452,165), (36413,229), (1252,214), (36442,512)] (by decide +kernel)
private theorem r52084 : OptReplay.Span certDb 52084 52085 :=
  OptReplay.advanceRup certDb 52084 [(5761,201), (51548,512)] (by decide +kernel)
private theorem r52085 : OptReplay.Span certDb 52085 52086 :=
  OptReplay.advanceRup certDb 52085 [(62,505), (28467,393), (244,417), (278,385), (7526,512)] (by decide +kernel)
private theorem r52086 : OptReplay.Span certDb 52086 52087 :=
  OptReplay.advanceRup certDb 52086 [(37108,63), (36486,191), (1246,512)] (by decide +kernel)
private theorem r52087 : OptReplay.Span certDb 52087 52088 :=
  OptReplay.advanceRup certDb 52087 [(43511,363), (542,321), (546,265), (7502,322), (14095,274), (690,259), (51103,512)] (by decide +kernel)
private theorem r52088 : OptReplay.Span certDb 52088 52089 :=
  OptReplay.advanceRup certDb 52088 [(7520,360), (38965,274), (36555,305), (486,307), (21379,512)] (by decide +kernel)
private theorem r52089 : OptReplay.Span certDb 52089 52090 :=
  OptReplay.advanceRup certDb 52089 [(34481,321), (36555,305), (49485,257), (7502,322), (21379,306), (21378,258), (38774,512)] (by decide +kernel)
private theorem r52090 : OptReplay.Span certDb 52090 52091 :=
  OptReplay.advanceRup certDb 52090 [(23305,329), (37446,512)] (by decide +kernel)
private theorem r52091 : OptReplay.Span certDb 52091 52092 :=
  OptReplay.advanceRup certDb 52091 [(19967,459), (49396,483), (14124,512)] (by decide +kernel)
private theorem r52092 : OptReplay.Span certDb 52092 52093 :=
  OptReplay.advanceRup certDb 52092 [(1254,90), (45723,389), (28486,483), (21284,509), (24485,421), (1239,34), (1163,59), (35316,43), (43591,99), (1245,444), (1257,484), (43642,437), (27328,493), (46127,461), (24644,468), (1904,429), (1260,106), (50152,19), (8888,122), (44591,512)] (by decide +kernel)
private theorem r52093 : OptReplay.Span certDb 52093 52094 :=
  OptReplay.advanceRup certDb 52093 [(52069,180), (52070,512)] (by decide +kernel)
private theorem r52094 : OptReplay.Span certDb 52094 52095 :=
  OptReplay.advanceRup certDb 52094 [(49284,141), (43682,237), (7386,228), (7365,148), (5440,512)] (by decide +kernel)
private theorem r52095 : OptReplay.Span certDb 52095 52096 :=
  OptReplay.advanceRup certDb 52095 [(43562,461), (35383,509), (45804,437), (7442,248), (7400,176), (803,225), (812,153), (46813,201), (46799,161), (7415,204), (7380,420), (897,229), (2272,485), (16686,512)] (by decide +kernel)
private theorem r52096 : OptReplay.Span certDb 52096 52097 :=
  OptReplay.advanceRup certDb 52096 [(45802,205), (50369,157), (834,221), (50663,172), (50215,188), (40354,228), (5668,512)] (by decide +kernel)
private theorem r52097 : OptReplay.Span certDb 52097 52098 :=
  OptReplay.advanceRup certDb 52097 [(7438,244), (52096,141), (7359,136), (47470,249), (1033,161), (7442,508), (7380,420), (34305,477), (24358,445), (46690,437), (14079,216), (7400,176), (42507,225), (21714,185), (49018,209), (7404,188), (7419,468), (5666,229), (24488,485), (16686,512)] (by decide +kernel)
private theorem r52098 : OptReplay.Span certDb 52098 52099 :=
  OptReplay.advanceRup certDb 52098 [(52097,212), (36811,229), (47538,189), (49939,141), (7359,136), (47470,249), (7442,508), (24358,445), (46690,437), (7404,184), (7400,176), (38612,512)] (by decide +kernel)
private theorem r52099 : OptReplay.Span certDb 52099 52100 :=
  OptReplay.advanceRup certDb 52099 [(52095,397), (52098,512)] (by decide +kernel)
private theorem r52100 : OptReplay.Span certDb 52100 52101 :=
  OptReplay.advanceRup certDb 52100 [(8574,173), (39208,512)] (by decide +kernel)
private theorem r52101 : OptReplay.Span certDb 52101 52102 :=
  OptReplay.advanceRup certDb 52101 [(35385,429), (31181,485), (45804,397), (44119,477), (323,445), (46690,509), (27526,420), (288,461), (47535,453), (40406,389), (7533,468), (1884,501), (36845,114), (44116,507), (41460,395), (1257,98), (44045,75), (1248,458), (44047,451), (27578,419), (28551,467), (46542,512)] (by decide +kernel)
private theorem r52102 : OptReplay.Span certDb 52102 52103 :=
  OptReplay.advanceRup certDb 52102 [(45804,397), (35385,429), (46690,509), (44045,75), (1248,458), (1061,123), (47535,453), (38002,58), (32782,42), (34528,512)] (by decide +kernel)
private theorem r52103 : OptReplay.Span certDb 52103 52104 :=
  OptReplay.advanceRup certDb 52103 [(35385,429), (31181,485), (45804,397), (44119,477), (323,445), (46690,509), (27526,420), (288,461), (47535,453), (40406,389), (7533,468), (1884,501), (36845,114), (44116,507), (44045,75), (1248,458), (27578,419), (52102,403), (1233,18), (37179,475), (23356,59), (6618,67), (8897,512)] (by decide +kernel)
private theorem r52104 : OptReplay.Span certDb 52104 52105 :=
  OptReplay.advanceRup certDb 52104 [(148,491), (25628,499), (28486,451), (21381,466), (23705,442), (1233,18), (27415,427), (40686,75), (22896,107), (49454,512)] (by decide +kernel)
private theorem r52105 : OptReplay.Span certDb 52105 52106 :=
  OptReplay.advanceRup certDb 52105 [(22751,322), (5161,259), (42073,263), (7267,512)] (by decide +kernel)
private theorem r52106 : OptReplay.Span certDb 52106 52107 :=
  OptReplay.advanceRup certDb 52106 [(646,339), (45751,323), (7278,270), (7319,326), (40476,512)] (by decide +kernel)
private theorem r52107 : OptReplay.Span certDb 52107 52108 :=
  OptReplay.advanceRup certDb 52107 [(755,279), (40476,327), (13944,512)] (by decide +kernel)
private theorem r52108 : OptReplay.Span certDb 52108 52109 :=
  OptReplay.advanceRup certDb 52108 [(37781,319), (19512,512)] (by decide +kernel)
private theorem r52109 : OptReplay.Span certDb 52109 52110 :=
  OptReplay.advanceRup certDb 52109 [(6477,95), (43601,15), (13956,512)] (by decide +kernel)
private theorem r52110 : OptReplay.Span certDb 52110 52111 :=
  OptReplay.advanceRup certDb 52110 [(3848,279), (3764,367), (13954,512)] (by decide +kernel)
private theorem r52111 : OptReplay.Span certDb 52111 52112 :=
  OptReplay.advanceRup certDb 52111 [(48310,103), (7286,274), (7299,54), (25076,283), (33425,31), (7291,512)] (by decide +kernel)
private theorem r52112 : OptReplay.Span certDb 52112 52113 :=
  OptReplay.advanceRup certDb 52112 [(7273,126), (38662,70), (51036,512)] (by decide +kernel)
private theorem r52113 : OptReplay.Span certDb 52113 52114 :=
  OptReplay.advanceRup certDb 52113 [(573,259), (418,379), (13946,512)] (by decide +kernel)
private theorem r52114 : OptReplay.Span certDb 52114 52115 :=
  OptReplay.advanceRup certDb 52114 [(32340,334), (583,512)] (by decide +kernel)
private theorem r52115 : OptReplay.Span certDb 52115 52116 :=
  OptReplay.advanceRup certDb 52115 [(3487,371), (44869,299), (23805,267), (13954,106), (7305,42), (1124,512)] (by decide +kernel)
private theorem r52116 : OptReplay.Span certDb 52116 52117 :=
  OptReplay.advanceRup certDb 52116 [(33920,465), (26481,385), (7510,336), (21378,256), (661,512)] (by decide +kernel)
private theorem r52117 : OptReplay.Span certDb 52117 52118 :=
  OptReplay.advanceRup certDb 52117 [(803,129), (5528,177), (41673,137), (5518,209), (50414,512)] (by decide +kernel)
private theorem r52118 : OptReplay.Span certDb 52118 52119 :=
  OptReplay.advanceRup certDb 52118 [(7328,82), (49114,18), (44216,512)] (by decide +kernel)
private theorem r52119 : OptReplay.Span certDb 52119 52120 :=
  OptReplay.advanceRup certDb 52119 [(7278,266), (45399,299), (23548,306), (23648,355), (5238,291), (7336,98), (7296,34), (42337,18), (43126,512)] (by decide +kernel)
private theorem r52120 : OptReplay.Span certDb 52120 52121 :=
  OptReplay.advanceRup certDb 52120 [(690,259), (724,283), (49438,355), (5238,291), (7452,378), (7336,98), (7296,34), (3597,299), (46260,43), (7305,512)] (by decide +kernel)
private theorem r52121 : OptReplay.Span certDb 52121 52122 :=
  OptReplay.advanceRup certDb 52121 [(42140,221), (47012,213), (1252,214), (40024,158), (42783,207), (49928,175), (1249,204), (1243,172), (40007,189), (42167,165), (6169,197), (7387,512)] (by decide +kernel)
private theorem r52122 : OptReplay.Span certDb 52122 52123 :=
  OptReplay.advanceRup certDb 52122 [(34915,257), (23531,312), (4720,305), (3673,377), (21379,432), (38687,512)] (by decide +kernel)
private theorem r52123 : OptReplay.Span certDb 52123 52124 :=
  OptReplay.advanceRup certDb 52123 [(34915,257), (21379,432), (27420,377), (38687,512)] (by decide +kernel)
private theorem r52124 : OptReplay.Span certDb 52124 52125 :=
  OptReplay.advanceRup certDb 52124 [(51243,166), (51244,206), (6041,512)] (by decide +kernel)
private theorem r52125 : OptReplay.Span certDb 52125 52126 :=
  OptReplay.advanceRup certDb 52125 [(1002,191), (5958,159), (41497,512)] (by decide +kernel)
private theorem r52126 : OptReplay.Span certDb 52126 52127 :=
  OptReplay.advanceRup certDb 52126 [(1246,190), (45015,247), (40538,255), (45690,223), (7425,512)] (by decide +kernel)
private theorem r52127 : OptReplay.Span certDb 52127 52128 :=
  OptReplay.advanceRup certDb 52127 [(51243,230), (40096,247), (1240,164), (1264,244), (5689,512)] (by decide +kernel)
private theorem r52128 : OptReplay.Span certDb 52128 52129 :=
  OptReplay.advanceRup certDb 52128 [(44216,19), (36060,501), (40157,421), (26327,512)] (by decide +kernel)
private theorem r52129 : OptReplay.Span certDb 52129 52130 :=
  OptReplay.advanceRup certDb 52129 [(35376,397), (26549,512)] (by decide +kernel)
private theorem r52130 : OptReplay.Span certDb 52130 52131 :=
  OptReplay.advanceRup certDb 52130 [(40845,27), (16942,509), (21868,467), (22389,458), (40638,483), (31331,491), (46569,512)] (by decide +kernel)
private theorem r52131 : OptReplay.Span certDb 52131 52132 :=
  OptReplay.advanceRup certDb 52131 [(44216,19), (1233,404), (38742,445), (37780,3), (52128,453), (40157,421), (7555,476), (1239,418), (26327,500), (28427,491), (34340,458), (23570,512)] (by decide +kernel)
private theorem r52132 : OptReplay.Span certDb 52132 52133 :=
  OptReplay.advanceRup certDb 52132 [(6091,217), (6018,225), (5918,233), (7427,344), (7431,352), (7435,360), (50465,512)] (by decide +kernel)
private theorem r52133 : OptReplay.Span certDb 52133 52134 :=
  OptReplay.advanceRup certDb 52133 [(48310,103), (47012,149), (1234,150), (50442,215), (40422,254), (52059,175), (46560,15), (7281,110), (35876,239), (46559,71), (40460,157), (1237,158), (5959,231), (33060,247), (1258,228), (1264,244), (40560,512)] (by decide +kernel)
private theorem r52134 : OptReplay.Span certDb 52134 52135 :=
  OptReplay.advanceRup certDb 52134 [(1258,230), (7355,156), (33614,512)] (by decide +kernel)
private theorem r52135 : OptReplay.Span certDb 52135 52136 :=
  OptReplay.advanceRup certDb 52135 [(766,159), (33614,157), (1237,512)] (by decide +kernel)
private theorem r52136 : OptReplay.Span certDb 52136 52137 :=
  OptReplay.advanceRup certDb 52136 [(48815,149), (7281,110), (52054,166), (52059,175), (40538,191), (1243,172), (1246,188), (873,237), (50236,141), (46174,247), (16464,512)] (by decide +kernel)
private theorem r52137 : OptReplay.Span certDb 52137 52138 :=
  OptReplay.advanceRup certDb 52137 [(7281,110), (49959,143), (50442,215), (35876,239), (32868,159), (1237,156), (52136,255), (40422,167), (41279,230), (43519,247), (5949,191), (1264,244), (39335,512)] (by decide +kernel)
private theorem r52138 : OptReplay.Span certDb 52138 52139 :=
  OptReplay.advanceRup certDb 52138 [(52137,151), (1234,148), (41285,214), (43539,157), (49928,175), (40725,247), (1237,158), (1243,172), (1264,244), (32835,221), (48351,204), (5696,512)] (by decide +kernel)
private theorem r52139 : OptReplay.Span certDb 52139 52140 :=
  OptReplay.advanceRup certDb 52139 [(1249,204), (1234,148), (41285,214), (47012,213), (43539,157), (33141,221), (49928,175), (51528,133), (47516,229), (1243,172), (7355,252), (44740,512)] (by decide +kernel)
private theorem r52140 : OptReplay.Span certDb 52140 52141 :=
  OptReplay.advanceRup certDb 52140 [(48310,103), (50442,215), (49959,143), (46560,15), (1237,158), (5959,167), (37251,188), (923,191), (46618,247), (1240,164), (45504,141), (5869,237), (1264,244), (47502,149), (16464,512)] (by decide +kernel)
private theorem r52141 : OptReplay.Span certDb 52141 52142 :=
  OptReplay.advanceRup certDb 52141 [(24629,339), (5238,291), (4869,347), (24877,512)] (by decide +kernel)
private theorem r52142 : OptReplay.Span certDb 52142 52143 :=
  OptReplay.advanceRup certDb 52142 [(1201,63), (5789,239), (1002,191), (42832,512)] (by decide +kernel)
private theorem r52143 : OptReplay.Span certDb 52143 52144 :=
  OptReplay.advanceRup certDb 52143 [(204,481), (49267,225), (7430,512)] (by decide +kernel)
private theorem r52144 : OptReplay.Span certDb 52144 52145 :=
  OptReplay.advanceRup certDb 52144 [(7312,50), (21536,3), (38415,107), (43598,91), (7339,362), (7333,346), (41794,370), (3963,512)] (by decide +kernel)
private theorem r52145 : OptReplay.Span certDb 52145 52146 :=
  OptReplay.advanceRup certDb 52145 [(25633,115), (1165,11), (41794,363), (7339,106), (16573,18), (6805,512)] (by decide +kernel)
private theorem r52146 : OptReplay.Span certDb 52146 52147 :=
  OptReplay.advanceRup certDb 52146 [(45500,51), (43591,99), (13971,512)] (by decide +kernel)
private theorem r52147 : OptReplay.Span certDb 52147 52148 :=
  OptReplay.advanceRup certDb 52147 [(1165,11), (45500,51), (7278,14), (7312,54), (1224,31), (6903,103), (32569,63), (50071,127), (7273,512)] (by decide +kernel)
private theorem r52148 : OptReplay.Span certDb 52148 52149 :=
  OptReplay.advanceRup certDb 52148 [(23548,306), (4874,347), (49438,355), (7333,90), (7336,98), (43591,512)] (by decide +kernel)
private theorem r52149 : OptReplay.Span certDb 52149 52150 :=
  OptReplay.advanceRup certDb 52149 [(38423,87), (37054,512)] (by decide +kernel)
private theorem r52150 : OptReplay.Span certDb 52150 52151 :=
  OptReplay.advanceRup certDb 52150 [(7333,346), (4872,283), (607,331), (13952,512)] (by decide +kernel)
private theorem r52151 : OptReplay.Span certDb 52151 52152 :=
  OptReplay.advanceRup certDb 52151 [(42552,7), (6510,71), (32408,512)] (by decide +kernel)
private theorem r52152 : OptReplay.Span certDb 52152 52153 :=
  OptReplay.advanceRup certDb 52152 [(49679,291), (7312,50), (28708,379), (7296,34), (23566,347), (45500,91), (7333,512)] (by decide +kernel)
private theorem r52153 : OptReplay.Span certDb 52153 52154 :=
  OptReplay.advanceRup certDb 52153 [(49157,27), (38485,115), (37905,75), (1157,67), (43107,51), (1263,498), (25305,492), (24358,509), (23575,461), (50339,418), (1248,458), (34965,512)] (by decide +kernel)
private theorem r52154 : OptReplay.Span certDb 52154 52155 :=
  OptReplay.advanceRup certDb 52154 [(5541,209), (5554,161), (7419,464), (7380,416), (27448,512)] (by decide +kernel)
private theorem r52155 : OptReplay.Span certDb 52155 52156 :=
  OptReplay.advanceRup certDb 52155 [(7376,152), (52154,512)] (by decide +kernel)
private theorem r52156 : OptReplay.Span certDb 52156 52157 :=
  OptReplay.advanceRup certDb 52156 [(27696,401), (2434,489), (7520,360), (546,265), (490,369), (14095,512)] (by decide +kernel)
private theorem r52157 : OptReplay.Span certDb 52157 52158 :=
  OptReplay.advanceRup certDb 52157 [(44856,237), (51553,512)] (by decide +kernel)
private theorem r52158 : OptReplay.Span certDb 52158 52159 :=
  OptReplay.advanceRup certDb 52158 [(38859,165), (788,221), (784,229), (39211,149), (792,189), (50134,244), (5400,205), (45667,512)] (by decide +kernel)
private theorem r52159 : OptReplay.Span certDb 52159 52160 :=
  OptReplay.advanceRup certDb 52159 [(392,383), (43595,271), (5259,295), (41297,512)] (by decide +kernel)
private theorem r52160 : OptReplay.Span certDb 52160 52161 :=
  OptReplay.advanceRup certDb 52160 [(52159,287), (44227,311), (43846,271), (511,279), (31243,295), (41297,512)] (by decide +kernel)
private theorem r52161 : OptReplay.Span certDb 52161 52162 :=
  OptReplay.advanceRup certDb 52161 [(45534,271), (45477,512)] (by decide +kernel)
private theorem r52162 : OptReplay.Span certDb 52162 52163 :=
  OptReplay.advanceRup certDb 52162 [(25298,347), (3584,267), (7333,90), (43317,323), (30236,307), (7319,66), (7312,50), (45702,512)] (by decide +kernel)
private theorem r52163 : OptReplay.Span certDb 52163 52164 :=
  OptReplay.advanceRup certDb 52163 [(606,347), (25618,307), (7333,90), (7312,50), (43000,512)] (by decide +kernel)
private theorem r52164 : OptReplay.Span certDb 52164 52165 :=
  OptReplay.advanceRup certDb 52164 [(7345,122), (52163,323), (7319,66), (43423,91), (43463,19), (7333,346), (7286,274), (43462,512)] (by decide +kernel)
private theorem r52165 : OptReplay.Span certDb 52165 52166 :=
  OptReplay.advanceRup certDb 52165 [(52164,378), (25298,347), (52162,283), (7333,90), (7291,26), (48854,363), (43145,307), (7339,106), (43414,267), (6800,67), (43317,323), (7319,512)] (by decide +kernel)
private theorem r52166 : OptReplay.Span certDb 52166 52167 :=
  OptReplay.advanceRup certDb 52166 [(486,275), (45554,266), (39867,315), (13961,512)] (by decide +kernel)
private theorem r52167 : OptReplay.Span certDb 52167 52168 :=
  OptReplay.advanceRup certDb 52167 [(39795,123), (1182,83), (48330,115), (49126,42), (49005,35), (32721,512)] (by decide +kernel)
private theorem r52168 : OptReplay.Span certDb 52168 52169 :=
  OptReplay.advanceRup certDb 52168 [(1109,79), (42023,38), (34825,30), (49048,205), (1249,512)] (by decide +kernel)
private theorem r52169 : OptReplay.Span certDb 52169 52170 :=
  OptReplay.advanceRup certDb 52169 [(3492,371), (3549,355), (7342,114), (7336,98), (1095,512)] (by decide +kernel)
private theorem r52170 : OptReplay.Span certDb 52170 52171 :=
  OptReplay.advanceRup certDb 52170 [(38415,107), (40774,512)] (by decide +kernel)
private theorem r52171 : OptReplay.Span certDb 52171 52172 :=
  OptReplay.advanceRup certDb 52171 [(38061,99), (7333,350), (7336,358), (4517,512)] (by decide +kernel)
private theorem r52172 : OptReplay.Span certDb 52172 52173 :=
  OptReplay.advanceRup certDb 52172 [(866,205), (42964,512)] (by decide +kernel)
private theorem r52173 : OptReplay.Span certDb 52173 52174 :=
  OptReplay.advanceRup certDb 52173 [(23604,248), (40360,225), (5532,169), (7430,484), (7390,428), (1904,512)] (by decide +kernel)
private theorem r52174 : OptReplay.Span certDb 52174 52175 :=
  OptReplay.advanceRup certDb 52174 [(47012,213), (874,237), (1252,86), (1261,110), (6711,512)] (by decide +kernel)
private theorem r52175 : OptReplay.Span certDb 52175 52176 :=
  OptReplay.advanceRup certDb 52175 [(48823,143), (1252,86), (41269,206), (41292,166), (33742,231), (49854,223), (35639,159), (1258,102), (1255,94), (1237,30), (48310,22), (6876,512)] (by decide +kernel)
private theorem r52176 : OptReplay.Span certDb 52176 52177 :=
  OptReplay.advanceRup certDb 52176 [(946,161), (805,185), (36405,233), (48826,512)] (by decide +kernel)
private theorem r52177 : OptReplay.Span certDb 52177 52178 :=
  OptReplay.advanceRup certDb 52177 [(946,161), (5883,225), (39802,177), (49326,512)] (by decide +kernel)
private theorem r52178 : OptReplay.Span certDb 52178 52179 :=
  OptReplay.advanceRup certDb 52178 [(778,229), (5397,197), (50210,149), (7408,448), (7369,400), (277,512)] (by decide +kernel)
private theorem r52179 : OptReplay.Span certDb 52179 52180 :=
  OptReplay.advanceRup certDb 52179 [(777,237), (778,229), (52178,205), (7413,196), (7415,456), (5403,149), (24984,449), (31148,473), (7369,400), (7551,440), (2948,512)] (by decide +kernel)
private theorem r52180 : OptReplay.Span certDb 52180 52181 :=
  OptReplay.advanceRup certDb 52180 [(121,401), (43682,237), (5471,173), (991,189), (7390,424), (47406,449), (281,385), (27311,512)] (by decide +kernel)
private theorem r52181 : OptReplay.Span certDb 52181 52182 :=
  OptReplay.advanceRup certDb 52181 [(777,237), (5405,189), (5402,197), (5409,173), (7408,448), (47406,512)] (by decide +kernel)
private theorem r52182 : OptReplay.Span certDb 52182 52183 :=
  OptReplay.advanceRup certDb 52182 [(7404,444), (1905,413), (43642,437), (16682,512)] (by decide +kernel)
private theorem r52183 : OptReplay.Span certDb 52183 52184 :=
  OptReplay.advanceRup certDb 52183 [(49303,247), (52086,119), (1264,512)] (by decide +kernel)
private theorem r52184 : OptReplay.Span certDb 52184 52185 :=
  OptReplay.advanceRup certDb 52184 [(7391,296), (46959,334), (49900,512)] (by decide +kernel)
private theorem r52185 : OptReplay.Span certDb 52185 52186 :=
  OptReplay.advanceRup certDb 52185 [(42507,177), (941,201), (1044,145), (23537,233), (43972,512)] (by decide +kernel)
private theorem r52186 : OptReplay.Span certDb 52186 52187 :=
  OptReplay.advanceRup certDb 52186 [(715,313), (3629,377), (497,337), (4167,257), (31092,361), (7490,512)] (by decide +kernel)
private theorem r52187 : OptReplay.Span certDb 52187 52188 :=
  OptReplay.advanceRup certDb 52187 [(41299,128), (21378,384), (66,465), (24397,409), (7419,208), (7376,152), (970,193), (41747,232), (41532,241), (7408,448), (7438,496), (32254,512)] (by decide +kernel)
private theorem r52188 : OptReplay.Span certDb 52188 52189 :=
  OptReplay.advanceRup certDb 52188 [(7420,336), (7419,464), (661,297), (34723,425), (7488,512)] (by decide +kernel)
private theorem r52189 : OptReplay.Span certDb 52189 52190 :=
  OptReplay.advanceRup certDb 52189 [(34619,95), (22384,15), (13956,512)] (by decide +kernel)
private theorem r52190 : OptReplay.Span certDb 52190 52191 :=
  OptReplay.advanceRup certDb 52190 [(23437,59), (27817,123), (7315,318), (44648,3), (3330,263), (7267,512)] (by decide +kernel)
private theorem r52191 : OptReplay.Span certDb 52191 52192 :=
  OptReplay.advanceRup certDb 52191 [(44648,122), (27817,512)] (by decide +kernel)
private theorem r52192 : OptReplay.Span certDb 52192 52193 :=
  OptReplay.advanceRup certDb 52192 [(33815,159), (41269,174), (37002,79), (22384,15), (6481,47), (1249,204), (42470,213), (33418,181), (35945,165), (41098,172), (981,141), (5978,229), (36563,221), (8882,512)] (by decide +kernel)
private theorem r52193 : OptReplay.Span certDb 52193 52194 :=
  OptReplay.advanceRup certDb 52193 [(1246,188), (1264,244), (33923,221), (42109,157), (33922,229), (8882,140), (840,149), (829,237), (48965,181), (33375,205), (51869,197), (7413,512)] (by decide +kernel)
private theorem r52194 : OptReplay.Span certDb 52194 52195 :=
  OptReplay.advanceRup certDb 52194 [(1246,188), (7288,30), (33381,38), (50068,127), (1264,244), (33923,221), (49476,103), (49193,86), (52193,94), (1145,79), (1249,204), (32885,229), (32914,149), (40782,253), (50329,512)] (by decide +kernel)
private theorem r52195 : OptReplay.Span certDb 52195 52196 :=
  OptReplay.advanceRup certDb 52195 [(17732,379), (17734,331), (7492,362), (7491,338), (4343,512)] (by decide +kernel)
private theorem r52196 : OptReplay.Span certDb 52196 52197 :=
  OptReplay.advanceRup certDb 52196 [(7278,10), (41936,27), (7183,75), (13956,512)] (by decide +kernel)
private theorem r52197 : OptReplay.Span certDb 52197 52198 :=
  OptReplay.advanceRup certDb 52197 [(42029,19), (31686,67), (7319,70), (51208,512)] (by decide +kernel)
private theorem r52198 : OptReplay.Span certDb 52198 52199 :=
  OptReplay.advanceRup certDb 52198 [(1161,91), (43463,123), (49126,42), (19719,26), (1211,512)] (by decide +kernel)
private theorem r52199 : OptReplay.Span certDb 52199 52200 :=
  OptReplay.advanceRup certDb 52199 [(38644,355), (22783,282), (37880,512)] (by decide +kernel)
private theorem r52200 : OptReplay.Span certDb 52200 52201 :=
  OptReplay.advanceRup certDb 52200 [(31834,329), (7439,240), (7416,200), (5479,512)] (by decide +kernel)
private theorem r52201 : OptReplay.Span certDb 52201 52202 :=
  OptReplay.advanceRup certDb 52201 [(26552,377), (658,321), (7443,248), (7409,192), (52200,368), (49274,281), (497,305), (7377,152), (48584,145), (41281,184), (810,512)] (by decide +kernel)
private theorem r52202 : OptReplay.Span certDb 52202 52203 :=
  OptReplay.advanceRup certDb 52202 [(50473,18), (43463,512)] (by decide +kernel)
private theorem r52203 : OptReplay.Span certDb 52203 52204 :=
  OptReplay.advanceRup certDb 52203 [(47164,74), (48810,512)] (by decide +kernel)
private theorem r52204 : OptReplay.Span certDb 52204 52205 :=
  OptReplay.advanceRup certDb 52204 [(31784,363), (32405,512)] (by decide +kernel)
private theorem r52205 : OptReplay.Span certDb 52205 52206 :=
  OptReplay.advanceRup certDb 52205 [(38304,95), (1217,47), (34843,23), (7333,346), (7305,298), (7286,274), (48466,512)] (by decide +kernel)
private theorem r52206 : OptReplay.Span certDb 52206 52207 :=
  OptReplay.advanceRup certDb 52206 [(51505,247), (33090,191), (890,231), (918,223), (49857,215), (48491,238), (35639,512)] (by decide +kernel)
private theorem r52207 : OptReplay.Span certDb 52207 52208 :=
  OptReplay.advanceRup certDb 52207 [(47012,149), (48310,103), (33742,231), (36486,191), (1258,228), (51449,133), (36811,197), (49876,253), (8877,512)] (by decide +kernel)
private theorem r52208 : OptReplay.Span certDb 52208 52209 :=
  OptReplay.advanceRup certDb 52208 [(48310,103), (34619,87), (7272,70), (46559,111), (52206,159), (51505,247), (24854,30), (23559,63), (1047,127), (47012,149), (1234,150), (52207,239), (1261,236), (40502,230), (19186,197), (5949,191), (51523,132), (51449,512)] (by decide +kernel)
private theorem r52209 : OptReplay.Span certDb 52209 52210 :=
  OptReplay.advanceRup certDb 52209 [(34619,87), (7272,70), (46559,111), (48310,103), (1047,127), (51505,247), (52208,213), (43689,252), (1252,214), (51494,191), (49857,512)] (by decide +kernel)
private theorem r52210 : OptReplay.Span certDb 52210 52211 :=
  OptReplay.advanceRup certDb 52210 [(753,273), (21890,297), (7370,144), (7391,168), (5553,512)] (by decide +kernel)
private theorem r52211 : OptReplay.Span certDb 52211 52212 :=
  OptReplay.advanceRup certDb 52211 [(41299,128), (50116,512)] (by decide +kernel)
private theorem r52212 : OptReplay.Span certDb 52212 52213 :=
  OptReplay.advanceRup certDb 52212 [(5283,313), (50453,329), (34306,369), (7416,200), (7439,240), (5479,512)] (by decide +kernel)
private theorem r52213 : OptReplay.Span certDb 52213 52214 :=
  OptReplay.advanceRup certDb 52213 [(737,289), (7480,344), (24052,329), (39996,369), (7416,200), (7439,240), (5479,512)] (by decide +kernel)
private theorem r52214 : OptReplay.Span certDb 52214 52215 :=
  OptReplay.advanceRup certDb 52214 [(46560,15), (35704,191), (49275,255), (41279,158), (47012,213), (43544,157), (828,237), (5665,229), (5675,221), (5694,197), (47502,165), (50210,253), (36355,111), (8901,70), (24611,87), (51036,127), (34074,512)] (by decide +kernel)
private theorem r52215 : OptReplay.Span certDb 52215 52216 :=
  OptReplay.advanceRup certDb 52215 [(23488,3), (1105,19), (41375,59), (7315,314), (13959,306), (708,512)] (by decide +kernel)
private theorem r52216 : OptReplay.Span certDb 52216 52217 :=
  OptReplay.advanceRup certDb 52216 [(49275,255), (32268,345), (50974,313), (7427,216), (7405,184), (50895,145), (6095,169), (7370,272), (7391,296), (3725,512)] (by decide +kernel)
private theorem r52217 : OptReplay.Span certDb 52217 52218 :=
  OptReplay.advanceRup certDb 52217 [(942,217), (38842,240), (7427,344), (5769,177), (30923,305), (41271,512)] (by decide +kernel)
private theorem r52218 : OptReplay.Span certDb 52218 52219 :=
  OptReplay.advanceRup certDb 52218 [(51544,246), (49021,512)] (by decide +kernel)
private theorem r52219 : OptReplay.Span certDb 52219 52220 :=
  OptReplay.advanceRup certDb 52219 [(5769,177), (21815,217), (41271,304), (7427,344), (30923,512)] (by decide +kernel)
private theorem r52220 : OptReplay.Span certDb 52220 52221 :=
  OptReplay.advanceRup certDb 52220 [(7427,344), (7421,248), (46932,297), (811,169), (7391,512)] (by decide +kernel)
private theorem r52221 : OptReplay.Span certDb 52221 52222 :=
  OptReplay.advanceRup certDb 52221 [(40725,207), (7416,328), (46932,345), (818,223), (49928,175), (46959,142), (49944,191), (44228,512)] (by decide +kernel)
private theorem r52222 : OptReplay.Span certDb 52222 52223 :=
  OptReplay.advanceRup certDb 52222 [(4507,351), (4530,279), (4528,303), (3270,383), (4521,335), (552,311), (554,263), (40725,207), (822,151), (818,223), (49928,175), (45001,255), (50060,257), (41299,128), (48469,265), (970,209), (997,145), (996,161), (910,225), (52217,185), (52219,241), (7370,272), (41589,201), (7382,176), (7416,328), (38537,153), (52220,216), (50882,169), (7391,296), (443,313), (3738,281), (3725,321), (52221,286), (4553,319), (39852,158), (7405,190), (5618,512)] (by decide +kernel)
private theorem r52223 : OptReplay.Span certDb 52223 52224 :=
  OptReplay.advanceRup certDb 52223 [(7370,144), (32257,329), (48511,201), (7416,512)] (by decide +kernel)
private theorem r52224 : OptReplay.Span certDb 52224 52225 :=
  OptReplay.advanceRup certDb 52224 [(818,223), (49021,199), (7409,320), (32268,345), (7427,216), (49928,175), (822,151), (40725,207), (52223,272), (3725,297), (7391,168), (6095,185), (50974,313), (52216,190), (5568,239), (5617,167), (36454,230), (14050,288), (3726,281), (5249,305), (44964,144), (41271,176), (48511,201), (35380,512)] (by decide +kernel)
private theorem r52225 : OptReplay.Span certDb 52225 52226 :=
  OptReplay.advanceRup certDb 52225 [(32268,345), (40725,207), (818,223), (49928,175), (7416,328), (29417,265), (27490,305), (26880,281), (41271,176), (6096,153), (14028,142), (49944,191), (44228,512)] (by decide +kernel)
private theorem r52226 : OptReplay.Span certDb 52226 52227 :=
  OptReplay.advanceRup certDb 52226 [(4507,351), (4530,279), (4528,303), (3270,383), (4521,335), (24430,327), (552,311), (554,263), (40725,207), (49021,199), (822,151), (818,223), (49928,175), (52222,193), (7409,320), (27489,257), (32268,345), (41299,128), (7427,216), (52223,272), (3725,297), (3622,369), (7391,168), (6095,185), (52224,318), (4553,287), (52225,200), (33473,241), (45498,176), (983,512)] (by decide +kernel)
private theorem r52227 : OptReplay.Span certDb 52227 52228 :=
  OptReplay.advanceRup certDb 52227 [(26490,257), (44112,265), (41299,128), (22416,305), (46813,177), (41271,512)] (by decide +kernel)
private theorem r52228 : OptReplay.Span certDb 52228 52229 :=
  OptReplay.advanceRup certDb 52228 [(42072,257), (31210,345), (41299,128), (7427,216), (48511,512)] (by decide +kernel)
private theorem r52229 : OptReplay.Span certDb 52229 52230 :=
  OptReplay.advanceRup certDb 52229 [(5553,169), (5533,217), (997,129), (7391,296), (7427,344), (41299,256), (32516,512)] (by decide +kernel)
private theorem r52230 : OptReplay.Span certDb 52230 52231 :=
  OptReplay.advanceRup certDb 52230 [(50453,297), (50794,169), (7391,512)] (by decide +kernel)
private theorem r52231 : OptReplay.Span certDb 52231 52232 :=
  OptReplay.advanceRup certDb 52231 [(33029,245), (34610,512)] (by decide +kernel)
private theorem r52232 : OptReplay.Span certDb 52232 52233 :=
  OptReplay.advanceRup certDb 52232 [(33431,149), (7365,140), (33847,512)] (by decide +kernel)
private theorem r52233 : OptReplay.Span certDb 52233 52234 :=
  OptReplay.advanceRup certDb 52233 [(982,157), (48965,181), (44205,512)] (by decide +kernel)
private theorem r52234 : OptReplay.Span certDb 52234 52235 :=
  OptReplay.advanceRup certDb 52234 [(35071,107), (45099,43), (7339,362), (40680,512)] (by decide +kernel)
private theorem r52235 : OptReplay.Span certDb 52235 52236 :=
  OptReplay.advanceRup certDb 52235 [(45747,106), (35800,512)] (by decide +kernel)
private theorem r52236 : OptReplay.Span certDb 52236 52237 :=
  OptReplay.advanceRup certDb 52236 [(7267,2), (37808,67), (48709,19), (13944,338), (414,379), (483,307), (480,347), (7345,122), (7312,50), (45279,11), (23552,512)] (by decide +kernel)
private theorem r52237 : OptReplay.Span certDb 52237 52238 :=
  OptReplay.advanceRup certDb 52237 [(26333,107), (41795,35), (1061,99), (7339,362), (48593,339), (49448,283), (7291,26), (1075,59), (6353,51), (31247,66), (41411,19), (47093,512)] (by decide +kernel)
private theorem r52238 : OptReplay.Span certDb 52238 52239 :=
  OptReplay.advanceRup certDb 52238 [(1100,83), (1095,99), (1190,75), (7324,330), (47559,3), (3594,267), (35073,107), (13954,512)] (by decide +kernel)
private theorem r52239 : OptReplay.Span certDb 52239 52240 :=
  OptReplay.advanceRup certDb 52239 [(52238,51), (7312,306), (37338,331), (7324,74), (34689,107), (7339,362), (13954,266), (3521,323), (44594,512)] (by decide +kernel)
private theorem r52240 : OptReplay.Span certDb 52240 52241 :=
  OptReplay.advanceRup certDb 52240 [(52239,18), (48330,51), (50041,75), (7312,306), (7324,330), (37338,512)] (by decide +kernel)
private theorem r52241 : OptReplay.Span certDb 52241 52242 :=
  OptReplay.advanceRup certDb 52241 [(7345,378), (34781,283), (7291,26), (52240,512)] (by decide +kernel)
private theorem r52242 : OptReplay.Span certDb 52242 52243 :=
  OptReplay.advanceRup certDb 52242 [(1061,99), (26333,107), (41795,35), (1075,59), (6353,51), (41411,19), (45597,66), (47093,512)] (by decide +kernel)
private theorem r52243 : OptReplay.Span certDb 52243 52244 :=
  OptReplay.advanceRup certDb 52243 [(52241,122), (26333,107), (7339,362), (52242,27), (7291,282), (751,267), (4401,331), (13954,18), (7324,74), (50041,512)] (by decide +kernel)
private theorem r52244 : OptReplay.Span certDb 52244 52245 :=
  OptReplay.advanceRup certDb 52244 [(48709,19), (27817,91), (26333,107), (7339,362), (50513,51), (13954,266), (48399,307), (7312,512)] (by decide +kernel)
private theorem r52245 : OptReplay.Span certDb 52245 52246 :=
  OptReplay.advanceRup certDb 52245 [(7339,362), (13954,266), (48399,307), (27313,512)] (by decide +kernel)
private theorem r52246 : OptReplay.Span certDb 52246 52247 :=
  OptReplay.advanceRup certDb 52246 [(3573,331), (3584,283), (7324,74), (7291,26), (34689,512)] (by decide +kernel)
private theorem r52247 : OptReplay.Span certDb 52247 52248 :=
  OptReplay.advanceRup certDb 52247 [(1055,127), (32550,63), (46591,87), (29020,7), (7345,378), (7272,22), (7267,2), (37808,67), (48709,19), (7319,322), (44533,363), (48308,338), (43317,266), (7339,106), (49136,42), (6601,512)] (by decide +kernel)
private theorem r52248 : OptReplay.Span certDb 52248 52249 :=
  OptReplay.advanceRup certDb 52248 [(46560,15), (7281,118), (48310,103), (6526,63), (7321,78), (44883,512)] (by decide +kernel)
private theorem r52249 : OptReplay.Span certDb 52249 52250 :=
  OptReplay.advanceRup certDb 52249 [(49101,42), (41885,512)] (by decide +kernel)
private theorem r52250 : OptReplay.Span certDb 52250 52251 :=
  OptReplay.advanceRup certDb 52250 [(46560,15), (26333,107), (41795,35), (1061,99), (52242,27), (7339,362), (52249,19), (13954,266), (751,283), (3530,379), (29148,323), (22674,346), (7291,30), (49135,10), (7319,66), (51597,331), (1148,79), (6662,75), (7324,512)] (by decide +kernel)
private theorem r52251 : OptReplay.Span certDb 52251 52252 :=
  OptReplay.advanceRup certDb 52251 [(7510,466), (7419,468), (50358,403), (41778,405), (1233,512)] (by decide +kernel)
private theorem r52252 : OptReplay.Span certDb 52252 52253 :=
  OptReplay.advanceRup certDb 52252 [(7381,166), (14040,198), (47501,512)] (by decide +kernel)
private theorem r52253 : OptReplay.Span certDb 52253 52254 :=
  OptReplay.advanceRup certDb 52253 [(47439,249), (34385,209), (1029,169), (44625,185), (50322,233), (7393,512)] (by decide +kernel)
private theorem r52254 : OptReplay.Span certDb 52254 52255 :=
  OptReplay.advanceRup certDb 52254 [(49928,175), (45880,207), (33357,191), (759,255), (34017,231), (41279,158), (814,151), (36328,223), (39442,23), (49164,79), (46436,62), (1234,148), (1249,204), (35428,237), (33778,512)] (by decide +kernel)
private theorem r52255 : OptReplay.Span certDb 52255 52256 :=
  OptReplay.advanceRup certDb 52255 [(652,259), (423,379), (13946,512)] (by decide +kernel)
private theorem r52256 : OptReplay.Span certDb 52256 52257 :=
  OptReplay.advanceRup certDb 52256 [(38363,395), (23669,59), (48855,35), (36694,451), (22665,501), (26333,123), (48709,19), (46094,507), (41423,418), (23230,466), (28426,427), (50212,403), (1242,428), (1233,404), (41778,469), (28443,475), (46597,461), (1248,458), (35706,508), (49145,444), (32,512)] (by decide +kernel)
private theorem r52257 : OptReplay.Span certDb 52257 52258 :=
  OptReplay.advanceRup certDb 52257 [(41460,482), (46595,403), (46540,466), (45527,442), (1233,404), (48888,459), (40120,461), (1248,512)] (by decide +kernel)
private theorem r52258 : OptReplay.Span certDb 52258 52259 :=
  OptReplay.advanceRup certDb 52258 [(34374,459), (22389,507), (21382,482), (1248,460), (52257,395), (38172,509), (32671,402), (31983,419), (25785,443), (48112,445), (1245,512)] (by decide +kernel)
private theorem r52259 : OptReplay.Span certDb 52259 52260 :=
  OptReplay.advanceRup certDb 52259 [(34374,459), (22389,507), (21382,482), (26333,123), (48855,35), (35847,11), (41898,19), (23669,59), (52258,413), (1236,26), (47559,3), (32445,91), (34522,403), (21381,466), (21383,442), (27415,427), (48804,512)] (by decide +kernel)
private theorem r52260 : OptReplay.Span certDb 52260 52261 :=
  OptReplay.advanceRup certDb 52260 [(39996,369), (32516,329), (7522,496), (7508,456), (49935,512)] (by decide +kernel)
private theorem r52261 : OptReplay.Span certDb 52261 52262 :=
  OptReplay.advanceRup certDb 52261 [(243,441), (2836,401), (21389,512)] (by decide +kernel)
private theorem r52262 : OptReplay.Span certDb 52262 52263 :=
  OptReplay.advanceRup certDb 52262 [(414,371), (424,259), (7522,496), (21378,384), (38704,512)] (by decide +kernel)
private theorem r52263 : OptReplay.Span certDb 52263 52264 :=
  OptReplay.advanceRup certDb 52263 [(657,337), (726,305), (36559,369), (7489,328), (26880,512)] (by decide +kernel)
private theorem r52264 : OptReplay.Span certDb 52264 52265 :=
  OptReplay.advanceRup certDb 52264 [(7518,482), (25628,499), (7478,416), (21409,496), (2074,441), (118,473), (7500,442), (7516,474), (26809,512)] (by decide +kernel)
private theorem r52265 : OptReplay.Span certDb 52265 52266 :=
  OptReplay.advanceRup certDb 52265 [(47385,193), (937,217), (968,169), (967,177), (7408,196), (7426,220), (7390,172), (7400,180), (6066,512)] (by decide +kernel)
private theorem r52266 : OptReplay.Span certDb 52266 52267 :=
  OptReplay.advanceRup certDb 52266 [(5726,241), (5997,185), (907,177), (7438,244), (7404,188), (7400,180), (5699,512)] (by decide +kernel)
private theorem r52267 : OptReplay.Span certDb 52267 52268 :=
  OptReplay.advanceRup certDb 52267 [(7430,228), (897,205), (36811,213), (867,237), (901,133), (900,165), (14006,252), (5440,149), (5439,173), (778,245), (50134,157), (5430,221), (5438,189), (50029,512)] (by decide +kernel)
private theorem r52268 : OptReplay.Span certDb 52268 52269 :=
  OptReplay.advanceRup certDb 52268 [(834,221), (829,237), (45802,205), (50369,157), (44828,213), (52096,180), (50663,172), (47566,512)] (by decide +kernel)
private theorem r52269 : OptReplay.Span certDb 52269 52270 :=
  OptReplay.advanceRup certDb 52269 [(27948,429), (49975,421), (35383,493), (40558,477), (7555,444), (45575,405), (7568,460), (45487,512)] (by decide +kernel)
private theorem r52270 : OptReplay.Span certDb 52270 52271 :=
  OptReplay.advanceRup certDb 52270 [(937,209), (198,481), (830,229), (835,213), (7430,224), (7419,464), (5510,249), (1711,505), (7442,512)] (by decide +kernel)
private theorem r52271 : OptReplay.Span certDb 52271 52272 :=
  OptReplay.advanceRup certDb 52271 [(40738,393), (941,137), (52268,141), (7359,396), (52269,509), (940,153), (937,209), (939,193), (198,481), (296,433), (51558,469), (7533,388), (18389,413), (3162,437), (46013,460), (52270,181), (7400,176), (983,169), (907,225), (6089,145), (7390,172), (52267,504), (7430,228), (5671,133), (5662,213), (1711,465), (45864,512)] (by decide +kernel)
private theorem r52272 : OptReplay.Span certDb 52272 52273 :=
  OptReplay.advanceRup certDb 52272 [(7563,492), (41723,389), (87,501), (45804,437), (52266,225), (7430,228), (901,133), (5666,189), (830,181), (7346,128), (7404,184), (7400,176), (46813,249), (49280,232), (5901,512)] (by decide +kernel)
private theorem r52273 : OptReplay.Span certDb 52273 52274 :=
  OptReplay.advanceRup certDb 52273 [(40738,393), (941,137), (52268,141), (7359,396), (52269,509), (198,481), (296,433), (52272,444), (35665,405), (52271,512)] (by decide +kernel)
private theorem r52274 : OptReplay.Span certDb 52274 52275 :=
  OptReplay.advanceRup certDb 52274 [(941,137), (40738,393), (52268,141), (7359,396), (52269,509), (52273,428), (43546,461), (350,421), (352,389), (7568,492), (27529,413), (7534,512)] (by decide +kernel)
private theorem r52275 : OptReplay.Span certDb 52275 52276 :=
  OptReplay.advanceRup certDb 52275 [(43546,461), (350,421), (352,389), (7568,492), (27529,413), (7534,512)] (by decide +kernel)
private theorem r52276 : OptReplay.Span certDb 52276 52277 :=
  OptReplay.advanceRup certDb 52276 [(296,433), (241,473), (779,221), (18389,468), (27576,437), (51558,445), (7400,180), (5404,189), (837,165), (7404,440), (14047,416), (3084,512)] (by decide +kernel)
private theorem r52277 : OptReplay.Span certDb 52277 52278 :=
  OptReplay.advanceRup certDb 52277 [(778,229), (198,481), (7430,224), (907,177), (908,153), (296,433), (780,213), (939,193), (937,209), (5997,185), (52276,413), (7534,388), (46235,469), (46013,460), (7419,464), (3037,437), (42273,441), (2951,401), (7400,180), (5404,189), (838,149), (14034,512)] (by decide +kernel)
private theorem r52278 : OptReplay.Span certDb 52278 52279 :=
  OptReplay.advanceRup certDb 52278 [(46217,389), (27629,493), (35214,512)] (by decide +kernel)
private theorem r52279 : OptReplay.Span certDb 52279 52280 :=
  OptReplay.advanceRup certDb 52279 [(5404,189), (50151,133), (7404,184), (7346,128), (17541,176), (51352,512)] (by decide +kernel)
private theorem r52280 : OptReplay.Span certDb 52280 52281 :=
  OptReplay.advanceRup certDb 52280 [(296,433), (25260,385), (52279,181), (7400,176), (6000,185), (7404,188), (5401,197), (5405,165), (7408,448), (14047,416), (3075,512)] (by decide +kernel)
private theorem r52281 : OptReplay.Span certDb 52281 52282 :=
  OptReplay.advanceRup certDb 52281 [(778,229), (198,481), (7430,224), (777,237), (52280,440), (3067,449), (2440,489), (3084,417), (7408,196), (5397,205), (5402,165), (16719,232), (14047,184), (5884,512)] (by decide +kernel)
private theorem r52282 : OptReplay.Span certDb 52282 52283 :=
  OptReplay.advanceRup certDb 52282 [(778,229), (780,213), (52275,429), (52278,477), (27675,405), (7533,468), (51558,445), (7534,412), (27576,437), (290,461), (296,433), (198,481), (52277,201), (7430,224), (52281,192), (942,185), (5999,177), (7400,180), (44743,173), (5404,189), (7404,440), (3082,425), (42273,465), (14060,512)] (by decide +kernel)
private theorem r52283 : OptReplay.Span certDb 52283 52284 :=
  OptReplay.advanceRup certDb 52283 [(23589,465), (19457,449), (7527,512)] (by decide +kernel)
private theorem r52284 : OptReplay.Span certDb 52284 52285 :=
  OptReplay.advanceRup certDb 52284 [(246,473), (5400,157), (44738,173), (5397,197), (779,221), (777,237), (780,213), (5999,193), (7408,448), (35186,417), (2956,465), (14047,164), (5405,189), (51467,133), (7346,128), (14004,144), (35371,512)] (by decide +kernel)
private theorem r52285 : OptReplay.Span certDb 52285 52286 :=
  OptReplay.advanceRup certDb 52285 [(246,473), (41934,401), (68,505), (19457,449), (52283,480), (7527,464), (16954,392), (2971,512)] (by decide +kernel)
private theorem r52286 : OptReplay.Span certDb 52286 52287 :=
  OptReplay.advanceRup certDb 52286 [(6000,185), (52284,512)] (by decide +kernel)
private theorem r52287 : OptReplay.Span certDb 52287 52288 :=
  OptReplay.advanceRup certDb 52287 [(7408,192), (14071,488), (6091,169), (2411,425), (7390,512)] (by decide +kernel)
private theorem r52288 : OptReplay.Span certDb 52288 52289 :=
  OptReplay.advanceRup certDb 52288 [(942,185), (6093,145), (7404,188), (7369,148), (5406,512)] (by decide +kernel)
private theorem r52289 : OptReplay.Span certDb 52289 52290 :=
  OptReplay.advanceRup certDb 52289 [(779,221), (7404,188), (14047,164), (5405,512)] (by decide +kernel)
private theorem r52290 : OptReplay.Span certDb 52290 52291 :=
  OptReplay.advanceRup certDb 52290 [(778,229), (777,237), (52275,429), (52278,477), (27675,405), (7533,468), (51558,445), (7534,412), (290,461), (7430,480), (52287,448), (44742,417), (51557,489), (2632,473), (2664,401), (52288,193), (7410,232), (52049,128), (52289,184), (21599,145), (6095,169), (805,249), (7369,148), (14054,188), (5406,512)] (by decide +kernel)
private theorem r52291 : OptReplay.Span certDb 52291 52292 :=
  OptReplay.advanceRup certDb 52291 [(2644,465), (44742,417), (40551,441), (196,457), (60,505), (22420,433), (7558,424), (2632,473), (52275,429), (7563,492), (52289,184), (43562,461), (41723,389), (805,249), (6085,201), (1013,145), (6000,225), (7415,204), (45806,197), (52290,172), (44738,512)] (by decide +kernel)
private theorem r52292 : OptReplay.Span certDb 52292 52293 :=
  OptReplay.advanceRup certDb 52292 [(777,237), (780,213), (52275,429), (51558,469), (19952,421), (7419,208), (6079,161), (804,249), (971,169), (7380,164), (14054,188), (5405,512)] (by decide +kernel)
private theorem r52293 : OptReplay.Span certDb 52293 52294 :=
  OptReplay.advanceRup certDb 52293 [(52275,429), (52278,477), (27675,405), (2644,465), (44742,417), (51557,489), (2664,401), (40551,441), (52292,445), (52288,193), (52291,512)] (by decide +kernel)
private theorem r52294 : OptReplay.Span certDb 52294 52295 :=
  OptReplay.advanceRup certDb 52294 [(48865,443), (50043,18), (1245,58), (32697,512)] (by decide +kernel)
private theorem r52295 : OptReplay.Span certDb 52295 52296 :=
  OptReplay.advanceRup certDb 52295 [(792,157), (791,173), (779,221), (778,229), (777,237), (780,213), (45001,215), (52059,175), (49853,223), (1252,86), (52175,239), (1243,46), (1255,94), (34619,119), (1261,110), (38291,39), (42023,512)] (by decide +kernel)
private theorem r52296 : OptReplay.Span certDb 52296 52297 :=
  OptReplay.advanceRup certDb 52296 [(35467,23), (6711,47), (1234,150), (48310,103), (51528,215), (1243,174), (1258,230), (7425,246), (21806,158), (5599,512)] (by decide +kernel)
private theorem r52297 : OptReplay.Span certDb 52297 52298 :=
  OptReplay.advanceRup certDb 52297 [(1255,94), (52296,87), (1252,214), (49928,175), (44934,159), (48998,151), (49047,247), (51803,207), (50327,512)] (by decide +kernel)
private theorem r52298 : OptReplay.Span certDb 52298 52299 :=
  OptReplay.advanceRup certDb 52298 [(1261,110), (49928,175), (818,247), (44934,159), (48998,151), (915,207), (1243,46), (7399,190), (37132,94), (1237,30), (49048,118), (37192,512)] (by decide +kernel)
private theorem r52299 : OptReplay.Span certDb 52299 52300 :=
  OptReplay.advanceRup certDb 52299 [(48533,167), (42160,512)] (by decide +kernel)
private theorem r52300 : OptReplay.Span certDb 52300 52301 :=
  OptReplay.advanceRup certDb 52300 [(1261,110), (37699,103), (47678,30), (35467,23), (46560,15), (34619,119), (1145,79), (6711,47), (38624,207), (6974,55), (16464,246), (32894,512)] (by decide +kernel)
private theorem r52301 : OptReplay.Span certDb 52301 52302 :=
  OptReplay.advanceRup certDb 52301 [(49303,207), (35935,14), (43588,79), (52074,512)] (by decide +kernel)
private theorem r52302 : OptReplay.Span certDb 52302 52303 :=
  OptReplay.advanceRup certDb 52302 [(1261,110), (35467,23), (1234,150), (1240,38), (47678,30), (37699,103), (1258,230), (52300,95), (52301,247), (37132,191), (8895,54), (39666,207), (23600,63), (42832,512)] (by decide +kernel)
private theorem r52303 : OptReplay.Span certDb 52303 52304 :=
  OptReplay.advanceRup certDb 52303 [(52295,255), (5401,197), (780,213), (5406,149), (7354,132), (777,237), (778,229), (7413,204), (33749,141), (5405,165), (5404,181), (792,157), (791,173), (779,221), (1261,110), (52297,222), (52298,215), (48823,143), (1252,86), (45662,127), (35467,23), (1234,150), (52299,174), (52302,166), (40422,207), (6207,159), (922,191), (1237,30), (40374,55), (33939,7), (37949,103), (42018,38), (52300,95), (33754,14), (52192,119), (43588,79), (38968,47), (21520,63), (34234,512)] (by decide +kernel)
private theorem r52304 : OptReplay.Span certDb 52304 52305 :=
  OptReplay.advanceRup certDb 52304 [(36328,247), (42061,207), (45662,127), (35467,23), (1234,150), (48744,159), (5806,167), (1237,30), (40374,55), (33939,7), (37949,103), (8895,512)] (by decide +kernel)
private theorem r52305 : OptReplay.Span certDb 52305 52306 :=
  OptReplay.advanceRup certDb 52305 [(37182,191), (52304,87), (1252,214), (50375,151), (5776,231), (35101,103), (1258,512)] (by decide +kernel)
private theorem r52306 : OptReplay.Span certDb 52306 52307 :=
  OptReplay.advanceRup certDb 52306 [(42061,207), (37182,191), (49928,175), (50375,151), (5776,231), (1243,46), (1258,102), (48537,512)] (by decide +kernel)
private theorem r52307 : OptReplay.Span certDb 52307 52308 :=
  OptReplay.advanceRup certDb 52307 [(37182,191), (42061,207), (52305,111), (52306,215), (51765,230), (1252,86), (35486,167), (5779,159), (44793,79), (1240,38), (1237,30), (49400,7), (45684,512)] (by decide +kernel)
private theorem r52308 : OptReplay.Span certDb 52308 52309 :=
  OptReplay.advanceRup certDb 52308 [(779,221), (780,213), (777,237), (778,229), (5401,197), (791,173), (792,157), (5404,181), (5405,165), (5406,149), (7413,204), (33749,141), (52303,238), (52307,223), (1255,94), (46560,15), (52295,255), (7354,132), (45662,127), (52296,111), (34619,119), (37117,63), (1145,79), (24611,71), (7309,46), (42318,247), (7281,22), (46591,31), (41368,39), (1172,55), (1237,158), (1240,166), (33253,151), (47608,191), (37320,512)] (by decide +kernel)
private theorem r52309 : OptReplay.Span certDb 52309 52310 :=
  OptReplay.advanceRup certDb 52309 [(21378,258), (41299,262), (34781,283), (392,287), (7291,512)] (by decide +kernel)
private theorem r52310 : OptReplay.Span certDb 52310 52311 :=
  OptReplay.advanceRup certDb 52310 [(3584,283), (3515,363), (7291,286), (7339,366), (40808,310), (3254,512)] (by decide +kernel)
private theorem r52311 : OptReplay.Span certDb 52311 52312 :=
  OptReplay.advanceRup certDb 52311 [(754,265), (7360,270), (7460,266), (52310,339), (48461,336), (7328,342), (49274,369), (34628,375), (7439,512)] (by decide +kernel)
private theorem r52312 : OptReplay.Span certDb 52312 52313 :=
  OptReplay.advanceRup certDb 52312 [(1252,214), (49928,175), (48461,336), (7328,342), (661,297), (662,273), (48868,263), (37334,287), (40661,295), (7291,282), (32406,367), (20058,363), (7339,512)] (by decide +kernel)
private theorem r52313 : OptReplay.Span certDb 52313 52314 :=
  OptReplay.advanceRup certDb 52313 [(26669,375), (505,335), (3251,287), (38709,270), (7291,282), (52310,267), (30236,307), (45449,512)] (by decide +kernel)
private theorem r52314 : OptReplay.Span certDb 52314 52315 :=
  OptReplay.advanceRup certDb 52314 [(52313,367), (7339,362), (41781,307), (3515,267), (45449,512)] (by decide +kernel)
private theorem r52315 : OptReplay.Span certDb 52315 52316 :=
  OptReplay.advanceRup certDb 52315 [(46560,15), (791,173), (1252,214), (49928,175), (1243,46), (41368,39), (49400,7), (52112,102), (48310,22), (792,157), (1237,158), (49121,54), (6859,71), (42005,127), (1081,119), (29542,199), (42318,247), (46578,143), (52311,281), (38747,321), (7409,326), (52312,338), (52314,512)] (by decide +kernel)
private theorem r52316 : OptReplay.Span certDb 52316 52317 :=
  OptReplay.advanceRup certDb 52316 [(52314,339), (7328,342), (36020,263), (37334,287), (40661,295), (7291,282), (32406,367), (20058,363), (7339,512)] (by decide +kernel)
private theorem r52317 : OptReplay.Span certDb 52317 52318 :=
  OptReplay.advanceRup certDb 52317 [(792,157), (1234,22), (36033,79), (52315,512)] (by decide +kernel)
private theorem r52318 : OptReplay.Span certDb 52318 52319 :=
  OptReplay.advanceRup certDb 52318 [(1252,214), (52309,256), (52316,327), (52317,150), (49959,143), (822,247), (951,199), (52311,281), (7409,320), (38747,512)] (by decide +kernel)
private theorem r52319 : OptReplay.Span certDb 52319 52320 :=
  OptReplay.advanceRup certDb 52319 [(1148,79), (46560,15), (822,247), (45814,207), (50013,119), (50006,231), (39507,23), (7281,512)] (by decide +kernel)
private theorem r52320 : OptReplay.Span certDb 52320 52321 :=
  OptReplay.advanceRup certDb 52320 [(29419,329), (36624,368), (7508,330), (49294,512)] (by decide +kernel)
private theorem r52321 : OptReplay.Span certDb 52321 52322 :=
  OptReplay.advanceRup certDb 52321 [(46540,395), (754,265), (49274,337), (38613,361), (7460,266), (7510,338), (7520,362), (3515,512)] (by decide +kernel)
private theorem r52322 : OptReplay.Span certDb 52322 52323 :=
  OptReplay.advanceRup certDb 52322 [(3573,267), (646,307), (45449,512)] (by decide +kernel)
private theorem r52323 : OptReplay.Span certDb 52323 52324 :=
  OptReplay.advanceRup certDb 52323 [(46540,395), (117,465), (35905,385), (25636,489), (45706,433), (49294,328), (37135,259), (36496,312), (52322,339), (48461,336), (45410,361), (497,305), (7520,362), (21379,306), (43511,371), (44553,512)] (by decide +kernel)
private theorem r52324 : OptReplay.Span certDb 52324 52325 :=
  OptReplay.advanceRup certDb 52324 [(48461,336), (7328,342), (497,305), (23672,361), (40661,295), (21379,306), (14123,354), (7296,290), (29321,512)] (by decide +kernel)
private theorem r52325 : OptReplay.Span certDb 52325 52326 :=
  OptReplay.advanceRup certDb 52325 [(424,259), (651,275), (30253,266), (26663,322), (48399,363), (3574,315), (7520,360), (21389,304), (4073,345), (34693,512)] (by decide +kernel)
private theorem r52326 : OptReplay.Span certDb 52326 52327 :=
  OptReplay.advanceRup certDb 52326 [(24979,457), (117,465), (52320,321), (46540,395), (45649,451), (35905,385), (25636,489), (2839,401), (248,393), (45706,433), (52323,331), (7508,328), (36496,312), (52321,281), (52324,338), (52325,307), (21379,304), (45449,266), (4086,361), (3515,363), (7520,512)] (by decide +kernel)
private theorem r52327 : OptReplay.Span certDb 52327 52328 :=
  OptReplay.advanceRup certDb 52327 [(52326,369), (7439,374), (26669,367), (34628,343), (36025,335), (7339,362), (7328,338), (24855,279), (43511,371), (52245,512)] (by decide +kernel)
private theorem r52328 : OptReplay.Span certDb 52328 52329 :=
  OptReplay.advanceRup certDb 52328 [(117,465), (24979,457), (52320,321), (52327,327), (7409,512)] (by decide +kernel)
private theorem r52329 : OptReplay.Span certDb 52329 52330 :=
  OptReplay.advanceRup certDb 52329 [(21378,258), (41299,262), (424,339), (36020,343), (7328,512)] (by decide +kernel)
private theorem r52330 : OptReplay.Span certDb 52330 52331 :=
  OptReplay.advanceRup certDb 52330 [(35905,385), (52329,256), (46540,395), (117,465), (248,393), (791,173), (1252,214), (49928,175), (1243,46), (46560,15), (41368,39), (52318,30), (32550,63), (52319,151), (1234,22), (6998,71), (29542,199), (42318,247), (33494,119), (52328,512)] (by decide +kernel)
private theorem r52331 : OptReplay.Span certDb 52331 52332 :=
  OptReplay.advanceRup certDb 52331 [(46560,15), (37796,6), (7014,512)] (by decide +kernel)
private theorem r52332 : OptReplay.Span certDb 52332 52333 :=
  OptReplay.advanceRup certDb 52332 [(49928,175), (1243,46), (1051,127), (50260,103), (23809,23), (50442,151), (51448,512)] (by decide +kernel)
private theorem r52333 : OptReplay.Span certDb 52333 52334 :=
  OptReplay.advanceRup certDb 52333 [(1252,214), (49928,175), (48461,336), (7328,342), (661,297), (36020,263), (40661,295), (23500,310), (32406,367), (3307,319), (14065,512)] (by decide +kernel)
private theorem r52334 : OptReplay.Span certDb 52334 52335 :=
  OptReplay.advanceRup certDb 52334 [(414,371), (36020,263), (37334,287), (28567,279), (40661,295), (7291,282), (32406,367), (3584,267), (13954,512)] (by decide +kernel)
private theorem r52335 : OptReplay.Span certDb 52335 52336 :=
  OptReplay.advanceRup certDb 52335 [(7296,290), (28358,267), (34917,307), (45449,512)] (by decide +kernel)
private theorem r52336 : OptReplay.Span certDb 52336 52337 :=
  OptReplay.advanceRup certDb 52336 [(45691,375), (7439,368), (36496,312), (52321,281), (52325,307), (21379,304), (7312,310), (24055,297), (38708,270), (696,319), (14065,366), (45732,512)] (by decide +kernel)
private theorem r52337 : OptReplay.Span certDb 52337 52338 :=
  OptReplay.advanceRup certDb 52337 [(1079,119), (40357,31), (46540,395), (24979,457), (1252,214), (49928,175), (46560,15), (52333,338), (52322,331), (7508,328), (52334,343), (52335,294), (52336,512)] (by decide +kernel)
private theorem r52338 : OptReplay.Span certDb 52338 52339 :=
  OptReplay.advanceRup certDb 52338 [(24979,457), (117,465), (35905,385), (52329,256), (52320,321), (25636,489), (2839,401), (248,393), (45706,433), (791,173), (1252,214), (49928,175), (1243,46), (7354,132), (792,157), (52330,110), (46559,71), (22804,39), (52332,7), (39402,55), (7272,22), (40357,31), (44205,247), (8886,150), (52337,327), (951,199), (7409,512)] (by decide +kernel)
private theorem r52339 : OptReplay.Span certDb 52339 52340 :=
  OptReplay.advanceRup certDb 52339 [(23555,55), (52337,512)] (by decide +kernel)
private theorem r52340 : OptReplay.Span certDb 52340 52341 :=
  OptReplay.advanceRup certDb 52340 [(117,465), (35905,385), (25636,489), (2839,401), (31211,505), (248,393), (45706,433), (24979,457), (791,173), (1252,214), (49928,175), (1243,46), (1255,94), (46560,15), (7413,204), (7524,378), (7443,382), (52329,256), (52320,321), (52338,190), (5808,207), (5568,247), (863,151), (860,199), (1234,22), (36357,166), (7409,326), (49952,39), (5785,231), (1258,102), (50260,7), (52339,111), (8901,70), (52328,118), (51481,512)] (by decide +kernel)
private theorem r52341 : OptReplay.Span certDb 52341 52342 :=
  OptReplay.advanceRup certDb 52341 [(26552,337), (49485,361), (35985,305), (7510,338), (7520,362), (21379,306), (41781,512)] (by decide +kernel)
private theorem r52342 : OptReplay.Span certDb 52342 52343 :=
  OptReplay.advanceRup certDb 52342 [(40781,315), (37338,331), (7500,312), (7508,328), (37913,512)] (by decide +kernel)
private theorem r52343 : OptReplay.Span certDb 52343 52344 :=
  OptReplay.advanceRup certDb 52343 [(52341,257), (21378,258), (424,339), (48461,336), (52342,307), (21379,304), (38053,363), (36555,361), (7520,512)] (by decide +kernel)
private theorem r52344 : OptReplay.Span certDb 52344 52345 :=
  OptReplay.advanceRup certDb 52344 [(48461,336), (7328,342), (36020,383), (631,327), (7345,126), (42663,71), (7319,322), (47064,328), (49307,512)] (by decide +kernel)
private theorem r52345 : OptReplay.Span certDb 52345 52346 :=
  OptReplay.advanceRup certDb 52345 [(646,307), (24082,370), (21379,304), (3967,363), (36555,361), (7520,512)] (by decide +kernel)
private theorem r52346 : OptReplay.Span certDb 52346 52347 :=
  OptReplay.advanceRup certDb 52346 [(7492,314), (7520,360), (42220,307), (36555,305), (21379,512)] (by decide +kernel)
private theorem r52347 : OptReplay.Span certDb 52347 52348 :=
  OptReplay.advanceRup certDb 52347 [(21378,258), (41299,262), (52344,338), (652,299), (52345,331), (7508,328), (49316,321), (52346,362), (4390,315), (48258,355), (7500,312), (14123,360), (434,512)] (by decide +kernel)
private theorem r52348 : OptReplay.Span certDb 52348 52349 :=
  OptReplay.advanceRup certDb 52348 [(45649,451), (21381,402), (46540,395), (117,465), (35905,385), (25636,489), (31211,505), (248,393), (45706,433), (24979,457), (1255,94), (7404,188), (1120,107), (1178,83), (1191,11), (1189,51), (52294,114), (32485,91), (46241,123), (50041,19), (27424,99), (41472,35), (40780,2), (20263,443), (37808,67), (52340,376), (52343,379), (52347,256), (26552,337), (49485,361), (27489,321), (35985,305), (47024,258), (7510,338), (7520,362), (19545,347), (21379,306), (48593,371), (48786,512)] (by decide +kernel)
private theorem r52349 : OptReplay.Span certDb 52349 52350 :=
  OptReplay.advanceRup certDb 52349 [(46540,395), (26552,337), (49485,361), (27489,321), (35985,305), (47024,258), (7510,338), (7520,362), (19545,347), (21379,306), (48593,371), (48786,512)] (by decide +kernel)
private theorem r52350 : OptReplay.Span certDb 52350 52351 :=
  OptReplay.advanceRup certDb 52350 [(652,299), (52345,331), (7508,328), (52346,362), (4390,315), (48258,355), (41376,267), (7460,264), (35131,361), (29417,321), (14123,512)] (by decide +kernel)
private theorem r52351 : OptReplay.Span certDb 52351 52352 :=
  OptReplay.advanceRup certDb 52351 [(49928,175), (861,151), (40803,158), (857,207), (860,191), (49021,247), (5942,231), (1234,22), (44970,512)] (by decide +kernel)
private theorem r52352 : OptReplay.Span certDb 52352 52353 :=
  OptReplay.advanceRup certDb 52352 [(46560,15), (25700,283), (477,267), (3978,307), (7278,270), (50467,287), (7291,512)] (by decide +kernel)
private theorem r52353 : OptReplay.Span certDb 52353 52354 :=
  OptReplay.advanceRup certDb 52353 [(41993,83), (7328,342), (635,279), (631,327), (21378,258), (27415,467), (46540,395), (38362,507), (7279,114), (25699,2), (37808,67), (48461,336), (52344,122), (27817,91), (1061,99), (23552,51), (20263,443), (657,273), (49316,329), (49327,304), (23739,313), (48380,275), (7508,330), (47064,323), (7500,314), (7286,22), (36522,370), (7319,70), (6998,31), (52352,363), (47717,361), (7520,512)] (by decide +kernel)
private theorem r52354 : OptReplay.Span certDb 52354 52355 :=
  OptReplay.advanceRup certDb 52354 [(27415,467), (7510,336), (21378,258), (1248,74), (41993,83), (7328,342), (631,327), (7409,320), (52353,18), (34481,361), (32084,329), (27420,304), (50041,115), (7520,362), (7508,330), (3708,289), (37250,419), (4399,291), (7478,512)] (by decide +kernel)
private theorem r52355 : OptReplay.Span certDb 52355 52356 :=
  OptReplay.advanceRup certDb 52355 [(7563,492), (35382,412), (87,501), (36076,19), (27853,442), (2617,419), (48865,114), (24256,499), (36817,99), (23658,58), (26002,50), (35078,512)] (by decide +kernel)
private theorem r52356 : OptReplay.Span certDb 52356 52357 :=
  OptReplay.advanceRup certDb 52356 [(47564,83), (31441,59), (50041,19), (6662,67), (7269,2), (45097,512)] (by decide +kernel)
private theorem r52357 : OptReplay.Span certDb 52357 52358 :=
  OptReplay.advanceRup certDb 52357 [(7563,492), (87,501), (52356,115), (48865,443), (1245,58), (17892,512)] (by decide +kernel)
private theorem r52358 : OptReplay.Span certDb 52358 52359 :=
  OptReplay.advanceRup certDb 52358 [(27415,467), (21381,402), (46540,395), (52349,257), (21378,258), (41299,262), (52350,339), (52354,512)] (by decide +kernel)
private theorem r52359 : OptReplay.Span certDb 52359 52360 :=
  OptReplay.advanceRup certDb 52359 [(1248,74), (41993,83), (27415,467), (52358,378), (52341,257), (21378,258), (41299,262), (424,339), (7510,336), (7328,342), (631,327), (7409,320), (34481,361), (32084,329), (7520,362), (7508,330), (38053,306), (37338,512)] (by decide +kernel)
private theorem r52360 : OptReplay.Span certDb 52360 52361 :=
  OptReplay.advanceRup certDb 52360 [(7510,336), (7328,342), (661,297), (658,321), (36020,263), (7409,326), (40661,295), (23500,310), (32406,367), (3307,319), (14065,512)] (by decide +kernel)
private theorem r52361 : OptReplay.Span certDb 52361 52362 :=
  OptReplay.advanceRup certDb 52361 [(29419,321), (424,259), (45649,451), (651,275), (26663,322), (41781,363), (3574,315), (3537,355), (40831,360), (38966,265), (50039,273), (41666,281), (21389,304), (34693,344), (39421,313), (4118,369), (7500,442), (45530,512)] (by decide +kernel)
private theorem r52362 : OptReplay.Span certDb 52362 52363 :=
  OptReplay.advanceRup certDb 52362 [(45649,451), (45706,433), (7550,496), (117,465), (35905,385), (25636,489), (248,393), (7526,424), (2839,401), (31211,505), (24979,457), (1255,94), (1252,214), (52351,199), (49928,175), (7563,492), (35382,412), (45804,437), (87,501), (43562,461), (52278,477), (27415,467), (38362,507), (46540,395), (21381,402), (21382,482), (48397,27), (48398,459), (1248,74), (52348,43), (52355,107), (52357,11), (41993,83), (52359,377), (7524,378), (7443,382), (52329,256), (52360,338), (52322,331), (7508,328), (52361,307), (21379,304), (45449,266), (676,281), (3582,291), (3515,363), (43324,275), (7520,360), (34693,344), (4118,369), (4914,289), (49374,498), (7478,418), (102,512)] (by decide +kernel)
private theorem r52363 : OptReplay.Span certDb 52363 52364 :=
  OptReplay.advanceRup certDb 52363 [(1248,74), (21385,466), (48367,512)] (by decide +kernel)
private theorem r52364 : OptReplay.Span certDb 52364 52365 :=
  OptReplay.advanceRup certDb 52364 [(45649,451), (7563,492), (87,501), (43562,461), (52278,477), (27675,405), (52362,427), (1242,42), (25186,499), (1263,114), (52363,458), (26809,443), (7561,506), (1245,58), (32168,483), (34528,99), (1257,512)] (by decide +kernel)
private theorem r52365 : OptReplay.Span certDb 52365 52366 :=
  OptReplay.advanceRup certDb 52365 [(21379,304), (45449,266), (39847,265), (3582,291), (3515,363), (43324,275), (7478,288), (14095,368), (38024,312), (714,512)] (by decide +kernel)
private theorem r52366 : OptReplay.Span certDb 52366 52367 :=
  OptReplay.advanceRup certDb 52366 [(45655,467), (46540,395), (25636,489), (24979,457), (7443,382), (7524,378), (52329,256), (52360,338), (424,259), (52322,331), (7508,328), (52365,306), (26663,322), (3574,315), (49297,313), (7500,512)] (by decide +kernel)
private theorem r52367 : OptReplay.Span certDb 52367 52368 :=
  OptReplay.advanceRup certDb 52367 [(424,259), (21378,256), (35985,305), (446,281), (52322,331), (21379,306), (651,275), (26663,322), (21389,314), (3574,512)] (by decide +kernel)
private theorem r52368 : OptReplay.Span certDb 52368 52369 :=
  OptReplay.advanceRup certDb 52368 [(45655,467), (46540,395), (24979,457), (52367,339), (7510,336), (26552,257), (31122,369), (21378,258), (24480,355), (52342,307), (14107,288), (21379,304), (3708,512)] (by decide +kernel)
private theorem r52369 : OptReplay.Span certDb 52369 52370 :=
  OptReplay.advanceRup certDb 52369 [(21385,426), (7510,336), (7328,342), (26552,257), (21378,258), (41299,262), (36020,383), (631,327), (7345,126), (7409,320), (42663,71), (32084,329), (27420,304), (7319,322), (7508,330), (49397,290), (31219,512)] (by decide +kernel)
private theorem r52370 : OptReplay.Span certDb 52370 52371 :=
  OptReplay.advanceRup certDb 52370 [(653,275), (5012,283), (41378,267), (22087,291), (7278,270), (755,279), (739,295), (7286,22), (7296,38), (49952,512)] (by decide +kernel)
private theorem r52371 : OptReplay.Span certDb 52371 52372 :=
  OptReplay.advanceRup certDb 52371 [(653,275), (39847,265), (50087,313), (31114,369), (7500,314), (14095,362), (4390,512)] (by decide +kernel)
private theorem r52372 : OptReplay.Span certDb 52372 52373 :=
  OptReplay.advanceRup certDb 52372 [(45655,467), (46540,395), (21378,258), (41299,262), (653,275), (52370,331), (7508,328), (49316,321), (7409,326), (682,279), (681,295), (7286,22), (52371,305), (49952,39), (21379,306), (42256,314), (7296,290), (708,512)] (by decide +kernel)
private theorem r52373 : OptReplay.Span certDb 52373 52374 :=
  OptReplay.advanceRup certDb 52373 [(45655,467), (46540,395), (52372,256), (48788,265), (35985,305), (7460,266), (21379,306), (31858,291), (651,275), (48399,363), (7478,288), (14095,368), (3635,512)] (by decide +kernel)
private theorem r52374 : OptReplay.Span certDb 52374 52375 :=
  OptReplay.advanceRup certDb 52374 [(45706,433), (7550,496), (117,465), (35905,385), (25636,489), (248,393), (7526,424), (2839,401), (31211,505), (24979,457), (1255,94), (1252,214), (52351,199), (7404,188), (791,173), (49928,175), (1243,46), (46560,15), (7563,492), (35382,412), (87,501), (43562,461), (52364,490), (31772,459), (27828,499), (26607,443), (46094,507), (1248,74), (1263,114), (45655,467), (21383,402), (1245,58), (50041,19), (26022,83), (23230,419), (21385,426), (48508,35), (31441,11), (47561,2), (37808,67), (52366,376), (52368,379), (52373,339), (52369,122), (1061,99), (47928,512)] (by decide +kernel)
private theorem r52375 : OptReplay.Span certDb 52375 52376 :=
  OptReplay.advanceRup certDb 52375 [(1254,90), (45649,451), (1248,74), (7541,394), (28332,58), (46595,403), (51647,512)] (by decide +kernel)
private theorem r52376 : OptReplay.Span certDb 52376 52377 :=
  OptReplay.advanceRup certDb 52376 [(52275,429), (52278,477), (7563,492), (26043,468), (45804,437), (87,501), (43562,461), (7555,420), (27675,405), (45649,451), (52374,475), (1254,90), (52375,458), (42488,427), (37158,114), (1242,42), (27817,123), (32485,75), (52191,3), (23437,59), (37204,98), (36379,512)] (by decide +kernel)
private theorem r52377 : OptReplay.Span certDb 52377 52378 :=
  OptReplay.advanceRup certDb 52377 [(7563,492), (45804,437), (87,501), (43562,461), (52278,477), (27675,405), (38363,395), (37705,427), (21380,418), (27317,451), (1242,42), (37250,114), (52363,458), (21501,512)] (by decide +kernel)
private theorem r52378 : OptReplay.Span certDb 52378 52379 :=
  OptReplay.advanceRup certDb 52378 [(52275,429), (52278,477), (7563,492), (26043,468), (7555,420), (35382,412), (52377,411), (7404,188), (52308,87), (780,213), (777,237), (778,229), (779,221), (5401,197), (791,173), (792,157), (5404,181), (5405,165), (5406,149), (7413,204), (33749,141), (52303,238), (52307,223), (52295,255), (52289,472), (52376,512)] (by decide +kernel)
private theorem r52379 : OptReplay.Span certDb 52379 52380 :=
  OptReplay.advanceRup certDb 52379 [(1242,42), (1254,90), (32485,75), (19946,51), (8892,512)] (by decide +kernel)
private theorem r52380 : OptReplay.Span certDb 52380 52381 :=
  OptReplay.advanceRup certDb 52380 [(1242,42), (32635,402), (49881,506), (32031,491), (46308,467), (52379,474), (2593,483), (48288,58), (1257,98), (34528,512)] (by decide +kernel)
private theorem r52381 : OptReplay.Span certDb 52381 52382 :=
  OptReplay.advanceRup certDb 52381 [(52275,429), (52278,477), (7563,492), (87,501), (37158,114), (44048,499), (26043,468), (7555,420), (35382,412), (52377,411), (45649,451), (45804,437), (43562,461), (27675,405), (1242,42), (52380,419), (28597,507), (37270,491), (21380,394), (37976,466), (7561,442), (33491,107), (231,475), (48367,75), (23291,18), (1254,90), (23437,59), (49454,98), (36379,512)] (by decide +kernel)
private theorem r52382 : OptReplay.Span certDb 52382 52383 :=
  OptReplay.advanceRup certDb 52382 [(52275,429), (52278,477), (7563,492), (26043,468), (7555,420), (35382,412), (52377,411), (45649,451), (45804,437), (87,501), (43562,461), (52381,426), (27415,467), (42488,474), (35081,482), (21381,402), (48397,27), (48398,512)] (by decide +kernel)
private theorem r52383 : OptReplay.Span certDb 52383 52384 :=
  OptReplay.advanceRup certDb 52383 [(49485,361), (27489,321), (48788,265), (35985,305), (7460,266), (21379,306), (31147,258), (5161,331), (38506,355), (14123,512)] (by decide +kernel)
private theorem r52384 : OptReplay.Span certDb 52384 52385 :=
  OptReplay.advanceRup certDb 52384 [(1051,111), (35024,63), (1055,31), (42663,71), (42005,55), (41368,39), (1237,158), (42318,247), (1240,166), (32527,79), (33253,151), (47608,191), (8886,512)] (by decide +kernel)
private theorem r52385 : OptReplay.Span certDb 52385 52386 :=
  OptReplay.advanceRup certDb 52385 [(5808,207), (50743,512)] (by decide +kernel)
private theorem r52386 : OptReplay.Span certDb 52386 52387 :=
  OptReplay.advanceRup certDb 52386 [(46560,15), (1234,150), (7281,118), (50013,512)] (by decide +kernel)
private theorem r52387 : OptReplay.Span certDb 52387 52388 :=
  OptReplay.advanceRup certDb 52387 [(24480,355), (3594,331), (14123,512)] (by decide +kernel)
private theorem r52388 : OptReplay.Span certDb 52388 52389 :=
  OptReplay.advanceRup certDb 52388 [(34685,433), (33529,385), (244,473), (50023,401), (46540,395), (45649,451), (49485,361), (27489,321), (48788,265), (35985,305), (446,281), (7460,266), (21379,306), (27312,322), (49320,299), (52387,259), (47023,464), (2126,497), (18582,425), (23327,313), (7500,314), (48302,355), (3586,331), (14123,512)] (by decide +kernel)
private theorem r52389 : OptReplay.Span certDb 52389 52390 :=
  OptReplay.advanceRup certDb 52389 [(50260,103), (22088,23), (50442,151), (1234,512)] (by decide +kernel)
private theorem r52390 : OptReplay.Span certDb 52390 52391 :=
  OptReplay.advanceRup certDb 52390 [(34781,283), (424,339), (47933,367), (7291,286), (7328,342), (20475,512)] (by decide +kernel)
private theorem r52391 : OptReplay.Span certDb 52391 52392 :=
  OptReplay.advanceRup certDb 52391 [(3583,275), (418,355), (3584,267), (23673,331), (7460,264), (14123,360), (38966,512)] (by decide +kernel)
private theorem r52392 : OptReplay.Span certDb 52392 52393 :=
  OptReplay.advanceRup certDb 52392 [(34685,433), (244,473), (46540,395), (22389,507), (29419,329), (658,337), (52320,464), (49335,496), (2126,512)] (by decide +kernel)
private theorem r52393 : OptReplay.Span certDb 52393 52394 :=
  OptReplay.advanceRup certDb 52393 [(3150,417), (2839,473), (52289,512)] (by decide +kernel)
private theorem r52394 : OptReplay.Span certDb 52394 52395 :=
  OptReplay.advanceRup certDb 52394 [(46590,335), (37334,287), (14028,512)] (by decide +kernel)
private theorem r52395 : OptReplay.Span certDb 52395 52396 :=
  OptReplay.advanceRup certDb 52395 [(48788,265), (7460,266), (446,281), (32449,345), (45649,451), (25298,347), (52391,283), (3573,331), (16771,512)] (by decide +kernel)
private theorem r52396 : OptReplay.Span certDb 52396 52397 :=
  OptReplay.advanceRup certDb 52396 [(49928,175), (44229,207), (52076,512)] (by decide +kernel)
private theorem r52397 : OptReplay.Span certDb 52397 52398 :=
  OptReplay.advanceRup certDb 52397 [(46590,335), (7360,270), (14028,286), (40454,512)] (by decide +kernel)
private theorem r52398 : OptReplay.Span certDb 52398 52399 :=
  OptReplay.advanceRup certDb 52398 [(1255,94), (49959,151), (815,247), (859,207), (1234,22), (36357,166), (50990,512)] (by decide +kernel)
private theorem r52399 : OptReplay.Span certDb 52399 52400 :=
  OptReplay.advanceRup certDb 52399 [(7460,266), (7360,270), (3573,331), (3582,291), (7508,328), (7296,294), (739,263), (5211,287), (46587,335), (13996,272), (36491,512)] (by decide +kernel)
private theorem r52400 : OptReplay.Span certDb 52400 52401 :=
  OptReplay.advanceRup certDb 52400 [(631,263), (34628,375), (40661,295), (23500,310), (7439,368), (32406,367), (3307,319), (14065,296), (738,265), (39996,345), (52394,512)] (by decide +kernel)
private theorem r52401 : OptReplay.Span certDb 52401 52402 :=
  OptReplay.advanceRup certDb 52401 [(49928,175), (1243,46), (37053,207), (822,151), (5617,191), (34017,231), (1258,102), (48537,512)] (by decide +kernel)
private theorem r52402 : OptReplay.Span certDb 52402 52403 :=
  OptReplay.advanceRup certDb 52402 [(754,281), (25752,305), (21379,306), (24023,322), (651,275), (3574,315), (21389,512)] (by decide +kernel)
private theorem r52403 : OptReplay.Span certDb 52403 52404 :=
  OptReplay.advanceRup certDb 52403 [(1234,22), (52399,38), (49952,512)] (by decide +kernel)
private theorem r52404 : OptReplay.Span certDb 52404 52405 :=
  OptReplay.advanceRup certDb 52404 [(7460,266), (3584,283), (3582,291), (7360,270), (52403,150), (45814,207), (50013,119), (863,191), (50445,79), (50006,231), (50442,102), (50443,39), (48310,22), (7296,294), (39507,31), (5211,287), (7291,512)] (by decide +kernel)
private theorem r52405 : OptReplay.Span certDb 52405 52406 :=
  OptReplay.advanceRup certDb 52405 [(26022,83), (50041,19), (45649,451), (27415,467), (21381,402), (48810,2), (49168,11), (1102,51), (6359,123), (25633,91), (1096,99), (48855,107), (1220,43), (20263,443), (28387,499), (41902,419), (32785,491), (17898,512)] (by decide +kernel)
private theorem r52406 : OptReplay.Span certDb 52406 52407 :=
  OptReplay.advanceRup certDb 52406 [(52351,199), (49928,175), (7409,326), (52400,343), (7328,338), (52402,265), (52404,512)] (by decide +kernel)
private theorem r52407 : OptReplay.Span certDb 52407 52408 :=
  OptReplay.advanceRup certDb 52407 [(46540,395), (34685,433), (33529,385), (244,473), (22389,507), (7443,382), (7524,378), (52329,256), (52406,320), (29419,329), (38747,280), (42072,305), (28492,265), (658,337), (52392,442), (7508,330), (21379,306), (7460,266), (49335,496), (26607,491), (24256,499), (22751,322), (23815,275), (527,363), (2071,489), (42274,512)] (by decide +kernel)
private theorem r52408 : OptReplay.Span certDb 52408 52409 :=
  OptReplay.advanceRup certDb 52408 [(41299,262), (21378,258), (7460,266), (7360,270), (25125,291), (47079,22), (739,295), (49952,39), (7296,512)] (by decide +kernel)
private theorem r52409 : OptReplay.Span certDb 52409 52410 :=
  OptReplay.advanceRup certDb 52409 [(424,339), (7328,342), (631,327), (3594,267), (3558,347), (14098,280), (3732,297), (3629,369), (7439,374), (3818,295), (3776,359), (52114,351), (41297,270), (7487,318), (23657,512)] (by decide +kernel)
private theorem r52410 : OptReplay.Span certDb 52410 52411 :=
  OptReplay.advanceRup certDb 52410 [(7439,374), (40476,327), (52046,318), (36509,334), (3224,383), (44712,343), (39025,512)] (by decide +kernel)
private theorem r52411 : OptReplay.Span certDb 52411 52412 :=
  OptReplay.advanceRup certDb 52411 [(755,279), (52410,368), (3629,281), (14098,346), (4866,275), (51570,339), (7286,22), (7328,342), (37964,78), (631,327), (44712,335), (50445,151), (36033,190), (48323,512)] (by decide +kernel)
private theorem r52412 : OptReplay.Span certDb 52412 52413 :=
  OptReplay.advanceRup certDb 52412 [(26022,83), (49098,43), (52356,512)] (by decide +kernel)
private theorem r52413 : OptReplay.Span certDb 52413 52414 :=
  OptReplay.advanceRup certDb 52413 [(46560,15), (7278,270), (739,295), (52411,512)] (by decide +kernel)
private theorem r52414 : OptReplay.Span certDb 52414 52415 :=
  OptReplay.advanceRup certDb 52414 [(26022,83), (50041,19), (49928,175), (46560,15), (27489,257), (21378,258), (41299,262), (52408,264), (28549,304), (29417,329), (7508,330), (52409,379), (52370,339), (52413,266), (7328,342), (24540,275), (25125,291), (5161,307), (29148,323), (631,327), (635,279), (36020,383), (7286,22), (7345,122), (49952,39), (27817,91), (48602,58), (23552,51), (7296,294), (47014,67), (4963,311), (7319,70), (7312,54), (46555,512)] (by decide +kernel)
private theorem r52415 : OptReplay.Span certDb 52415 52416 :=
  OptReplay.advanceRup certDb 52415 [(21378,258), (41299,262), (24540,275), (25125,291), (682,279), (681,295), (7286,22), (7296,38), (49952,512)] (by decide +kernel)
private theorem r52416 : OptReplay.Span certDb 52416 52417 :=
  OptReplay.advanceRup certDb 52416 [(52415,256), (48788,265), (35985,305), (32449,345), (446,281), (21379,306), (52397,343), (7328,338), (48557,347), (646,331), (34746,283), (16771,512)] (by decide +kernel)
private theorem r52417 : OptReplay.Span certDb 52417 52418 :=
  OptReplay.advanceRup certDb 52417 [(35382,412), (45649,451), (27415,467), (21381,402), (52278,477), (43562,461), (48396,27), (46540,395), (34685,433), (33529,385), (244,473), (1248,74), (52351,199), (46560,15), (45804,437), (87,501), (50041,19), (26022,83), (52405,35), (52407,376), (52412,11), (52414,321), (7409,326), (52416,267), (7460,264), (7278,270), (48788,257), (41974,305), (41299,262), (31115,369), (40476,375), (7439,512)] (by decide +kernel)
private theorem r52418 : OptReplay.Span certDb 52418 52419 :=
  OptReplay.advanceRup certDb 52418 [(41299,262), (41704,382), (40476,375), (52329,379), (7439,368), (7524,376), (31115,304), (41974,512)] (by decide +kernel)
private theorem r52419 : OptReplay.Span certDb 52419 52420 :=
  OptReplay.advanceRup certDb 52419 [(7409,326), (52418,256), (48788,377), (7443,382), (7524,378), (52400,343), (52402,339), (7328,512)] (by decide +kernel)
private theorem r52420 : OptReplay.Span certDb 52420 52421 :=
  OptReplay.advanceRup certDb 52420 [(33529,385), (7460,264), (28492,257), (21378,258), (36684,361), (34685,433), (49316,329), (244,473), (22389,507), (21382,482), (28549,304), (52410,368), (4155,313), (52409,379), (3629,281), (7500,314), (14098,346), (4372,363), (37929,299), (7520,488), (50126,424), (2450,512)] (by decide +kernel)
private theorem r52421 : OptReplay.Span certDb 52421 52422 :=
  OptReplay.advanceRup certDb 52421 [(34685,433), (33529,385), (22389,507), (7460,264), (7278,270), (52419,320), (28492,257), (49316,329), (41299,262), (7508,330), (52420,377), (7443,382), (7524,378), (52329,512)] (by decide +kernel)
private theorem r52422 : OptReplay.Span certDb 52422 52423 :=
  OptReplay.advanceRup certDb 52422 [(7508,330), (673,299), (51597,347), (33529,385), (22389,507), (21378,258), (41299,262), (47717,361), (3594,379), (41378,339), (22674,363), (7524,376), (29148,323), (7328,342), (7520,488), (631,327), (2450,425), (7319,70), (14118,312), (46559,111), (45761,369), (7339,366), (7439,374), (3751,512)] (by decide +kernel)
private theorem r52423 : OptReplay.Span certDb 52423 52424 :=
  OptReplay.advanceRup certDb 52423 [(46540,395), (34685,433), (33529,385), (22389,507), (49316,329), (52422,256), (27489,377), (52392,379), (7524,512)] (by decide +kernel)
private theorem r52424 : OptReplay.Span certDb 52424 52425 :=
  OptReplay.advanceRup certDb 52424 [(22389,507), (45649,451), (7443,382), (7524,378), (52400,343), (45553,371), (7328,338), (52402,265), (3515,363), (3584,283), (424,259), (7360,270), (7267,262), (40476,375), (32375,367), (392,287), (7342,118), (7339,110), (7291,30), (6477,512)] (by decide +kernel)
private theorem r52425 : OptReplay.Span certDb 52425 52426 :=
  OptReplay.advanceRup certDb 52425 [(46540,395), (34685,433), (244,473), (45649,451), (52424,376), (48788,265), (35985,305), (32449,345), (446,281), (52388,379), (21379,306), (52383,338), (48399,363), (25079,283), (23352,314), (42142,347), (646,331), (16771,512)] (by decide +kernel)
private theorem r52426 : OptReplay.Span certDb 52426 52427 :=
  OptReplay.advanceRup certDb 52426 [(34685,433), (33529,385), (52389,7), (7563,492), (43562,461), (1248,74), (22389,507), (35382,412), (52377,411), (45649,451), (52351,199), (49928,175), (46560,15), (87,501), (52278,477), (27415,467), (46540,395), (21381,402), (48396,27), (52417,115), (48865,443), (1263,498), (37250,419), (52294,43), (1245,58), (27828,491), (28387,122), (52357,11), (6444,67), (23651,107), (52235,3), (49106,83), (52421,266), (52423,321), (7409,326), (52425,257), (21378,258), (41299,262), (24540,275), (25125,291), (751,283), (51184,299), (631,343), (7328,338), (424,379), (649,323), (41376,314), (4390,363), (41378,331), (42220,307), (17704,347), (7508,328), (21379,304), (41404,497), (676,281), (41395,512)] (by decide +kernel)
private theorem r52427 : OptReplay.Span certDb 52427 52428 :=
  OptReplay.advanceRup certDb 52427 [(778,229), (52293,481), (7430,224), (42507,137), (912,153), (5999,193), (5512,249), (911,161), (5994,209), (844,241), (6000,185), (907,201), (779,221), (777,237), (780,213), (52275,429), (52278,477), (27675,405), (7563,492), (7555,420), (7404,188), (43562,461), (87,501), (26043,468), (35382,412), (5401,197), (791,173), (792,157), (5404,181), (5405,165), (5406,149), (7413,204), (33749,141), (52295,255), (52303,238), (52307,223), (1255,94), (52308,87), (1252,214), (49928,175), (1243,46), (52377,411), (45649,451), (52382,459), (52375,474), (52384,127), (52393,401), (7369,144), (35371,129), (5894,233), (52378,416), (3075,457), (3151,393), (1736,505), (52398,143), (41292,166), (52401,247), (52426,427), (1242,42), (25186,499), (52363,115), (1263,512)] (by decide +kernel)
private theorem r52428 : OptReplay.Span certDb 52428 52429 :=
  OptReplay.advanceRup certDb 52428 [(7524,376), (7345,382), (40423,375), (7439,368), (45761,313), (429,361), (14118,512)] (by decide +kernel)
private theorem r52429 : OptReplay.Span certDb 52429 52430 :=
  OptReplay.advanceRup certDb 52429 [(22389,507), (21378,258), (41299,262), (51184,299), (52428,378), (45553,371), (3594,331), (52387,360), (7522,368), (7508,328), (49382,512)] (by decide +kernel)
private theorem r52430 : OptReplay.Span certDb 52430 52431 :=
  OptReplay.advanceRup certDb 52430 [(49329,328), (24540,275), (751,283), (51184,299), (3594,331), (3570,347), (52387,360), (424,339), (36496,312), (42268,314), (39182,512)] (by decide +kernel)
private theorem r52431 : OptReplay.Span certDb 52431 52432 :=
  OptReplay.advanceRup certDb 52431 [(7443,382), (45477,270), (392,287), (3261,367), (32220,335), (45534,319), (14065,296), (738,265), (39996,345), (14028,512)] (by decide +kernel)
private theorem r52432 : OptReplay.Span certDb 52432 52433 :=
  OptReplay.advanceRup certDb 52432 [(631,343), (682,279), (681,295), (52431,376), (48788,265), (32449,345), (52395,339), (7360,270), (52107,375), (41704,382), (27365,287), (45860,335), (14028,512)] (by decide +kernel)
private theorem r52433 : OptReplay.Span certDb 52433 52434 :=
  OptReplay.advanceRup certDb 52433 [(45553,371), (7522,368), (52430,259), (52432,263), (7267,512)] (by decide +kernel)
private theorem r52434 : OptReplay.Span certDb 52434 52435 :=
  OptReplay.advanceRup certDb 52434 [(22389,507), (7409,326), (52429,256), (52433,379), (7524,376), (52383,338), (48788,265), (35985,305), (32449,345), (446,281), (21379,306), (25079,283), (48557,347), (646,331), (16771,512)] (by decide +kernel)
private theorem r52435 : OptReplay.Span certDb 52435 52436 :=
  OptReplay.advanceRup certDb 52435 [(22389,507), (27489,377), (52392,379), (7524,512)] (by decide +kernel)
private theorem r52436 : OptReplay.Span certDb 52436 52437 :=
  OptReplay.advanceRup certDb 52436 [(43646,433), (7550,416), (277,401), (19378,425), (22389,507), (278,385), (24984,457), (52434,320), (49316,329), (7508,330), (673,299), (52435,257), (21378,258), (41299,262), (3594,379), (29148,323), (5161,307), (47717,361), (52428,327), (7524,376), (7345,382), (21379,304), (14118,312), (7319,70), (45761,369), (46555,55), (7439,374), (52410,271), (7312,310), (23625,512)] (by decide +kernel)
private theorem r52437 : OptReplay.Span certDb 52437 52438 :=
  OptReplay.advanceRup certDb 52437 [(7524,376), (7345,382), (28549,304), (392,287), (32220,335), (45534,319), (52410,368), (45798,206), (45761,313), (5808,191), (7405,512)] (by decide +kernel)
private theorem r52438 : OptReplay.Span certDb 52438 52439 :=
  OptReplay.advanceRup certDb 52438 [(7460,264), (22389,507), (51609,345), (49316,329), (52435,257), (7508,330), (21378,258), (41299,262), (52437,378), (3558,347), (37338,307), (14098,280), (21379,304), (5052,337), (52410,368), (25755,376), (3629,512)] (by decide +kernel)
private theorem r52439 : OptReplay.Span certDb 52439 52440 :=
  OptReplay.advanceRup certDb 52439 [(41299,262), (41704,382), (40476,375), (32375,367), (45534,319), (7439,368), (26790,289), (502,273), (496,345), (7480,312), (7448,336), (45761,377), (39917,297), (14065,512)] (by decide +kernel)
private theorem r52440 : OptReplay.Span certDb 52440 52441 :=
  OptReplay.advanceRup certDb 52440 [(46560,15), (49928,175), (43646,433), (7550,416), (18505,99), (44369,19), (51629,3), (7541,474), (22389,507), (278,385), (24984,457), (1124,59), (1126,11), (1181,51), (28626,443), (35077,67), (52436,267), (7460,264), (7278,270), (52438,321), (7409,326), (52439,256), (25752,305), (48788,377), (38966,361), (21379,306), (7524,378), (47724,371), (49317,323), (20431,355), (7522,368), (14123,330), (52431,263), (37338,259), (7267,512)] (by decide +kernel)
private theorem r52441 : OptReplay.Span certDb 52441 52442 :=
  OptReplay.advanceRup certDb 52441 [(7409,326), (52439,256), (25752,305), (48788,377), (38966,361), (21379,306), (7524,378), (45554,371), (49317,323), (20431,355), (7522,368), (14123,330), (52431,263), (37338,259), (7267,512)] (by decide +kernel)
private theorem r52442 : OptReplay.Span certDb 52442 52443 :=
  OptReplay.advanceRup certDb 52442 [(49928,175), (22389,507), (7460,264), (7278,270), (52441,320), (51609,345), (29417,329), (28492,257), (7508,330), (21378,258), (41299,262), (52437,378), (24480,355), (37338,307), (3558,347), (21379,304), (31776,337), (14098,280), (52410,368), (25755,376), (3629,512)] (by decide +kernel)
private theorem r52443 : OptReplay.Span certDb 52443 52444 :=
  OptReplay.advanceRup certDb 52443 [(49928,175), (22389,507), (3622,273), (32257,329), (7508,330), (3594,379), (41378,339), (5161,307), (7345,382), (21379,304), (27347,264), (4164,297), (52437,271), (41297,294), (3297,351), (46574,512)] (by decide +kernel)
private theorem r52444 : OptReplay.Span certDb 52444 52445 :=
  OptReplay.advanceRup certDb 52444 [(278,385), (21378,258), (24984,457), (51609,345), (49928,175), (2063,497), (52443,369), (7439,374), (7522,370), (42251,323), (48154,307), (4011,355), (50380,379), (21379,304), (23442,288), (7345,382), (27490,329), (27347,264), (52410,271), (736,297), (3232,295), (41297,512)] (by decide +kernel)
private theorem r52445 : OptReplay.Span certDb 52445 52446 :=
  OptReplay.advanceRup certDb 52445 [(2063,497), (22389,507), (278,385), (24984,457), (21378,258), (41299,262), (52444,377), (7524,378), (3594,331), (424,339), (3570,347), (7508,328), (49447,371), (32084,337), (23413,512)] (by decide +kernel)
private theorem r52446 : OptReplay.Span certDb 52446 52447 :=
  OptReplay.advanceRup certDb 52446 [(2063,497), (278,385), (25636,473), (22389,507), (43646,433), (24984,457), (52445,256), (27489,377), (29419,329), (658,337), (7524,378), (49335,512)] (by decide +kernel)
private theorem r52447 : OptReplay.Span certDb 52447 52448 :=
  OptReplay.advanceRup certDb 52447 [(7443,382), (52431,369), (40423,375), (7439,512)] (by decide +kernel)
private theorem r52448 : OptReplay.Span certDb 52448 52449 :=
  OptReplay.advanceRup certDb 52448 [(22389,507), (7524,378), (52447,263), (7267,258), (3594,331), (52430,369), (49447,371), (7522,512)] (by decide +kernel)
private theorem r52449 : OptReplay.Span certDb 52449 52450 :=
  OptReplay.advanceRup certDb 52449 [(24540,275), (5271,315), (21389,512)] (by decide +kernel)
private theorem r52450 : OptReplay.Span certDb 52450 52451 :=
  OptReplay.advanceRup certDb 52450 [(52448,376), (48788,265), (35985,305), (32449,345), (446,281), (7360,270), (21379,306), (52449,259), (7267,262), (41704,382), (392,287), (32220,335), (14028,512)] (by decide +kernel)
private theorem r52451 : OptReplay.Span certDb 52451 52452 :=
  OptReplay.advanceRup certDb 52451 [(21379,306), (52449,280), (5161,331), (38506,355), (48154,371), (444,313), (7508,328), (14123,360), (7522,368), (24148,512)] (by decide +kernel)
private theorem r52452 : OptReplay.Span certDb 52452 52453 :=
  OptReplay.advanceRup certDb 52452 [(52451,304), (44222,337), (31370,265), (7360,270), (31114,369), (52410,512)] (by decide +kernel)
private theorem r52453 : OptReplay.Span certDb 52453 52454 :=
  OptReplay.advanceRup certDb 52453 [(2063,497), (278,385), (25636,473), (18505,99), (44369,19), (51629,3), (22389,507), (43646,433), (277,401), (24984,457), (779,221), (778,229), (777,237), (780,213), (49285,141), (7374,188), (5405,165), (52295,255), (52303,238), (52308,87), (52307,223), (1252,214), (1255,94), (49928,175), (52351,199), (52398,143), (46560,15), (1243,46), (41292,166), (52384,127), (52389,7), (52401,247), (52440,43), (41834,50), (52170,11), (1208,59), (50532,91), (41963,419), (52442,266), (52446,321), (7409,326), (52450,257), (21378,258), (41299,262), (24540,275), (751,283), (51184,299), (52452,377), (7443,382), (7524,378), (35988,310), (3594,331), (424,339), (3570,347), (36147,314), (39182,512)] (by decide +kernel)
private theorem r52454 : OptReplay.Span certDb 52454 52455 :=
  OptReplay.advanceRup certDb 52454 [(424,339), (22389,507), (3594,331), (3570,347), (7508,328), (49447,371), (7522,368), (23413,336), (41724,512)] (by decide +kernel)
private theorem r52455 : OptReplay.Span certDb 52455 52456 :=
  OptReplay.advanceRup certDb 52455 [(7508,328), (14123,320), (29417,512)] (by decide +kernel)
private theorem r52456 : OptReplay.Span certDb 52456 52457 :=
  OptReplay.advanceRup certDb 52456 [(22389,507), (7524,378), (24480,355), (52454,267), (7460,264), (47030,361), (52455,330), (37338,307), (3558,347), (21379,304), (44661,329), (25755,336), (14098,280), (40616,512)] (by decide +kernel)
private theorem r52457 : OptReplay.Span certDb 52457 52458 :=
  OptReplay.advanceRup certDb 52457 [(44219,43), (38415,51), (41834,512)] (by decide +kernel)
private theorem r52458 : OptReplay.Span certDb 52458 52459 :=
  OptReplay.advanceRup certDb 52458 [(7425,214), (49928,175), (41292,166), (6114,151), (7367,238), (40052,158), (6101,207), (987,199), (7460,264), (7278,270), (52441,320), (29417,329), (28549,304), (7416,334), (52410,368), (32220,383), (507,367), (430,353), (41704,327), (45829,512)] (by decide +kernel)
private theorem r52459 : OptReplay.Span certDb 52459 52460 :=
  OptReplay.advanceRup certDb 52459 [(7416,334), (32220,383), (507,367), (44712,343), (41704,327), (14076,368), (45829,352), (430,512)] (by decide +kernel)
private theorem r52460 : OptReplay.Span certDb 52460 52461 :=
  OptReplay.advanceRup certDb 52460 [(27490,305), (3716,281), (21379,306), (52449,512)] (by decide +kernel)
private theorem r52461 : OptReplay.Span certDb 52461 52462 :=
  OptReplay.advanceRup certDb 52461 [(1051,111), (42663,71), (8901,512)] (by decide +kernel)
private theorem r52462 : OptReplay.Span certDb 52462 52463 :=
  OptReplay.advanceRup certDb 52462 [(779,221), (40509,255), (7425,214), (49928,175), (1255,94), (46560,15), (780,213), (7419,464), (24984,457), (43646,433), (46595,395), (46308,467), (278,385), (25636,473), (2063,497), (21378,258), (52456,376), (41299,262), (7572,500), (1236,26), (18505,99), (44369,19), (52457,11), (31974,82), (51629,3), (22389,507), (277,401), (778,229), (777,237), (41292,166), (987,199), (6114,151), (6101,207), (7367,238), (48355,87), (47521,231), (1258,102), (50260,7), (52458,266), (52452,320), (52461,127), (52440,43), (41834,50), (7268,34), (24454,91), (41963,419), (52445,512)] (by decide +kernel)
private theorem r52463 : OptReplay.Span certDb 52463 52464 :=
  OptReplay.advanceRup certDb 52463 [(779,221), (780,213), (7419,464), (7572,500), (1236,26), (46595,395), (46308,467), (31974,82), (52453,148), (47502,190), (40509,255), (777,237), (5406,189), (778,229), (43551,79), (1255,94), (7425,214), (43560,63), (49928,175), (1243,46), (52462,142), (49959,151), (50238,159), (41279,230), (1237,30), (51878,238), (49890,119), (5785,167), (28972,71), (8898,512)] (by decide +kernel)
private theorem r52464 : OptReplay.Span certDb 52464 52465 :=
  OptReplay.advanceRup certDb 52464 [(777,237), (780,213), (7419,464), (7572,500), (1236,26), (46595,395), (46308,467), (31974,82), (52453,148), (5406,189), (778,229), (779,221), (43551,79), (47502,190), (41299,262), (52463,222), (37182,239), (45690,207), (923,159), (48352,87), (45480,151), (1252,214), (35984,94), (51878,512)] (by decide +kernel)
private theorem r52465 : OptReplay.Span certDb 52465 52466 :=
  OptReplay.advanceRup certDb 52465 [(777,237), (5400,157), (780,213), (5406,189), (778,229), (5398,181), (5397,197), (44738,173), (779,221), (43551,79), (50210,164), (47502,190), (37182,239), (45690,207), (923,159), (1261,110), (48352,87), (1237,30), (49950,127), (1252,214), (49055,512)] (by decide +kernel)
private theorem r52466 : OptReplay.Span certDb 52466 52467 :=
  OptReplay.advanceRup certDb 52466 [(44934,159), (48998,151), (51878,512)] (by decide +kernel)
private theorem r52467 : OptReplay.Span certDb 52467 52468 :=
  OptReplay.advanceRup certDb 52467 [(1237,30), (33274,167), (28972,71), (8898,512)] (by decide +kernel)
private theorem r52468 : OptReplay.Span certDb 52468 52469 :=
  OptReplay.advanceRup certDb 52468 [(779,221), (5400,157), (778,229), (780,213), (7419,464), (7572,500), (1236,26), (46595,395), (46308,467), (31974,82), (5397,197), (44738,173), (5398,181), (52453,148), (50210,164), (47502,190), (40509,255), (777,237), (5406,189), (43551,79), (2063,497), (278,385), (25636,473), (18505,99), (44369,19), (52457,11), (51629,3), (43646,433), (277,401), (24984,457), (52464,256), (52465,223), (1255,94), (7425,214), (46560,15), (43560,63), (49928,175), (1243,46), (52466,238), (5808,207), (863,151), (860,199), (48354,87), (37106,119), (52467,158), (50238,143), (49488,231), (1258,102), (52461,127), (50260,7), (52440,43), (41834,50), (7268,34), (24454,91), (41963,419), (52442,266), (52446,321), (7409,326), (52450,512)] (by decide +kernel)
private theorem r52469 : OptReplay.Span certDb 52469 52470 :=
  OptReplay.advanceRup certDb 52469 [(46595,395), (31974,82), (46308,467), (7567,482), (40574,411), (1236,26), (1260,106), (780,213), (5994,209), (7419,464), (24984,457), (7572,500), (42507,137), (912,153), (5999,193), (5512,249), (911,161), (844,241), (6000,185), (907,201), (779,221), (778,229), (777,237), (7349,144), (52049,233), (7348,168), (50199,204), (7434,488), (5397,197), (44738,173), (5400,157), (5398,181), (52453,148), (50210,164), (5406,189), (47502,190), (43551,79), (40509,255), (52468,246), (49303,207), (33310,223), (42333,239), (46912,159), (44857,151), (1255,94), (52466,215), (40803,199), (41285,512)] (by decide +kernel)
private theorem r52470 : OptReplay.Span certDb 52470 52471 :=
  OptReplay.advanceRup certDb 52470 [(778,229), (52293,481), (7430,224), (5999,193), (5512,249), (5994,209), (6000,185), (779,221), (780,213), (52275,429), (52278,477), (27675,405), (52427,444), (51558,469), (19952,421), (7533,388), (18389,413), (26043,493), (7419,464), (7572,500), (45723,451), (46013,460), (3162,437), (49053,123), (277,401), (2962,393), (1715,505), (40549,491), (40550,499), (40544,459), (36387,115), (1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52469,128), (41771,232), (35371,145), (5893,169), (7369,148), (52181,165), (5406,189), (5403,197), (7387,512)] (by decide +kernel)
private theorem r52471 : OptReplay.Span certDb 52471 52472 :=
  OptReplay.advanceRup certDb 52471 [(778,229), (780,213), (52275,429), (52278,477), (27675,405), (52293,481), (7430,224), (907,201), (5994,209), (52470,440), (3067,457), (42328,385), (2956,465), (7419,468), (46235,389), (51558,445), (7534,412), (52286,205), (290,461), (7415,512)] (by decide +kernel)
private theorem r52472 : OptReplay.Span certDb 52472 52473 :=
  OptReplay.advanceRup certDb 52472 [(779,221), (46235,389), (51558,445), (7534,412), (7404,440), (290,461), (246,473), (7415,456), (52282,512)] (by decide +kernel)
private theorem r52473 : OptReplay.Span certDb 52473 52474 :=
  OptReplay.advanceRup certDb 52473 [(41934,401), (42273,457), (7369,144), (14067,232), (5894,512)] (by decide +kernel)
private theorem r52474 : OptReplay.Span certDb 52474 52475 :=
  OptReplay.advanceRup certDb 52474 [(14067,232), (5893,169), (5894,145), (7369,400), (2975,425), (23350,433), (7390,172), (14052,180), (44743,512)] (by decide +kernel)
private theorem r52475 : OptReplay.Span certDb 52475 52476 :=
  OptReplay.advanceRup certDb 52475 [(36833,87), (1252,214), (50028,118), (50447,151), (45537,23), (1234,512)] (by decide +kernel)
private theorem r52476 : OptReplay.Span certDb 52476 52477 :=
  OptReplay.advanceRup certDb 52476 [(1087,87), (40353,239), (1079,111), (1261,512)] (by decide +kernel)
private theorem r52477 : OptReplay.Span certDb 52477 52478 :=
  OptReplay.advanceRup certDb 52477 [(45001,255), (1261,110), (44934,159), (49036,79), (49950,127), (40357,31), (41279,230), (35810,39), (40023,512)] (by decide +kernel)
private theorem r52478 : OptReplay.Span certDb 52478 52479 :=
  OptReplay.advanceRup certDb 52478 [(5401,189), (5402,165), (5403,149), (5397,205), (779,221), (778,229), (777,237), (52003,206), (1114,63), (5808,191), (1246,512)] (by decide +kernel)
private theorem r52479 : OptReplay.Span certDb 52479 52480 :=
  OptReplay.advanceRup certDb 52479 [(49928,175), (45001,255), (52447,376), (681,295), (48788,265), (34914,353), (35985,305), (7360,270), (41268,374), (40476,512)] (by decide +kernel)
private theorem r52480 : OptReplay.Span certDb 52480 52481 :=
  OptReplay.advanceRup certDb 52480 [(45001,255), (7502,322), (7409,326), (39819,306), (47059,378), (49317,266), (52479,263), (7267,258), (5161,331), (48154,371), (49318,336), (7324,334), (7342,374), (26552,377), (36025,383), (7443,512)] (by decide +kernel)
private theorem r52481 : OptReplay.Span certDb 52481 52482 :=
  OptReplay.advanceRup certDb 52481 [(45001,255), (52480,320), (27489,377), (28492,265), (28468,345), (34562,313), (7443,382), (7360,270), (7405,318), (43823,512)] (by decide +kernel)
private theorem r52482 : OptReplay.Span certDb 52482 52483 :=
  OptReplay.advanceRup certDb 52482 [(32220,335), (45534,319), (36509,375), (7324,330), (7405,312), (7439,368), (3594,267), (4156,265), (7460,512)] (by decide +kernel)
private theorem r52483 : OptReplay.Span certDb 52483 52484 :=
  OptReplay.advanceRup certDb 52483 [(7443,382), (7524,378), (424,339), (34781,283), (52482,271), (7360,264), (7278,266), (50380,322), (49314,336), (3489,371), (34279,512)] (by decide +kernel)
private theorem r52484 : OptReplay.Span certDb 52484 52485 :=
  OptReplay.advanceRup certDb 52484 [(751,283), (50380,322), (3594,331), (49313,442), (7324,334), (2617,419), (28626,43), (3288,351), (1239,34), (24454,91), (13952,512)] (by decide +kernel)
private theorem r52485 : OptReplay.Span certDb 52485 52486 :=
  OptReplay.advanceRup certDb 52485 [(49259,42), (17716,34), (6830,512)] (by decide +kernel)
private theorem r52486 : OptReplay.Span certDb 52486 52487 :=
  OptReplay.advanceRup certDb 52486 [(392,287), (45001,255), (32220,335), (52482,379), (52437,265), (14028,512)] (by decide +kernel)
private theorem r52487 : OptReplay.Span certDb 52487 52488 :=
  OptReplay.advanceRup certDb 52487 [(21378,258), (46595,395), (52486,271), (7360,264), (7278,266), (45477,327), (29417,329), (7319,322), (52484,379), (29148,512)] (by decide +kernel)
private theorem r52488 : OptReplay.Span certDb 52488 52489 :=
  OptReplay.advanceRup certDb 52488 [(21378,258), (24480,355), (34481,361), (37735,306), (3489,371), (49317,266), (35878,291), (7522,368), (7342,374), (52460,329), (45761,313), (430,353), (3621,289), (49313,442), (2617,419), (28626,43), (18157,50), (1239,34), (21409,304), (51212,367), (27347,264), (4164,297), (41340,303), (16714,512)] (by decide +kernel)
private theorem r52489 : OptReplay.Span certDb 52489 52490 :=
  OptReplay.advanceRup certDb 52489 [(21378,258), (49928,175), (45001,255), (46595,395), (31974,82), (1236,26), (52483,376), (35062,345), (52487,383), (7345,378), (52488,323), (7319,326), (50380,267), (41704,271), (7278,512)] (by decide +kernel)
private theorem r52490 : OptReplay.Span certDb 52490 52491 :=
  OptReplay.advanceRup certDb 52490 [(681,295), (631,343), (41704,271), (14076,368), (7360,264), (41297,296), (3633,512)] (by decide +kernel)
private theorem r52491 : OptReplay.Span certDb 52491 52492 :=
  OptReplay.advanceRup certDb 52491 [(41299,262), (49928,175), (45001,255), (35062,345), (52490,382), (392,287), (45477,270), (52439,265), (32220,335), (14028,512)] (by decide +kernel)
private theorem r52492 : OptReplay.Span certDb 52492 52493 :=
  OptReplay.advanceRup certDb 52492 [(1234,22), (52476,119), (45001,255), (46595,395), (1246,62), (41280,158), (39588,31), (36936,79), (51604,55), (49956,7), (49841,231), (43556,94), (45667,206), (19338,223), (46560,15), (52351,199), (26696,71), (35024,127), (859,143), (52481,257), (21378,258), (41299,262), (52489,321), (7502,322), (7409,326), (52491,377), (7443,382), (7524,378), (40423,375), (3489,371), (7342,512)] (by decide +kernel)
private theorem r52493 : OptReplay.Span certDb 52493 52494 :=
  OptReplay.advanceRup certDb 52493 [(41299,262), (21378,258), (45001,255), (7502,322), (52491,377), (7443,382), (7524,378), (40423,375), (3489,371), (7342,512)] (by decide +kernel)
private theorem r52494 : OptReplay.Span certDb 52494 52495 :=
  OptReplay.advanceRup certDb 52494 [(7443,382), (392,287), (45477,270), (35988,310), (32220,335), (49305,328), (45798,344), (618,512)] (by decide +kernel)
private theorem r52495 : OptReplay.Span certDb 52495 52496 :=
  OptReplay.advanceRup certDb 52495 [(49928,175), (45001,255), (41299,262), (52493,320), (52494,376), (35062,345), (52490,382), (392,287), (45477,270), (45798,334), (32220,512)] (by decide +kernel)
private theorem r52496 : OptReplay.Span certDb 52496 52497 :=
  OptReplay.advanceRup certDb 52496 [(27489,377), (28492,265), (42072,305), (658,337), (7524,378), (7460,266), (21379,306), (49318,323), (50380,512)] (by decide +kernel)
private theorem r52497 : OptReplay.Span certDb 52497 52498 :=
  OptReplay.advanceRup certDb 52497 [(52495,256), (52479,263), (7267,258), (52496,321), (7502,322), (39819,306), (47059,378), (49317,266), (48154,371), (49318,336), (7522,368), (497,305), (49274,281), (52449,512)] (by decide +kernel)
private theorem r52498 : OptReplay.Span certDb 52498 52499 :=
  OptReplay.advanceRup certDb 52498 [(27489,377), (28492,265), (658,337), (52496,259), (7524,378), (7360,270), (19547,339), (7267,262), (13944,278), (755,512)] (by decide +kernel)
private theorem r52499 : OptReplay.Span certDb 52499 52500 :=
  OptReplay.advanceRup certDb 52499 [(690,275), (3561,347), (649,339), (3489,371), (40836,315), (7522,368), (34781,283), (25399,266), (3521,363), (860,199), (7409,320), (5808,207), (52460,329), (430,353), (7416,334), (49313,442), (45829,366), (28626,43), (23498,318), (47607,512)] (by decide +kernel)
private theorem r52500 : OptReplay.Span certDb 52500 52501 :=
  OptReplay.advanceRup certDb 52500 [(649,339), (860,199), (7409,320), (5808,207), (45001,255), (34781,283), (3489,371), (7342,374), (52499,377), (7443,382), (49314,336), (391,303), (32084,329), (34279,265), (49929,512)] (by decide +kernel)
private theorem r52501 : OptReplay.Span certDb 52501 52502 :=
  OptReplay.advanceRup certDb 52501 [(777,237), (778,229), (779,221), (5397,205), (5403,149), (5402,165), (5401,189), (780,213), (44743,181), (52475,247), (50447,151), (1234,22), (52476,119), (45001,255), (40354,156), (44689,141), (46595,395), (31974,82), (51629,3), (46308,467), (1236,26), (52477,238), (36357,166), (52478,111), (52492,190), (37132,94), (5808,207), (37182,223), (860,199), (38836,143), (33274,158), (5785,231), (46560,15), (1249,78), (45667,63), (1258,102), (49401,7), (49111,71), (41374,39), (32527,127), (52497,327), (7409,320), (7319,322), (52498,257), (21378,258), (41299,262), (52500,379), (7524,376), (29148,267), (35062,345), (7460,264), (7278,270), (52437,512)] (by decide +kernel)
private theorem r52502 : OptReplay.Span certDb 52502 52503 :=
  OptReplay.advanceRup certDb 52502 [(780,213), (777,237), (778,229), (779,221), (5397,205), (5403,149), (5401,189), (44743,181), (52475,247), (40354,156), (44689,141), (5402,165), (50447,151), (1234,22), (52476,119), (52501,86), (36785,95), (45662,127), (44741,79), (35467,111), (36784,39), (43495,102), (37191,191), (44231,63), (42048,512)] (by decide +kernel)
private theorem r52503 : OptReplay.Span certDb 52503 52504 :=
  OptReplay.advanceRup certDb 52503 [(780,213), (5401,189), (778,229), (5397,205), (777,237), (779,221), (5403,149), (44689,141), (5402,165), (44741,79), (1246,62), (37117,95), (1255,222), (44239,23), (49853,255), (42061,239), (34264,110), (49854,167), (47710,103), (44270,47), (35410,55), (8895,512)] (by decide +kernel)
private theorem r52504 : OptReplay.Span certDb 52504 52505 :=
  OptReplay.advanceRup certDb 52504 [(5401,189), (5403,149), (5397,205), (779,221), (778,229), (777,237), (780,213), (40354,156), (44743,181), (52475,247), (52502,215), (1252,86), (44740,206), (52503,190), (40509,255), (45690,223), (7425,512)] (by decide +kernel)
private theorem r52505 : OptReplay.Span certDb 52505 52506 :=
  OptReplay.advanceRup certDb 52505 [(48823,143), (40509,255), (40029,159), (7425,222), (41279,230), (1237,30), (37182,239), (45690,207), (920,199), (47521,150), (33939,7), (1261,110), (1249,78), (45480,263), (40357,23), (37002,119), (41299,256), (7267,258), (52496,321), (7502,322), (7409,326), (39819,306), (690,275), (49880,377), (47059,378), (49317,266), (48154,371), (7286,278), (7443,382), (7342,374), (3233,287), (17624,512)] (by decide +kernel)
private theorem r52506 : OptReplay.Span certDb 52506 52507 :=
  OptReplay.advanceRup certDb 52506 [(24480,355), (690,275), (7336,358), (7286,278), (44349,512)] (by decide +kernel)
private theorem r52507 : OptReplay.Span certDb 52507 52508 :=
  OptReplay.advanceRup certDb 52507 [(631,343), (392,287), (40423,375), (7420,336), (7377,280), (7439,368), (49274,512)] (by decide +kernel)
private theorem r52508 : OptReplay.Span certDb 52508 52509 :=
  OptReplay.advanceRup certDb 52508 [(48823,143), (49880,377), (7443,382), (7524,378), (52507,263), (7267,258), (52496,321), (52506,323), (7502,512)] (by decide +kernel)
private theorem r52509 : OptReplay.Span certDb 52509 52510 :=
  OptReplay.advanceRup certDb 52509 [(52508,257), (21378,258), (41299,262), (631,343), (24431,359), (682,279), (7420,336), (7336,354), (7286,274), (569,323), (573,283), (24540,267), (42030,298), (7502,320), (7460,264), (41978,371), (34279,512)] (by decide +kernel)
private theorem r52510 : OptReplay.Span certDb 52510 52511 :=
  OptReplay.advanceRup certDb 52510 [(52496,257), (690,275), (41299,262), (7286,278), (52483,376), (46184,367), (34481,361), (7435,512)] (by decide +kernel)
private theorem r52511 : OptReplay.Span certDb 52511 52512 :=
  OptReplay.advanceRup certDb 52511 [(48823,143), (52505,191), (1246,62), (51872,95), (37145,79), (46212,206), (50344,7), (1255,222), (44239,23), (51345,110), (49853,255), (42061,239), (39232,150), (918,159), (917,199), (35944,103), (47013,119), (25253,71), (36463,15), (52509,327), (7409,320), (7319,322), (52510,259), (21378,256), (7267,262), (658,337), (693,289), (44873,361), (34562,313), (7420,342), (50219,319), (7405,512)] (by decide +kernel)
private theorem r52512 : OptReplay.Span certDb 52512 52513 :=
  OptReplay.advanceRup certDb 52512 [(7396,180), (1252,86), (52511,246), (49303,207), (1249,78), (45667,63), (41269,174), (24483,103), (1246,190), (5594,231), (1258,512)] (by decide +kernel)
private theorem r52513 : OptReplay.Span certDb 52513 52514 :=
  OptReplay.advanceRup certDb 52513 [(45001,255), (1249,78), (45667,63), (1169,87), (36829,22), (1109,111), (38397,15), (7160,31), (7140,71), (49464,39), (1246,190), (44883,119), (52015,151), (49401,7), (1261,238), (38292,94), (1237,158), (1240,166), (32527,127), (40750,247), (38836,143), (39240,223), (47521,231), (860,199), (52497,327), (7409,320), (7319,322), (52498,257), (21378,258), (41299,262), (52500,379), (7524,376), (29148,267), (35062,345), (7460,264), (7278,270), (52437,512)] (by decide +kernel)
private theorem r52514 : OptReplay.Span certDb 52514 52515 :=
  OptReplay.advanceRup certDb 52514 [(52471,449), (779,221), (778,229), (777,237), (780,213), (52275,429), (52278,477), (27675,405), (7430,224), (907,201), (6000,185), (844,241), (5994,209), (911,161), (5512,249), (5999,193), (912,153), (42507,137), (7408,196), (5397,205), (5403,149), (5402,165), (5401,189), (52472,469), (7533,388), (18389,413), (26043,493), (7419,464), (7572,500), (45711,421), (45723,451), (46013,460), (41729,444), (1957,437), (40549,491), (40550,499), (40544,459), (7380,416), (36387,115), (49053,123), (1260,106), (7567,482), (22389,507), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (46308,467), (31974,82), (7541,474), (21385,426), (51629,3), (40493,75), (52457,11), (52473,441), (52474,456), (241,473), (296,433), (40738,393), (25260,385), (36884,425), (2123,497), (1711,505), (2951,401), (7559,488), (7369,144), (35371,129), (5894,233), (52485,67), (52504,173), (7396,180), (50031,140), (5408,157), (52512,214), (45001,255), (49928,175), (1243,46), (52513,206), (40725,247), (45814,151), (915,223), (948,199), (36442,119), (1234,22), (1255,94), (38291,39), (47548,15), (52389,7), (1240,166), (6101,191), (5939,231), (1246,62), (7399,238), (44229,143), (32550,31), (36936,79), (26696,71), (35024,127), (52481,257), (41299,262), (52489,321), (7409,326), (52493,512)] (by decide +kernel)
private theorem r52515 : OptReplay.Span certDb 52515 52516 :=
  OptReplay.advanceRup certDb 52515 [(49928,175), (45001,255), (7399,238), (52486,271), (45477,512)] (by decide +kernel)
private theorem r52516 : OptReplay.Span certDb 52516 52517 :=
  OptReplay.advanceRup certDb 52516 [(22389,507), (49928,175), (45001,255), (21378,258), (41299,262), (52493,320), (51609,345), (52515,383), (7443,376), (52490,512)] (by decide +kernel)
private theorem r52517 : OptReplay.Span certDb 52517 52518 :=
  OptReplay.advanceRup certDb 52517 [(22389,507), (27489,377), (29419,329), (7524,378), (49329,512)] (by decide +kernel)
private theorem r52518 : OptReplay.Span certDb 52518 52519 :=
  OptReplay.advanceRup certDb 52518 [(22389,507), (52516,256), (52479,263), (7267,258), (52517,321), (7502,322), (39819,306), (47059,378), (49317,266), (5161,331), (48154,371), (7324,334), (7342,374), (23667,319), (46590,343), (36025,383), (38947,271), (13996,272), (7360,264), (24653,512)] (by decide +kernel)
private theorem r52519 : OptReplay.Span certDb 52519 52520 :=
  OptReplay.advanceRup certDb 52519 [(22389,507), (27489,377), (29419,329), (658,337), (7524,378), (49335,512)] (by decide +kernel)
private theorem r52520 : OptReplay.Span certDb 52520 52521 :=
  OptReplay.advanceRup certDb 52520 [(690,275), (22389,507), (34781,283), (37735,306), (3561,347), (3489,371), (25399,266), (5161,331), (7522,368), (7508,328), (38847,337), (52460,377), (14127,512)] (by decide +kernel)
private theorem r52521 : OptReplay.Span certDb 52521 52522 :=
  OptReplay.advanceRup certDb 52521 [(46308,467), (21385,426), (46595,395), (7541,474), (1236,26), (22389,507), (7567,482), (915,223), (1255,94), (46560,15), (948,199), (45814,151), (40725,247), (49928,175), (45001,255), (1246,62), (7399,238), (44229,143), (32550,31), (36936,79), (26696,71), (35024,127), (49956,7), (33742,231), (52518,327), (7409,320), (7319,322), (51609,345), (52519,257), (21378,258), (41299,262), (52520,379), (7524,376), (7345,382), (52487,512)] (by decide +kernel)
private theorem r52522 : OptReplay.Span certDb 52522 52523 :=
  OptReplay.advanceRup certDb 52522 [(779,221), (915,223), (1255,94), (45814,151), (40725,247), (49928,175), (45001,255), (52514,480), (198,457), (204,385), (60,505), (52471,449), (778,229), (777,237), (780,213), (52275,429), (52278,477), (27675,405), (907,201), (6000,185), (844,241), (5994,209), (911,161), (5999,193), (912,153), (42507,137), (7408,196), (5397,205), (5403,149), (5402,165), (5401,189), (7415,460), (1234,22), (52472,469), (31451,421), (43562,493), (290,413), (52476,119), (7533,388), (7419,464), (7572,500), (7555,444), (7380,416), (45723,451), (3037,437), (2647,425), (2090,497), (2649,401), (2627,473), (40549,491), (40550,499), (40544,459), (201,433), (2680,393), (49053,123), (36387,115), (7369,144), (1260,106), (7567,482), (22389,507), (23726,441), (35371,129), (5894,233), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (51629,3), (40493,75), (52457,11), (52485,67), (52521,190), (5808,239), (6101,167), (33090,159), (36781,7), (1261,110), (46185,79), (47710,103), (48498,512)] (by decide +kernel)
private theorem r52523 : OptReplay.Span certDb 52523 52524 :=
  OptReplay.advanceRup certDb 52523 [(7408,196), (5397,205), (5403,149), (7369,144), (6089,201), (972,209), (7410,232), (5924,169), (14052,180), (7390,172), (44743,512)] (by decide +kernel)
private theorem r52524 : OptReplay.Span certDb 52524 52525 :=
  OptReplay.advanceRup certDb 52524 [(6091,169), (6093,145), (7390,172), (7369,148), (5410,512)] (by decide +kernel)
private theorem r52525 : OptReplay.Span certDb 52525 52526 :=
  OptReplay.advanceRup certDb 52525 [(52514,480), (198,457), (52471,449), (52275,429), (52278,477), (27675,405), (116,497), (2679,401), (2677,425), (23891,441), (52524,193), (7408,196), (52523,468), (5403,149), (5401,189), (51558,445), (7369,144), (7404,184), (1013,512)] (by decide +kernel)
private theorem r52526 : OptReplay.Span certDb 52526 52527 :=
  OptReplay.advanceRup certDb 52526 [(777,237), (5397,205), (5401,189), (7415,200), (14054,168), (983,512)] (by decide +kernel)
private theorem r52527 : OptReplay.Span certDb 52527 52528 :=
  OptReplay.advanceRup certDb 52527 [(52514,480), (198,457), (204,385), (52471,449), (777,237), (52275,429), (7526,424), (2411,489), (2647,465), (23626,441), (52292,445), (7563,492), (43562,461), (52526,197), (7408,192), (14071,200), (939,512)] (by decide +kernel)
private theorem r52528 : OptReplay.Span certDb 52528 52529 :=
  OptReplay.advanceRup certDb 52528 [(52514,480), (52527,416), (201,433), (52525,512)] (by decide +kernel)
private theorem r52529 : OptReplay.Span certDb 52529 52530 :=
  OptReplay.advanceRup certDb 52529 [(52514,480), (198,457), (60,505), (52471,449), (779,221), (52275,429), (52278,477), (27675,405), (52528,392), (248,473), (369,401), (2678,425), (2680,417), (2104,497), (52524,193), (32145,433), (7408,196), (52523,468), (5403,149), (5402,165), (51558,445), (7369,144), (14047,184), (1013,512)] (by decide +kernel)
private theorem r52530 : OptReplay.Span certDb 52530 52531 :=
  OptReplay.advanceRup certDb 52530 [(40509,255), (45690,223), (7425,512)] (by decide +kernel)
private theorem r52531 : OptReplay.Span certDb 52531 52532 :=
  OptReplay.advanceRup certDb 52531 [(7409,320), (7319,322), (52519,257), (21378,258), (41299,262), (569,355), (52520,379), (7336,358), (7345,382), (383,512)] (by decide +kernel)
private theorem r52532 : OptReplay.Span certDb 52532 52533 :=
  OptReplay.advanceRup certDb 52532 [(21378,258), (41299,262), (631,343), (24431,359), (682,279), (681,295), (7420,336), (7336,354), (7286,274), (7381,288), (569,323), (24540,267), (7502,320), (7460,264), (5054,512)] (by decide +kernel)
private theorem r52533 : OptReplay.Span certDb 52533 52534 :=
  OptReplay.advanceRup certDb 52533 [(22389,507), (777,237), (780,213), (1252,86), (45662,127), (5401,189), (5402,165), (5403,149), (5397,205), (48823,143), (779,221), (778,229), (7396,180), (50031,140), (5408,157), (49303,247), (52530,191), (1246,62), (51872,95), (37145,79), (50344,7), (1255,222), (44239,23), (51345,110), (49853,255), (39232,150), (49854,167), (918,159), (917,199), (35944,103), (25253,71), (52531,326), (52532,256), (49880,377), (52519,321), (7443,382), (7524,378), (7502,322), (52507,263), (52506,259), (7267,512)] (by decide +kernel)
private theorem r52534 : OptReplay.Span certDb 52534 52535 :=
  OptReplay.advanceRup certDb 52534 [(52514,480), (198,457), (204,385), (60,505), (52471,449), (779,221), (778,229), (777,237), (780,213), (52275,429), (52278,477), (27675,405), (52529,224), (907,201), (6000,185), (844,241), (5994,209), (911,161), (5999,193), (912,153), (42507,137), (52522,215), (7408,196), (1252,86), (5397,205), (5403,149), (5402,165), (5401,189), (7415,460), (52472,469), (31451,421), (43562,493), (290,413), (7533,388), (7419,464), (7572,500), (7555,444), (7380,416), (45723,451), (3037,437), (40550,499), (2090,497), (2649,401), (2627,473), (40544,459), (40549,491), (201,433), (2680,393), (23891,441), (49053,123), (7369,144), (22389,507), (1260,106), (7567,482), (35371,129), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (46308,467), (31974,82), (49148,3), (40493,75), (52485,67), (52533,172), (44743,181), (40354,156), (52475,247), (52503,190), (52530,512)] (by decide +kernel)
private theorem r52535 : OptReplay.Span certDb 52535 52536 :=
  OptReplay.advanceRup certDb 52535 [(5512,225), (5530,201), (805,185), (52514,480), (52471,449), (777,237), (52275,429), (41934,441), (2415,489), (2649,465), (2679,417), (52292,445), (7563,492), (7404,188), (43562,461), (5401,197), (14071,512)] (by decide +kernel)
private theorem r52536 : OptReplay.Span certDb 52536 52537 :=
  OptReplay.advanceRup certDb 52536 [(52514,480), (204,385), (52471,449), (52275,429), (52278,477), (27675,405), (5536,145), (5534,169), (52535,401), (7527,464), (7369,148), (2647,425), (5410,173), (7390,512)] (by decide +kernel)
private theorem r52537 : OptReplay.Span certDb 52537 52538 :=
  OptReplay.advanceRup certDb 52537 [(22389,507), (49275,255), (48823,143), (1252,86), (41269,174), (45662,127), (1168,55), (24483,103), (1167,71), (35813,23), (1145,95), (37514,7), (1258,230), (1234,150), (44199,159), (5951,199), (41334,247), (45480,263), (52531,326), (41299,256), (7267,258), (49880,377), (52519,321), (7443,382), (7524,378), (7502,322), (52506,512)] (by decide +kernel)
private theorem r52538 : OptReplay.Span certDb 52538 52539 :=
  OptReplay.advanceRup certDb 52538 [(753,281), (4915,345), (3638,377), (44624,305), (52449,512)] (by decide +kernel)
private theorem r52539 : OptReplay.Span certDb 52539 52540 :=
  OptReplay.advanceRup certDb 52539 [(21385,426), (22389,507), (49275,255), (52495,256), (52479,263), (52519,321), (7267,258), (7502,322), (39819,306), (47059,378), (49317,266), (48154,371), (49329,328), (7522,368), (7342,374), (52538,273), (13996,342), (28567,279), (34628,383), (28356,311), (7443,376), (40282,305), (446,281), (52449,512)] (by decide +kernel)
private theorem r52540 : OptReplay.Span certDb 52540 52541 :=
  OptReplay.advanceRup certDb 52540 [(1249,78), (51591,247), (49928,175), (777,237), (779,221), (39240,223), (50327,238), (860,199), (37191,94), (1147,71), (1148,31), (50445,151), (46560,15), (22389,507), (49275,255), (780,213), (7396,180), (5408,157), (1243,46), (41631,119), (49647,22), (52389,7), (49952,39), (1237,158), (32527,127), (50238,143), (49488,231), (52539,327), (7409,320), (7319,322), (51609,345), (52519,257), (21378,258), (41299,262), (52520,379), (29148,267), (7460,264), (7278,270), (52437,512)] (by decide +kernel)
private theorem r52541 : OptReplay.Span certDb 52541 52542 :=
  OptReplay.advanceRup certDb 52541 [(52275,429), (52278,477), (27675,405), (780,213), (777,237), (778,229), (779,221), (52471,449), (52514,480), (60,505), (204,385), (198,457), (52536,249), (52529,224), (52534,207), (907,201), (6000,185), (844,241), (5994,209), (911,161), (5999,193), (912,153), (42507,137), (49275,255), (7408,196), (5397,205), (5403,149), (5402,165), (5401,189), (7415,460), (1249,78), (45667,63), (52472,469), (31451,421), (43562,493), (290,413), (1246,190), (7533,388), (7419,464), (7572,500), (7555,444), (7380,416), (45723,451), (3037,437), (40550,499), (2090,497), (2649,401), (2627,473), (40544,459), (40549,491), (201,433), (2680,393), (23891,441), (49053,123), (36387,115), (7369,144), (22389,507), (1260,106), (7567,482), (35371,129), (5894,233), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (46308,467), (31974,82), (49148,3), (40493,75), (52485,67), (52457,11), (52537,214), (49928,175), (51591,247), (37191,94), (39240,223), (46560,15), (50445,151), (1148,31), (1147,71), (50327,238), (860,199), (52540,172), (1234,22), (44883,119), (44743,181), (49401,7), (36357,166), (52398,143), (5785,231), (1258,102), (52539,327), (41374,39), (7409,320), (7319,322), (32527,127), (51609,345), (52519,257), (21378,258), (41299,262), (52520,379), (29148,267), (7460,264), (7278,270), (52437,512)] (by decide +kernel)
private theorem r52542 : OptReplay.Span certDb 52542 52543 :=
  OptReplay.advanceRup certDb 52542 [(50237,133), (5696,205), (14006,412), (7415,460), (290,512)] (by decide +kernel)
private theorem r52543 : OptReplay.Span certDb 52543 52544 :=
  OptReplay.advanceRup certDb 52543 [(60,505), (7442,248), (805,185), (806,153), (804,209), (198,457), (204,385), (52275,429), (52278,477), (27675,405), (44676,473), (7369,148), (47012,213), (840,141), (828,237), (52542,173), (7397,188), (7390,424), (5680,221), (5702,165), (2647,465), (2677,417), (2678,393), (7419,468), (46235,389), (51558,445), (13993,128), (14047,192), (41930,512)] (by decide +kernel)
private theorem r52544 : OptReplay.Span certDb 52544 52545 :=
  OptReplay.advanceRup certDb 52544 [(7397,188), (7442,248), (5534,169), (5512,225), (5530,201), (797,241), (805,185), (52275,429), (46235,389), (51558,445), (7534,412), (7563,492), (16702,232), (290,461), (87,501), (5496,193), (52049,128), (7415,204), (14071,196), (48968,165), (52099,180), (5692,512)] (by decide +kernel)
private theorem r52545 : OptReplay.Span certDb 52545 52546 :=
  OptReplay.advanceRup certDb 52545 [(7442,248), (5535,161), (804,209), (52275,429), (52278,477), (27675,405), (7397,188), (52544,469), (7533,388), (7419,212), (45711,421), (5689,165), (7380,512)] (by decide +kernel)
private theorem r52546 : OptReplay.Span certDb 52546 52547 :=
  OptReplay.advanceRup certDb 52546 [(18389,413), (7419,212), (14006,132), (832,221), (39858,164), (5643,189), (52093,512)] (by decide +kernel)
private theorem r52547 : OptReplay.Span certDb 52547 52548 :=
  OptReplay.advanceRup certDb 52547 [(52275,429), (827,229), (52546,468), (46235,389), (51558,445), (7534,412), (7563,492), (7404,188), (27576,437), (87,501), (5650,181), (5651,165), (16686,512)] (by decide +kernel)
private theorem r52548 : OptReplay.Span certDb 52548 52549 :=
  OptReplay.advanceRup certDb 52548 [(52275,429), (46235,389), (51558,445), (7534,412), (7563,492), (7404,188), (27576,437), (87,501), (5668,229), (1004,181), (1008,165), (16686,512)] (by decide +kernel)
private theorem r52549 : OptReplay.Span certDb 52549 52550 :=
  OptReplay.advanceRup certDb 52549 [(52541,253), (60,505), (204,385), (198,457), (7442,248), (804,209), (806,153), (805,185), (797,241), (5530,201), (5512,225), (5536,145), (5535,161), (5534,169), (52543,400), (346,433), (369,393), (41934,441), (2664,449), (2415,489), (2649,465), (2103,497), (2679,417), (52547,237), (52545,172), (52548,469), (18389,413), (7419,212), (14006,132), (964,512)] (by decide +kernel)
private theorem r52550 : OptReplay.Span certDb 52550 52551 :=
  OptReplay.advanceRup certDb 52550 [(5664,205), (5671,133), (7415,460), (14006,412), (290,512)] (by decide +kernel)
private theorem r52551 : OptReplay.Span certDb 52551 52552 :=
  OptReplay.advanceRup certDb 52551 [(370,385), (52549,481), (36556,473), (41934,441), (52541,253), (52275,429), (7442,248), (806,153), (805,185), (5530,201), (5512,225), (5535,161), (5534,169), (7430,228), (827,237), (831,165), (52550,173), (7390,424), (7397,188), (2468,489), (3212,417), (5658,221), (7380,420), (19952,445), (14047,192), (16702,232), (5496,512)] (by decide +kernel)
private theorem r52552 : OptReplay.Span certDb 52552 52553 :=
  OptReplay.advanceRup certDb 52552 [(369,393), (52549,481), (52551,504), (40720,449), (36812,489), (7566,512)] (by decide +kernel)
private theorem r52553 : OptReplay.Span certDb 52553 52554 :=
  OptReplay.advanceRup certDb 52553 [(50041,19), (23550,51), (47561,59), (7287,512)] (by decide +kernel)
private theorem r52554 : OptReplay.Span certDb 52554 52555 :=
  OptReplay.advanceRup certDb 52554 [(36684,361), (4136,369), (7520,362), (7522,370), (3977,512)] (by decide +kernel)
private theorem r52555 : OptReplay.Span certDb 52555 52556 :=
  OptReplay.advanceRup certDb 52555 [(649,339), (7510,336), (32084,329), (28574,345), (52554,265), (7460,266), (7462,280), (51184,299), (5052,305), (21391,512)] (by decide +kernel)
private theorem r52556 : OptReplay.Span certDb 52556 52557 :=
  OptReplay.advanceRup certDb 52556 [(44284,111), (51036,127), (1170,87), (42086,55), (1261,238), (43686,191), (33967,231), (8886,30), (1258,102), (39253,512)] (by decide +kernel)
private theorem r52557 : OptReplay.Span certDb 52557 52558 :=
  OptReplay.advanceRup certDb 52557 [(49928,175), (49275,255), (921,223), (40803,158), (5942,231), (987,191), (44971,512)] (by decide +kernel)
private theorem r52558 : OptReplay.Span certDb 52558 52559 :=
  OptReplay.advanceRup certDb 52558 [(22389,507), (7319,322), (7409,320), (52555,259), (21378,256), (28492,265), (42072,305), (658,337), (27489,377), (7460,266), (21379,306), (38926,379), (25619,512)] (by decide +kernel)
private theorem r52559 : OptReplay.Span certDb 52559 52560 :=
  OptReplay.advanceRup certDb 52559 [(22389,507), (52555,259), (21378,256), (28492,265), (42072,305), (658,337), (27489,377), (7460,266), (21379,306), (38926,379), (25619,512)] (by decide +kernel)
private theorem r52560 : OptReplay.Span certDb 52560 52561 :=
  OptReplay.advanceRup certDb 52560 [(28492,265), (29419,329), (42072,305), (44873,361), (7460,266), (21379,306), (7520,362), (22750,512)] (by decide +kernel)
private theorem r52561 : OptReplay.Span certDb 52561 52562 :=
  OptReplay.advanceRup certDb 52561 [(52560,257), (41299,262), (52415,267), (7460,264), (7278,270), (29417,329), (41704,382), (7416,334), (32220,512)] (by decide +kernel)
private theorem r52562 : OptReplay.Span certDb 52562 52563 :=
  OptReplay.advanceRup certDb 52562 [(52415,267), (7460,264), (7278,270), (52439,512)] (by decide +kernel)
private theorem r52563 : OptReplay.Span certDb 52563 52564 :=
  OptReplay.advanceRup certDb 52563 [(7460,264), (754,281), (25752,305), (24653,273), (38966,361), (21379,306), (7471,312), (7520,362), (49317,379), (24878,355), (31771,283), (25618,339), (7452,258), (40829,299), (7510,336), (21391,328), (48451,512)] (by decide +kernel)
private theorem r52564 : OptReplay.Span certDb 52564 52565 :=
  OptReplay.advanceRup certDb 52564 [(22389,507), (754,281), (25752,305), (24653,273), (48788,377), (38966,361), (21379,306), (7471,312), (7520,362), (25619,378), (22750,328), (38926,336), (48451,512)] (by decide +kernel)
private theorem r52565 : OptReplay.Span certDb 52565 52566 :=
  OptReplay.advanceRup certDb 52565 [(21379,306), (25619,378), (52341,377), (38926,336), (7443,382), (49931,312), (661,297), (4473,361), (7520,362), (41781,339), (20058,283), (38040,291), (47933,367), (7296,294), (14065,318), (20197,310), (696,512)] (by decide +kernel)
private theorem r52566 : OptReplay.Span certDb 52566 52567 :=
  OptReplay.advanceRup certDb 52566 [(22389,507), (52565,304), (35985,377), (36069,337), (36307,371), (7510,338), (14127,346), (606,512)] (by decide +kernel)
private theorem r52567 : OptReplay.Span certDb 52567 52568 :=
  OptReplay.advanceRup certDb 52567 [(49928,175), (49275,255), (22389,507), (1234,22), (49952,39), (1240,166), (47548,15), (52556,71), (52557,199), (52558,326), (52561,321), (7502,322), (52562,256), (52563,266), (52566,329), (31172,377), (7416,334), (7443,382), (36025,375), (7439,368), (36493,353), (23662,337), (7503,360), (7510,338), (38926,379), (4091,297), (5021,299), (645,331), (25619,307), (21413,512)] (by decide +kernel)
private theorem r52568 : OptReplay.Span certDb 52568 52569 :=
  OptReplay.advanceRup certDb 52568 [(47548,15), (49275,255), (7502,322), (7409,326), (52562,256), (52563,266), (52564,265), (52566,329), (7360,270), (7416,334), (46587,295), (505,367), (7296,290), (7339,362), (38303,339), (20473,512)] (by decide +kernel)
private theorem r52569 : OptReplay.Span certDb 52569 52570 :=
  OptReplay.advanceRup certDb 52569 [(49928,175), (5699,181), (931,221), (871,237), (52567,150), (49959,143), (50375,223), (951,199), (50442,102), (50443,39), (1255,94), (48310,22), (47548,15), (36355,111), (52568,320), (52559,323), (52561,327), (7319,70), (51036,127), (1170,87), (39520,512)] (by decide +kernel)
private theorem r52570 : OptReplay.Span certDb 52570 52571 :=
  OptReplay.advanceRup certDb 52570 [(49928,175), (39442,87), (42086,55), (39253,31), (44205,512)] (by decide +kernel)
private theorem r52571 : OptReplay.Span certDb 52571 52572 :=
  OptReplay.advanceRup certDb 52571 [(21378,258), (41299,262), (649,339), (631,343), (7328,512)] (by decide +kernel)
private theorem r52572 : OptReplay.Span certDb 52572 52573 :=
  OptReplay.advanceRup certDb 52572 [(49928,175), (1243,46), (7563,492), (87,501), (1263,114), (52553,2), (37808,67), (26022,83), (50041,19), (32629,402), (49396,467), (49275,255), (5699,181), (39803,165), (52268,141), (7353,132), (52100,157), (931,221), (871,237), (901,229), (961,213), (993,149), (52355,107), (52569,246), (45540,22), (45539,119), (818,223), (822,151), (49021,199), (49047,158), (39442,87), (49952,39), (24876,102), (1255,94), (44934,238), (5576,191), (1240,166), (47548,15), (35101,111), (815,143), (36033,79), (51731,63), (49139,127), (52570,71), (52558,326), (52561,321), (7502,322), (52571,256), (52563,266), (52564,265), (52566,329), (7360,270), (31172,377), (7416,334), (46587,295), (7443,382), (7296,290), (52360,338), (38303,512)] (by decide +kernel)
private theorem r52573 : OptReplay.Span certDb 52573 52574 :=
  OptReplay.advanceRup certDb 52573 [(31172,377), (23662,337), (14127,512)] (by decide +kernel)
private theorem r52574 : OptReplay.Span certDb 52574 52575 :=
  OptReplay.advanceRup certDb 52574 [(606,347), (649,259), (23137,371), (7522,368), (52573,328), (23302,377), (23326,281), (36496,312), (14127,336), (38043,289), (23733,265), (14086,512)] (by decide +kernel)
private theorem r52575 : OptReplay.Span certDb 52575 52576 :=
  OptReplay.advanceRup certDb 52575 [(52574,298), (5021,267), (650,307), (7460,264), (21379,304), (25752,512)] (by decide +kernel)
private theorem r52576 : OptReplay.Span certDb 52576 52577 :=
  OptReplay.advanceRup certDb 52576 [(52571,256), (52575,339), (7510,336), (26552,377), (7443,382), (52360,512)] (by decide +kernel)
private theorem r52577 : OptReplay.Span certDb 52577 52578 :=
  OptReplay.advanceRup certDb 52577 [(547,359), (38692,351), (28468,345), (28492,265), (34562,313), (578,353), (45019,270), (7405,318), (5074,512)] (by decide +kernel)
private theorem r52578 : OptReplay.Span certDb 52578 52579 :=
  OptReplay.advanceRup certDb 52578 [(49928,175), (1243,46), (49275,255), (45540,22), (49021,199), (49047,158), (39442,87), (49952,39), (44934,238), (5576,191), (47548,15), (52576,323), (7502,320), (49316,329), (7416,334), (52577,257), (41299,262), (52415,267), (7278,270), (5074,319), (28024,512)] (by decide +kernel)
private theorem r52579 : OptReplay.Span certDb 52579 52580 :=
  OptReplay.advanceRup certDb 52579 [(505,367), (49928,175), (41299,262), (52415,267), (682,279), (681,295), (7460,264), (34753,374), (40476,271), (7278,14), (50304,289), (46560,95), (7381,166), (1255,222), (37900,23), (6035,151), (1234,512)] (by decide +kernel)
private theorem r52580 : OptReplay.Span certDb 52580 52581 :=
  OptReplay.advanceRup certDb 52580 [(26607,443), (7502,320), (49316,329), (7416,334), (52579,256), (34931,314), (28492,265), (34915,296), (42072,305), (658,337), (27489,377), (7460,266), (21379,306), (38926,379), (26553,299), (5271,259), (47657,512)] (by decide +kernel)
private theorem r52581 : OptReplay.Span certDb 52581 52582 :=
  OptReplay.advanceRup certDb 52581 [(7416,334), (23662,369), (36025,375), (7439,512)] (by decide +kernel)
private theorem r52582 : OptReplay.Span certDb 52582 52583 :=
  OptReplay.advanceRup certDb 52582 [(505,367), (14065,318), (20197,310), (3320,512)] (by decide +kernel)
private theorem r52583 : OptReplay.Span certDb 52583 52584 :=
  OptReplay.advanceRup certDb 52583 [(49928,175), (52582,335), (14065,318), (7435,238), (38466,287), (20197,310), (32478,375), (7377,158), (696,295), (3277,359), (52055,230), (7381,166), (5938,223), (8596,143), (14028,512)] (by decide +kernel)
private theorem r52584 : OptReplay.Span certDb 52584 52585 :=
  OptReplay.advanceRup certDb 52584 [(49928,175), (49275,255), (52575,339), (7510,336), (26552,377), (661,297), (7443,382), (52581,328), (49295,368), (36496,312), (48722,353), (48451,265), (616,345), (36069,305), (38038,289), (49274,281), (4473,361), (52582,335), (52583,366), (504,359), (26669,375), (3251,287), (32517,295), (7377,158), (52055,230), (7381,166), (44934,238), (5938,223), (8596,143), (14028,512)] (by decide +kernel)
private theorem r52585 : OptReplay.Span certDb 52585 52586 :=
  OptReplay.advanceRup certDb 52585 [(26607,443), (49928,175), (1243,46), (36884,425), (52578,247), (52580,322), (52584,257), (21378,258), (41299,262), (52415,267), (52571,86), (690,275), (649,339), (569,355), (7460,264), (1169,79), (47786,290), (7510,336), (32181,306), (20473,363), (48378,379), (35788,512)] (by decide +kernel)
private theorem r52586 : OptReplay.Span certDb 52586 52587 :=
  OptReplay.advanceRup certDb 52586 [(569,355), (32181,306), (38774,371), (37926,299), (7522,368), (41724,329), (497,305), (21391,512)] (by decide +kernel)
private theorem r52587 : OptReplay.Span certDb 52587 52588 :=
  OptReplay.advanceRup certDb 52587 [(21378,258), (45649,451), (36884,425), (52586,323), (7502,320), (49316,329), (4136,369), (49321,306), (7522,370), (48154,267), (4062,299), (21391,304), (23737,313), (40616,281), (7500,314), (14098,346), (4018,512)] (by decide +kernel)
private theorem r52588 : OptReplay.Span certDb 52588 52589 :=
  OptReplay.advanceRup certDb 52588 [(21378,258), (45649,451), (52587,338), (649,323), (7502,320), (49316,329), (4136,369), (49321,306), (7522,370), (483,512)] (by decide +kernel)
private theorem r52589 : OptReplay.Span certDb 52589 52590 :=
  OptReplay.advanceRup certDb 52589 [(49928,175), (49959,151), (1234,22), (49952,39), (1240,166), (825,247), (924,223), (50327,238), (52398,512)] (by decide +kernel)
private theorem r52590 : OptReplay.Span certDb 52590 52591 :=
  OptReplay.advanceRup certDb 52590 [(1255,94), (24611,87), (42663,127), (33822,512)] (by decide +kernel)
private theorem r52591 : OptReplay.Span certDb 52591 52592 :=
  OptReplay.advanceRup certDb 52591 [(39803,165), (52268,141), (7353,132), (901,229), (961,213), (993,149), (52590,222), (52298,238), (5776,231), (50375,151), (1258,102), (1234,22), (48877,15), (52556,512)] (by decide +kernel)
private theorem r52592 : OptReplay.Span certDb 52592 52593 :=
  OptReplay.advanceRup certDb 52592 [(49928,175), (1243,46), (39803,165), (52268,141), (7353,132), (901,229), (961,213), (993,149), (52591,246), (45540,22), (45539,119), (49952,39), (41960,127), (24876,102), (52570,512)] (by decide +kernel)
private theorem r52593 : OptReplay.Span certDb 52593 52594 :=
  OptReplay.advanceRup certDb 52593 [(21378,258), (52408,264), (649,339), (52588,337), (7510,512)] (by decide +kernel)
private theorem r52594 : OptReplay.Span certDb 52594 52595 :=
  OptReplay.advanceRup certDb 52594 [(7563,492), (87,501), (1263,114), (52553,2), (37808,67), (36884,425), (7390,168), (971,209), (39803,165), (52268,141), (7353,132), (961,213), (7419,468), (45649,451), (22389,507), (21382,482), (32629,402), (52412,11), (26022,83), (50041,19), (49396,467), (49275,255), (1010,185), (7404,188), (5699,181), (52100,157), (931,221), (871,237), (901,229), (993,149), (1020,161), (983,201), (49928,175), (1243,46), (52572,490), (26607,443), (2336,419), (52585,327), (52589,143), (41292,166), (52592,71), (7319,322), (52593,256), (52575,339), (7510,336), (658,321), (7409,198), (49021,247), (951,151), (52557,512)] (by decide +kernel)
private theorem r52595 : OptReplay.Span certDb 52595 52596 :=
  OptReplay.advanceRup certDb 52595 [(1252,86), (45662,127), (41269,174), (48823,143), (38791,15), (1170,23), (44598,103), (24611,95), (1234,150), (45540,247), (1258,230), (1255,222), (8882,158), (47596,119), (16464,238), (5805,512)] (by decide +kernel)
private theorem r52596 : OptReplay.Span certDb 52596 52597 :=
  OptReplay.advanceRup certDb 52596 [(7353,132), (961,213), (1252,86), (48823,143), (931,221), (871,237), (901,229), (993,149), (51869,190), (52302,166), (922,512)] (by decide +kernel)
private theorem r52597 : OptReplay.Span certDb 52597 52598 :=
  OptReplay.advanceRup certDb 52597 [(7353,132), (993,149), (961,213), (901,229), (871,237), (931,221), (52595,71), (1252,86), (45662,127), (50033,79), (49275,255), (7425,222), (52596,238), (41099,167), (52305,111), (1240,38), (7321,102), (34845,47), (50334,512)] (by decide +kernel)
private theorem r52598 : OptReplay.Span certDb 52598 52599 :=
  OptReplay.advanceRup certDb 52598 [(931,221), (871,237), (7353,132), (901,229), (961,213), (993,149), (1252,86), (41269,174), (52597,246), (45540,22), (38784,239), (35467,111), (1261,512)] (by decide +kernel)
private theorem r52599 : OptReplay.Span certDb 52599 52600 :=
  OptReplay.advanceRup certDb 52599 [(22389,507), (36884,425), (7390,168), (971,209), (39803,165), (52268,141), (7353,132), (961,213), (7419,468), (46235,389), (7534,412), (52377,411), (21382,482), (45649,451), (32629,402), (49396,467), (21385,426), (52278,477), (27576,437), (290,461), (7563,492), (87,501), (48397,27), (1010,185), (7404,188), (5699,181), (52100,157), (52598,214), (1248,74), (901,229), (7430,224), (5893,233), (1263,114), (52594,34), (52405,512)] (by decide +kernel)
private theorem r52600 : OptReplay.Span certDb 52600 52601 :=
  OptReplay.advanceRup certDb 52600 [(45540,22), (39442,512)] (by decide +kernel)
private theorem r52601 : OptReplay.Span certDb 52601 52602 :=
  OptReplay.advanceRup certDb 52601 [(505,367), (36312,287), (7339,362), (7291,282), (44596,306), (44662,512)] (by decide +kernel)
private theorem r52602 : OptReplay.Span certDb 52602 52603 :=
  OptReplay.advanceRup certDb 52602 [(21378,258), (41299,262), (649,339), (681,295), (7510,336), (52601,335), (7416,328), (41724,369), (656,297), (7439,374), (41297,270), (40476,512)] (by decide +kernel)
private theorem r52603 : OptReplay.Span certDb 52603 52604 :=
  OptReplay.advanceRup certDb 52603 [(49928,175), (52602,256), (52479,263), (52563,266), (7267,258), (52564,265), (4411,363), (42251,371), (7360,270), (7339,366), (7342,374), (32522,512)] (by decide +kernel)
private theorem r52604 : OptReplay.Span certDb 52604 52605 :=
  OptReplay.advanceRup certDb 52604 [(49928,175), (41292,166), (5785,231), (49275,255), (52603,323), (7502,320), (52560,257), (49316,329), (41299,262), (52494,376), (32268,345), (52459,271), (52490,382), (45477,512)] (by decide +kernel)
private theorem r52605 : OptReplay.Span certDb 52605 52606 :=
  OptReplay.advanceRup certDb 52605 [(7360,264), (7278,266), (36684,361), (4411,363), (7520,512)] (by decide +kernel)
private theorem r52606 : OptReplay.Span certDb 52606 52607 :=
  OptReplay.advanceRup certDb 52606 [(49275,255), (52604,327), (7319,322), (7409,320), (52560,257), (49316,329), (21378,258), (41299,262), (7416,334), (649,339), (7510,336), (28574,345), (52605,270), (32220,383), (52459,377), (7443,512)] (by decide +kernel)
private theorem r52607 : OptReplay.Span certDb 52607 52608 :=
  OptReplay.advanceRup certDb 52607 [(7319,322), (7409,320), (52560,257), (49316,329), (21378,258), (7416,334), (52605,270), (25333,311), (33499,287), (7312,306), (7291,282), (44662,512)] (by decide +kernel)
private theorem r52608 : OptReplay.Span certDb 52608 52609 :=
  OptReplay.advanceRup certDb 52608 [(26561,7), (1172,55), (49928,175), (49275,255), (36784,39), (35467,111), (47548,15), (39539,31), (38292,94), (1261,238), (1237,158), (50724,223), (52351,199), (52606,191), (37320,150), (50006,231), (52607,326), (52603,323), (7502,320), (52560,257), (49316,329), (41299,262), (7416,334), (682,279), (52494,376), (505,367), (32268,345), (52490,382), (34753,374), (40423,512)] (by decide +kernel)
private theorem r52609 : OptReplay.Span certDb 52609 52610 :=
  OptReplay.advanceRup certDb 52609 [(49928,175), (1243,46), (45662,127), (47595,119), (52600,247), (52608,23), (1234,150), (50375,223), (48998,238), (7368,158), (48744,512)] (by decide +kernel)
private theorem r52610 : OptReplay.Span certDb 52610 52611 :=
  OptReplay.advanceRup certDb 52610 [(1234,150), (7272,6), (48998,238), (50442,102), (35055,126), (34721,512)] (by decide +kernel)
private theorem r52611 : OptReplay.Span certDb 52611 52612 :=
  OptReplay.advanceRup certDb 52611 [(49928,175), (41292,166), (49275,255), (822,247), (50375,223), (951,199), (50006,231), (50442,102), (35055,126), (6114,191), (52015,79), (1255,94), (36355,111), (47663,7), (40326,119), (1055,31), (42005,55), (52607,326), (52603,323), (7502,320), (52560,257), (49316,329), (41299,262), (7416,334), (682,279), (52494,376), (505,367), (32268,345), (52490,382), (34753,374), (40423,512)] (by decide +kernel)
private theorem r52612 : OptReplay.Span certDb 52612 52613 :=
  OptReplay.advanceRup certDb 52612 [(49255,39), (47548,15), (49928,175), (41292,166), (1051,111), (19062,63), (40003,7), (48139,119), (41829,55), (50071,102), (23783,79), (31786,94), (33493,31), (49067,247), (49675,190), (1237,158), (52557,199), (922,223), (52606,512)] (by decide +kernel)
private theorem r52613 : OptReplay.Span certDb 52613 52614 :=
  OptReplay.advanceRup certDb 52613 [(7319,322), (7409,320), (52560,257), (49316,329), (21378,258), (41299,262), (7416,334), (649,339), (52605,270), (7328,342), (44712,512)] (by decide +kernel)
private theorem r52614 : OptReplay.Span certDb 52614 52615 :=
  OptReplay.advanceRup certDb 52614 [(7328,338), (649,259), (606,347), (7267,262), (38693,283), (681,295), (27365,287), (7291,512)] (by decide +kernel)
private theorem r52615 : OptReplay.Span certDb 52615 52616 :=
  OptReplay.advanceRup certDb 52615 [(52614,342), (631,263), (40454,287), (7267,258), (7291,282), (751,512)] (by decide +kernel)
private theorem r52616 : OptReplay.Span certDb 52616 52617 :=
  OptReplay.advanceRup certDb 52616 [(52571,256), (52563,266), (52564,265), (7360,270), (52615,512)] (by decide +kernel)
private theorem r52617 : OptReplay.Span certDb 52617 52618 :=
  OptReplay.advanceRup certDb 52617 [(52616,323), (7502,320), (52560,257), (49316,329), (21378,258), (41299,262), (7416,334), (682,279), (36312,287), (505,367), (7291,282), (34753,374), (751,267), (40476,271), (7278,512)] (by decide +kernel)
private theorem r52618 : OptReplay.Span certDb 52618 52619 :=
  OptReplay.advanceRup certDb 52618 [(49275,255), (52560,257), (49316,329), (21378,258), (41299,262), (7416,334), (631,343), (682,279), (52494,376), (36312,287), (505,367), (7328,338), (44131,303), (7339,362), (34753,374), (52345,331), (13977,306), (40476,271), (48399,267), (7278,512)] (by decide +kernel)
private theorem r52619 : OptReplay.Span certDb 52619 52620 :=
  OptReplay.advanceRup certDb 52619 [(631,343), (729,303), (40476,375), (7328,338), (38636,299), (7342,370), (23137,512)] (by decide +kernel)
private theorem r52620 : OptReplay.Span certDb 52620 52621 :=
  OptReplay.advanceRup certDb 52620 [(49928,175), (49275,255), (52351,199), (52613,326), (52617,30), (42093,55), (52618,321), (7502,322), (52571,256), (52563,266), (52564,265), (7360,270), (52619,263), (7267,258), (649,339), (29148,378), (52341,377), (7443,382), (52360,512)] (by decide +kernel)
private theorem r52621 : OptReplay.Span certDb 52621 52622 :=
  OptReplay.advanceRup certDb 52621 [(52571,256), (52563,266), (52564,265), (7360,270), (52619,263), (7267,258), (649,339), (29148,378), (52341,377), (7443,382), (52360,512)] (by decide +kernel)
private theorem r52622 : OptReplay.Span certDb 52622 52623 :=
  OptReplay.advanceRup certDb 52622 [(49928,175), (1243,46), (49255,39), (52610,22), (47548,15), (41292,166), (49275,255), (52611,151), (52612,127), (43686,191), (41280,158), (51731,63), (34156,231), (7300,94), (1258,102), (52008,79), (52389,7), (49843,119), (35101,111), (52620,222), (916,199), (52613,326), (52617,30), (42093,55), (52621,323), (7502,320), (52560,257), (49316,329), (21378,258), (41299,262), (7416,334), (631,343), (682,279), (36312,287), (44131,303), (505,367), (7328,338), (38636,299), (7339,362), (34753,374), (4390,315), (40476,271), (41376,267), (7278,512)] (by decide +kernel)
private theorem r52623 : OptReplay.Span certDb 52623 52624 :=
  OptReplay.advanceRup certDb 52623 [(7353,132), (1261,110), (52298,223), (52297,512)] (by decide +kernel)
private theorem r52624 : OptReplay.Span certDb 52624 52625 :=
  OptReplay.advanceRup certDb 52624 [(41993,83), (7404,188), (52294,43), (7279,18), (52622,2), (48709,512)] (by decide +kernel)
private theorem r52625 : OptReplay.Span certDb 52625 52626 :=
  OptReplay.advanceRup certDb 52625 [(47548,15), (49275,255), (52561,321), (7502,322), (52571,256), (52563,266), (52564,265), (52566,329), (7360,270), (7416,334), (46590,343), (46587,295), (7328,338), (7296,290), (38303,512)] (by decide +kernel)
private theorem r52626 : OptReplay.Span certDb 52626 52627 :=
  OptReplay.advanceRup certDb 52626 [(49021,247), (951,151), (52557,512)] (by decide +kernel)
private theorem r52627 : OptReplay.Span certDb 52627 52628 :=
  OptReplay.advanceRup certDb 52627 [(22389,507), (21382,482), (45649,451), (32629,402), (49396,467), (21385,426), (50041,19), (52405,35), (52625,512)] (by decide +kernel)
private theorem r52628 : OptReplay.Span certDb 52628 52629 :=
  OptReplay.advanceRup certDb 52628 [(1245,58), (17892,11), (41993,83), (22389,507), (21382,482), (45649,451), (32629,402), (49396,467), (49928,175), (41292,166), (52626,199), (1243,46), (7563,492), (7419,468), (49255,39), (52610,22), (47548,15), (52613,326), (52627,115), (7279,18), (52624,50), (1209,512)] (by decide +kernel)
private theorem r52629 : OptReplay.Span certDb 52629 52630 :=
  OptReplay.advanceRup certDb 52629 [(7279,18), (48709,3), (1209,51), (52609,512)] (by decide +kernel)
private theorem r52630 : OptReplay.Span certDb 52630 52631 :=
  OptReplay.advanceRup certDb 52630 [(36784,39), (35467,111), (52568,512)] (by decide +kernel)
private theorem r52631 : OptReplay.Span certDb 52631 52632 :=
  OptReplay.advanceRup certDb 52631 [(1234,150), (38423,103), (50442,512)] (by decide +kernel)
private theorem r52632 : OptReplay.Span certDb 52632 52633 :=
  OptReplay.advanceRup certDb 52632 [(6450,123), (1206,43), (28387,512)] (by decide +kernel)
private theorem r52633 : OptReplay.Span certDb 52633 52634 :=
  OptReplay.advanceRup certDb 52633 [(1172,55), (49928,175), (52631,22), (36784,39), (52630,320), (39539,31), (52561,327), (52607,512)] (by decide +kernel)
private theorem r52634 : OptReplay.Span certDb 52634 52635 :=
  OptReplay.advanceRup certDb 52634 [(27828,491), (25258,443), (1245,58), (17892,11), (41993,83), (22389,507), (21382,482), (45649,451), (32629,402), (49396,467), (21385,426), (49928,175), (41292,166), (52626,199), (1243,46), (7563,492), (7419,468), (52628,86), (1169,79), (1172,55), (47595,119), (52600,247), (52629,114), (50041,19), (52405,35), (52553,2), (52632,51), (52633,14), (46560,95), (38968,111), (1216,39), (31019,102), (47548,23), (33776,30), (35279,512)] (by decide +kernel)
private theorem r52635 : OptReplay.Span certDb 52635 52636 :=
  OptReplay.advanceRup certDb 52635 [(52268,141), (39803,165), (7353,132), (993,149), (961,213), (901,229), (36884,425), (7390,168), (1010,185), (7404,188), (871,237), (931,221), (5699,181), (52100,157), (49275,255), (52598,214), (52623,238), (49928,175), (1243,46), (52589,143), (41292,166), (52592,71), (22389,507), (971,209), (7419,468), (46235,389), (7534,412), (52377,411), (21382,482), (45649,451), (290,461), (1248,74), (7563,492), (87,501), (27576,437), (7430,224), (5893,233), (1020,161), (983,201), (52278,477), (32629,402), (48397,27), (52599,498), (25258,443), (27828,491), (1245,58), (52355,107), (17892,11), (41993,83), (52634,66), (37808,3), (6444,123), (1158,91), (52198,19), (47561,115), (7329,512)] (by decide +kernel)
private theorem r52636 : OptReplay.Span certDb 52636 52637 :=
  OptReplay.advanceRup certDb 52636 [(46540,466), (2338,491), (35697,499), (2590,419), (36554,512)] (by decide +kernel)
private theorem r52637 : OptReplay.Span certDb 52637 52638 :=
  OptReplay.advanceRup certDb 52637 [(45001,255), (49928,175), (45814,151), (915,223), (52623,238), (1243,46), (1234,22), (1255,94), (5808,191), (33742,231), (51731,63), (37320,87), (36033,79), (1258,102), (43689,126), (1046,119), (49675,512)] (by decide +kernel)
private theorem r52638 : OptReplay.Span certDb 52638 52639 :=
  OptReplay.advanceRup certDb 52638 [(52552,456), (2145,497), (2444,489), (2951,465), (3077,449), (36884,425), (370,385), (52549,481), (36556,473), (41934,441), (369,393), (346,433), (52541,253), (52275,429), (52278,477), (27675,405), (7390,168), (971,209), (6091,193), (5534,249), (983,201), (1010,185), (5749,241), (6096,153), (7408,196), (52268,141), (39803,165), (7353,132), (993,149), (961,213), (901,229), (7419,468), (7430,224), (46235,389), (51558,445), (42507,137), (5893,233), (7534,412), (7563,492), (7555,420), (52382,459), (7404,188), (49280,129), (290,461), (52377,411), (87,501), (22389,507), (871,237), (931,221), (5699,181), (52100,157), (16719,204), (52375,474), (21382,482), (52636,395), (52635,206), (49303,247), (52637,215), (52530,191), (37318,238), (52175,174), (858,512)] (by decide +kernel)
private theorem r52639 : OptReplay.Span certDb 52639 52640 :=
  OptReplay.advanceRup certDb 52639 [(7408,196), (45711,389), (31451,461), (19952,445), (7346,132), (7404,188), (5671,229), (47770,237), (6164,205), (16719,512)] (by decide +kernel)
private theorem r52640 : OptReplay.Span certDb 52640 52641 :=
  OptReplay.advanceRup certDb 52640 [(7408,196), (52275,429), (52278,477), (52049,233), (7410,224), (6000,185), (911,161), (7348,168), (52639,421), (7555,444), (51558,469), (26043,493), (45661,512)] (by decide +kernel)
private theorem r52641 : OptReplay.Span certDb 52641 52642 :=
  OptReplay.advanceRup certDb 52641 [(49280,248), (47773,512)] (by decide +kernel)
private theorem r52642 : OptReplay.Span certDb 52642 52643 :=
  OptReplay.advanceRup certDb 52642 [(5512,225), (5536,145), (7430,228), (36811,213), (901,133), (14004,512)] (by decide +kernel)
private theorem r52643 : OptReplay.Span certDb 52643 52644 :=
  OptReplay.advanceRup certDb 52643 [(827,237), (5666,189), (36811,213), (901,133), (14054,168), (14004,144), (35380,512)] (by decide +kernel)
private theorem r52644 : OptReplay.Span certDb 52644 52645 :=
  OptReplay.advanceRup certDb 52644 [(5688,189), (5691,165), (39858,237), (14054,512)] (by decide +kernel)
private theorem r52645 : OptReplay.Span certDb 52645 52646 :=
  OptReplay.advanceRup certDb 52645 [(52638,172), (52552,456), (2145,497), (2444,489), (2951,465), (3077,449), (36884,425), (41934,441), (370,385), (52549,481), (52541,253), (52275,429), (52278,477), (27675,405), (7408,196), (52274,201), (52640,128), (52641,232), (52642,249), (52643,229), (7430,224), (6000,185), (5994,209), (5893,169), (35371,145), (52644,213), (7419,468), (14004,132), (51558,445), (7404,188), (6164,205), (35014,157), (40354,512)] (by decide +kernel)
private theorem r52646 : OptReplay.Span certDb 52646 52647 :=
  OptReplay.advanceRup certDb 52646 [(52638,172), (52552,456), (2444,489), (41934,441), (52549,481), (52275,429), (52645,192), (943,161), (5999,225), (6091,169), (7430,228), (7348,128), (827,237), (5668,189), (51560,249), (14054,512)] (by decide +kernel)
private theorem r52647 : OptReplay.Span certDb 52647 52648 :=
  OptReplay.advanceRup certDb 52647 [(52549,481), (52275,429), (52278,477), (27675,405), (370,385), (52552,456), (2951,465), (52638,172), (52646,136), (42507,225), (35116,145), (7430,228), (5671,133), (5662,213), (14004,192), (938,209), (23759,129), (7419,468), (7346,388), (46235,512)] (by decide +kernel)
private theorem r52648 : OptReplay.Span certDb 52648 52649 :=
  OptReplay.advanceRup certDb 52648 [(7346,388), (45711,421), (46235,469), (368,413), (46013,460), (41723,493), (3037,437), (7380,416), (7419,464), (49075,449), (51645,457), (16721,512)] (by decide +kernel)
private theorem r52649 : OptReplay.Span certDb 52649 52650 :=
  OptReplay.advanceRup certDb 52649 [(24397,505), (52275,429), (2972,433), (24159,488), (36637,457), (2434,441), (43567,468), (7404,444), (51558,512)] (by decide +kernel)
private theorem r52650 : OptReplay.Span certDb 52650 52651 :=
  OptReplay.advanceRup certDb 52650 [(52549,481), (5999,225), (7430,228), (831,165), (52647,401), (52275,429), (52278,477), (27675,405), (6093,145), (7369,148), (49868,172), (5670,189), (47058,133), (5672,157), (5667,197), (5665,205), (840,141), (47012,213), (830,181), (827,237), (6092,153), (6091,169), (943,161), (942,185), (938,209), (939,201), (52541,253), (52049,233), (52648,384), (371,393), (52649,465), (7419,468), (46235,389), (51558,445), (7534,412), (13993,416), (7404,440), (290,461), (33529,449), (44114,512)] (by decide +kernel)
private theorem r52651 : OptReplay.Span certDb 52651 52652 :=
  OptReplay.advanceRup certDb 52651 [(52647,401), (52549,481), (52541,253), (52275,429), (52278,477), (27675,405), (938,209), (942,185), (5999,225), (6091,169), (6093,145), (7430,228), (7369,148), (827,237), (830,181), (5665,205), (5670,189), (52650,128), (41930,249), (7442,504), (68,441), (7404,444), (14054,488), (51558,469), (1656,457), (1662,433), (14052,512)] (by decide +kernel)
private theorem r52652 : OptReplay.Span certDb 52652 52653 :=
  OptReplay.advanceRup certDb 52652 [(18389,413), (7419,464), (14006,384), (278,512)] (by decide +kernel)
private theorem r52653 : OptReplay.Span certDb 52653 52654 :=
  OptReplay.advanceRup certDb 52653 [(52549,481), (7430,228), (52651,193), (52647,401), (52541,253), (52275,429), (52278,477), (27675,405), (7369,148), (47012,213), (5665,205), (5667,197), (47058,133), (5670,189), (7408,448), (44009,505), (7442,248), (804,209), (806,153), (805,185), (5530,201), (52652,468), (46235,389), (51558,445), (7534,412), (7404,440), (290,461), (3067,457), (7415,512)] (by decide +kernel)
private theorem r52654 : OptReplay.Span certDb 52654 52655 :=
  OptReplay.advanceRup certDb 52654 [(68,441), (831,165), (7404,188), (5668,173), (5658,221), (7390,424), (46740,512)] (by decide +kernel)
private theorem r52655 : OptReplay.Span certDb 52655 52656 :=
  OptReplay.advanceRup certDb 52655 [(52653,144), (6098,161), (972,209), (1013,185), (6089,201), (52549,481), (7430,228), (830,181), (831,165), (52651,193), (52647,401), (52541,253), (52275,429), (52641,232), (41913,249), (35380,169), (7442,504), (24397,385), (52654,444), (51558,469), (19952,421), (7380,416), (1749,425), (1736,449), (1753,393), (47651,457), (7390,172), (7527,464), (31369,433), (5664,205), (14052,512)] (by decide +kernel)
private theorem r52656 : OptReplay.Span certDb 52656 52657 :=
  OptReplay.advanceRup certDb 52656 [(52653,144), (6089,201), (852,241), (6098,161), (52655,129), (21809,232), (52049,512)] (by decide +kernel)
private theorem r52657 : OptReplay.Span certDb 52657 52658 :=
  OptReplay.advanceRup certDb 52657 [(45880,247), (42061,223), (36486,191), (1255,94), (1246,62), (37117,512)] (by decide +kernel)
private theorem r52658 : OptReplay.Span certDb 52658 52659 :=
  OptReplay.advanceRup certDb 52658 [(52657,239), (1261,110), (35467,23), (1246,62), (37117,95), (47013,119), (1255,222), (49853,255), (33863,247), (49854,167), (47710,103), (16464,14), (1240,38), (21520,512)] (by decide +kernel)
private theorem r52659 : OptReplay.Span certDb 52659 52660 :=
  OptReplay.advanceRup certDb 52659 [(48823,143), (1252,86), (52658,190), (43577,247), (52530,512)] (by decide +kernel)
private theorem r52660 : OptReplay.Span certDb 52660 52661 :=
  OptReplay.advanceRup certDb 52660 [(7366,156), (831,165), (827,237), (52659,214), (45814,151), (915,223), (46758,238), (1255,94), (5808,191), (52657,87), (41929,166), (45677,512)] (by decide +kernel)
private theorem r52661 : OptReplay.Span certDb 52661 52662 :=
  OptReplay.advanceRup certDb 52661 [(21378,258), (41299,262), (51184,299), (729,303), (7305,512)] (by decide +kernel)
private theorem r52662 : OptReplay.Span certDb 52662 52663 :=
  OptReplay.advanceRup certDb 52662 [(7360,264), (7278,266), (28492,257), (29417,329), (21378,258), (7508,330), (29148,378), (3594,512)] (by decide +kernel)
private theorem r52663 : OptReplay.Span certDb 52663 52664 :=
  OptReplay.advanceRup certDb 52663 [(29419,329), (34562,313), (7416,334), (7405,318), (5074,512)] (by decide +kernel)
private theorem r52664 : OptReplay.Span certDb 52664 52665 :=
  OptReplay.advanceRup certDb 52664 [(7460,264), (25752,305), (38966,361), (21379,306), (24878,355), (45751,331), (14123,512)] (by decide +kernel)
private theorem r52665 : OptReplay.Span certDb 52665 52666 :=
  OptReplay.advanceRup certDb 52665 [(21378,258), (41299,262), (52661,267), (569,355), (7460,264), (7336,358), (29417,329), (46466,342), (7416,334), (44712,512)] (by decide +kernel)
private theorem r52666 : OptReplay.Span certDb 52666 52667 :=
  OptReplay.advanceRup certDb 52666 [(49316,329), (28492,265), (42072,305), (34562,313), (7508,330), (7460,266), (21379,306), (7500,314), (32336,512)] (by decide +kernel)
private theorem r52667 : OptReplay.Span certDb 52667 52668 :=
  OptReplay.advanceRup certDb 52667 [(7508,330), (7416,334), (565,355), (547,359), (7336,512)] (by decide +kernel)
private theorem r52668 : OptReplay.Span certDb 52668 52669 :=
  OptReplay.advanceRup certDb 52668 [(565,355), (607,347), (7336,358), (7333,350), (39423,383), (22897,512)] (by decide +kernel)
private theorem r52669 : OptReplay.Span certDb 52669 52670 :=
  OptReplay.advanceRup certDb 52669 [(7502,322), (7409,326), (569,355), (24431,359), (7336,512)] (by decide +kernel)
private theorem r52670 : OptReplay.Span certDb 52670 52671 :=
  OptReplay.advanceRup certDb 52670 [(21378,258), (41299,262), (52669,512)] (by decide +kernel)
private theorem r52671 : OptReplay.Span certDb 52671 52672 :=
  OptReplay.advanceRup certDb 52671 [(46595,395), (52666,442), (28492,265), (29419,329), (42072,305), (693,289), (2617,419), (7460,266), (7508,330), (21379,306), (673,299), (5161,259), (19550,512)] (by decide +kernel)
private theorem r52672 : OptReplay.Span certDb 52672 52673 :=
  OptReplay.advanceRup certDb 52672 [(24540,275), (41378,339), (3594,379), (29172,355), (29148,323), (7336,358), (7319,326), (24431,512)] (by decide +kernel)
private theorem r52673 : OptReplay.Span certDb 52673 52674 :=
  OptReplay.advanceRup certDb 52673 [(49111,71), (49401,7), (35813,87), (46560,15), (6716,111), (50119,63), (1148,31), (7278,270), (38662,38), (49255,47), (50973,207), (7416,334), (44712,343), (32220,383), (28691,359), (41704,327), (7336,354), (7319,322), (569,512)] (by decide +kernel)
private theorem r52674 : OptReplay.Span certDb 52674 52675 :=
  OptReplay.advanceRup certDb 52674 [(18505,99), (729,303), (41704,327), (7319,322), (569,355), (527,363), (31839,314), (607,347), (7336,358), (5136,299), (46466,342), (7305,42), (41997,351), (35313,91), (7333,512)] (by decide +kernel)
private theorem r52675 : OptReplay.Span certDb 52675 52676 :=
  OptReplay.advanceRup certDb 52675 [(49111,71), (35813,87), (49401,7), (32408,38), (49255,47), (7330,126), (45665,111), (7156,55), (6316,63), (42591,174), (44193,207), (49928,215), (33032,512)] (by decide +kernel)
private theorem r52676 : OptReplay.Span certDb 52676 52677 :=
  OptReplay.advanceRup certDb 52676 [(18505,99), (35813,87), (49401,7), (49111,71), (52673,95), (7330,126), (32408,38), (45665,111), (49255,47), (35812,31), (52675,15), (7278,270), (52674,382), (32220,335), (383,359), (38663,512)] (by decide +kernel)
private theorem r52677 : OptReplay.Span certDb 52677 52678 :=
  OptReplay.advanceRup certDb 52677 [(23484,47), (18505,99), (44369,19), (49193,86), (7070,15), (42189,71), (7278,270), (755,279), (52674,382), (7286,274), (383,359), (5165,299), (7336,354), (42030,512)] (by decide +kernel)
private theorem r52678 : OptReplay.Span certDb 52678 52679 :=
  OptReplay.advanceRup certDb 52678 [(34459,149), (33772,237), (33482,221), (1234,150), (1255,222), (34460,512)] (by decide +kernel)
private theorem r52679 : OptReplay.Span certDb 52679 52680 :=
  OptReplay.advanceRup certDb 52679 [(23484,47), (36206,7), (52677,39), (7271,14), (7299,54), (38944,31), (43588,111), (1168,87), (52678,512)] (by decide +kernel)
private theorem r52680 : OptReplay.Span certDb 52680 52681 :=
  OptReplay.advanceRup certDb 52680 [(52676,23), (23484,47), (52679,94), (40008,127), (1145,87), (1148,31), (22562,39), (35103,212), (959,173), (48607,175), (1243,512)] (by decide +kernel)
private theorem r52681 : OptReplay.Span certDb 52681 52682 :=
  OptReplay.advanceRup certDb 52681 [(46560,15), (7278,270), (7281,110), (755,279), (46559,71), (7286,274), (690,323), (5165,299), (7319,326), (42030,355), (24431,359), (7336,512)] (by decide +kernel)
private theorem r52682 : OptReplay.Span certDb 52682 52683 :=
  OptReplay.advanceRup certDb 52682 [(52681,95), (49950,127), (7330,86), (48763,7), (7278,270), (755,279), (7286,274), (690,323), (5165,299), (42030,355), (7336,358), (24431,327), (7319,70), (6728,47), (6727,55), (33862,512)] (by decide +kernel)
private theorem r52683 : OptReplay.Span certDb 52683 52684 :=
  OptReplay.advanceRup certDb 52683 [(52681,95), (48763,7), (49950,127), (7330,86), (7273,30), (39539,38), (52682,14), (38968,47), (38699,71), (21520,63), (34737,55), (42103,157), (33454,207), (34236,149), (33393,221), (1234,150), (34465,247), (45480,191), (34230,239), (1246,188), (8889,172), (33323,181), (51869,197), (1008,165), (7408,448), (7380,416), (1736,512)] (by decide +kernel)
private theorem r52684 : OptReplay.Span certDb 52684 52685 :=
  OptReplay.advanceRup certDb 52684 [(52681,95), (52683,111), (7281,14), (7321,70), (38791,87), (34975,39), (34277,31), (52678,512)] (by decide +kernel)
private theorem r52685 : OptReplay.Span certDb 52685 52686 :=
  OptReplay.advanceRup certDb 52685 [(1258,230), (18505,99), (44369,19), (7508,330), (52680,79), (52684,22), (35810,39), (7299,54), (26757,63), (50071,127), (24876,47), (42086,71), (27462,87), (42093,31), (7309,110), (42139,221), (7273,6), (35103,212), (39566,158), (47012,149), (959,173), (5685,157), (34173,151), (45797,223), (1243,174), (36057,512)] (by decide +kernel)
private theorem r52686 : OptReplay.Span certDb 52686 52687 :=
  OptReplay.advanceRup certDb 52686 [(1258,230), (35467,87), (44284,71), (40357,31), (45665,127), (7273,6), (42192,39), (7330,94), (49401,79), (23809,47), (39566,158), (42139,221), (35103,212), (47012,149), (959,173), (5685,157), (34173,151), (1243,174), (50333,223), (36057,512)] (by decide +kernel)
private theorem r52687 : OptReplay.Span certDb 52687 52688 :=
  OptReplay.advanceRup certDb 52687 [(7299,54), (24102,512)] (by decide +kernel)
private theorem r52688 : OptReplay.Span certDb 52688 52689 :=
  OptReplay.advanceRup certDb 52688 [(24397,385), (7419,464), (1252,214), (1715,449), (1723,393), (49928,175), (42307,199), (52670,320), (7460,264), (29417,512)] (by decide +kernel)
private theorem r52689 : OptReplay.Span certDb 52689 52690 :=
  OptReplay.advanceRup certDb 52689 [(35813,87), (52687,38), (49952,47), (35812,31), (52688,212), (959,173), (5641,237), (5685,157), (1243,174), (1261,238), (1237,158), (5790,512)] (by decide +kernel)
private theorem r52690 : OptReplay.Span certDb 52690 52691 :=
  OptReplay.advanceRup certDb 52690 [(52689,79), (35810,39), (49400,7), (7321,70), (26757,63), (50071,127), (24876,47), (7271,14), (46556,512)] (by decide +kernel)
private theorem r52691 : OptReplay.Span certDb 52691 52692 :=
  OptReplay.advanceRup certDb 52691 [(1258,230), (52686,111), (52690,512)] (by decide +kernel)
private theorem r52692 : OptReplay.Span certDb 52692 52693 :=
  OptReplay.advanceRup certDb 52692 [(7281,14), (46560,95), (7321,70), (38791,87), (34975,39), (34277,31), (52678,512)] (by decide +kernel)
private theorem r52693 : OptReplay.Span certDb 52693 52694 :=
  OptReplay.advanceRup certDb 52693 [(7281,14), (46560,95), (17282,7), (52692,78), (38944,31), (7273,126), (37950,87), (50068,39), (52678,512)] (by decide +kernel)
private theorem r52694 : OptReplay.Span certDb 52694 52695 :=
  OptReplay.advanceRup certDb 52694 [(43588,15), (1108,71), (7278,270), (755,279), (7286,274), (690,323), (7319,326), (24431,359), (40476,375), (7336,354), (7342,370), (42030,298), (41978,512)] (by decide +kernel)
private theorem r52695 : OptReplay.Span certDb 52695 52696 :=
  OptReplay.advanceRup certDb 52695 [(755,279), (32220,383), (7286,274), (7345,378), (690,323), (51525,291), (46272,363), (44642,347), (24153,512)] (by decide +kernel)
private theorem r52696 : OptReplay.Span certDb 52696 52697 :=
  OptReplay.advanceRup certDb 52696 [(41299,262), (24397,385), (21378,258), (18505,99), (44369,19), (911,161), (7348,168), (5894,233), (912,153), (844,241), (907,201), (50199,204), (52685,328), (52691,23), (52693,110), (41949,127), (52694,79), (52684,331), (7324,334), (52695,271), (7278,14), (46560,95), (38968,47), (17282,7), (37347,71), (34737,55), (7330,86), (7273,30), (7299,38), (36463,63), (42103,157), (33454,207), (34236,149), (33393,221), (1234,150), (34465,247), (45480,191), (34230,239), (1246,188), (37313,172), (33323,181), (51869,197), (1008,165), (7408,448), (7380,416), (1736,512)] (by decide +kernel)
private theorem r52697 : OptReplay.Span certDb 52697 52698 :=
  OptReplay.advanceRup certDb 52697 [(40738,393), (1623,497), (47648,512)] (by decide +kernel)
private theorem r52698 : OptReplay.Span certDb 52698 52699 :=
  OptReplay.advanceRup certDb 52698 [(7460,264), (28492,321), (25752,305), (1715,449), (24844,433), (7502,322), (21379,306), (52664,338), (25618,378), (49317,512)] (by decide +kernel)
private theorem r52699 : OptReplay.Span certDb 52699 52700 :=
  OptReplay.advanceRup certDb 52699 [(52697,457), (52698,465), (40699,417), (7419,212), (7380,164), (5684,512)] (by decide +kernel)
private theorem r52700 : OptReplay.Span certDb 52700 52701 :=
  OptReplay.advanceRup certDb 52700 [(24397,385), (38863,448), (2453,489), (1753,417), (7434,236), (7380,164), (5646,512)] (by decide +kernel)
private theorem r52701 : OptReplay.Span certDb 52701 52702 :=
  OptReplay.advanceRup certDb 52701 [(911,161), (5894,233), (7348,168), (52697,457), (50199,204), (52700,393), (1260,106), (52696,256), (52699,512)] (by decide +kernel)
private theorem r52702 : OptReplay.Span certDb 52702 52703 :=
  OptReplay.advanceRup certDb 52702 [(5693,197), (5646,237), (7408,448), (7434,488), (41407,512)] (by decide +kernel)
private theorem r52703 : OptReplay.Span certDb 52703 52704 :=
  OptReplay.advanceRup certDb 52703 [(21385,426), (22389,507), (606,347), (52575,418), (5021,299), (645,331), (3537,355), (23137,371), (52395,377), (3574,315), (38360,443), (14123,360), (14127,336), (7500,312), (4473,512)] (by decide +kernel)
private theorem r52704 : OptReplay.Span certDb 52704 52705 :=
  OptReplay.advanceRup certDb 52704 [(7502,322), (42765,377), (50039,273), (41666,281), (23672,337), (14127,370), (42251,259), (51103,275), (21404,512)] (by decide +kernel)
private theorem r52705 : OptReplay.Span certDb 52705 52706 :=
  OptReplay.advanceRup certDb 52705 [(52387,259), (14123,354), (3555,275), (22774,315), (412,371), (7522,368), (42270,336), (36069,305), (49274,281), (21389,512)] (by decide +kernel)
private theorem r52706 : OptReplay.Span certDb 52706 52707 :=
  OptReplay.advanceRup certDb 52706 [(7502,322), (22389,507), (7508,328), (52705,360), (50039,273), (41666,281), (52704,346), (23672,337), (3560,275), (4875,259), (21404,512)] (by decide +kernel)
private theorem r52707 : OptReplay.Span certDb 52707 52708 :=
  OptReplay.advanceRup certDb 52707 [(7502,322), (24844,433), (22389,507), (28708,306), (52703,339), (52706,330), (51597,347), (5161,259), (3586,315), (23815,275), (3481,371), (7522,368), (42270,336), (52573,328), (36069,305), (49274,281), (21389,512)] (by decide +kernel)
private theorem r52708 : OptReplay.Span certDb 52708 52709 :=
  OptReplay.advanceRup certDb 52708 [(7502,322), (25619,307), (23548,275), (23566,347), (29148,259), (7512,370), (29172,355), (32584,331), (14123,360), (7508,328), (50039,273), (36069,337), (21404,512)] (by decide +kernel)
private theorem r52709 : OptReplay.Span certDb 52709 52710 :=
  OptReplay.advanceRup certDb 52709 [(24844,433), (7567,482), (49396,467), (46595,395), (22389,507), (52671,321), (7502,322), (52707,379), (25619,307), (23566,347), (21379,304), (35985,377), (52708,338), (5021,299), (645,331), (23137,371), (7508,328), (14127,336), (36069,512)] (by decide +kernel)
private theorem r52710 : OptReplay.Span certDb 52710 52711 :=
  OptReplay.advanceRup certDb 52710 [(24540,275), (928,221), (29148,323), (21387,336), (7502,320), (32084,329), (7508,330), (41378,339), (5161,307), (52672,70), (29171,355), (21379,304), (7336,358), (49412,376), (3708,289), (27347,264), (40616,281), (554,295), (555,287), (7381,166), (7377,158), (817,247), (5938,223), (52590,512)] (by decide +kernel)
private theorem r52711 : OptReplay.Span certDb 52711 52712 :=
  OptReplay.advanceRup certDb 52711 [(24844,433), (7567,482), (49396,467), (22389,507), (52709,257), (21378,258), (41299,262), (52710,378), (50380,322), (3594,331), (3561,347), (3489,371), (7508,328), (7522,368), (41724,337), (49382,361), (14127,376), (52387,320), (52460,512)] (by decide +kernel)
private theorem r52712 : OptReplay.Span certDb 52712 52713 :=
  OptReplay.advanceRup certDb 52712 [(24397,385), (21378,258), (7460,264), (24844,433), (52697,457), (31211,473), (29417,329), (7508,330), (37338,307), (3558,347), (37735,323), (21379,304), (45185,280), (5052,337), (31766,376), (21387,274), (3629,369), (24153,290), (7522,370), (3501,512)] (by decide +kernel)
private theorem r52713 : OptReplay.Span certDb 52713 52714 :=
  OptReplay.advanceRup certDb 52713 [(24397,385), (21378,258), (52712,321), (7502,322), (49317,307), (37735,512)] (by decide +kernel)
private theorem r52714 : OptReplay.Span certDb 52714 52715 :=
  OptReplay.advanceRup certDb 52714 [(41299,262), (21378,258), (7502,322), (52670,198), (569,355), (856,239), (7336,358), (1261,110), (383,383), (1045,127), (7345,512)] (by decide +kernel)
private theorem r52715 : OptReplay.Span certDb 52715 52716 :=
  OptReplay.advanceRup certDb 52715 [(36684,361), (29417,329), (649,339), (569,355), (607,347), (45751,307), (7336,358), (14098,280), (21379,304), (383,383), (554,295), (36606,289), (5052,337), (7345,126), (7381,166), (49334,214), (1047,95), (5929,223), (1255,512)] (by decide +kernel)
private theorem r52716 : OptReplay.Span certDb 52716 52717 :=
  OptReplay.advanceRup certDb 52716 [(37950,87), (48139,23), (1252,214), (1234,150), (50442,512)] (by decide +kernel)
private theorem r52717 : OptReplay.Span certDb 52717 52718 :=
  OptReplay.advanceRup certDb 52717 [(911,161), (7348,168), (52697,457), (50199,204), (5894,233), (52700,393), (52702,165), (7380,416), (1736,449), (7408,196), (5694,149), (868,237), (957,213), (928,221), (40699,464), (24844,433), (7566,488), (1639,497), (1749,425), (7567,482), (49396,467), (46595,395), (1260,106), (18505,99), (40574,411), (24397,385), (68,441), (31211,473), (912,153), (907,201), (1258,230), (52711,267), (7460,264), (52699,257), (52701,118), (21378,258), (41299,262), (52713,379), (52714,320), (29417,329), (36684,361), (7508,330), (52715,323), (52716,127), (7345,382), (48255,270), (3261,367), (32220,335), (7435,238), (7416,206), (33742,512)] (by decide +kernel)
private theorem r52718 : OptReplay.Span certDb 52718 52719 :=
  OptReplay.advanceRup certDb 52718 [(43689,86), (42061,223), (34619,95), (1255,512)] (by decide +kernel)
private theorem r52719 : OptReplay.Span certDb 52719 52720 :=
  OptReplay.advanceRup certDb 52719 [(44557,111), (1081,55), (1046,127), (46560,95), (48877,71), (50480,23), (1090,39), (6515,47), (29161,86), (50502,7), (35354,78), (37002,512)] (by decide +kernel)
private theorem r52720 : OptReplay.Span certDb 52720 52721 :=
  OptReplay.advanceRup certDb 52720 [(29417,321), (39847,305), (24065,369), (7502,322), (21379,306), (7522,370), (38774,512)] (by decide +kernel)
private theorem r52721 : OptReplay.Span certDb 52721 52722 :=
  OptReplay.advanceRup certDb 52721 [(7502,322), (649,339), (607,347), (45751,307), (14098,280), (21379,304), (40616,337), (46580,512)] (by decide +kernel)
private theorem r52722 : OptReplay.Span certDb 52722 52723 :=
  OptReplay.advanceRup certDb 52722 [(649,339), (607,347), (45751,307), (14098,280), (21379,304), (5052,337), (31766,376), (49334,214), (3629,369), (45001,255), (40725,247), (915,223), (1255,94), (52410,271), (46560,15), (7278,512)] (by decide +kernel)
private theorem r52723 : OptReplay.Span certDb 52723 52724 :=
  OptReplay.advanceRup certDb 52723 [(24844,433), (21379,304), (31766,376), (49336,347), (49334,214), (14098,280), (45001,255), (40725,247), (915,223), (3629,369), (1255,94), (52410,271), (46560,15), (7278,512)] (by decide +kernel)
private theorem r52724 : OptReplay.Span certDb 52724 52725 :=
  OptReplay.advanceRup certDb 52724 [(46560,15), (41374,39), (50260,7), (7278,270), (1240,166), (36509,375), (45734,111), (7439,246), (1261,238), (5571,512)] (by decide +kernel)
private theorem r52725 : OptReplay.Span certDb 52725 52726 :=
  OptReplay.advanceRup certDb 52725 [(31211,473), (46595,395), (24844,433), (24397,385), (21378,258), (52713,379), (7460,264), (52720,329), (52697,457), (7508,330), (52721,320), (52722,323), (21385,426), (7541,474), (31974,82), (21379,304), (52723,336), (4136,369), (40616,281), (7522,370), (14098,346), (4025,283), (4866,275), (4864,299), (17734,355), (45130,418), (50418,34), (38360,443), (31996,42), (22407,59), (1181,51), (52724,95), (1255,222), (42061,239), (39232,150), (918,159), (5602,247), (40514,375), (7439,512)] (by decide +kernel)
private theorem r52726 : OptReplay.Span certDb 52726 52727 :=
  OptReplay.advanceRup certDb 52726 [(36684,361), (44120,275), (672,283), (50052,291), (49332,336), (4136,369), (43454,297), (7522,370), (44655,314), (4018,347), (14098,280), (50079,313), (44876,377), (7490,512)] (by decide +kernel)
private theorem r52727 : OptReplay.Span certDb 52727 52728 :=
  OptReplay.advanceRup certDb 52727 [(31211,473), (46595,395), (7460,264), (24397,385), (21378,258), (52713,379), (24844,433), (52720,329), (52697,457), (7508,330), (52721,320), (52726,307), (7416,206), (52725,512)] (by decide +kernel)
private theorem r52728 : OptReplay.Span certDb 52728 52729 :=
  OptReplay.advanceRup certDb 52728 [(24397,385), (21378,258), (21385,426), (31211,473), (4136,369), (40616,281), (7522,370), (14098,346), (4025,283), (607,323), (4866,275), (4864,299), (17734,355), (48600,363), (45130,418), (38360,443), (31996,42), (1181,51), (49322,311), (7312,54), (47092,127), (7345,382), (48255,270), (32220,512)] (by decide +kernel)
private theorem r52729 : OptReplay.Span certDb 52729 52730 :=
  OptReplay.advanceRup certDb 52729 [(32220,383), (40745,311), (587,351), (24550,512)] (by decide +kernel)
private theorem r52730 : OptReplay.Span certDb 52730 52731 :=
  OptReplay.advanceRup certDb 52730 [(3732,297), (7572,500), (52457,11), (21385,426), (46595,395), (31974,82), (21387,322), (49312,418), (50418,34), (38360,443), (31996,42), (50165,91), (1181,51), (49328,279), (7286,22), (52729,271), (7278,14), (41297,294), (46560,95), (4766,351), (7333,512)] (by decide +kernel)
private theorem r52731 : OptReplay.Span certDb 52731 52732 :=
  OptReplay.advanceRup certDb 52731 [(7278,14), (41297,294), (46560,95), (4766,351), (7333,512)] (by decide +kernel)
private theorem r52732 : OptReplay.Span certDb 52732 52733 :=
  OptReplay.advanceRup certDb 52732 [(7380,416), (1736,449), (52700,393), (40699,464), (24844,433), (52697,457), (7566,488), (1639,497), (7572,500), (1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (52457,11), (46595,395), (7541,474), (31974,82), (49396,467), (24397,385), (31211,473), (7460,264), (52699,257), (21378,258), (41299,262), (52713,379), (52720,329), (7508,330), (52721,320), (40796,345), (52726,307), (21379,304), (52727,334), (52728,337), (31766,376), (35699,339), (49336,347), (49334,214), (14098,280), (7512,370), (49928,175), (31225,289), (3629,369), (3732,297), (52730,274), (690,323), (3998,355), (24168,418), (50418,34), (50165,91), (52731,270), (32220,383), (40745,311), (42398,327), (7345,126), (7319,70), (47681,512)] (by decide +kernel)
private theorem r52733 : OptReplay.Span certDb 52733 52734 :=
  OptReplay.advanceRup certDb 52733 [(24540,275), (22389,507), (21387,322), (29148,378), (42251,371), (4875,347), (3594,331), (7522,368), (14127,376), (7508,328), (49382,361), (52460,321), (52387,512)] (by decide +kernel)
private theorem r52734 : OptReplay.Span certDb 52734 52735 :=
  OptReplay.advanceRup certDb 52734 [(7508,328), (41928,371), (41724,369), (7522,512)] (by decide +kernel)
private theorem r52735 : OptReplay.Span certDb 52735 52736 :=
  OptReplay.advanceRup certDb 52735 [(32220,383), (40745,311), (22428,374), (3779,359), (42398,327), (50534,512)] (by decide +kernel)
private theorem r52736 : OptReplay.Span certDb 52736 52737 :=
  OptReplay.advanceRup certDb 52736 [(47681,71), (47092,55), (7319,326), (7312,310), (505,367), (45789,512)] (by decide +kernel)
private theorem r52737 : OptReplay.Span certDb 52737 52738 :=
  OptReplay.advanceRup certDb 52737 [(29148,323), (52735,271), (52736,127), (7345,382), (3322,311), (35988,327), (7312,54), (7319,70), (45621,512)] (by decide +kernel)
private theorem r52738 : OptReplay.Span certDb 52738 52739 :=
  OptReplay.advanceRup certDb 52738 [(392,287), (38541,295), (7377,158), (7381,166), (41297,174), (6161,512)] (by decide +kernel)
private theorem r52739 : OptReplay.Span certDb 52739 52740 :=
  OptReplay.advanceRup certDb 52739 [(47681,71), (44532,111), (7319,326), (13987,358), (24431,512)] (by decide +kernel)
private theorem r52740 : OptReplay.Span certDb 52740 52741 :=
  OptReplay.advanceRup certDb 52740 [(392,287), (36020,343), (7291,30), (7328,86), (33939,7), (37949,512)] (by decide +kernel)
private theorem r52741 : OptReplay.Span certDb 52741 52742 :=
  OptReplay.advanceRup certDb 52741 [(52740,383), (7345,126), (47681,71), (44532,111), (1052,31), (7319,326), (7339,366), (7291,286), (681,295), (4255,303), (18937,512)] (by decide +kernel)
private theorem r52742 : OptReplay.Span certDb 52742 52743 :=
  OptReplay.advanceRup certDb 52742 [(48823,214), (42192,39), (49480,7), (48853,238), (5797,223), (42688,512)] (by decide +kernel)
private theorem r52743 : OptReplay.Span certDb 52743 52744 :=
  OptReplay.advanceRup certDb 52743 [(24540,275), (5271,307), (40836,346), (23636,512)] (by decide +kernel)
private theorem r52744 : OptReplay.Span certDb 52744 52745 :=
  OptReplay.advanceRup certDb 52744 [(631,343), (682,279), (47786,78), (7328,86), (7286,22), (35813,512)] (by decide +kernel)
private theorem r52745 : OptReplay.Span certDb 52745 52746 :=
  OptReplay.advanceRup certDb 52745 [(635,343), (25388,287), (7328,86), (7291,30), (20463,7), (37949,512)] (by decide +kernel)
private theorem r52746 : OptReplay.Span certDb 52746 52747 :=
  OptReplay.advanceRup certDb 52746 [(36817,99), (47902,512)] (by decide +kernel)
private theorem r52747 : OptReplay.Span certDb 52747 52748 :=
  OptReplay.advanceRup certDb 52747 [(477,363), (33406,291), (39995,315), (23113,298), (4039,339), (39994,449), (36068,307), (3613,379), (7527,464), (52708,305), (24844,433), (21379,512)] (by decide +kernel)
private theorem r52748 : OptReplay.Span certDb 52748 52749 :=
  OptReplay.advanceRup certDb 52748 [(27853,107), (8888,42), (7339,366), (1189,51), (3253,311), (7312,512)] (by decide +kernel)
private theorem r52749 : OptReplay.Span certDb 52749 52750 :=
  OptReplay.advanceRup certDb 52749 [(25618,323), (29295,258), (7482,346), (4855,512)] (by decide +kernel)
private theorem r52750 : OptReplay.Span certDb 52750 52751 :=
  OptReplay.advanceRup certDb 52750 [(39962,369), (7500,442), (7522,498), (22942,512)] (by decide +kernel)
private theorem r52751 : OptReplay.Span certDb 52751 52752 :=
  OptReplay.advanceRup certDb 52751 [(5061,281), (4473,361), (21389,304), (38934,512)] (by decide +kernel)
private theorem r52752 : OptReplay.Span certDb 52752 52753 :=
  OptReplay.advanceRup certDb 52752 [(52751,313), (39962,369), (7500,442), (31834,329), (39800,459), (7508,512)] (by decide +kernel)
private theorem r52753 : OptReplay.Span certDb 52753 52754 :=
  OptReplay.advanceRup certDb 52753 [(47322,465), (49091,385), (124,393), (345,425), (7527,448), (19138,512)] (by decide +kernel)
private theorem r52754 : OptReplay.Span certDb 52754 52755 :=
  OptReplay.advanceRup certDb 52754 [(7510,338), (22388,259), (29295,512)] (by decide +kernel)
private theorem r52755 : OptReplay.Span certDb 52755 52756 :=
  OptReplay.advanceRup certDb 52755 [(27415,467), (724,275), (709,315), (672,331), (123,401), (52753,417), (47322,465), (7551,472), (45418,457), (52754,336), (4701,329), (7508,458), (3050,403), (39800,443), (7470,272), (7500,312), (5059,512)] (by decide +kernel)
private theorem r52756 : OptReplay.Span certDb 52756 52757 :=
  OptReplay.advanceRup certDb 52756 [(27415,467), (724,275), (709,315), (571,355), (672,331), (123,401), (52753,417), (7478,288), (115,481), (47322,465), (46542,450), (7518,352), (52755,448), (49935,457), (38704,385), (21378,258), (34781,379), (52749,339), (7510,336), (4701,329), (7508,458), (3050,403), (39800,443), (7470,272), (7500,312), (5059,512)] (by decide +kernel)
private theorem r52757 : OptReplay.Span certDb 52757 52758 :=
  OptReplay.advanceRup certDb 52757 [(123,401), (52753,417), (49935,449), (45418,473), (7551,512)] (by decide +kernel)
private theorem r52758 : OptReplay.Span certDb 52758 52759 :=
  OptReplay.advanceRup certDb 52758 [(50455,114), (1102,512)] (by decide +kernel)
private theorem r52759 : OptReplay.Span certDb 52759 52760 :=
  OptReplay.advanceRup certDb 52759 [(7286,22), (13944,6), (49480,512)] (by decide +kernel)
private theorem r52760 : OptReplay.Span certDb 52760 52761 :=
  OptReplay.advanceRup certDb 52760 [(7442,252), (7443,254), (52295,512)] (by decide +kernel)
private theorem r52761 : OptReplay.Span certDb 52761 52762 :=
  OptReplay.advanceRup certDb 52761 [(52042,144), (39210,512)] (by decide +kernel)
private theorem r52762 : OptReplay.Span certDb 52762 52763 :=
  OptReplay.advanceRup certDb 52762 [(4092,289), (7478,416), (22555,337), (2648,465), (7510,512)] (by decide +kernel)
private theorem r52763 : OptReplay.Span certDb 52763 52764 :=
  OptReplay.advanceRup certDb 52763 [(34723,465), (35701,385), (59,489), (67,441), (7510,336), (21378,256), (7520,360), (7500,312), (4473,512)] (by decide +kernel)
private theorem r52764 : OptReplay.Span certDb 52764 52765 :=
  OptReplay.advanceRup certDb 52764 [(48709,3), (34876,27), (41885,123), (7270,512)] (by decide +kernel)
private theorem r52765 : OptReplay.Span certDb 52765 52766 :=
  OptReplay.advanceRup certDb 52765 [(49005,35), (7296,294), (681,327), (5259,319), (3850,375), (7342,114), (6618,67), (34528,59), (13973,512)] (by decide +kernel)
private theorem r52766 : OptReplay.Span certDb 52766 52767 :=
  OptReplay.advanceRup certDb 52766 [(1211,59), (49005,35), (52764,98), (24608,90), (1138,75), (49157,83), (6951,67), (1067,123), (23782,115), (41453,512)] (by decide +kernel)
private theorem r52767 : OptReplay.Span certDb 52767 52768 :=
  OptReplay.advanceRup certDb 52767 [(631,343), (7312,310), (13977,302), (49015,512)] (by decide +kernel)
private theorem r52768 : OptReplay.Span certDb 52768 52769 :=
  OptReplay.advanceRup certDb 52768 [(1079,119), (7342,374), (3776,359), (50482,311), (40817,512)] (by decide +kernel)
private theorem r52769 : OptReplay.Span certDb 52769 52770 :=
  OptReplay.advanceRup certDb 52769 [(32631,362), (48593,512)] (by decide +kernel)
private theorem r52770 : OptReplay.Span certDb 52770 52771 :=
  OptReplay.advanceRup certDb 52770 [(50482,263), (632,303), (44105,512)] (by decide +kernel)
private theorem r52771 : OptReplay.Span certDb 52771 52772 :=
  OptReplay.advanceRup certDb 52771 [(31215,306), (723,512)] (by decide +kernel)
private theorem r52772 : OptReplay.Span certDb 52772 52773 :=
  OptReplay.advanceRup certDb 52772 [(652,339), (52771,512)] (by decide +kernel)
private theorem r52773 : OptReplay.Span certDb 52773 52774 :=
  OptReplay.advanceRup certDb 52773 [(7329,122), (52235,3), (1192,11), (1190,51), (49107,107), (6446,67), (48703,512)] (by decide +kernel)
private theorem r52774 : OptReplay.Span certDb 52774 52775 :=
  OptReplay.advanceRup certDb 52774 [(45017,236), (42057,205), (44790,156), (1249,206), (5640,221), (50927,512)] (by decide +kernel)
private theorem r52775 : OptReplay.Span certDb 52775 52776 :=
  OptReplay.advanceRup certDb 52775 [(46616,477), (17743,512)] (by decide +kernel)
private theorem r52776 : OptReplay.Span certDb 52776 52777 :=
  OptReplay.advanceRup certDb 52776 [(49396,403), (103,499), (2590,419), (24651,394), (2334,491), (36554,493), (1260,512)] (by decide +kernel)
private theorem r52777 : OptReplay.Span certDb 52777 52778 :=
  OptReplay.advanceRup certDb 52777 [(568,291), (34671,370), (37810,512)] (by decide +kernel)
private theorem r52778 : OptReplay.Span certDb 52778 52779 :=
  OptReplay.advanceRup certDb 52778 [(23648,307), (565,331), (24629,339), (7491,512)] (by decide +kernel)
private theorem r52779 : OptReplay.Span certDb 52779 52780 :=
  OptReplay.advanceRup certDb 52779 [(37347,111), (48411,512)] (by decide +kernel)
private theorem r52780 : OptReplay.Span certDb 52780 52781 :=
  OptReplay.advanceRup certDb 52780 [(1096,35), (6623,11), (13942,512)] (by decide +kernel)
private theorem r52781 : OptReplay.Span certDb 52781 52782 :=
  OptReplay.advanceRup certDb 52781 [(41885,123), (49005,35), (48343,91), (7297,50), (39787,512)] (by decide +kernel)
private theorem r52782 : OptReplay.Span certDb 52782 52783 :=
  OptReplay.advanceRup certDb 52782 [(45717,389), (1245,444), (47445,453), (24323,477), (38364,501), (2262,421), (49842,437), (2263,413), (32003,461), (48384,411), (48385,512)] (by decide +kernel)
private theorem r52783 : OptReplay.Span certDb 52783 52784 :=
  OptReplay.advanceRup certDb 52783 [(846,217), (798,249), (7426,472), (7442,504), (62,512)] (by decide +kernel)
private theorem r52784 : OptReplay.Span certDb 52784 52785 :=
  OptReplay.advanceRup certDb 52784 [(658,321), (661,297), (7502,448), (7488,424), (45449,512)] (by decide +kernel)
private theorem r52785 : OptReplay.Span certDb 52785 52786 :=
  OptReplay.advanceRup certDb 52785 [(46560,95), (52779,71), (45066,63), (7300,38), (1216,47), (1224,23), (29335,7), (7272,86), (45684,110), (49476,103), (30317,127), (43601,119), (32492,79), (33951,55), (50442,151), (1234,148), (34236,206), (38634,246), (40725,512)] (by decide +kernel)
private theorem r52786 : OptReplay.Span certDb 52786 52787 :=
  OptReplay.advanceRup certDb 52786 [(36802,313), (7360,136), (7405,184), (38612,512)] (by decide +kernel)
private theorem r52787 : OptReplay.Span certDb 52787 52788 :=
  OptReplay.advanceRup certDb 52787 [(41778,405), (34711,453), (45496,501), (50451,437), (2576,413), (49994,461), (1263,498), (36874,512)] (by decide +kernel)
private theorem r52788 : OptReplay.Span certDb 52788 52789 :=
  OptReplay.advanceRup certDb 52788 [(224,413), (27224,501), (37861,461), (16916,499), (1263,512)] (by decide +kernel)
private theorem r52789 : OptReplay.Span certDb 52789 52790 :=
  OptReplay.advanceRup certDb 52789 [(412,379), (478,307), (7345,122), (7312,50), (52235,3), (42993,83), (38641,512)] (by decide +kernel)
private theorem r52790 : OptReplay.Span certDb 52790 52791 :=
  OptReplay.advanceRup certDb 52790 [(52235,3), (7267,258), (13939,274), (37952,34), (32054,379), (486,307), (47018,283), (47164,74), (7312,50), (16544,26), (1190,512)] (by decide +kernel)
private theorem r52791 : OptReplay.Span certDb 52791 52792 :=
  OptReplay.advanceRup certDb 52791 [(52790,82), (31433,67), (49862,35), (42993,51), (50469,59), (45597,512)] (by decide +kernel)
private theorem r52792 : OptReplay.Span certDb 52792 52793 :=
  OptReplay.advanceRup certDb 52792 [(49126,19), (43509,443), (37573,445), (1245,512)] (by decide +kernel)
private theorem r52793 : OptReplay.Span certDb 52793 52794 :=
  OptReplay.advanceRup certDb 52793 [(46540,395), (25752,265), (5065,281), (45126,512)] (by decide +kernel)
private theorem r52794 : OptReplay.Span certDb 52794 52795 :=
  OptReplay.advanceRup certDb 52794 [(662,273), (658,321), (27344,451), (49274,369), (5061,313), (5065,305), (754,265), (31834,329), (21379,432), (7460,392), (23271,497), (32534,465), (31222,417), (21391,424), (42024,504), (37921,473), (14110,442), (59,489), (1752,401), (45530,512)] (by decide +kernel)
private theorem r52795 : OptReplay.Span certDb 52795 52796 :=
  OptReplay.advanceRup certDb 52795 [(27344,451), (46540,395), (658,321), (7502,448), (52794,281), (7476,408), (38043,289), (52793,305), (7478,416), (21379,432), (52020,504), (1736,512)] (by decide +kernel)
private theorem r52796 : OptReplay.Span certDb 52796 52797 :=
  OptReplay.advanceRup certDb 52796 [(31098,312), (24154,512)] (by decide +kernel)
private theorem r52797 : OptReplay.Span certDb 52797 52798 :=
  OptReplay.advanceRup certDb 52797 [(497,369), (40616,265), (7460,392), (32534,465), (32055,416), (31755,512)] (by decide +kernel)
private theorem r52798 : OptReplay.Span certDb 52798 52799 :=
  OptReplay.advanceRup certDb 52798 [(346,401), (32086,489), (7460,392), (14095,368), (33818,504), (41724,329), (26734,512)] (by decide +kernel)
private theorem r52799 : OptReplay.Span certDb 52799 52800 :=
  OptReplay.advanceRup certDb 52799 [(32084,329), (44876,377), (5052,305), (5050,313), (45053,385), (21379,432), (52285,441), (34933,393), (7460,264), (43454,297), (36684,361), (7490,512)] (by decide +kernel)
private theorem r52800 : OptReplay.Span certDb 52800 52801 :=
  OptReplay.advanceRup certDb 52800 [(35766,267), (45554,307), (414,339), (413,347), (21379,432), (35374,425), (27310,497), (26734,505), (201,481), (45115,473), (32145,393), (14098,512)] (by decide +kernel)
private theorem r52801 : OptReplay.Span certDb 52801 52802 :=
  OptReplay.advanceRup certDb 52801 [(27310,497), (45181,473), (32145,393), (14098,512)] (by decide +kernel)
private theorem r52802 : OptReplay.Span certDb 52802 52803 :=
  OptReplay.advanceRup certDb 52802 [(32084,329), (28574,345), (35766,267), (413,347), (414,339), (43511,363), (45554,307), (7504,330), (37962,283), (3501,291), (24153,275), (52795,257), (27344,451), (46540,395), (52799,281), (7462,264), (5054,289), (36684,361), (4136,369), (7478,416), (52800,304), (49412,376), (31764,442), (34250,491), (7520,488), (24168,505), (52801,433), (14107,480), (2398,473), (2680,393), (14098,512)] (by decide +kernel)
private theorem r52803 : OptReplay.Span certDb 52803 52804 :=
  OptReplay.advanceRup certDb 52803 [(5054,289), (4136,369), (7478,416), (44742,481), (1736,505), (14107,432), (52020,512)] (by decide +kernel)
private theorem r52804 : OptReplay.Span certDb 52804 52805 :=
  OptReplay.advanceRup certDb 52804 [(7312,50), (13967,34), (1141,512)] (by decide +kernel)
private theorem r52805 : OptReplay.Span certDb 52805 52806 :=
  OptReplay.advanceRup certDb 52805 [(36684,361), (43454,297), (44876,377), (5050,313), (7490,512)] (by decide +kernel)
private theorem r52806 : OptReplay.Span certDb 52806 52807 :=
  OptReplay.advanceRup certDb 52806 [(52785,215), (46560,95), (52779,71), (45066,63), (7300,38), (1216,47), (1224,23), (29335,7), (7272,86), (45684,110), (49476,103), (30317,127), (32492,79), (33951,55), (49275,206), (50224,199), (38634,246), (39667,151), (41285,512)] (by decide +kernel)
private theorem r52807 : OptReplay.Span certDb 52807 52808 :=
  OptReplay.advanceRup certDb 52807 [(811,169), (808,209), (41921,217), (7392,200), (7400,180), (7426,220), (46831,193), (5965,197), (7408,512)] (by decide +kernel)
private theorem r52808 : OptReplay.Span certDb 52808 52809 :=
  OptReplay.advanceRup certDb 52808 [(32084,329), (28574,345), (7460,392), (7462,280), (25231,505), (44876,377), (7524,512)] (by decide +kernel)
private theorem r52809 : OptReplay.Span certDb 52809 52810 :=
  OptReplay.advanceRup certDb 52809 [(626,345), (444,313), (39763,512)] (by decide +kernel)
private theorem r52810 : OptReplay.Span certDb 52810 52811 :=
  OptReplay.advanceRup certDb 52810 [(52806,255), (52785,215), (46560,95), (52779,71), (45066,63), (7300,38), (1216,47), (1224,23), (29335,7), (7272,86), (45684,110), (49476,103), (30317,127), (43601,119), (32492,79), (33951,55), (34526,199), (33321,207), (7425,222), (7439,240), (41285,150), (7416,200), (34230,239), (34382,159), (7435,232), (7377,152), (5717,512)] (by decide +kernel)
private theorem r52811 : OptReplay.Span certDb 52811 52812 :=
  OptReplay.advanceRup certDb 52811 [(1251,468), (41778,405), (41855,11), (46260,35), (1066,107), (1067,27), (52202,67), (47149,75), (1074,59), (27475,418), (34957,451), (27478,499), (38359,402), (41870,458), (1263,500), (45774,485), (28464,493), (25316,445), (93,437), (28116,512)] (by decide +kernel)
private theorem r52812 : OptReplay.Span certDb 52812 52813 :=
  OptReplay.advanceRup certDb 52812 [(46260,35), (1189,75), (1206,59), (1181,83), (39203,3), (49159,90), (45702,67), (43000,123), (50532,107), (7057,27), (23247,18), (41452,443), (41455,500), (41453,418), (1245,444), (48344,427), (38359,402), (25316,459), (21385,512)] (by decide +kernel)
private theorem r52813 : OptReplay.Span certDb 52813 52814 :=
  OptReplay.advanceRup certDb 52813 [(44124,504), (1698,512)] (by decide +kernel)
private theorem r52814 : OptReplay.Span certDb 52814 52815 :=
  OptReplay.advanceRup certDb 52814 [(49412,321), (25732,273), (659,297), (7470,400), (48748,512)] (by decide +kernel)
private theorem r52815 : OptReplay.Span certDb 52815 52816 :=
  OptReplay.advanceRup certDb 52815 [(279,433), (2419,489), (40238,409), (14103,512)] (by decide +kernel)
private theorem r52816 : OptReplay.Span certDb 52816 52817 :=
  OptReplay.advanceRup certDb 52816 [(1690,481), (39226,457), (50018,512)] (by decide +kernel)
private theorem r52817 : OptReplay.Span certDb 52817 52818 :=
  OptReplay.advanceRup certDb 52817 [(657,321), (38017,369), (4904,281), (4906,265), (31714,313), (40838,512)] (by decide +kernel)
private theorem r52818 : OptReplay.Span certDb 52818 52819 :=
  OptReplay.advanceRup certDb 52818 [(26803,339), (478,371), (24480,379), (7512,512)] (by decide +kernel)
private theorem r52819 : OptReplay.Span certDb 52819 52820 :=
  OptReplay.advanceRup certDb 52819 [(41979,265), (25732,305), (657,321), (7460,392), (21379,432), (7502,448), (33818,512)] (by decide +kernel)
private theorem r52820 : OptReplay.Span certDb 52820 52821 :=
  OptReplay.advanceRup certDb 52820 [(45496,421), (34512,490), (27415,427), (27317,451), (49396,483), (37733,475), (19967,459), (100,499), (1248,460), (41425,469), (34540,453), (32032,508), (8900,492), (40784,512)] (by decide +kernel)
private theorem r52821 : OptReplay.Span certDb 52821 52822 :=
  OptReplay.advanceRup certDb 52821 [(26552,257), (441,297), (7488,424), (48748,320), (27420,304), (23739,313), (7500,440), (2965,465), (47703,393), (337,417), (21386,512)] (by decide +kernel)
private theorem r52822 : OptReplay.Span certDb 52822 52823 :=
  OptReplay.advanceRup certDb 52822 [(36069,329), (52814,256), (37446,360), (23740,512)] (by decide +kernel)
private theorem r52823 : OptReplay.Span certDb 52823 52824 :=
  OptReplay.advanceRup certDb 52823 [(505,367), (37459,279), (7468,512)] (by decide +kernel)
private theorem r52824 : OptReplay.Span certDb 52824 52825 :=
  OptReplay.advanceRup certDb 52824 [(25347,265), (4697,345), (582,281), (7462,328), (7516,472), (29729,297), (1671,481), (37386,425), (7488,512)] (by decide +kernel)
private theorem r52825 : OptReplay.Span certDb 52825 52826 :=
  OptReplay.advanceRup certDb 52825 [(1671,473), (1684,425), (7516,344), (7488,296), (4925,512)] (by decide +kernel)
private theorem r52826 : OptReplay.Span certDb 52826 52827 :=
  OptReplay.advanceRup certDb 52826 [(798,241), (7431,224), (41268,160), (5517,512)] (by decide +kernel)
private theorem r52827 : OptReplay.Span certDb 52827 52828 :=
  OptReplay.advanceRup certDb 52827 [(738,297), (24653,273), (7488,424), (7470,400), (1735,512)] (by decide +kernel)
private theorem r52828 : OptReplay.Span certDb 52828 52829 :=
  OptReplay.advanceRup certDb 52828 [(37861,461), (23644,512)] (by decide +kernel)
private theorem r52829 : OptReplay.Span certDb 52829 52830 :=
  OptReplay.advanceRup certDb 52829 [(47519,368), (502,273), (4156,321), (7448,512)] (by decide +kernel)
private theorem r52830 : OptReplay.Span certDb 52830 52831 :=
  OptReplay.advanceRup certDb 52830 [(36802,345), (44602,329), (38923,281), (32178,512)] (by decide +kernel)
private theorem r52831 : OptReplay.Span certDb 52831 52832 :=
  OptReplay.advanceRup certDb 52831 [(7449,352), (31714,368), (32183,512)] (by decide +kernel)
private theorem r52832 : OptReplay.Span certDb 52832 52833 :=
  OptReplay.advanceRup certDb 52832 [(48823,143), (14028,222), (7416,206), (52299,174), (5601,512)] (by decide +kernel)
private theorem r52833 : OptReplay.Span certDb 52833 52834 :=
  OptReplay.advanceRup certDb 52833 [(543,361), (5281,265), (7461,512)] (by decide +kernel)
private theorem r52834 : OptReplay.Span certDb 52834 52835 :=
  OptReplay.advanceRup certDb 52834 [(984,153), (907,225), (41282,512)] (by decide +kernel)
private theorem r52835 : OptReplay.Span certDb 52835 52836 :=
  OptReplay.advanceRup certDb 52835 [(41778,469), (7419,464), (1715,409), (1714,417), (7376,412), (7380,420), (46489,512)] (by decide +kernel)
private theorem r52836 : OptReplay.Span certDb 52836 52837 :=
  OptReplay.advanceRup certDb 52836 [(814,239), (44857,191), (822,215), (45746,7), (46559,111), (1147,79), (26696,63), (24611,87), (1261,236), (51505,207), (1246,188), (1252,212), (5861,205), (1249,512)] (by decide +kernel)
private theorem r52837 : OptReplay.Span certDb 52837 52838 :=
  OptReplay.advanceRup certDb 52837 [(46555,71), (42406,46), (7272,86), (1172,512)] (by decide +kernel)
private theorem r52838 : OptReplay.Span certDb 52838 52839 :=
  OptReplay.advanceRup certDb 52838 [(814,239), (44857,191), (822,215), (52837,6), (38356,39), (48310,103), (46560,15), (33939,31), (1172,47), (34619,119), (37117,63), (52137,207), (41269,174), (5633,167), (1240,164), (48811,158), (40005,229), (5599,231), (1258,512)] (by decide +kernel)
private theorem r52839 : OptReplay.Span certDb 52839 52840 :=
  OptReplay.advanceRup certDb 52839 [(814,239), (44857,191), (1246,188), (32999,205), (40005,229), (47538,197), (17618,237), (7413,512)] (by decide +kernel)
private theorem r52840 : OptReplay.Span certDb 52840 52841 :=
  OptReplay.advanceRup certDb 52840 [(822,215), (52838,87), (1252,212), (814,239), (52837,6), (38356,39), (46555,71), (48310,103), (46560,15), (41269,174), (5633,167), (1240,164), (52839,62), (48813,31), (42126,79), (6526,119), (48608,512)] (by decide +kernel)
private theorem r52841 : OptReplay.Span certDb 52841 52842 :=
  OptReplay.advanceRup certDb 52841 [(49169,39), (52837,6), (48310,103), (46555,71), (42005,127), (46560,15), (52840,46), (49647,79), (7014,31), (6531,119), (1200,63), (33429,512)] (by decide +kernel)
private theorem r52842 : OptReplay.Span certDb 52842 52843 :=
  OptReplay.advanceRup certDb 52842 [(24489,2), (49148,512)] (by decide +kernel)
private theorem r52843 : OptReplay.Span certDb 52843 52844 :=
  OptReplay.advanceRup certDb 52843 [(42251,267), (44670,291), (7278,270), (7296,294), (37208,512)] (by decide +kernel)
private theorem r52844 : OptReplay.Span certDb 52844 52845 :=
  OptReplay.advanceRup certDb 52844 [(32550,31), (6714,79), (13952,512)] (by decide +kernel)
private theorem r52845 : OptReplay.Span certDb 52845 52846 :=
  OptReplay.advanceRup certDb 52845 [(13981,46), (7324,78), (49647,512)] (by decide +kernel)
private theorem r52846 : OptReplay.Span certDb 52846 52847 :=
  OptReplay.advanceRup certDb 52846 [(1200,55), (48482,6), (31793,512)] (by decide +kernel)
private theorem r52847 : OptReplay.Span certDb 52847 52848 :=
  OptReplay.advanceRup certDb 52847 [(494,369), (36802,313), (7439,240), (7405,184), (21807,512)] (by decide +kernel)
private theorem r52848 : OptReplay.Span certDb 52848 52849 :=
  OptReplay.advanceRup certDb 52848 [(49017,224), (48896,512)] (by decide +kernel)
private theorem r52849 : OptReplay.Span certDb 52849 52850 :=
  OptReplay.advanceRup certDb 52849 [(23537,176), (843,241), (39802,209), (7439,368), (7420,336), (4136,512)] (by decide +kernel)
private theorem r52850 : OptReplay.Span certDb 52850 52851 :=
  OptReplay.advanceRup certDb 52850 [(45762,355), (672,283), (13940,512)] (by decide +kernel)
private theorem r52851 : OptReplay.Span certDb 52851 52852 :=
  OptReplay.advanceRup certDb 52851 [(1063,123), (26022,75), (41926,3), (7345,378), (7324,330), (3542,355), (3557,347), (47324,371), (13940,282), (45742,512)] (by decide +kernel)
private theorem r52852 : OptReplay.Span certDb 52852 52853 :=
  OptReplay.advanceRup certDb 52852 [(7319,66), (13939,2), (37808,512)] (by decide +kernel)
private theorem r52853 : OptReplay.Span certDb 52853 52854 :=
  OptReplay.advanceRup certDb 52853 [(681,295), (31869,351), (13969,512)] (by decide +kernel)
private theorem r52854 : OptReplay.Span certDb 52854 52855 :=
  OptReplay.advanceRup certDb 52854 [(139,461), (49552,500), (1248,458), (37618,512)] (by decide +kernel)
private theorem r52855 : OptReplay.Span certDb 52855 52856 :=
  OptReplay.advanceRup certDb 52855 [(1101,19), (27426,98), (42121,412), (38611,492), (48452,405), (1233,402), (31686,67), (42666,43), (41926,3), (26022,75), (23669,107), (48903,474), (23289,35), (1063,123), (22672,419), (37618,459), (25714,461), (1248,512)] (by decide +kernel)
private theorem r52856 : OptReplay.Span certDb 52856 52857 :=
  OptReplay.advanceRup certDb 52856 [(7280,10), (46595,395), (21380,426), (27415,467), (3061,459), (46584,483), (2393,491), (46542,450), (24402,475), (45719,35), (1254,476), (1239,420), (34305,493), (18184,405), (49995,512)] (by decide +kernel)
private theorem r52857 : OptReplay.Span certDb 52857 52858 :=
  OptReplay.advanceRup certDb 52857 [(7345,378), (13979,314), (48378,274), (3604,512)] (by decide +kernel)
private theorem r52858 : OptReplay.Span certDb 52858 52859 :=
  OptReplay.advanceRup certDb 52858 [(505,335), (7305,302), (13981,310), (32140,512)] (by decide +kernel)
private theorem r52859 : OptReplay.Span certDb 52859 52860 :=
  OptReplay.advanceRup certDb 52859 [(49400,7), (5634,247), (6049,223), (1264,244), (52774,188), (39520,197), (50878,157), (33253,236), (42694,205), (44790,512)] (by decide +kernel)
private theorem r52860 : OptReplay.Span certDb 52860 52861 :=
  OptReplay.advanceRup certDb 52860 [(43439,19), (27814,115), (45654,512)] (by decide +kernel)
private theorem r52861 : OptReplay.Span certDb 52861 52862 :=
  OptReplay.advanceRup certDb 52861 [(21384,482), (27344,451), (43439,19), (38690,3), (27421,411), (52776,475), (49396,403), (27416,442), (1233,404), (41778,469), (52860,11), (7280,26), (47679,42), (7279,114), (43056,83), (37816,66), (22634,501), (46287,493), (8903,508), (47352,389), (50403,429), (44147,460), (45569,420), (39844,512)] (by decide +kernel)
private theorem r52862 : OptReplay.Span certDb 52862 52863 :=
  OptReplay.advanceRup certDb 52862 [(21384,498), (34958,512)] (by decide +kernel)
private theorem r52863 : OptReplay.Span certDb 52863 52864 :=
  OptReplay.advanceRup certDb 52863 [(44934,238), (5808,207), (5631,247), (1249,204), (50743,512)] (by decide +kernel)
private theorem r52864 : OptReplay.Span certDb 52864 52865 :=
  OptReplay.advanceRup certDb 52864 [(52859,167), (41292,174), (1240,164), (49928,215), (6162,207), (1252,212), (1249,204), (42466,512)] (by decide +kernel)
private theorem r52865 : OptReplay.Span certDb 52865 52866 :=
  OptReplay.advanceRup certDb 52865 [(1252,212), (51462,191), (41285,198), (45870,246), (1246,188), (45869,167), (47975,207), (35745,512)] (by decide +kernel)
private theorem r52866 : OptReplay.Span certDb 52866 52867 :=
  OptReplay.advanceRup certDb 52866 [(40796,321), (36803,305), (30931,512)] (by decide +kernel)
private theorem r52867 : OptReplay.Span certDb 52867 52868 :=
  OptReplay.advanceRup certDb 52867 [(27375,335), (7496,512)] (by decide +kernel)
private theorem r52868 : OptReplay.Span certDb 52868 52869 :=
  OptReplay.advanceRup certDb 52868 [(38708,311), (45477,263), (23500,343), (52867,512)] (by decide +kernel)
private theorem r52869 : OptReplay.Span certDb 52869 52870 :=
  OptReplay.advanceRup certDb 52869 [(7475,286), (7496,334), (52867,262), (19516,375), (34753,366), (4231,512)] (by decide +kernel)
private theorem r52870 : OptReplay.Span certDb 52870 52871 :=
  OptReplay.advanceRup certDb 52870 [(37808,67), (21536,11), (7319,322), (7278,266), (28708,512)] (by decide +kernel)
private theorem r52871 : OptReplay.Span certDb 52871 52872 :=
  OptReplay.advanceRup certDb 52871 [(46560,95), (22561,39), (7300,512)] (by decide +kernel)
private theorem r52872 : OptReplay.Span certDb 52872 52873 :=
  OptReplay.advanceRup certDb 52872 [(1095,99), (48330,19), (7336,354), (7286,274), (35825,512)] (by decide +kernel)
private theorem r52873 : OptReplay.Span certDb 52873 52874 :=
  OptReplay.advanceRup certDb 52873 [(46518,354), (35825,512)] (by decide +kernel)
private theorem r52874 : OptReplay.Span certDb 52874 52875 :=
  OptReplay.advanceRup certDb 52874 [(1206,43), (1209,19), (7305,298), (7286,274), (417,363), (52873,512)] (by decide +kernel)
private theorem r52875 : OptReplay.Span certDb 52875 52876 :=
  OptReplay.advanceRup certDb 52875 [(49401,23), (49647,47), (50260,103), (1147,71), (1148,31), (22562,39), (1145,87), (1234,148), (47012,213), (43544,157), (48816,238), (1252,214), (1237,158), (43504,223), (49928,175), (1243,172), (50604,205), (51582,141), (51585,228), (7366,220), (32398,207), (34210,237), (33221,247), (8904,252), (36679,512)] (by decide +kernel)
private theorem r52876 : OptReplay.Span certDb 52876 52877 :=
  OptReplay.advanceRup certDb 52876 [(1237,158), (21722,223), (34070,231), (1258,228), (36660,236), (866,205), (5835,173), (5834,181), (36954,188), (1243,174), (41508,238), (5827,512)] (by decide +kernel)
private theorem r52877 : OptReplay.Span certDb 52877 52878 :=
  OptReplay.advanceRup certDb 52877 [(21722,223), (34070,231), (1258,228), (34151,253), (5975,173), (1243,174), (6162,207), (5827,239), (35704,191), (8889,512)] (by decide +kernel)
private theorem r52878 : OptReplay.Span certDb 52878 52879 :=
  OptReplay.advanceRup certDb 52878 [(25226,377), (716,273), (36585,512)] (by decide +kernel)
private theorem r52879 : OptReplay.Span certDb 52879 52880 :=
  OptReplay.advanceRup certDb 52879 [(6019,225), (6181,201), (14073,512)] (by decide +kernel)
private theorem r52880 : OptReplay.Span certDb 52880 52881 :=
  OptReplay.advanceRup certDb 52880 [(42789,241), (52879,177), (41271,310), (4965,287), (7377,152), (6204,161), (6021,225), (7382,512)] (by decide +kernel)
private theorem r52881 : OptReplay.Span certDb 52881 52882 :=
  OptReplay.advanceRup certDb 52881 [(7416,206), (14028,222), (5932,512)] (by decide +kernel)
private theorem r52882 : OptReplay.Span certDb 52882 52883 :=
  OptReplay.advanceRup certDb 52882 [(48709,3), (1105,11), (50041,75), (31447,35), (23356,59), (7268,42), (7278,266), (7315,314), (32756,107), (25619,378), (610,347), (40781,259), (32436,299), (39785,512)] (by decide +kernel)
private theorem r52883 : OptReplay.Span certDb 52883 52884 :=
  OptReplay.advanceRup certDb 52883 [(37002,87), (6473,95), (39295,512)] (by decide +kernel)
private theorem r52884 : OptReplay.Span certDb 52884 52885 :=
  OptReplay.advanceRup certDb 52884 [(527,331), (38080,259), (47546,512)] (by decide +kernel)
private theorem r52885 : OptReplay.Span certDb 52885 52886 :=
  OptReplay.advanceRup certDb 52885 [(39265,107), (48762,389), (37905,91), (43509,443), (42035,450), (23485,507), (27344,498), (27317,426), (28486,483), (34957,419), (23492,403), (23233,491), (2015,475), (50148,493), (1260,512)] (by decide +kernel)
private theorem r52886 : OptReplay.Span certDb 52886 52887 :=
  OptReplay.advanceRup certDb 52886 [(47089,58), (37905,91), (37931,419), (7571,498), (1254,476), (1239,420), (34084,443), (34578,491), (18196,405), (25107,403), (24535,492), (40172,468), (22520,512)] (by decide +kernel)
private theorem r52887 : OptReplay.Span certDb 52887 52888 :=
  OptReplay.advanceRup certDb 52887 [(21381,450), (26811,443), (38359,419), (27344,498), (2362,491), (1239,420), (34579,493), (1260,512)] (by decide +kernel)
private theorem r52888 : OptReplay.Span certDb 52888 52889 :=
  OptReplay.advanceRup certDb 52888 [(7508,456), (21378,384), (42291,336), (48564,281), (7476,408), (38037,289), (3084,417), (7478,512)] (by decide +kernel)
private theorem r52889 : OptReplay.Span certDb 52889 52890 :=
  OptReplay.advanceRup certDb 52889 [(48570,496), (48567,512)] (by decide +kernel)
private theorem r52890 : OptReplay.Span certDb 52890 52891 :=
  OptReplay.advanceRup certDb 52890 [(24256,443), (7500,440), (25186,426), (38362,507), (2025,411), (38358,419), (2016,459), (27828,491), (37351,451), (37733,467), (7508,456), (52888,256), (45414,280), (45413,288), (33969,336), (52889,512)] (by decide +kernel)
private theorem r52891 : OptReplay.Span certDb 52891 52892 :=
  OptReplay.advanceRup certDb 52891 [(27535,335), (38539,512)] (by decide +kernel)
private theorem r52892 : OptReplay.Span certDb 52892 52893 :=
  OptReplay.advanceRup certDb 52892 [(7345,382), (26669,375), (33723,351), (13992,512)] (by decide +kernel)
private theorem r52893 : OptReplay.Span certDb 52893 52894 :=
  OptReplay.advanceRup certDb 52893 [(47757,111), (1059,7), (35075,15), (48139,23), (7272,70), (51036,512)] (by decide +kernel)
private theorem r52894 : OptReplay.Span certDb 52894 52895 :=
  OptReplay.advanceRup certDb 52894 [(1234,148), (45389,177), (876,141), (40718,181), (7400,512)] (by decide +kernel)
private theorem r52895 : OptReplay.Span certDb 52895 52896 :=
  OptReplay.advanceRup certDb 52895 [(41805,263), (33723,287), (589,327), (3295,303), (7291,30), (7319,70), (13938,14), (52779,512)] (by decide +kernel)
private theorem r52896 : OptReplay.Span certDb 52896 52897 :=
  OptReplay.advanceRup certDb 52896 [(7345,382), (7296,294), (52895,351), (13992,374), (46574,263), (45691,327), (3228,303), (3231,287), (7319,70), (13938,14), (7291,30), (52779,512)] (by decide +kernel)
private theorem r52897 : OptReplay.Span certDb 52897 52898 :=
  OptReplay.advanceRup certDb 52897 [(45691,375), (37256,335), (38539,512)] (by decide +kernel)
private theorem r52898 : OptReplay.Span certDb 52898 52899 :=
  OptReplay.advanceRup certDb 52898 [(7296,294), (681,263), (52897,303), (7305,46), (13938,14), (43600,512)] (by decide +kernel)
private theorem r52899 : OptReplay.Span certDb 52899 52900 :=
  OptReplay.advanceRup certDb 52899 [(44248,31), (38804,103), (13940,512)] (by decide +kernel)
private theorem r52900 : OptReplay.Span certDb 52900 52901 :=
  OptReplay.advanceRup certDb 52900 [(1138,27), (1121,11), (35862,123), (38302,3), (26204,512)] (by decide +kernel)
private theorem r52901 : OptReplay.Span certDb 52901 52902 :=
  OptReplay.advanceRup certDb 52901 [(34570,477), (47667,509), (27822,396), (8888,428), (50030,512)] (by decide +kernel)
private theorem r52902 : OptReplay.Span certDb 52902 52903 :=
  OptReplay.advanceRup certDb 52902 [(37208,271), (40661,327), (7278,14), (7319,70), (38699,512)] (by decide +kernel)
private theorem r52903 : OptReplay.Span certDb 52903 52904 :=
  OptReplay.advanceRup certDb 52903 [(1252,214), (50012,244), (48998,238), (45814,207), (822,247), (50375,223), (43606,191), (48739,512)] (by decide +kernel)
private theorem r52904 : OptReplay.Span certDb 52904 52905 :=
  OptReplay.advanceRup certDb 52904 [(47012,149), (7369,144), (997,193), (1044,137), (7408,196), (7359,140), (36811,229), (49939,236), (49940,512)] (by decide +kernel)
private theorem r52905 : OptReplay.Span certDb 52905 52906 :=
  OptReplay.advanceRup certDb 52905 [(13969,322), (7296,290), (20473,512)] (by decide +kernel)
private theorem r52906 : OptReplay.Span certDb 52906 52907 :=
  OptReplay.advanceRup certDb 52906 [(1242,426), (27415,467), (48762,389), (1251,82), (7533,452), (38508,3), (42777,19), (142,493), (47679,10), (35997,115), (40774,27), (38742,512)] (by decide +kernel)
private theorem r52907 : OptReplay.Span certDb 52907 52908 :=
  OptReplay.advanceRup certDb 52907 [(1242,426), (48762,389), (38508,3), (42777,19), (47679,10), (40774,27), (28439,67), (38742,114), (34536,509), (46566,51), (26022,75), (36966,58), (48903,474), (37532,459), (31587,461), (1248,512)] (by decide +kernel)
private theorem r52908 : OptReplay.Span certDb 52908 52909 :=
  OptReplay.advanceRup certDb 52908 [(123,497), (22867,241), (7438,512)] (by decide +kernel)
private theorem r52909 : OptReplay.Span certDb 52909 52910 :=
  OptReplay.advanceRup certDb 52909 [(42072,257), (34481,377), (26478,512)] (by decide +kernel)
private theorem r52910 : OptReplay.Span certDb 52910 52911 :=
  OptReplay.advanceRup certDb 52910 [(27415,467), (46540,395), (38362,507), (27380,393), (27696,465), (7460,266), (7510,338), (44594,379), (477,371), (4371,347), (7524,504), (40362,497), (35702,473), (14127,512)] (by decide +kernel)
private theorem r52911 : OptReplay.Span certDb 52911 52912 :=
  OptReplay.advanceRup certDb 52911 [(30087,338), (4371,347), (22674,512)] (by decide +kernel)
private theorem r52912 : OptReplay.Span certDb 52912 52913 :=
  OptReplay.advanceRup certDb 52912 [(621,345), (4721,353), (7516,474), (7518,482), (2593,512)] (by decide +kernel)
private theorem r52913 : OptReplay.Span certDb 52913 52914 :=
  OptReplay.advanceRup certDb 52913 [(1242,428), (46743,444), (44830,460), (41984,512)] (by decide +kernel)
private theorem r52914 : OptReplay.Span certDb 52914 52915 :=
  OptReplay.advanceRup certDb 52914 [(48752,106), (49345,477), (44449,91), (1254,512)] (by decide +kernel)
private theorem r52915 : OptReplay.Span certDb 52915 52916 :=
  OptReplay.advanceRup certDb 52915 [(41698,476), (47352,405), (45711,421), (37493,485), (24597,469), (49359,512)] (by decide +kernel)
private theorem r52916 : OptReplay.Span certDb 52916 52917 :=
  OptReplay.advanceRup certDb 52916 [(7404,188), (5700,173), (5680,221), (7390,168), (14047,192), (40368,512)] (by decide +kernel)
private theorem r52917 : OptReplay.Span certDb 52917 52918 :=
  OptReplay.advanceRup certDb 52917 [(47012,213), (47058,229), (51565,512)] (by decide +kernel)
private theorem r52918 : OptReplay.Span certDb 52918 52919 :=
  OptReplay.advanceRup certDb 52918 [(5775,153), (5773,185), (7376,156), (7404,188), (1009,512)] (by decide +kernel)
private theorem r52919 : OptReplay.Span certDb 52919 52920 :=
  OptReplay.advanceRup certDb 52919 [(5767,201), (1015,185), (7415,204), (7404,188), (34610,237), (45504,141), (7365,512)] (by decide +kernel)
private theorem r52920 : OptReplay.Span certDb 52920 52921 :=
  OptReplay.advanceRup certDb 52920 [(1032,141), (51567,180), (48907,157), (7365,236), (1005,189), (52070,220), (43677,213), (51562,512)] (by decide +kernel)
private theorem r52921 : OptReplay.Span certDb 52921 52922 :=
  OptReplay.advanceRup certDb 52921 [(854,137), (796,225), (48824,512)] (by decide +kernel)
private theorem r52922 : OptReplay.Span certDb 52922 52923 :=
  OptReplay.advanceRup certDb 52922 [(47352,405), (41729,444), (7542,396), (39810,461), (46013,512)] (by decide +kernel)
private theorem r52923 : OptReplay.Span certDb 52923 52924 :=
  OptReplay.advanceRup certDb 52923 [(48823,143), (7420,342), (7360,270), (40762,512)] (by decide +kernel)
private theorem r52924 : OptReplay.Span certDb 52924 52925 :=
  OptReplay.advanceRup certDb 52924 [(49157,27), (42337,10), (1236,410), (22347,43), (18155,512)] (by decide +kernel)
private theorem r52925 : OptReplay.Span certDb 52925 52926 :=
  OptReplay.advanceRup certDb 52925 [(31660,59), (1245,442), (332,411), (22942,499), (1236,26), (44179,512)] (by decide +kernel)
private theorem r52926 : OptReplay.Span certDb 52926 52927 :=
  OptReplay.advanceRup certDb 52926 [(52922,492), (41698,476), (40406,413), (44719,429), (45723,451), (45711,421), (22347,43), (1242,426), (48762,106), (48761,411), (35071,123), (38357,67), (1236,26), (26203,91), (41936,59), (37706,115), (35769,512)] (by decide +kernel)
private theorem r52927 : OptReplay.Span certDb 52927 52928 :=
  OptReplay.advanceRup certDb 52927 [(7360,142), (7278,14), (51578,512)] (by decide +kernel)
private theorem r52928 : OptReplay.Span certDb 52928 52929 :=
  OptReplay.advanceRup certDb 52928 [(50977,280), (31092,272), (726,512)] (by decide +kernel)
private theorem r52929 : OptReplay.Span certDb 52929 52930 :=
  OptReplay.advanceRup certDb 52929 [(24540,267), (690,323), (47018,283), (7460,394), (22749,451), (38363,411), (46540,466), (2358,475), (25214,459), (7502,320), (31210,345), (28524,329), (7516,346), (16768,330), (4866,512)] (by decide +kernel)
private theorem r52930 : OptReplay.Span certDb 52930 52931 :=
  OptReplay.advanceRup certDb 52930 [(21381,466), (22399,507), (32671,394), (7476,280), (2358,475), (676,329), (44664,353), (27347,377), (43919,345), (21388,354), (7516,346), (50518,371), (40813,512)] (by decide +kernel)
private theorem r52931 : OptReplay.Span certDb 52931 52932 :=
  OptReplay.advanceRup certDb 52931 [(21381,466), (27415,427), (52929,275), (22399,507), (50195,313), (52930,410), (38363,395), (27421,418), (7460,266), (17704,347), (51184,299), (7488,296), (24055,329), (27347,377), (34849,379), (40519,307), (29148,323), (7502,320), (31210,345), (22416,273), (7516,474), (44675,512)] (by decide +kernel)
private theorem r52932 : OptReplay.Span certDb 52932 52933 :=
  OptReplay.advanceRup certDb 52932 [(52929,275), (21381,466), (52931,282), (751,267), (573,355), (7460,394), (7463,370), (38363,411), (41460,482), (33475,419), (2358,475), (25214,459), (33495,307), (4025,347), (99,499), (7516,344), (30923,377), (30926,281), (44661,329), (14098,512)] (by decide +kernel)
private theorem r52933 : OptReplay.Span certDb 52933 52934 :=
  OptReplay.advanceRup certDb 52933 [(23561,338), (42088,512)] (by decide +kernel)
private theorem r52934 : OptReplay.Span certDb 52934 52935 :=
  OptReplay.advanceRup certDb 52934 [(47018,275), (43485,347), (48847,512)] (by decide +kernel)
private theorem r52935 : OptReplay.Span certDb 52935 52936 :=
  OptReplay.advanceRup certDb 52935 [(7324,334), (46259,127), (32220,383), (7345,512)] (by decide +kernel)
private theorem r52936 : OptReplay.Span certDb 52936 52937 :=
  OptReplay.advanceRup certDb 52936 [(803,249), (44821,161), (875,173), (34114,253), (14002,136), (7355,156), (52185,217), (936,221), (7426,512)] (by decide +kernel)
private theorem r52937 : OptReplay.Span certDb 52937 52938 :=
  OptReplay.advanceRup certDb 52937 [(7359,136), (14022,232), (42502,177), (23537,512)] (by decide +kernel)
private theorem r52938 : OptReplay.Span certDb 52938 52939 :=
  OptReplay.advanceRup certDb 52938 [(49344,157), (50024,512)] (by decide +kernel)
private theorem r52939 : OptReplay.Span certDb 52939 52940 :=
  OptReplay.advanceRup certDb 52939 [(52938,212), (52936,132), (51567,180), (48907,157), (8606,221), (41773,189), (37048,512)] (by decide +kernel)
private theorem r52940 : OptReplay.Span certDb 52940 52941 :=
  OptReplay.advanceRup certDb 52940 [(803,249), (35992,233), (48609,512)] (by decide +kernel)
private theorem r52941 : OptReplay.Span certDb 52941 52942 :=
  OptReplay.advanceRup certDb 52941 [(803,249), (52185,137), (43972,200), (7361,240), (5726,512)] (by decide +kernel)
private theorem r52942 : OptReplay.Span certDb 52942 52943 :=
  OptReplay.advanceRup certDb 52942 [(834,221), (839,165), (7404,188), (16687,196), (52268,252), (5401,512)] (by decide +kernel)
private theorem r52943 : OptReplay.Span certDb 52943 52944 :=
  OptReplay.advanceRup certDb 52943 [(44662,307), (50124,347), (21379,304), (7516,344), (36803,512)] (by decide +kernel)
private theorem r52944 : OptReplay.Span certDb 52944 52945 :=
  OptReplay.advanceRup certDb 52944 [(27317,451), (40796,345), (7516,346), (50196,315), (7500,312), (4156,369), (34474,297), (7522,370), (7488,298), (37917,512)] (by decide +kernel)
private theorem r52945 : OptReplay.Span certDb 52945 52946 :=
  OptReplay.advanceRup certDb 52945 [(17704,362), (23636,306), (44233,355), (48309,353), (7518,512)] (by decide +kernel)
private theorem r52946 : OptReplay.Span certDb 52946 52947 :=
  OptReplay.advanceRup certDb 52946 [(27696,385), (277,449), (36854,441), (7551,416), (2648,481), (27317,451), (7502,320), (44791,329), (2974,425), (280,433), (121,497), (7460,266), (51184,299), (7488,296), (52945,347), (7516,344), (31210,305), (50176,504), (621,313), (42759,512)] (by decide +kernel)
private theorem r52947 : OptReplay.Span certDb 52947 52948 :=
  OptReplay.advanceRup certDb 52947 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (27317,451), (121,497), (7502,320), (52946,264), (40796,345), (52944,282), (7516,346), (573,355), (4025,371), (7518,352), (7522,368), (4108,512)] (by decide +kernel)
private theorem r52948 : OptReplay.Span certDb 52948 52949 :=
  OptReplay.advanceRup certDb 52948 [(569,355), (7518,352), (52943,283), (40829,299), (52944,321), (7488,296), (43360,305), (42794,369), (21379,306), (7522,370), (38774,512)] (by decide +kernel)
private theorem r52949 : OptReplay.Span certDb 52949 52950 :=
  OptReplay.advanceRup certDb 52949 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (121,497), (52947,322), (690,275), (569,355), (7518,352), (52948,265), (7460,266), (25125,291), (51184,299), (29148,378), (4875,347), (42251,371), (7488,296), (37735,306), (40781,315), (7516,344), (7522,368), (45054,337), (7500,312), (32640,329), (32591,512)] (by decide +kernel)
private theorem r52950 : OptReplay.Span certDb 52950 52951 :=
  OptReplay.advanceRup certDb 52950 [(582,281), (36493,328), (36026,273), (24300,297), (4098,345), (34854,305), (7488,298), (7516,346), (21379,306), (4883,512)] (by decide +kernel)
private theorem r52951 : OptReplay.Span certDb 52951 52952 :=
  OptReplay.advanceRup certDb 52951 [(34914,377), (582,281), (52950,369), (39862,344), (7522,370), (4697,313), (4052,315), (7500,512)] (by decide +kernel)
private theorem r52952 : OptReplay.Span certDb 52952 52953 :=
  OptReplay.advanceRup certDb 52952 [(568,291), (42645,347), (488,275), (4052,315), (412,379), (29172,338), (32068,512)] (by decide +kernel)
private theorem r52953 : OptReplay.Span certDb 52953 52954 :=
  OptReplay.advanceRup certDb 52953 [(7460,266), (50174,328), (50175,305), (21379,306), (25619,378), (50197,347), (25964,299), (7516,344), (7488,296), (32516,512)] (by decide +kernel)
private theorem r52954 : OptReplay.Span certDb 52954 52955 :=
  OptReplay.advanceRup certDb 52954 [(7460,266), (52951,353), (7518,354), (52952,371), (7522,368), (52953,313), (7500,314), (4661,307), (610,347), (21379,304), (7516,344), (50198,512)] (by decide +kernel)
private theorem r52955 : OptReplay.Span certDb 52955 52956 :=
  OptReplay.advanceRup certDb 52955 [(27696,385), (21378,256), (277,449), (36854,441), (7551,416), (2974,425), (2648,481), (27317,451), (280,433), (121,497), (7460,266), (52954,323), (7502,320), (33920,306), (36624,368), (28468,345), (50197,347), (7516,512)] (by decide +kernel)
private theorem r52956 : OptReplay.Span certDb 52956 52957 :=
  OptReplay.advanceRup certDb 52956 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (31282,405), (23644,477), (45496,421), (31284,389), (7532,428), (47492,452), (27833,469), (23642,437), (23650,493), (51531,466), (32,509), (1904,485), (51533,443), (34512,490), (45527,395), (27415,427), (27317,451), (40521,507), (280,433), (1248,458), (47645,483), (37765,475), (19967,403), (19984,499), (52949,259), (21378,256), (52955,264), (28492,321), (25752,305), (24790,345), (738,297), (7502,322), (21379,306), (7516,346), (7488,298), (4869,275), (4868,283), (48192,291), (4883,267), (25433,378), (48872,512)] (by decide +kernel)
private theorem r52957 : OptReplay.Span certDb 52957 52958 :=
  OptReplay.advanceRup certDb 52957 [(610,315), (50415,291), (28492,321), (25752,305), (738,297), (21379,306), (43780,259), (49317,379), (52141,275), (4868,283), (25433,512)] (by decide +kernel)
private theorem r52958 : OptReplay.Span certDb 52958 52959 :=
  OptReplay.advanceRup certDb 52958 [(277,449), (280,433), (27696,385), (610,315), (7500,312), (52957,257), (21378,258), (569,355), (3561,379), (4871,299), (44646,362), (7488,296), (52934,283), (443,377), (21388,408), (7524,504), (1722,512)] (by decide +kernel)
private theorem r52959 : OptReplay.Span certDb 52959 52960 :=
  OptReplay.advanceRup certDb 52959 [(40797,321), (43360,512)] (by decide +kernel)
private theorem r52960 : OptReplay.Span certDb 52960 52961 :=
  OptReplay.advanceRup certDb 52960 [(27415,427), (277,449), (7551,416), (2648,481), (2974,425), (52958,347), (34512,490), (280,433), (690,275), (649,339), (569,355), (48847,363), (23914,370), (38774,307), (21379,304), (39847,329), (36803,345), (7516,474), (37179,459), (2334,483), (7518,352), (52959,297), (7488,298), (40829,282), (5231,315), (5148,331), (7500,312), (7508,456), (3676,377), (2429,489), (29598,512)] (by decide +kernel)
private theorem r52961 : OptReplay.Span certDb 52961 52962 :=
  OptReplay.advanceRup certDb 52961 [(277,449), (7551,416), (2974,425), (2648,481), (27415,427), (280,433), (27696,385), (52958,347), (52960,259), (21378,256), (48788,377), (25752,305), (738,297), (21379,306), (7488,298), (49317,379), (52141,275), (723,291), (707,315), (32465,370), (25433,282), (7524,504), (44589,363), (1653,489), (14116,512)] (by decide +kernel)
private theorem r52962 : OptReplay.Span certDb 52962 52963 :=
  OptReplay.advanceRup certDb 52962 [(27696,385), (21378,258), (27415,427), (27317,451), (277,449), (7502,320), (34512,490), (45527,395), (121,497), (671,331), (707,315), (4062,371), (5307,275), (45252,346), (7500,312), (23638,355), (28470,283), (26785,369), (7522,498), (19984,459), (99,483), (7508,456), (7518,352), (2951,409), (3673,377), (21388,512)] (by decide +kernel)
private theorem r52963 : OptReplay.Span certDb 52963 52964 :=
  OptReplay.advanceRup certDb 52963 [(27696,385), (27415,427), (27317,451), (277,449), (7502,320), (28492,257), (21378,258), (34512,490), (121,497), (37929,315), (4864,331), (37732,274), (7500,312), (50178,498), (4720,353), (19984,459), (99,483), (14124,488), (7508,456), (2429,512)] (by decide +kernel)
private theorem r52964 : OptReplay.Span certDb 52964 52965 :=
  OptReplay.advanceRup certDb 52964 [(44821,161), (877,201), (35992,209), (7415,204), (35994,137), (44738,173), (7359,140), (14002,132), (870,237), (1043,149), (790,213), (35185,181), (49285,512)] (by decide +kernel)
private theorem r52965 : OptReplay.Span certDb 52965 52966 :=
  OptReplay.advanceRup certDb 52965 [(35185,205), (785,229), (50151,245), (7413,196), (14075,220), (8524,512)] (by decide +kernel)
private theorem r52966 : OptReplay.Span certDb 52966 52967 :=
  OptReplay.advanceRup certDb 52966 [(914,153), (803,249), (44821,161), (44743,173), (52965,133), (14002,136), (52080,145), (42502,177), (52185,217), (7371,184), (7421,240), (41752,512)] (by decide +kernel)
private theorem r52967 : OptReplay.Span certDb 52967 52968 :=
  OptReplay.advanceRup certDb 52967 [(803,249), (51352,185), (41771,512)] (by decide +kernel)
private theorem r52968 : OptReplay.Span certDb 52968 52969 :=
  OptReplay.advanceRup certDb 52968 [(829,245), (52938,512)] (by decide +kernel)
private theorem r52969 : OptReplay.Span certDb 52969 52970 :=
  OptReplay.advanceRup certDb 52969 [(803,249), (48609,217), (7426,220), (930,205), (7415,200), (49276,240), (5730,512)] (by decide +kernel)
private theorem r52970 : OptReplay.Span certDb 52970 52971 :=
  OptReplay.advanceRup certDb 52970 [(52966,236), (829,245), (34114,213), (49344,157), (50024,512)] (by decide +kernel)
private theorem r52971 : OptReplay.Span certDb 52971 52972 :=
  OptReplay.advanceRup certDb 52971 [(52969,209), (52970,512)] (by decide +kernel)
private theorem r52972 : OptReplay.Span certDb 52972 52973 :=
  OptReplay.advanceRup certDb 52972 [(803,249), (7442,252), (52964,233), (52967,177), (7400,180), (52971,141), (7359,136), (50031,245), (1044,145), (52937,512)] (by decide +kernel)
private theorem r52973 : OptReplay.Span certDb 52973 52974 :=
  OptReplay.advanceRup certDb 52973 [(781,237), (51553,213), (784,157), (778,245), (44743,173), (902,165), (50228,149), (898,205), (5431,221), (5441,189), (50029,512)] (by decide +kernel)
private theorem r52974 : OptReplay.Span certDb 52974 52975 :=
  OptReplay.advanceRup certDb 52974 [(781,237), (51553,213), (778,245), (967,209), (23959,137), (46813,249), (7359,140), (14075,220), (36411,512)] (by decide +kernel)
private theorem r52975 : OptReplay.Span certDb 52975 52976 :=
  OptReplay.advanceRup certDb 52975 [(778,245), (52973,181), (7400,176), (52974,201), (7415,204), (43645,141), (5429,221), (7359,136), (7426,216), (49018,209), (23759,193), (52176,249), (14075,512)] (by decide +kernel)
private theorem r52976 : OptReplay.Span certDb 52976 52977 :=
  OptReplay.advanceRup certDb 52976 [(7426,216), (7424,212), (41930,193), (52176,137), (959,173), (14002,512)] (by decide +kernel)
private theorem r52977 : OptReplay.Span certDb 52977 52978 :=
  OptReplay.advanceRup certDb 52977 [(7442,248), (808,209), (51567,133), (52976,220), (926,213), (930,141), (16723,216), (7359,136), (41930,193), (52176,512)] (by decide +kernel)
private theorem r52978 : OptReplay.Span certDb 52978 52979 :=
  OptReplay.advanceRup certDb 52978 [(7442,248), (812,153), (811,169), (7400,176), (46813,201), (7415,204), (46799,161), (46925,241), (897,197), (899,157), (52977,244), (5665,149), (5656,221), (5660,213), (7374,188), (7426,216), (7354,132), (8565,141), (41930,193), (52176,137), (7359,512)] (by decide +kernel)
private theorem r52979 : OptReplay.Span certDb 52979 52980 :=
  OptReplay.advanceRup certDb 52979 [(52972,225), (7430,228), (52975,253), (7442,248), (52978,180), (898,205), (7415,200), (46813,177), (46831,193), (41921,217), (47470,137), (7426,220), (7359,140), (5960,213), (36413,512)] (by decide +kernel)
private theorem r52980 : OptReplay.Span certDb 52980 52981 :=
  OptReplay.advanceRup certDb 52980 [(898,205), (830,245), (7442,248), (5960,213), (5967,189), (36413,141), (7359,136), (941,217), (50404,144), (14039,160), (854,241), (47422,209), (16723,512)] (by decide +kernel)
private theorem r52981 : OptReplay.Span certDb 52981 52982 :=
  OptReplay.advanceRup certDb 52981 [(901,197), (47058,149), (785,253), (830,245), (898,205), (7415,200), (52980,221), (7424,212), (39865,237), (47440,512)] (by decide +kernel)
private theorem r52982 : OptReplay.Span certDb 52982 52983 :=
  OptReplay.advanceRup certDb 52982 [(49126,42), (50455,35), (49334,214), (24562,67), (1120,107), (49928,175), (52741,103), (7391,302), (50442,151), (32175,295), (24342,343), (1234,22), (7296,38), (41732,86), (36784,512)] (by decide +kernel)
private theorem r52983 : OptReplay.Span certDb 52983 52984 :=
  OptReplay.advanceRup certDb 52983 [(49928,175), (50443,151), (1243,46), (1234,22), (49952,512)] (by decide +kernel)
private theorem r52984 : OptReplay.Span certDb 52984 52985 :=
  OptReplay.advanceRup certDb 52984 [(1252,86), (7420,342), (45662,127), (631,327), (46471,271), (7319,70), (7278,14), (46556,512)] (by decide +kernel)
private theorem r52985 : OptReplay.Span certDb 52985 52986 :=
  OptReplay.advanceRup certDb 52985 [(48746,11), (785,253), (47058,149), (905,157), (7442,248), (52981,181), (7400,176), (51567,244), (7374,188), (827,237), (33109,221), (5671,173), (40560,213), (7426,216), (804,209), (5534,169), (52982,122), (6389,91), (43463,67), (35862,107), (24608,34), (52984,214), (49928,175), (1243,46), (7391,302), (729,271), (24342,343), (7278,14), (41732,86), (38791,71), (52785,31), (38968,111), (1172,55), (39189,512)] (by decide +kernel)
private theorem r52986 : OptReplay.Span certDb 52986 52987 :=
  OptReplay.advanceRup certDb 52986 [(5511,193), (5510,201), (5512,177), (52176,137), (7415,204), (7400,180), (7359,140), (33417,512)] (by decide +kernel)
private theorem r52987 : OptReplay.Span certDb 52987 52988 :=
  OptReplay.advanceRup certDb 52987 [(49928,175), (1243,46), (48746,11), (52986,217), (7426,220), (779,253), (7397,188), (5678,181), (7400,176), (39288,169), (5516,209), (52982,122), (7391,302), (6389,91), (729,271), (24342,343), (24608,34), (7278,14), (41732,86), (38791,71), (52785,31), (38968,111), (1172,55), (39189,512)] (by decide +kernel)
private theorem r52988 : OptReplay.Span certDb 52988 52989 :=
  OptReplay.advanceRup certDb 52988 [(779,221), (50151,181), (49285,141), (7426,216), (7400,176), (7359,136), (42507,512)] (by decide +kernel)
private theorem r52989 : OptReplay.Span certDb 52989 52990 :=
  OptReplay.advanceRup certDb 52989 [(52988,253), (7442,248), (799,233), (52986,217), (52987,236), (7426,220), (829,141), (5636,205), (47735,180), (5650,189), (48893,197), (7359,136), (7415,200), (14039,160), (5514,209), (47108,512)] (by decide +kernel)
private theorem r52990 : OptReplay.Span certDb 52990 52991 :=
  OptReplay.advanceRup certDb 52990 [(832,221), (780,253), (835,181), (7426,216), (7442,248), (7400,176), (5512,512)] (by decide +kernel)
private theorem r52991 : OptReplay.Span certDb 52991 52992 :=
  OptReplay.advanceRup certDb 52991 [(5510,201), (5512,177), (52986,172), (7415,204), (7400,180), (979,512)] (by decide +kernel)
private theorem r52992 : OptReplay.Span certDb 52992 52993 :=
  OptReplay.advanceRup certDb 52992 [(47422,209), (47108,512)] (by decide +kernel)
private theorem r52993 : OptReplay.Span certDb 52993 52994 :=
  OptReplay.advanceRup certDb 52993 [(52990,213), (48746,11), (52988,253), (7442,248), (52991,217), (7426,220), (834,141), (47593,157), (7359,136), (47068,197), (52992,161), (14039,188), (5679,173), (5638,237), (5678,181), (52989,215), (7400,176), (39288,169), (5516,209), (52982,122), (6389,91), (43463,67), (35862,107), (52984,512)] (by decide +kernel)
private theorem r52994 : OptReplay.Span certDb 52994 52995 :=
  OptReplay.advanceRup certDb 52994 [(52993,148), (840,141), (838,181), (48832,188), (7359,136), (7400,176), (5680,221), (42507,217), (7426,512)] (by decide +kernel)
private theorem r52995 : OptReplay.Span certDb 52995 52996 :=
  OptReplay.advanceRup certDb 52995 [(1007,149), (787,253), (34390,205), (7442,248), (50404,144), (41673,512)] (by decide +kernel)
private theorem r52996 : OptReplay.Span certDb 52996 52997 :=
  OptReplay.advanceRup certDb 52996 [(51567,180), (46210,197), (52995,189), (48832,149), (14039,160), (7365,236), (52992,249), (36449,253), (7442,512)] (by decide +kernel)
private theorem r52997 : OptReplay.Span certDb 52997 52998 :=
  OptReplay.advanceRup certDb 52997 [(51567,180), (930,205), (1027,173), (48894,237), (47440,213), (7413,196), (50663,252), (8524,512)] (by decide +kernel)
private theorem r52998 : OptReplay.Span certDb 52998 52999 :=
  OptReplay.advanceRup certDb 52998 [(7426,220), (52997,141), (7359,136), (52996,512)] (by decide +kernel)
private theorem r52999 : OptReplay.Span certDb 52999 53000 :=
  OptReplay.advanceRup certDb 52999 [(35185,236), (5421,512)] (by decide +kernel)
private theorem r53000 : OptReplay.Span certDb 53000 53001 :=
  OptReplay.advanceRup certDb 53000 [(40360,193), (941,201), (52176,249), (7415,204), (7442,252), (52999,512)] (by decide +kernel)
private theorem r53001 : OptReplay.Span certDb 53001 53002 :=
  OptReplay.advanceRup certDb 53001 [(27696,385), (27415,427), (27317,451), (277,449), (36854,441), (45655,410), (50136,403), (52961,323), (7502,320), (28492,257), (21378,258), (40796,345), (45527,395), (280,433), (49316,329), (1233,18), (7551,416), (2974,425), (2648,481), (34512,490), (51532,418), (121,497), (7488,298), (427,379), (52772,291), (652,339), (52962,307), (29655,363), (21379,304), (52963,347), (45252,330), (7516,474), (5164,283), (4656,355), (103,499), (2334,483), (40685,27), (1257,98), (7518,352), (4735,273), (4720,313), (23531,337), (44675,408), (1722,505), (2951,457), (52979,129), (7346,132), (41299,262), (52985,229), (7430,224), (52994,245), (51567,180), (52998,216), (53000,137), (7359,140), (52997,221), (35119,205), (7415,200), (5510,249), (937,209), (14075,512)] (by decide +kernel)
private theorem r53002 : OptReplay.Span certDb 53002 53003 :=
  OptReplay.advanceRup certDb 53002 [(51567,180), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (121,497), (50413,408), (2951,457), (7415,200), (53000,137), (5510,249), (937,209), (7359,140), (14075,220), (52997,512)] (by decide +kernel)
private theorem r53003 : OptReplay.Span certDb 53003 53004 :=
  OptReplay.advanceRup certDb 53003 [(48907,157), (51567,180), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (53002,504), (1653,489), (23415,409), (13997,248), (799,233), (805,185), (5511,193), (5513,161), (7434,236), (48826,137), (47589,253), (48893,197), (47069,149), (7359,140), (52920,165), (52997,221), (47028,189), (7387,512)] (by decide +kernel)
private theorem r53004 : OptReplay.Span certDb 53004 53005 :=
  OptReplay.advanceRup certDb 53004 [(799,233), (41673,145), (14022,512)] (by decide +kernel)
private theorem r53005 : OptReplay.Span certDb 53005 53006 :=
  OptReplay.advanceRup certDb 53005 [(48907,157), (51567,180), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (121,497), (7430,224), (53003,217), (7426,220), (52997,141), (7359,136), (46210,197), (7413,236), (47589,253), (53004,249), (13997,408), (7442,504), (1722,512)] (by decide +kernel)
private theorem r53006 : OptReplay.Span certDb 53006 53007 :=
  OptReplay.advanceRup certDb 53006 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (121,497), (1722,505), (2951,457), (52981,512)] (by decide +kernel)
private theorem r53007 : OptReplay.Span certDb 53007 53008 :=
  OptReplay.advanceRup certDb 53007 [(785,253), (40590,189), (44825,512)] (by decide +kernel)
private theorem r53008 : OptReplay.Span certDb 53008 53009 :=
  OptReplay.advanceRup certDb 53008 [(53004,249), (47108,208), (47529,177), (49821,145), (47525,233), (14022,512)] (by decide +kernel)
private theorem r53009 : OptReplay.Span certDb 53009 53010 :=
  OptReplay.advanceRup certDb 53009 [(46480,91), (46238,512)] (by decide +kernel)
private theorem r53010 : OptReplay.Span certDb 53010 53011 :=
  OptReplay.advanceRup certDb 53010 [(48709,3), (34512,490), (45527,395), (45655,410), (27415,427), (27317,451), (1254,474), (7329,122), (49391,27), (37179,459), (2334,483), (43463,67), (25770,34), (1257,98), (7518,354), (50196,347), (46260,43), (19885,107), (572,291), (573,283), (24480,379), (40283,363), (45061,299), (7464,330), (42030,275), (4643,339), (25823,512)] (by decide +kernel)
private theorem r53011 : OptReplay.Span certDb 53011 53012 :=
  OptReplay.advanceRup certDb 53011 [(27696,385), (7346,132), (277,449), (36854,441), (7551,416), (2974,425), (2648,481), (51567,180), (53006,229), (7430,224), (53005,204), (52998,216), (52999,253), (958,213), (53000,137), (7424,220), (7359,140), (52997,512)] (by decide +kernel)
private theorem r53012 : OptReplay.Span certDb 53012 53013 :=
  OptReplay.advanceRup certDb 53012 [(50151,253), (838,149), (7442,248), (52991,217), (7426,220), (834,141), (5678,189), (5676,197), (7359,136), (14039,160), (52992,512)] (by decide +kernel)
private theorem r53013 : OptReplay.Span certDb 53013 53014 :=
  OptReplay.advanceRup certDb 53013 [(7400,176), (907,201), (7415,204), (52990,213), (7426,220), (7427,222), (779,253), (47593,157), (5675,149), (47735,237), (49575,173), (7442,248), (7374,188), (5516,209), (933,165), (49334,214), (52983,39), (5929,167), (1240,512)] (by decide +kernel)
private theorem r53014 : OptReplay.Span certDb 53014 53015 :=
  OptReplay.advanceRup certDb 53014 [(7430,224), (1258,230), (52990,213), (53012,181), (7400,176), (40417,233), (907,201), (7415,204), (53013,216), (5512,249), (7442,252), (52988,148), (8514,165), (50210,512)] (by decide +kernel)
private theorem r53015 : OptReplay.Span certDb 53015 53016 :=
  OptReplay.advanceRup certDb 53015 [(1158,67), (47582,27), (27317,451), (277,449), (7502,320), (43454,337), (40797,353), (27696,385), (28492,257), (21378,258), (40796,345), (38504,115), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (121,497), (43591,35), (6389,123), (42079,483), (21322,459), (7518,354), (50196,347), (14124,488), (572,291), (24480,379), (45061,299), (52818,307), (7464,330), (2429,457), (22894,408), (1653,505), (42030,275), (21379,304), (4643,339), (52979,129), (22895,273), (25850,351), (7346,132), (41299,262), (52741,103), (53011,244), (53014,228), (785,253), (47058,149), (905,157), (53006,181), (827,237), (33109,221), (5671,173), (7442,248), (7374,188), (7400,176), (7426,216), (804,209), (40560,213), (5536,145), (49334,214), (49928,175), (52983,39), (50442,151), (1243,46), (1234,22), (7370,278), (24876,118), (25095,512)] (by decide +kernel)
private theorem r53016 : OptReplay.Span certDb 53016 53017 :=
  OptReplay.advanceRup certDb 53016 [(1722,505), (280,433), (785,253), (47058,149), (905,157), (53006,181), (827,237), (33109,221), (5671,173), (7442,248), (7374,188), (7400,176), (7426,216), (797,241), (47776,233), (805,185), (40560,213), (5530,201), (5512,225), (7410,192), (7416,206), (49303,247), (7439,374), (32340,343), (36509,271), (35378,319), (7278,14), (23568,295), (7405,190), (46560,95), (38987,512)] (by decide +kernel)
private theorem r53017 : OptReplay.Span certDb 53017 53018 :=
  OptReplay.advanceRup certDb 53017 [(52988,148), (8514,165), (50210,512)] (by decide +kernel)
private theorem r53018 : OptReplay.Span certDb 53018 53019 :=
  OptReplay.advanceRup certDb 53018 [(1233,18), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (2974,425), (38504,115), (27415,427), (27317,451), (7502,320), (28492,257), (21378,258), (40797,353), (34474,313), (7500,314), (53010,90), (7037,51), (6798,107), (736,289), (40796,345), (45527,395), (280,433), (49316,329), (48709,3), (34512,490), (121,497), (53015,99), (1257,482), (2334,475), (7516,346), (44814,335), (42142,307), (21379,304), (22895,273), (4164,369), (14103,408), (1722,505), (2951,457), (52979,129), (7346,132), (41299,262), (53011,244), (53016,229), (7430,224), (52990,213), (53012,181), (7400,176), (844,241), (907,201), (7415,204), (7416,206), (53017,253), (7442,248), (5524,185), (5512,217), (7426,220), (47593,157), (5675,149), (7374,188), (51805,238), (45880,247), (7439,374), (36486,191), (32340,343), (35378,319), (7405,512)] (by decide +kernel)
private theorem r53019 : OptReplay.Span certDb 53019 53020 :=
  OptReplay.advanceRup certDb 53019 [(27696,385), (36854,441), (27415,427), (27317,451), (277,449), (45655,410), (50136,403), (52961,323), (7502,320), (51532,418), (38504,115), (53001,296), (34474,313), (7500,314), (40797,353), (28492,257), (21378,258), (40796,345), (45527,395), (280,433), (49316,329), (7551,416), (2648,481), (34512,490), (121,497), (53018,362), (4390,339), (44473,355), (7518,482), (148,459), (2334,475), (99,499), (7516,346), (4372,331), (42197,371), (7508,456), (7522,368), (2951,409), (3633,377), (21388,512)] (by decide +kernel)
private theorem r53020 : OptReplay.Span certDb 53020 53021 :=
  OptReplay.advanceRup certDb 53020 [(51532,418), (38504,115), (27415,427), (45655,410), (50136,403), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (34512,490), (27317,451), (52961,323), (7502,320), (40796,345), (28492,257), (21378,258), (53001,296), (40797,353), (34474,313), (7500,314), (53019,282), (573,355), (613,347), (7518,482), (7516,474), (2334,512)] (by decide +kernel)
private theorem r53021 : OptReplay.Span certDb 53021 53022 :=
  OptReplay.advanceRup certDb 53021 [(27317,451), (751,259), (21378,256), (28492,321), (25752,305), (738,297), (7502,322), (21379,306), (7488,298), (23703,371), (23106,512)] (by decide +kernel)
private theorem r53022 : OptReplay.Span certDb 53022 53023 :=
  OptReplay.advanceRup certDb 53022 [(27415,427), (27317,451), (51184,259), (23660,371), (21378,256), (28492,321), (25752,305), (24790,345), (7502,322), (21379,306), (45399,275), (45392,347), (23638,355), (7516,474), (103,499), (2334,483), (7522,368), (7518,352), (4117,512)] (by decide +kernel)
private theorem r53023 : OptReplay.Span certDb 53023 53024 :=
  OptReplay.advanceRup certDb 53023 [(649,339), (4875,347), (42251,371), (52743,315), (7500,312), (25701,352), (4924,345), (42794,369), (7516,474), (7522,498), (103,512)] (by decide +kernel)
private theorem r53024 : OptReplay.Span certDb 53024 53025 :=
  OptReplay.advanceRup certDb 53024 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (34512,490), (27415,427), (27317,451), (280,433), (121,497), (53020,266), (53021,283), (53022,299), (7488,296), (738,257), (21378,258), (53023,323), (7502,320), (40796,345), (40797,353), (34474,313), (7500,314), (5271,307), (23636,347), (21379,304), (7516,474), (4164,369), (103,499), (2334,483), (7522,370), (7518,354), (4011,512)] (by decide +kernel)
private theorem r53025 : OptReplay.Span certDb 53025 53026 :=
  OptReplay.advanceRup certDb 53025 [(27696,385), (21378,258), (277,449), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (48154,307), (477,363), (21379,304), (27347,377), (52932,408), (7524,504), (1722,512)] (by decide +kernel)
private theorem r53026 : OptReplay.Span certDb 53026 53027 :=
  OptReplay.advanceRup certDb 53026 [(27696,385), (21378,258), (277,449), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (21379,304), (52911,363), (27347,377), (52932,408), (7524,504), (1722,512)] (by decide +kernel)
private theorem r53027 : OptReplay.Span certDb 53027 53028 :=
  OptReplay.advanceRup certDb 53027 [(27696,385), (21378,258), (7460,266), (277,449), (36854,441), (7551,416), (2974,425), (2648,481), (27317,451), (280,433), (7502,320), (50380,379), (49316,329), (53025,371), (53026,306), (5271,315), (48786,346), (7500,312), (50177,504), (443,377), (1653,489), (23415,409), (40519,512)] (by decide +kernel)
private theorem r53028 : OptReplay.Span certDb 53028 53029 :=
  OptReplay.advanceRup certDb 53028 [(49316,329), (52912,459), (7508,512)] (by decide +kernel)
private theorem r53029 : OptReplay.Span certDb 53029 53030 :=
  OptReplay.advanceRup certDb 53029 [(19984,499), (32574,512)] (by decide +kernel)
private theorem r53030 : OptReplay.Span certDb 53030 53031 :=
  OptReplay.advanceRup certDb 53030 [(7460,266), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (280,433), (21378,258), (24540,275), (51184,299), (53027,322), (649,339), (569,355), (4875,347), (42251,371), (52743,315), (31071,306), (37922,331), (7500,312), (443,377), (40519,408), (2951,457), (53028,321), (7508,328), (656,337), (44602,273), (7448,512)] (by decide +kernel)
private theorem r53031 : OptReplay.Span certDb 53031 53032 :=
  OptReplay.advanceRup certDb 53031 [(569,355), (4875,347), (7518,482), (7516,474), (2334,512)] (by decide +kernel)
private theorem r53032 : OptReplay.Span certDb 53032 53033 :=
  OptReplay.advanceRup certDb 53032 [(49959,143), (18506,287), (50219,223), (14028,512)] (by decide +kernel)
private theorem r53033 : OptReplay.Span certDb 53033 53034 :=
  OptReplay.advanceRup certDb 53033 [(635,279), (32340,375), (7370,150), (7342,118), (53032,319), (34709,366), (7315,62), (34710,271), (41797,23), (50008,215), (13950,110), (1252,86), (6480,512)] (by decide +kernel)
private theorem r53034 : OptReplay.Span certDb 53034 53035 :=
  OptReplay.advanceRup certDb 53034 [(7420,214), (7328,86), (49928,175), (52983,39), (1243,46), (42023,111), (45485,238), (36757,119), (52306,223), (39539,31), (7342,374), (7427,350), (7291,286), (3805,512)] (by decide +kernel)
private theorem r53035 : OptReplay.Span certDb 53035 53036 :=
  OptReplay.advanceRup certDb 53035 [(53034,342), (635,279), (53033,334), (7370,150), (4944,287), (583,351), (4942,295), (7377,158), (7427,222), (7381,166), (6049,512)] (by decide +kernel)
private theorem r53036 : OptReplay.Span certDb 53036 53037 :=
  OptReplay.advanceRup certDb 53036 [(45746,71), (7377,158), (7291,30), (29578,110), (918,207), (50333,46), (34916,94), (50309,118), (6531,512)] (by decide +kernel)
private theorem r53037 : OptReplay.Span certDb 53037 53038 :=
  OptReplay.advanceRup certDb 53037 [(45746,71), (38393,87), (49957,23), (1252,214), (52610,38), (52983,512)] (by decide +kernel)
private theorem r53038 : OptReplay.Span certDb 53038 53039 :=
  OptReplay.advanceRup certDb 53038 [(24881,279), (53036,286), (3815,319), (44139,239), (49854,207), (41281,158), (33815,512)] (by decide +kernel)
private theorem r53039 : OptReplay.Span certDb 53039 53040 :=
  OptReplay.advanceRup certDb 53039 [(817,247), (24881,279), (7370,150), (53038,223), (5959,159), (50006,215), (5792,239), (49959,143), (23606,175), (7368,206), (48492,512)] (by decide +kernel)
private theorem r53040 : OptReplay.Span certDb 53040 53041 :=
  OptReplay.advanceRup certDb 53040 [(7430,224), (52990,213), (53012,181), (7400,176), (40417,233), (912,153), (907,201), (911,161), (7415,204), (53017,253), (7442,248), (5524,185), (5516,209), (5512,217), (5528,145), (7426,220), (47593,157), (928,197), (5675,149), (47735,237), (49575,173), (7374,188), (933,165), (53035,263), (7267,6), (50372,127), (53037,119), (47641,39), (7342,374), (36206,94), (49955,103), (1240,166), (1258,230), (891,199), (53039,343), (49964,150), (7420,214), (50442,512)] (by decide +kernel)
private theorem r53041 : OptReplay.Span certDb 53041 53042 :=
  OptReplay.advanceRup certDb 53041 [(7420,214), (7328,86), (52631,22), (1175,512)] (by decide +kernel)
private theorem r53042 : OptReplay.Span certDb 53042 53043 :=
  OptReplay.advanceRup certDb 53042 [(53037,119), (47641,39), (17282,15), (49954,127), (7342,374), (36206,94), (49955,103), (1240,166), (53041,342), (24881,279), (7370,150), (50442,215), (53038,223), (1252,86), (1175,23), (47605,111), (7281,512)] (by decide +kernel)
private theorem r53043 : OptReplay.Span certDb 53043 53044 :=
  OptReplay.advanceRup certDb 53043 [(635,279), (3751,367), (3818,295), (3776,359), (7370,150), (7435,238), (7381,166), (7431,230), (5792,512)] (by decide +kernel)
private theorem r53044 : OptReplay.Span certDb 53044 53045 :=
  OptReplay.advanceRup certDb 53044 [(7342,374), (53043,343), (7420,214), (7328,86), (49928,175), (52983,39), (39539,31), (1243,46), (1240,166), (7291,286), (1237,158), (34439,71), (42023,111), (25388,279), (33253,151), (7370,512)] (by decide +kernel)
private theorem r53045 : OptReplay.Span certDb 53045 53046 :=
  OptReplay.advanceRup certDb 53045 [(7420,214), (7328,86), (49928,175), (47595,47), (1243,512)] (by decide +kernel)
private theorem r53046 : OptReplay.Span certDb 53046 53047 :=
  OptReplay.advanceRup certDb 53046 [(50013,95), (50375,223), (1255,512)] (by decide +kernel)
private theorem r53047 : OptReplay.Span certDb 53047 53048 :=
  OptReplay.advanceRup certDb 53047 [(27696,385), (121,497), (280,433), (277,449), (36854,441), (7551,416), (2648,481), (2974,425), (7539,408), (1722,505), (52979,129), (53031,259), (21379,306), (25619,378), (48709,3), (103,499), (2334,483), (40685,27), (7518,354), (526,363), (52952,371), (4661,315), (571,283), (3553,299), (52778,275), (3537,339), (53040,228), (785,253), (904,165), (47058,149), (901,197), (905,157), (53006,181), (827,237), (33109,221), (5671,173), (7442,248), (7374,188), (7400,176), (7426,216), (806,153), (47776,233), (40560,213), (35220,141), (5512,225), (47642,209), (5536,145), (5535,161), (805,185), (53042,7), (7267,262), (53044,118), (53045,342), (635,279), (7370,150), (53046,215), (1252,86), (45662,127), (34619,95), (47595,47), (39826,14), (50334,103), (22384,512)] (by decide +kernel)
private theorem r53048 : OptReplay.Span certDb 53048 53049 :=
  OptReplay.advanceRup certDb 53048 [(34512,490), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (45527,395), (7460,266), (4109,353), (53031,259), (280,433), (21379,306), (25619,378), (48709,3), (2974,425), (27415,427), (121,497), (7539,408), (1722,505), (52979,129), (7346,132), (53011,244), (53047,475), (1254,90), (7516,346), (47582,27), (610,315), (3568,275), (606,339), (4868,283), (3507,363), (42645,371), (4883,299), (50197,482), (53040,228), (47646,43), (785,253), (904,165), (47058,149), (901,197), (905,157), (53006,181), (827,237), (33109,221), (5671,173), (7442,248), (7374,188), (7400,176), (7426,216), (806,153), (47776,233), (40560,213), (35220,141), (5512,225), (47642,209), (5536,145), (5535,161), (805,185), (53042,7), (7267,262), (53044,118), (53045,342), (24342,303), (635,279), (7305,46), (7370,150), (47595,87), (53046,215), (1252,512)] (by decide +kernel)
private theorem r53049 : OptReplay.Span certDb 53049 53050 :=
  OptReplay.advanceRup certDb 53049 [(44816,149), (827,245), (14022,140), (5848,157), (50024,212), (5833,221), (34351,133), (5834,181), (50022,249), (7426,216), (7346,128), (7400,176), (39217,512)] (by decide +kernel)
private theorem r53050 : OptReplay.Span certDb 53050 53051 :=
  OptReplay.advanceRup certDb 53050 [(277,449), (27696,385), (36854,441), (7551,416), (2648,481), (7430,224), (2974,425), (121,497), (14022,140), (52939,129), (870,205), (7346,132), (53005,512)] (by decide +kernel)
private theorem r53051 : OptReplay.Span certDb 53051 53052 :=
  OptReplay.advanceRup certDb 53051 [(44790,78), (44799,110), (40102,23), (44845,151), (1234,512)] (by decide +kernel)
private theorem r53052 : OptReplay.Span certDb 53052 53053 :=
  OptReplay.advanceRup certDb 53052 [(5645,181), (5636,221), (7400,176), (7426,216), (42507,512)] (by decide +kernel)
private theorem r53053 : OptReplay.Span certDb 53053 53054 :=
  OptReplay.advanceRup certDb 53053 [(277,449), (27696,385), (36854,441), (7551,416), (2648,481), (280,433), (121,497), (44816,149), (53049,229), (7430,224), (53050,244), (829,141), (7359,136), (53052,205), (53051,156), (5640,221), (47592,133), (5654,181), (7426,216), (7346,128), (7400,176), (52185,248), (46920,512)] (by decide +kernel)
private theorem r53054 : OptReplay.Span certDb 53054 53055 :=
  OptReplay.advanceRup certDb 53054 [(1044,129), (41673,249), (7346,132), (13997,156), (47592,512)] (by decide +kernel)
private theorem r53055 : OptReplay.Span certDb 53055 53056 :=
  OptReplay.advanceRup certDb 53055 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (7430,224), (53054,137), (7359,140), (829,245), (52939,129), (870,205), (7346,132), (53005,512)] (by decide +kernel)
private theorem r53056 : OptReplay.Span certDb 53056 53057 :=
  OptReplay.advanceRup certDb 53056 [(876,149), (52968,212), (875,173), (34351,133), (50022,249), (7346,128), (52080,512)] (by decide +kernel)
private theorem r53057 : OptReplay.Span certDb 53057 53058 :=
  OptReplay.advanceRup certDb 53057 [(53008,161), (53004,249), (14039,216), (40360,193), (21786,185), (7393,168), (8648,209), (7420,342), (7409,326), (631,512)] (by decide +kernel)
private theorem r53058 : OptReplay.Span certDb 53058 53059 :=
  OptReplay.advanceRup certDb 53058 [(445,377), (661,337), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (121,497), (53053,144), (53055,228), (827,245), (781,253), (866,205), (867,197), (53056,141), (7359,136), (42964,189), (1044,129), (1040,153), (7346,132), (47069,149), (47592,157), (904,165), (34351,213), (7366,220), (40770,23), (52081,79), (1234,150), (1249,206), (49959,143), (50012,215), (40768,86), (37070,247), (47357,199), (43580,63), (34619,95), (36951,39), (50351,159), (53057,225), (7350,248), (32738,111), (7300,70), (7377,286), (40704,231), (392,383), (555,359), (43595,271), (50791,512)] (by decide +kernel)
private theorem r53059 : OptReplay.Span certDb 53059 53060 :=
  OptReplay.advanceRup certDb 53059 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (53055,228), (827,245), (866,205), (867,197), (53056,141), (1264,246), (7359,136), (42964,189), (1044,129), (7346,132), (47069,149), (47770,173), (47592,157), (904,165), (34351,213), (7366,220), (47077,79), (1249,206), (40725,215), (47752,512)] (by decide +kernel)
private theorem r53060 : OptReplay.Span certDb 53060 53061 :=
  OptReplay.advanceRup certDb 53060 [(777,253), (829,141), (44816,149), (5639,173), (5637,197), (5640,157), (47570,165), (5638,189), (7353,132), (7396,180), (33316,153), (44790,78), (44799,110), (46600,95), (1106,103), (1108,71), (48899,23), (1109,47), (36206,7), (1258,230), (1234,150), (49865,63), (1243,174), (51528,215), (7272,86), (50352,159), (1246,190), (44692,247), (52059,255), (7377,286), (862,239), (41693,327), (988,199), (392,383), (25388,279), (7435,366), (7409,192), (7443,248), (4246,319), (5521,185), (41281,512)] (by decide +kernel)
private theorem r53061 : OptReplay.Span certDb 53061 53062 :=
  OptReplay.advanceRup certDb 53061 [(53052,205), (53060,221), (7426,216), (43666,156), (42507,177), (5654,181), (7400,512)] (by decide +kernel)
private theorem r53062 : OptReplay.Span certDb 53062 53063 :=
  OptReplay.advanceRup certDb 53062 [(53061,212), (832,221), (835,181), (7426,216), (7400,176), (42507,512)] (by decide +kernel)
private theorem r53063 : OptReplay.Span certDb 53063 53064 :=
  OptReplay.advanceRup certDb 53063 [(50453,273), (24982,281), (24055,305), (539,361), (445,377), (737,289), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (280,433), (121,497), (7434,236), (53058,119), (53059,145), (53049,229), (7430,224), (53050,244), (829,141), (7359,136), (53062,512)] (by decide +kernel)
private theorem r53064 : OptReplay.Span certDb 53064 53065 :=
  OptReplay.advanceRup certDb 53064 [(7346,132), (13997,156), (47592,512)] (by decide +kernel)
private theorem r53065 : OptReplay.Span certDb 53065 53066 :=
  OptReplay.advanceRup certDb 53065 [(799,249), (53064,128), (35992,209), (35994,137), (7359,140), (829,245), (52939,512)] (by decide +kernel)
private theorem r53066 : OptReplay.Span certDb 53066 53067 :=
  OptReplay.advanceRup certDb 53066 [(7359,140), (14075,220), (16669,148), (935,165), (48374,512)] (by decide +kernel)
private theorem r53067 : OptReplay.Span certDb 53067 53068 :=
  OptReplay.advanceRup certDb 53067 [(40354,204), (981,512)] (by decide +kernel)
private theorem r53068 : OptReplay.Span certDb 53068 53069 :=
  OptReplay.advanceRup certDb 53068 [(45001,255), (7443,382), (392,287), (7377,158), (44934,238), (52306,223), (52398,143), (14028,334), (7360,270), (32220,512)] (by decide +kernel)
private theorem r53069 : OptReplay.Span certDb 53069 53070 :=
  OptReplay.advanceRup certDb 53069 [(48823,143), (52923,311), (7420,342), (7360,270), (42398,327), (36020,383), (7409,198), (7443,254), (50224,512)] (by decide +kernel)
private theorem r53070 : OptReplay.Span certDb 53070 53071 :=
  OptReplay.advanceRup certDb 53070 [(7359,140), (839,165), (834,221), (840,149), (49939,213), (53067,173), (14002,132), (52988,253), (52268,197), (7397,188), (53068,180), (48965,512)] (by decide +kernel)
private theorem r53071 : OptReplay.Span certDb 53071 53072 :=
  OptReplay.advanceRup certDb 53071 [(7359,140), (877,201), (841,241), (799,249), (878,193), (44821,161), (914,153), (35992,209), (53066,244), (840,149), (53069,214), (53070,156), (1039,133), (50236,173), (14002,512)] (by decide +kernel)
private theorem r53072 : OptReplay.Span certDb 53072 53073 :=
  OptReplay.advanceRup certDb 53072 [(53065,237), (799,249), (7359,140), (53071,129), (7346,132), (13997,156), (1039,512)] (by decide +kernel)
private theorem r53073 : OptReplay.Span certDb 53073 53074 :=
  OptReplay.advanceRup certDb 53073 [(7430,224), (799,249), (53072,136), (36391,177), (35994,208), (23537,129), (5883,217), (7346,132), (13997,156), (7426,220), (47593,512)] (by decide +kernel)
private theorem r53074 : OptReplay.Span certDb 53074 53075 :=
  OptReplay.advanceRup certDb 53074 [(5832,237), (5966,197), (14071,512)] (by decide +kernel)
private theorem r53075 : OptReplay.Span certDb 53075 53076 :=
  OptReplay.advanceRup certDb 53075 [(881,201), (843,241), (905,133), (899,205), (903,181), (784,253), (7346,128), (7400,176), (39276,209), (36876,216), (42502,225), (36405,249), (53074,221), (37101,149), (14075,244), (827,237), (831,165), (5663,213), (5669,189), (7396,172), (51909,141), (52660,207), (49275,255), (1249,78), (52019,87), (7443,382), (1252,214), (36020,343), (50447,151), (7328,338), (1234,22), (7370,278), (650,299), (23137,371), (40102,119), (3235,375), (7342,512)] (by decide +kernel)
private theorem r53076 : OptReplay.Span certDb 53076 53077 :=
  OptReplay.advanceRup certDb 53076 [(827,237), (778,253), (14071,196), (16652,132), (901,512)] (by decide +kernel)
private theorem r53077 : OptReplay.Span certDb 53077 53078 :=
  OptReplay.advanceRup certDb 53077 [(901,133), (5430,253), (16652,512)] (by decide +kernel)
private theorem r53078 : OptReplay.Span certDb 53078 53079 :=
  OptReplay.advanceRup certDb 53078 [(881,201), (843,241), (1042,153), (39276,209), (23537,176), (36876,216), (48556,193), (36405,249), (53076,245), (14075,220), (53077,197), (14071,236), (781,253), (866,205), (5831,165), (5830,189), (5829,213), (16652,132), (47069,149), (47077,79), (1249,206), (40769,23), (47357,199), (1234,150), (7409,326), (50012,215), (631,343), (7420,512)] (by decide +kernel)
private theorem r53079 : OptReplay.Span certDb 53079 53080 :=
  OptReplay.advanceRup certDb 53079 [(881,201), (53078,129), (7346,132), (785,253), (904,165), (901,197), (47058,149), (14071,236), (827,245), (866,205), (47770,173), (5840,189), (34351,213), (7424,220), (47077,79), (1249,206), (40769,23), (47357,199), (1234,150), (50012,215), (40768,86), (40740,247), (36951,39), (1264,118), (50351,159), (1240,166), (46615,95), (40767,15), (43580,63), (38393,7), (32419,70), (32738,111), (40704,231), (7431,358), (24431,327), (555,287), (7409,192), (7377,152), (5920,177), (50132,512)] (by decide +kernel)
private theorem r53080 : OptReplay.Span certDb 53080 53081 :=
  OptReplay.advanceRup certDb 53080 [(53075,157), (53079,224), (36391,177), (35994,208), (23537,129), (7400,180), (47525,161), (5883,217), (7346,132), (7426,220), (901,197), (5967,189), (14039,512)] (by decide +kernel)
private theorem r53081 : OptReplay.Span certDb 53081 53082 :=
  OptReplay.advanceRup certDb 53081 [(7346,132), (40417,177), (1027,173), (7400,180), (898,205), (53007,512)] (by decide +kernel)
private theorem r53082 : OptReplay.Span certDb 53082 53083 :=
  OptReplay.advanceRup certDb 53082 [(1027,173), (898,205), (53007,512)] (by decide +kernel)
private theorem r53083 : OptReplay.Span certDb 53083 53084 :=
  OptReplay.advanceRup certDb 53083 [(47058,149), (1027,173), (53082,181), (51567,244), (7374,188), (35220,512)] (by decide +kernel)
private theorem r53084 : OptReplay.Span certDb 53084 53085 :=
  OptReplay.advanceRup certDb 53084 [(7359,140), (875,237), (5668,245), (16669,148), (14075,220), (43563,512)] (by decide +kernel)
private theorem r53085 : OptReplay.Span certDb 53085 53086 :=
  OptReplay.advanceRup certDb 53085 [(1025,165), (875,237), (981,205), (834,245), (49548,213), (8640,197), (43694,86), (50447,151), (52026,79), (36947,23), (7370,278), (41806,199), (682,327), (7409,512)] (by decide +kernel)
private theorem r53086 : OptReplay.Span certDb 53086 53087 :=
  OptReplay.advanceRup certDb 53086 [(53085,221), (43566,512)] (by decide +kernel)
private theorem r53087 : OptReplay.Span certDb 53087 53088 :=
  OptReplay.advanceRup certDb 53087 [(7359,140), (53083,133), (878,193), (799,249), (841,241), (53081,128), (44821,161), (914,153), (35992,209), (53069,214), (45001,255), (7443,382), (392,287), (7377,158), (44934,238), (14002,172), (875,237), (53084,189), (36976,148), (53086,512)] (by decide +kernel)
private theorem r53088 : OptReplay.Span certDb 53088 53089 :=
  OptReplay.advanceRup certDb 53088 [(875,237), (53083,133), (7346,128), (47012,213), (43566,220), (36413,181), (36411,253), (8640,197), (7400,176), (14071,200), (46813,249), (984,153), (16652,512)] (by decide +kernel)
private theorem r53089 : OptReplay.Span certDb 53089 53090 :=
  OptReplay.advanceRup certDb 53089 [(7359,140), (875,237), (53088,149), (36976,188), (5668,245), (5984,197), (1004,181), (16669,240), (14071,200), (7400,176), (5715,512)] (by decide +kernel)
private theorem r53090 : OptReplay.Span certDb 53090 53091 :=
  OptReplay.advanceRup certDb 53090 [(5922,185), (44021,249), (34376,241), (996,193), (36577,216), (5902,512)] (by decide +kernel)
private theorem r53091 : OptReplay.Span certDb 53091 53092 :=
  OptReplay.advanceRup certDb 53091 [(49869,197), (14071,512)] (by decide +kernel)
private theorem r53092 : OptReplay.Span certDb 53092 53093 :=
  OptReplay.advanceRup certDb 53092 [(27696,385), (7346,128), (53090,201), (44021,249), (2429,489), (2951,409), (277,449), (53091,236), (781,253), (48393,216), (16652,152), (44702,512)] (by decide +kernel)
private theorem r53093 : OptReplay.Span certDb 53093 53094 :=
  OptReplay.advanceRup certDb 53093 [(781,253), (866,205), (44825,512)] (by decide +kernel)
private theorem r53094 : OptReplay.Span certDb 53094 53095 :=
  OptReplay.advanceRup certDb 53094 [(7359,140), (2429,489), (2951,409), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (121,497), (53083,133), (53087,225), (7346,128), (53089,173), (14002,160), (53090,201), (53092,189), (53093,237), (7397,252), (14071,196), (778,245), (52973,181), (43645,205), (50217,165), (52094,512)] (by decide +kernel)
private theorem r53095 : OptReplay.Span certDb 53095 53096 :=
  OptReplay.advanceRup certDb 53095 [(2429,489), (2951,409), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (121,497), (53073,228), (53080,137), (7359,140), (53094,156), (905,133), (899,205), (5848,237), (1037,149), (50236,173), (36927,188), (7346,128), (14002,160), (5669,245), (34376,241), (16669,512)] (by decide +kernel)
private theorem r53096 : OptReplay.Span certDb 53096 53097 :=
  OptReplay.advanceRup certDb 53096 [(5927,129), (5896,225), (7346,132), (7430,228), (905,157), (53083,512)] (by decide +kernel)
private theorem r53097 : OptReplay.Span certDb 53097 53098 :=
  OptReplay.advanceRup certDb 53097 [(883,193), (885,185), (27696,385), (277,449), (36854,441), (7551,416), (2648,481), (887,137), (7359,140), (53096,161), (7383,216), (5900,209), (7528,504), (2974,425), (14002,132), (1039,157), (53083,229), (7430,224), (799,249), (877,201), (5894,177), (36002,129), (51678,212), (53055,237), (49939,512)] (by decide +kernel)
private theorem r53098 : OptReplay.Span certDb 53098 53099 :=
  OptReplay.advanceRup certDb 53098 [(2429,489), (2951,409), (280,433), (24055,305), (21379,306), (24052,312), (23674,368), (4109,353), (50453,273), (24982,281), (32516,345), (445,377), (661,337), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (53063,232), (53095,144), (885,185), (887,137), (883,193), (7359,140), (53096,161), (7383,216), (5906,153), (5900,209), (53097,172), (1027,133), (875,237), (7346,128), (48511,201), (48348,249), (36002,225), (14071,196), (7430,228), (5986,181), (49284,253), (50369,157), (16652,512)] (by decide +kernel)
private theorem r53099 : OptReplay.Span certDb 53099 53100 :=
  OptReplay.advanceRup certDb 53099 [(2429,489), (2951,409), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (885,185), (883,193), (53097,172), (7383,216), (1027,133), (875,237), (5906,153), (5900,209), (7346,128), (48511,201), (48348,249), (36002,225), (14071,196), (5986,181), (49284,253), (50369,157), (16652,512)] (by decide +kernel)
private theorem r53100 : OptReplay.Span certDb 53100 53101 :=
  OptReplay.advanceRup certDb 53100 [(7359,140), (45746,71), (53083,133), (7346,128), (14002,172), (981,205), (875,237), (1025,165), (53089,224), (799,249), (841,241), (35992,209), (53084,189), (36976,148), (840,245), (43566,220), (43694,86), (8640,197), (52026,79), (36947,23), (38393,119), (26561,47), (33939,31), (25334,15), (20463,103), (1249,206), (1237,158), (41802,63), (32835,512)] (by decide +kernel)
private theorem r53101 : OptReplay.Span certDb 53101 53102 :=
  OptReplay.advanceRup certDb 53101 [(7359,140), (2429,489), (2951,409), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (121,497), (53099,145), (53100,156), (905,133), (899,205), (784,253), (936,221), (14002,172), (42107,512)] (by decide +kernel)
private theorem r53102 : OptReplay.Span certDb 53102 53103 :=
  OptReplay.advanceRup certDb 53102 [(1039,133), (50236,173), (14002,512)] (by decide +kernel)
private theorem r53103 : OptReplay.Span certDb 53103 53104 :=
  OptReplay.advanceRup certDb 53103 [(817,247), (5958,175), (5959,151), (5938,223), (49488,191), (1243,46), (1234,22), (8904,86), (37320,512)] (by decide +kernel)
private theorem r53104 : OptReplay.Span certDb 53104 53105 :=
  OptReplay.advanceRup certDb 53104 [(7359,140), (49939,213), (45746,71), (839,165), (840,149), (50372,127), (53102,157), (53067,173), (14002,132), (52988,253), (7397,188), (53037,119), (48965,181), (47641,39), (36206,94), (49955,103), (1240,166), (1258,230), (53103,159), (1237,30), (33939,87), (1225,23), (1252,214), (52610,512)] (by decide +kernel)
private theorem r53105 : OptReplay.Span certDb 53105 53106 :=
  OptReplay.advanceRup certDb 53105 [(7359,140), (2429,489), (2951,409), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (121,497), (53101,229), (7430,224), (878,193), (799,249), (841,241), (877,201), (53065,237), (36568,153), (7362,216), (5883,209), (53104,245), (53066,144), (14075,220), (53097,172), (936,157), (53067,512)] (by decide +kernel)
private theorem r53106 : OptReplay.Span certDb 53106 53107 :=
  OptReplay.advanceRup certDb 53106 [(7359,140), (53096,145), (1027,133), (53067,228), (7346,128), (53089,224), (44821,512)] (by decide +kernel)
private theorem r53107 : OptReplay.Span certDb 53107 53108 :=
  OptReplay.advanceRup certDb 53107 [(2429,489), (277,449), (27696,385), (53083,133), (7346,128), (44821,225), (53090,201), (53092,189), (53093,237), (7397,252), (14071,196), (778,245), (52973,181), (43645,205), (50217,165), (52094,512)] (by decide +kernel)
private theorem r53108 : OptReplay.Span certDb 53108 53109 :=
  OptReplay.advanceRup certDb 53108 [(7359,140), (2429,489), (2951,409), (277,449), (280,433), (121,497), (27696,385), (53106,173), (53107,229), (7430,224), (33316,153), (877,201), (5885,217), (7362,512)] (by decide +kernel)
private theorem r53109 : OptReplay.Span certDb 53109 53110 :=
  OptReplay.advanceRup certDb 53109 [(7359,140), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (121,497), (53105,160), (53108,156), (982,205), (1039,133), (1037,149), (936,221), (7346,128), (7426,216), (44821,225), (44021,249), (49043,209), (7430,228), (14075,244), (36927,188), (5669,512)] (by decide +kernel)
private theorem r53110 : OptReplay.Span certDb 53110 53111 :=
  OptReplay.advanceRup certDb 53110 [(829,245), (1039,133), (5848,229), (7346,128), (7430,224), (52939,512)] (by decide +kernel)
private theorem r53111 : OptReplay.Span certDb 53111 53112 :=
  OptReplay.advanceRup certDb 53111 [(53055,145), (53050,512)] (by decide +kernel)
private theorem r53112 : OptReplay.Span certDb 53112 53113 :=
  OptReplay.advanceRup certDb 53112 [(2429,489), (2951,409), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (280,433), (121,497), (7359,140), (53109,233), (7434,236), (829,245), (53111,228), (53049,144), (53056,512)] (by decide +kernel)
private theorem r53113 : OptReplay.Span certDb 53113 53114 :=
  OptReplay.advanceRup certDb 53113 [(7434,236), (53049,144), (53056,512)] (by decide +kernel)
private theorem r53114 : OptReplay.Span certDb 53114 53115 :=
  OptReplay.advanceRup certDb 53114 [(876,149), (52968,212), (53110,157), (781,253), (5833,221), (34351,133), (7426,216), (7346,128), (947,153), (36405,249), (52185,225), (16652,512)] (by decide +kernel)
private theorem r53115 : OptReplay.Span certDb 53115 53116 :=
  OptReplay.advanceRup certDb 53115 [(881,201), (843,241), (53083,133), (7346,128), (1042,153), (39276,209), (23537,176), (36876,216), (23763,225), (46920,249), (14071,196), (53076,245), (53077,221), (14075,512)] (by decide +kernel)
private theorem r53116 : OptReplay.Span certDb 53116 53117 :=
  OptReplay.advanceRup certDb 53116 [(53113,232), (881,201), (53114,237), (53115,156), (982,205), (1039,133), (1037,149), (936,221), (50236,173), (36927,188), (7346,128), (7426,216), (53091,224), (23763,512)] (by decide +kernel)
private theorem r53117 : OptReplay.Span certDb 53117 53118 :=
  OptReplay.advanceRup certDb 53117 [(799,249), (36391,177), (23537,129), (7346,132), (13997,156), (1039,512)] (by decide +kernel)
private theorem r53118 : OptReplay.Span certDb 53118 53119 :=
  OptReplay.advanceRup certDb 53118 [(277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (280,433), (121,497), (53116,229), (7430,224), (53117,233), (7434,236), (829,245), (53111,512)] (by decide +kernel)
private theorem r53119 : OptReplay.Span certDb 53119 53120 :=
  OptReplay.advanceRup certDb 53119 [(777,253), (7355,132), (44790,78), (7366,220), (1185,47), (49401,23), (37514,87), (5637,197), (40759,213), (51528,215), (1252,512)] (by decide +kernel)
private theorem r53120 : OptReplay.Span certDb 53120 53121 :=
  OptReplay.advanceRup certDb 53120 [(277,449), (27696,385), (36854,441), (7551,416), (2648,481), (7430,224), (53118,141), (280,433), (121,497), (7434,236), (53055,145), (53111,244), (53053,119), (44816,149), (53052,205), (47641,39), (49955,103), (7299,54), (53119,156), (47592,133), (5654,181), (7346,128), (7400,176), (52967,512)] (by decide +kernel)
private theorem r53121 : OptReplay.Span certDb 53121 53122 :=
  OptReplay.advanceRup certDb 53121 [(277,449), (27696,385), (36854,441), (7551,416), (2648,481), (7430,224), (53120,232), (799,249), (36391,177), (35994,208), (23537,129), (5883,217), (7346,132), (13997,156), (7426,220), (47593,512)] (by decide +kernel)
private theorem r53122 : OptReplay.Span certDb 53122 53123 :=
  OptReplay.advanceRup certDb 53122 [(36391,177), (35994,208), (23537,129), (7400,180), (47525,161), (5883,217), (7346,132), (7426,220), (901,197), (5967,189), (14039,512)] (by decide +kernel)
private theorem r53123 : OptReplay.Span certDb 53123 53124 :=
  OptReplay.advanceRup certDb 53123 [(785,253), (904,165), (901,197), (905,157), (47058,149), (14071,236), (827,245), (866,205), (52172,189), (47770,173), (34351,213), (7366,220), (47077,79), (1249,206), (40769,23), (48763,94), (44451,39), (1234,150), (40008,127), (1240,166), (40768,86), (32946,46), (26561,512)] (by decide +kernel)
private theorem r53124 : OptReplay.Span certDb 53124 53125 :=
  OptReplay.advanceRup certDb 53124 [(53074,157), (53077,197), (16652,252), (14071,236), (781,512)] (by decide +kernel)
private theorem r53125 : OptReplay.Span certDb 53125 53126 :=
  OptReplay.advanceRup certDb 53125 [(843,241), (881,201), (53122,225), (53123,133), (7346,128), (1042,153), (39276,209), (23537,176), (36876,216), (46920,249), (53124,221), (14075,244), (42045,213), (827,237), (778,253), (831,165), (32948,149), (53076,156), (7353,172), (899,205), (5669,189), (52660,207), (1249,78), (52019,87), (49401,23), (1252,214), (1234,150), (50447,512)] (by decide +kernel)
private theorem r53126 : OptReplay.Span certDb 53126 53127 :=
  OptReplay.advanceRup certDb 53126 [(737,289), (661,337), (45527,395), (7460,266), (48709,3), (277,449), (27696,385), (36854,441), (7551,416), (2648,481), (34512,490), (27415,427), (27317,451), (280,433), (121,497), (49316,321), (539,361), (24052,312), (23674,368), (32516,345), (24055,305), (24982,281), (50453,273), (7502,322), (4109,353), (53031,259), (53048,456), (2951,409), (2429,489), (53098,263), (7267,6), (53112,136), (53118,141), (53121,228), (53125,233), (7434,236), (53049,144), (827,245), (53059,118), (1044,129), (49957,23), (38393,87), (7346,132), (47058,149), (34351,213), (1234,150), (1252,214), (50012,512)] (by decide +kernel)
private theorem r53127 : OptReplay.Span certDb 53127 53128 :=
  OptReplay.advanceRup certDb 53127 [(38747,321), (7462,344), (7502,322), (4925,313), (649,339), (42251,371), (7500,314), (52743,512)] (by decide +kernel)
private theorem r53128 : OptReplay.Span certDb 53128 53129 :=
  OptReplay.advanceRup certDb 53128 [(7460,266), (53127,280), (40684,368), (4167,305), (50174,313), (42759,512)] (by decide +kernel)
private theorem r53129 : OptReplay.Span certDb 53129 53130 :=
  OptReplay.advanceRup certDb 53129 [(277,449), (27696,385), (36854,441), (7551,416), (2648,481), (34512,490), (45527,395), (27415,427), (27317,451), (280,433), (40684,368), (21890,320), (582,353), (50174,313), (39996,345), (33920,306), (7500,314), (4876,347), (7516,474), (2334,483), (49362,322), (7518,354), (4661,512)] (by decide +kernel)
private theorem r53130 : OptReplay.Span certDb 53130 53131 :=
  OptReplay.advanceRup certDb 53130 [(445,377), (27696,385), (36854,441), (277,449), (280,433), (2429,457), (1653,505), (52666,321), (7508,330), (7524,378), (7502,322), (21890,281), (3586,315), (7462,344), (7500,312), (4925,512)] (by decide +kernel)
private theorem r53131 : OptReplay.Span certDb 53131 53132 :=
  OptReplay.advanceRup certDb 53131 [(445,377), (661,337), (16826,360), (7518,352), (46816,304), (4736,273), (24301,512)] (by decide +kernel)
private theorem r53132 : OptReplay.Span certDb 53132 53133 :=
  OptReplay.advanceRup certDb 53132 [(34512,490), (53029,459), (45527,395), (53024,265), (7460,266), (51532,418), (38504,115), (27415,427), (45655,410), (50136,403), (1233,18), (277,449), (27696,385), (36854,441), (7551,416), (2974,425), (2648,481), (27317,451), (280,433), (121,497), (53030,256), (53126,329), (53130,489), (7559,504), (40238,409), (53128,259), (53129,281), (38747,321), (7462,344), (7502,322), (50181,498), (39996,369), (4925,313), (99,483), (7500,314), (24206,363), (4052,371), (36525,331), (39180,291), (53131,354), (4661,307), (34671,283), (21379,304), (14103,272), (5315,512)] (by decide +kernel)
private theorem r53133 : OptReplay.Span certDb 53133 53134 :=
  OptReplay.advanceRup certDb 53133 [(417,379), (19551,512)] (by decide +kernel)
private theorem r53134 : OptReplay.Span certDb 53134 53135 :=
  OptReplay.advanceRup certDb 53134 [(34915,321), (27415,427), (14116,376), (38759,368), (431,345), (50087,305), (34914,353), (7516,474), (21379,306), (2334,483), (23638,355), (7518,512)] (by decide +kernel)
private theorem r53135 : OptReplay.Span certDb 53135 53136 :=
  OptReplay.advanceRup certDb 53135 [(47595,47), (1086,55), (41098,206), (50334,103), (34999,190), (32870,512)] (by decide +kernel)
private theorem r53136 : OptReplay.Span certDb 53136 53137 :=
  OptReplay.advanceRup certDb 53136 [(7420,342), (24342,303), (7391,174), (53135,119), (7342,374), (3820,287), (3818,295), (7377,158), (7381,166), (6207,512)] (by decide +kernel)
private theorem r53137 : OptReplay.Span certDb 53137 53138 :=
  OptReplay.advanceRup certDb 53137 [(1234,150), (45662,127), (50033,79), (53136,214), (45001,255), (45814,207), (50006,231), (48998,238), (41279,158), (48744,512)] (by decide +kernel)
private theorem r53138 : OptReplay.Span certDb 53138 53139 :=
  OptReplay.advanceRup certDb 53138 [(41694,342), (1252,214), (24342,303), (49928,175), (7391,512)] (by decide +kernel)
private theorem r53139 : OptReplay.Span certDb 53139 53140 :=
  OptReplay.advanceRup certDb 53139 [(52981,181), (785,253), (904,165), (901,197), (905,157), (47058,149), (827,237), (5671,173), (7400,176), (7442,248), (53083,141), (7374,188), (33109,221), (7359,136), (40560,213), (7426,216), (946,161), (947,153), (35116,145), (5534,169), (804,209), (805,185), (53042,7), (7267,262), (53138,86), (45662,127), (50033,79), (53137,22), (36784,39), (35467,111), (1087,119), (1170,71), (1240,166), (39539,31), (7321,102), (1237,158), (52745,279), (33253,151), (7370,512)] (by decide +kernel)
private theorem r53140 : OptReplay.Span certDb 53140 53141 :=
  OptReplay.advanceRup certDb 53140 [(27415,427), (7488,298), (23638,355), (48709,3), (7516,474), (103,499), (2334,483), (40685,27), (7518,352), (35212,289), (4732,273), (4727,305), (35172,361), (48722,337), (53139,229), (7430,224), (52990,213), (53012,181), (7400,176), (40417,233), (911,161), (912,153), (844,241), (907,201), (7415,204), (53017,253), (7442,248), (5528,145), (5512,217), (5524,185), (5516,209), (7361,136), (7426,220), (53052,237), (834,141), (47593,157), (928,197), (5675,149), (49575,173), (7374,188), (53035,263), (933,165), (7267,6), (53042,512)] (by decide +kernel)
private theorem r53141 : OptReplay.Span certDb 53141 53142 :=
  OptReplay.advanceRup certDb 53141 [(36784,39), (35467,111), (1087,119), (39539,31), (7339,366), (7342,374), (7291,286), (3766,512)] (by decide +kernel)
private theorem r53142 : OptReplay.Span certDb 53142 53143 :=
  OptReplay.advanceRup certDb 53142 [(32340,343), (35378,319), (7420,214), (7315,62), (45814,207), (48998,238), (51735,512)] (by decide +kernel)
private theorem r53143 : OptReplay.Span certDb 53143 53144 :=
  OptReplay.advanceRup certDb 53143 [(49928,175), (50442,102), (1243,46), (40667,512)] (by decide +kernel)
private theorem r53144 : OptReplay.Span certDb 53144 53145 :=
  OptReplay.advanceRup certDb 53144 [(7460,266), (27415,427), (7488,298), (27317,451), (34915,321), (7502,322), (25619,378), (3613,283), (45399,275), (23638,355), (36068,371), (53029,459), (673,331), (7508,328), (23674,368), (53133,363), (45392,347), (50182,315), (5021,339), (51184,259), (48709,3), (53140,344), (32449,377), (36802,337), (4915,273), (39287,353), (4118,305), (25215,289), (7518,482), (2334,475), (99,499), (33875,122), (1254,90), (40685,27), (20467,107), (31038,335), (53139,229), (7430,224), (52990,213), (53012,181), (7400,176), (40417,233), (911,161), (912,153), (844,241), (907,201), (7415,204), (53017,253), (7442,248), (5528,145), (5512,217), (5524,185), (5516,209), (5527,169), (7361,136), (7426,220), (53052,237), (834,141), (47593,157), (928,197), (5675,149), (49575,173), (7374,188), (933,165), (53042,7), (7267,262), (53138,86), (53141,23), (1234,150), (53142,375), (7342,118), (53143,215), (7420,342), (24342,303), (7391,174), (52059,255), (14081,350), (4754,295), (4756,287), (7381,166), (7377,158), (6207,512)] (by decide +kernel)
private theorem r53145 : OptReplay.Span certDb 53145 53146 :=
  OptReplay.advanceRup certDb 53145 [(31282,405), (23644,477), (45496,421), (31284,389), (7532,428), (47492,452), (27833,469), (23642,437), (23650,493), (51531,466), (32,509), (1904,485), (51533,443), (34512,490), (45527,395), (45655,410), (27415,427), (27317,451), (40521,507), (51532,418), (47052,59), (277,449), (280,433), (121,497), (27696,385), (36854,441), (7551,416), (2648,481), (2974,425), (52956,74), (50136,403), (40493,83), (1233,18), (38504,115), (53009,11), (53024,265), (7460,266), (53029,459), (53132,297), (7488,298), (673,331), (51184,259), (21378,256), (34915,321), (7502,322), (45399,275), (45392,347), (50182,315), (7500,312), (53133,363), (53134,488), (2429,457), (22894,408), (1653,505), (7508,328), (52979,129), (39819,306), (7346,132), (53011,244), (23638,355), (53144,280), (45072,345), (582,353), (7516,474), (7518,482), (2334,512)] (by decide +kernel)
private theorem r53146 : OptReplay.Span certDb 53146 53147 :=
  OptReplay.advanceRup certDb 53146 [(7434,232), (7413,204), (799,225), (5673,181), (14071,200), (7400,176), (5502,512)] (by decide +kernel)
private theorem r53147 : OptReplay.Span certDb 53147 53148 :=
  OptReplay.advanceRup certDb 53147 [(828,237), (838,181), (48832,188), (5406,253), (5702,165), (7434,232), (7400,176), (7442,248), (7380,160), (5506,512)] (by decide +kernel)
private theorem r53148 : OptReplay.Span certDb 53148 53149 :=
  OptReplay.advanceRup certDb 53148 [(785,253), (827,237), (33109,221), (7442,248), (7434,232), (7426,216), (47776,512)] (by decide +kernel)
private theorem r53149 : OptReplay.Span certDb 53149 53150 :=
  OptReplay.advanceRup certDb 53149 [(7434,232), (47776,217), (7426,220), (47593,157), (47068,197), (53146,512)] (by decide +kernel)
private theorem r53150 : OptReplay.Span certDb 53150 53151 :=
  OptReplay.advanceRup certDb 53150 [(53148,229), (7434,232), (53149,249), (7442,252), (779,221), (50151,181), (7426,216), (7400,176), (52049,512)] (by decide +kernel)
private theorem r53151 : OptReplay.Span certDb 53151 53152 :=
  OptReplay.advanceRup certDb 53151 [(47776,217), (7426,220), (5636,205), (47777,136), (7415,200), (881,512)] (by decide +kernel)
private theorem r53152 : OptReplay.Span certDb 53152 53153 :=
  OptReplay.advanceRup certDb 53152 [(47592,157), (829,141), (7426,216), (7366,204), (5645,181), (47070,165), (7400,176), (7380,160), (5535,512)] (by decide +kernel)
private theorem r53153 : OptReplay.Span certDb 53153 53154 :=
  OptReplay.advanceRup certDb 53153 [(53147,149), (827,229), (47589,253), (47592,157), (7442,248), (803,225), (53152,220), (47068,197), (5636,205), (7415,200), (41895,233), (46831,193), (16716,512)] (by decide +kernel)
private theorem r53154 : OptReplay.Span certDb 53154 53155 :=
  OptReplay.advanceRup certDb 53154 [(803,225), (44021,161), (41895,201), (7380,164), (14071,196), (992,512)] (by decide +kernel)
private theorem r53155 : OptReplay.Span certDb 53155 53156 :=
  OptReplay.advanceRup certDb 53155 [(53147,149), (53153,237), (7434,232), (53154,249), (7442,252), (794,157), (50151,181), (7400,176), (7374,188), (5401,197), (5405,165), (7380,160), (44821,225), (48787,201), (14071,512)] (by decide +kernel)
private theorem r53156 : OptReplay.Span certDb 53156 53157 :=
  OptReplay.advanceRup certDb 53156 [(52141,266), (45399,512)] (by decide +kernel)
private theorem r53157 : OptReplay.Span certDb 53157 53158 :=
  OptReplay.advanceRup certDb 53157 [(49391,90), (47582,512)] (by decide +kernel)
private theorem r53158 : OptReplay.Span certDb 53158 53159 :=
  OptReplay.advanceRup certDb 53158 [(5545,177), (5517,225), (14045,512)] (by decide +kernel)
private theorem r53159 : OptReplay.Span certDb 53159 53160 :=
  OptReplay.advanceRup certDb 53159 [(7442,248), (53158,209), (909,225), (5484,241), (943,217), (14045,176), (16723,212), (6180,201), (958,205), (7415,512)] (by decide +kernel)
private theorem r53160 : OptReplay.Span certDb 53160 53161 :=
  OptReplay.advanceRup certDb 53160 [(47069,149), (52920,165), (48395,241), (7380,160), (47770,173), (51567,180), (14045,176), (7410,200), (5535,217), (37388,129), (983,169), (39808,137), (7426,220), (16643,140), (48894,512)] (by decide +kernel)
private theorem r53161 : OptReplay.Span certDb 53161 53162 :=
  OptReplay.advanceRup certDb 53161 [(51567,180), (7434,236), (47589,253), (47069,149), (7442,248), (52920,165), (7380,160), (53158,209), (53159,193), (48395,241), (53160,224), (52992,137), (5513,217), (48541,204), (16723,212), (958,512)] (by decide +kernel)
private theorem r53162 : OptReplay.Span certDb 53162 53163 :=
  OptReplay.advanceRup certDb 53162 [(799,225), (7380,160), (14045,176), (5506,512)] (by decide +kernel)
private theorem r53163 : OptReplay.Span certDb 53163 53164 :=
  OptReplay.advanceRup certDb 53163 [(52920,148), (52917,512)] (by decide +kernel)
private theorem r53164 : OptReplay.Span certDb 53164 53165 :=
  OptReplay.advanceRup certDb 53164 [(7380,160), (44821,225), (996,193), (14045,176), (48787,201), (7415,204), (7410,232), (53162,249), (47794,237), (36878,216), (14071,196), (49043,209), (928,221), (14075,512)] (by decide +kernel)
private theorem r53165 : OptReplay.Span certDb 53165 53166 :=
  OptReplay.advanceRup certDb 53165 [(44821,225), (47794,237), (53090,201), (14071,196), (7415,204), (928,221), (7426,216), (14075,208), (49043,512)] (by decide +kernel)
private theorem r53166 : OptReplay.Span certDb 53166 53167 :=
  OptReplay.advanceRup certDb 53166 [(7442,252), (53165,233), (7434,236), (41769,177), (5425,181), (7400,512)] (by decide +kernel)
private theorem r53167 : OptReplay.Span certDb 53167 53168 :=
  OptReplay.advanceRup certDb 53167 [(7442,252), (5425,181), (36449,221), (51556,217), (7426,512)] (by decide +kernel)
private theorem r53168 : OptReplay.Span certDb 53168 53169 :=
  OptReplay.advanceRup certDb 53168 [(7442,252), (53166,161), (53167,237), (7434,232), (50134,157), (50217,204), (42167,173), (14002,136), (881,201), (843,241), (39276,209), (36876,216), (23763,225), (14071,196), (14075,220), (928,512)] (by decide +kernel)
private theorem r53169 : OptReplay.Span certDb 53169 53170 :=
  OptReplay.advanceRup certDb 53169 [(44021,161), (795,241), (41895,201), (41910,216), (7415,204), (23757,137), (42167,173), (14002,512)] (by decide +kernel)
private theorem r53170 : OptReplay.Span certDb 53170 53171 :=
  OptReplay.advanceRup certDb 53170 [(53168,248), (53169,233), (7434,236), (47773,217), (7426,220), (36449,253), (5831,229), (17266,173), (5853,205), (7355,156), (52079,185), (7415,200), (47084,181), (52761,177), (7400,512)] (by decide +kernel)
private theorem r53171 : OptReplay.Span certDb 53171 53172 :=
  OptReplay.advanceRup certDb 53171 [(53164,164), (53170,512)] (by decide +kernel)
private theorem r53172 : OptReplay.Span certDb 53172 53173 :=
  OptReplay.advanceRup certDb 53172 [(53169,233), (46813,201), (7434,236), (7415,204), (5646,512)] (by decide +kernel)
private theorem r53173 : OptReplay.Span certDb 53173 53174 :=
  OptReplay.advanceRup certDb 53173 [(5885,161), (35994,137), (14002,512)] (by decide +kernel)
private theorem r53174 : OptReplay.Span certDb 53174 53175 :=
  OptReplay.advanceRup certDb 53174 [(837,181), (7400,176), (53172,249), (7442,252), (53167,237), (779,221), (5409,173), (5402,197), (7434,232), (7426,216), (30356,209), (53173,225), (14071,200), (881,137), (53090,161), (14002,512)] (by decide +kernel)
private theorem r53175 : OptReplay.Span certDb 53175 53176 :=
  OptReplay.advanceRup certDb 53175 [(44821,225), (44021,249), (47794,237), (53090,201), (7442,252), (7415,204), (14071,196), (5397,512)] (by decide +kernel)
private theorem r53176 : OptReplay.Span certDb 53176 53177 :=
  OptReplay.advanceRup certDb 53176 [(53171,244), (53174,165), (7380,160), (53175,233), (7434,236), (44681,217), (827,229), (777,253), (7426,220), (7355,156), (5640,512)] (by decide +kernel)
private theorem r53177 : OptReplay.Span certDb 53177 53178 :=
  OptReplay.advanceRup certDb 53177 [(7532,428), (32,509), (48943,412), (7346,128), (53176,512)] (by decide +kernel)
private theorem r53178 : OptReplay.Span certDb 53178 53179 :=
  OptReplay.advanceRup certDb 53178 [(53155,245), (53163,165), (53164,512)] (by decide +kernel)
private theorem r53179 : OptReplay.Span certDb 53179 53180 :=
  OptReplay.advanceRup certDb 53179 [(51567,180), (53161,232), (53163,165), (53162,249), (7380,160), (7442,252), (52999,205), (7415,200), (877,225), (5915,177), (14045,512)] (by decide +kernel)
private theorem r53180 : OptReplay.Span certDb 53180 53181 :=
  OptReplay.advanceRup certDb 53180 [(943,217), (6184,137), (14016,512)] (by decide +kernel)
private theorem r53181 : OptReplay.Span certDb 53181 53182 :=
  OptReplay.advanceRup certDb 53181 [(277,449), (280,433), (121,497), (27696,385), (45496,421), (23642,437), (31284,389), (23644,477), (23650,493), (7532,428), (47492,452), (27833,469), (32,509), (1904,485), (53145,392), (169,489), (1724,505), (2978,417), (2977,425), (2953,457), (369,409), (53177,132), (53178,129), (53179,244), (53147,149), (53148,229), (53150,236), (829,141), (47770,173), (47589,253), (47592,157), (7442,248), (53151,233), (53152,220), (832,213), (47068,197), (5636,205), (47735,180), (7415,200), (837,165), (7380,160), (53180,193), (16716,224), (52992,137), (5529,169), (16643,512)] (by decide +kernel)
private theorem r53182 : OptReplay.Span certDb 53182 53183 :=
  OptReplay.advanceRup certDb 53182 [(47593,157), (993,149), (47068,512)] (by decide +kernel)
private theorem r53183 : OptReplay.Span certDb 53183 53184 :=
  OptReplay.advanceRup certDb 53183 [(7415,204), (5673,181), (5636,237), (5674,173), (7400,176), (14071,224), (7390,168), (6018,512)] (by decide +kernel)
private theorem r53184 : OptReplay.Span certDb 53184 53185 :=
  OptReplay.advanceRup certDb 53184 [(47593,157), (779,253), (53182,197), (7442,248), (7408,192), (53183,200), (5549,169), (7390,172), (5674,205), (5671,229), (40354,512)] (by decide +kernel)
private theorem r53185 : OptReplay.Span certDb 53185 53186 :=
  OptReplay.advanceRup certDb 53185 [(939,201), (47770,237), (1004,181), (14071,224), (7400,176), (5999,512)] (by decide +kernel)
private theorem r53186 : OptReplay.Span certDb 53186 53187 :=
  OptReplay.advanceRup certDb 53186 [(7408,192), (7387,188), (53185,173), (7390,168), (6091,177), (5532,249), (7400,180), (7442,252), (50151,512)] (by decide +kernel)
private theorem r53187 : OptReplay.Span certDb 53187 53188 :=
  OptReplay.advanceRup certDb 53187 [(961,213), (50151,181), (51476,205), (7396,512)] (by decide +kernel)
private theorem r53188 : OptReplay.Span certDb 53188 53189 :=
  OptReplay.advanceRup certDb 53188 [(7390,168), (53187,253), (7442,248), (5534,177), (5531,201), (7400,180), (7415,204), (5692,512)] (by decide +kernel)
private theorem r53189 : OptReplay.Span certDb 53189 53190 :=
  OptReplay.advanceRup certDb 53189 [(1027,141), (993,149), (52018,188), (6164,512)] (by decide +kernel)
private theorem r53190 : OptReplay.Span certDb 53190 53191 :=
  OptReplay.advanceRup certDb 53190 [(53184,221), (53186,196), (901,229), (53188,172), (793,253), (7442,248), (53189,205), (7415,200), (40354,156), (8576,181), (7400,176), (5502,233), (47704,512)] (by decide +kernel)
private theorem r53191 : OptReplay.Span certDb 53191 53192 :=
  OptReplay.advanceRup certDb 53191 [(53184,221), (7426,216), (53190,164), (837,181), (992,197), (5705,157), (7400,176), (7408,192), (43653,173), (6091,169), (7390,512)] (by decide +kernel)
private theorem r53192 : OptReplay.Span certDb 53192 53193 :=
  OptReplay.advanceRup certDb 53192 [(7426,216), (797,249), (7442,252), (793,173), (52999,205), (47081,201), (7415,512)] (by decide +kernel)
private theorem r53193 : OptReplay.Span certDb 53193 53194 :=
  OptReplay.advanceRup certDb 53193 [(796,225), (5489,177), (14045,512)] (by decide +kernel)
private theorem r53194 : OptReplay.Span certDb 53194 53195 :=
  OptReplay.advanceRup certDb 53194 [(51567,180), (785,229), (47589,237), (5453,149), (52997,141), (7365,512)] (by decide +kernel)
private theorem r53195 : OptReplay.Span certDb 53195 53196 :=
  OptReplay.advanceRup certDb 53195 [(49866,148), (50237,512)] (by decide +kernel)
private theorem r53196 : OptReplay.Span certDb 53196 53197 :=
  OptReplay.advanceRup certDb 53196 [(53191,245), (7438,240), (51567,180), (53163,165), (53192,220), (53194,253), (7442,248), (53193,169), (7390,172), (53195,512)] (by decide +kernel)
private theorem r53197 : OptReplay.Span certDb 53197 53198 :=
  OptReplay.advanceRup certDb 53197 [(797,217), (23607,193), (7426,220), (7408,196), (48395,164), (900,229), (6066,181), (36562,512)] (by decide +kernel)
private theorem r53198 : OptReplay.Span certDb 53198 53199 :=
  OptReplay.advanceRup certDb 53198 [(53197,249), (7442,252), (783,237), (44743,181), (44738,205), (791,189), (50134,157), (7400,176), (7415,200), (50215,220), (5769,193), (23959,137), (5741,217), (983,169), (47708,512)] (by decide +kernel)
private theorem r53199 : OptReplay.Span certDb 53199 53200 :=
  OptReplay.advanceRup certDb 53199 [(5769,193), (39028,512)] (by decide +kernel)
private theorem r53200 : OptReplay.Span certDb 53200 53201 :=
  OptReplay.advanceRup certDb 53200 [(49287,157), (46210,140), (935,165), (5447,205), (14045,224), (7415,200), (14016,216), (5726,512)] (by decide +kernel)
private theorem r53201 : OptReplay.Span certDb 53201 53202 :=
  OptReplay.advanceRup certDb 53201 [(7390,168), (53199,177), (1030,137), (7408,196), (53200,221), (7426,216), (47081,201), (40581,512)] (by decide +kernel)
private theorem r53202 : OptReplay.Span certDb 53202 53203 :=
  OptReplay.advanceRup certDb 53202 [(7438,240), (53198,173), (7390,168), (811,249), (7442,252), (53199,177), (7400,180), (53201,192), (21815,217), (910,225), (7426,220), (14045,164), (5452,512)] (by decide +kernel)
private theorem r53203 : OptReplay.Span certDb 53203 53204 :=
  OptReplay.advanceRup certDb 53203 [(838,149), (835,213), (7354,196), (5676,221), (5692,205), (7426,216), (7415,200), (797,249), (47081,172), (7442,252), (44743,512)] (by decide +kernel)
private theorem r53204 : OptReplay.Span certDb 53204 53205 :=
  OptReplay.advanceRup certDb 53204 [(280,433), (27696,385), (53203,181), (7400,176), (852,145), (5769,193), (53199,169), (39041,249), (7390,172), (7442,252), (779,221), (5409,165), (7426,216), (52179,200), (5741,512)] (by decide +kernel)
private theorem r53205 : OptReplay.Span certDb 53205 53206 :=
  OptReplay.advanceRup certDb 53205 [(778,229), (7400,176), (5409,165), (44738,205), (7415,200), (53090,161), (907,225), (16686,512)] (by decide +kernel)
private theorem r53206 : OptReplay.Span certDb 53206 53207 :=
  OptReplay.advanceRup certDb 53206 [(7400,176), (777,237), (779,221), (780,213), (7426,216), (52641,232), (53205,173), (7390,168), (7396,204), (880,201), (5893,225), (5397,197), (14071,512)] (by decide +kernel)
private theorem r53207 : OptReplay.Span certDb 53207 53208 :=
  OptReplay.advanceRup certDb 53207 [(7400,176), (53206,253), (7442,248), (811,169), (812,153), (803,225), (46813,201), (7390,172), (46799,161), (7415,204), (42167,165), (5664,229), (16686,512)] (by decide +kernel)
private theorem r53208 : OptReplay.Span certDb 53208 53209 :=
  OptReplay.advanceRup certDb 53208 [(7543,412), (49003,389), (26549,468), (7542,492), (277,449), (280,433), (121,497), (27696,385), (40238,409), (7566,480), (7539,392), (1679,505), (2648,417), (2977,425), (53196,133), (7346,128), (53202,244), (53204,241), (53207,180), (838,149), (835,213), (7354,196), (5676,221), (5692,205), (7426,216), (7415,200), (45498,176), (5530,249), (983,169), (7442,252), (7390,172), (44743,512)] (by decide +kernel)
private theorem r53209 : OptReplay.Span certDb 53209 53210 :=
  OptReplay.advanceRup certDb 53209 [(803,249), (7442,252), (49276,201), (5398,205), (7415,512)] (by decide +kernel)
private theorem r53210 : OptReplay.Span certDb 53210 53211 :=
  OptReplay.advanceRup certDb 53210 [(7543,412), (49003,389), (830,229), (838,149), (7430,224), (53209,129), (7346,132), (50151,253), (7442,248), (52991,217), (7426,220), (834,141), (5673,205), (5681,173), (7359,136), (7415,200), (7390,168), (46985,512)] (by decide +kernel)
private theorem r53211 : OptReplay.Span certDb 53211 53212 :=
  OptReplay.advanceRup certDb 53211 [(907,225), (983,169), (7430,228), (7390,172), (5671,512)] (by decide +kernel)
private theorem r53212 : OptReplay.Span certDb 53212 53213 :=
  OptReplay.advanceRup certDb 53212 [(901,197), (47058,149), (5671,173), (33956,221), (7408,192), (7390,168), (7426,216), (6091,512)] (by decide +kernel)
private theorem r53213 : OptReplay.Span certDb 53213 53214 :=
  OptReplay.advanceRup certDb 53213 [(911,161), (5512,217), (5527,169), (7348,136), (7426,220), (7390,172), (53052,237), (49575,512)] (by decide +kernel)
private theorem r53214 : OptReplay.Span certDb 53214 53215 :=
  OptReplay.advanceRup certDb 53214 [(7543,412), (49003,389), (7346,132), (53211,201), (7415,204), (53212,229), (7430,224), (52990,213), (53213,249), (53017,253), (7442,512)] (by decide +kernel)
private theorem r53215 : OptReplay.Span certDb 53215 53216 :=
  OptReplay.advanceRup certDb 53215 [(42502,137), (910,193), (7359,140), (7408,196), (45802,512)] (by decide +kernel)
private theorem r53216 : OptReplay.Span certDb 53216 53217 :=
  OptReplay.advanceRup certDb 53216 [(53215,225), (7430,228), (897,197), (5660,213), (5665,149), (53212,133), (7354,512)] (by decide +kernel)
private theorem r53217 : OptReplay.Span certDb 53217 53218 :=
  OptReplay.advanceRup certDb 53217 [(53214,128), (53216,205), (7415,200), (907,225), (46813,249), (7430,228), (7442,252), (778,512)] (by decide +kernel)
private theorem r53218 : OptReplay.Span certDb 53218 53219 :=
  OptReplay.advanceRup certDb 53218 [(53217,177), (7400,180), (830,229), (53210,240), (7430,224), (796,249), (52067,205), (7442,252), (7415,200), (779,221), (5726,217), (7426,512)] (by decide +kernel)
private theorem r53219 : OptReplay.Span certDb 53219 53220 :=
  OptReplay.advanceRup certDb 53219 [(844,177), (796,249), (5733,169), (7400,180), (7442,252), (7390,172), (44743,512)] (by decide +kernel)
private theorem r53220 : OptReplay.Span certDb 53220 53221 :=
  OptReplay.advanceRup certDb 53220 [(52973,253), (7442,248), (797,217), (5479,193), (5481,169), (7426,220), (7408,196), (7390,172), (6066,512)] (by decide +kernel)
private theorem r53221 : OptReplay.Span certDb 53221 53222 :=
  OptReplay.advanceRup certDb 53221 [(53219,225), (7430,228), (53220,181), (7400,176), (5741,217), (5480,249), (5760,193), (983,169), (7426,220), (7442,252), (7408,196), (7390,172), (5449,512)] (by decide +kernel)
private theorem r53222 : OptReplay.Span certDb 53222 53223 :=
  OptReplay.advanceRup certDb 53222 [(49867,133), (898,181), (897,197), (7346,128), (7400,176), (7408,192), (5769,512)] (by decide +kernel)
private theorem r53223 : OptReplay.Span certDb 53223 53224 :=
  OptReplay.advanceRup certDb 53223 [(7543,412), (49003,389), (277,449), (280,433), (121,497), (27696,385), (53208,488), (169,393), (2436,425), (1653,505), (2402,481), (53218,245), (7438,240), (53221,201), (7415,204), (53222,229), (7430,224), (844,177), (796,249), (7400,180), (7442,252), (47054,129), (52999,133), (7346,512)] (by decide +kernel)
private theorem r53224 : OptReplay.Span certDb 53224 53225 :=
  OptReplay.advanceRup certDb 53224 [(796,249), (47054,129), (7346,132), (48907,157), (13997,228), (901,197), (53083,141), (7408,192), (7359,136), (48896,512)] (by decide +kernel)
private theorem r53225 : OptReplay.Span certDb 53225 53226 :=
  OptReplay.advanceRup certDb 53225 [(7500,312), (7315,318), (34562,321), (4221,343), (4186,359), (7420,336), (50937,334), (23661,345), (4203,351), (7427,512)] (by decide +kernel)
private theorem r53226 : OptReplay.Span certDb 53226 53227 :=
  OptReplay.advanceRup certDb 53226 [(707,299), (708,291), (46261,347), (7450,266), (42127,363), (32336,331), (7520,490), (99,483), (27828,475), (48202,418), (7516,344), (28573,321), (34957,451), (28426,427), (7502,322), (7488,296), (4661,355), (32516,329), (16826,512)] (by decide +kernel)
private theorem r53227 : OptReplay.Span certDb 53227 53228 :=
  OptReplay.advanceRup certDb 53227 [(48709,3), (276,425), (2429,489), (2948,441), (7559,504), (2953,393), (27696,385), (25345,481), (277,449), (280,433), (21378,256), (7267,262), (53225,314), (53226,307), (21379,304), (7312,310), (37446,328), (19542,353), (38934,337), (42173,350), (24055,297), (7431,358), (39426,512)] (by decide +kernel)
private theorem r53228 : OptReplay.Span certDb 53228 53229 :=
  OptReplay.advanceRup certDb 53228 [(37446,328), (19542,353), (38934,337), (52090,368), (24055,297), (4118,345), (7431,358), (7427,350), (39426,512)] (by decide +kernel)
private theorem r53229 : OptReplay.Span certDb 53229 53230 :=
  OptReplay.advanceRup certDb 53229 [(36020,383), (631,327), (4221,319), (3751,375), (34710,271), (4216,335), (4963,295), (48720,512)] (by decide +kernel)
private theorem r53230 : OptReplay.Span certDb 53230 53231 :=
  OptReplay.advanceRup certDb 53230 [(21379,304), (7312,310), (53228,257), (41299,262), (53229,343), (7420,336), (497,369), (36761,345), (48530,382), (26669,375), (3261,271), (48715,267), (7278,512)] (by decide +kernel)
private theorem r53231 : OptReplay.Span certDb 53231 53232 :=
  OptReplay.advanceRup certDb 53231 [(7278,266), (48705,315), (40519,376), (7500,312), (7315,318), (438,345), (45761,369), (45904,383), (48530,512)] (by decide +kernel)
private theorem r53232 : OptReplay.Span certDb 53232 53233 :=
  OptReplay.advanceRup certDb 53232 [(587,335), (3300,383), (39422,359), (14073,320), (7431,352), (28574,345), (23531,312), (5050,281), (4720,305), (48530,368), (34686,512)] (by decide +kernel)
private theorem r53233 : OptReplay.Span certDb 53233 53234 :=
  OptReplay.advanceRup certDb 53233 [(42173,350), (53229,343), (53232,271), (7278,266), (5271,315), (7315,318), (53225,257), (3758,375), (53231,512)] (by decide +kernel)
private theorem r53234 : OptReplay.Span certDb 53234 53235 :=
  OptReplay.advanceRup certDb 53234 [(7435,366), (53233,311), (41271,304), (43907,377), (36069,329), (41493,264), (44118,512)] (by decide +kernel)
private theorem r53235 : OptReplay.Span certDb 53235 53236 :=
  OptReplay.advanceRup certDb 53235 [(7435,366), (53234,263), (41299,256), (38934,305), (26552,377), (661,297), (41271,310), (7490,312), (45731,319), (44107,279), (5061,281), (41281,512)] (by decide +kernel)
private theorem r53236 : OptReplay.Span certDb 53236 53237 :=
  OptReplay.advanceRup certDb 53236 [(41299,256), (53228,305), (41271,310), (45731,319), (4222,271), (7315,314), (7278,266), (5271,512)] (by decide +kernel)
private theorem r53237 : OptReplay.Span certDb 53237 53238 :=
  OptReplay.advanceRup certDb 53237 [(53236,262), (4221,319), (34710,271), (7315,314), (7278,266), (5271,512)] (by decide +kernel)
private theorem r53238 : OptReplay.Span certDb 53238 53239 :=
  OptReplay.advanceRup certDb 53238 [(22389,507), (2953,393), (27696,385), (25345,481), (2951,409), (2948,441), (280,433), (7435,366), (53227,258), (53230,306), (53235,337), (7420,342), (53237,512)] (by decide +kernel)
private theorem r53239 : OptReplay.Span certDb 53239 53240 :=
  OptReplay.advanceRup certDb 53239 [(4221,319), (34710,271), (7315,314), (7278,266), (5271,512)] (by decide +kernel)
private theorem r53240 : OptReplay.Span certDb 53240 53241 :=
  OptReplay.advanceRup certDb 53240 [(53239,263), (41299,256), (38966,265), (7460,266), (5271,315), (7500,312), (7315,318), (543,297), (45731,311), (3749,375), (46166,335), (14064,336), (4473,512)] (by decide +kernel)
private theorem r53241 : OptReplay.Span certDb 53241 53242 :=
  OptReplay.advanceRup certDb 53241 [(38966,265), (4473,313), (7460,266), (7500,314), (5271,512)] (by decide +kernel)
private theorem r53242 : OptReplay.Span certDb 53242 53243 :=
  OptReplay.advanceRup certDb 53242 [(5271,315), (40519,376), (7500,312), (434,512)] (by decide +kernel)
private theorem r53243 : OptReplay.Span certDb 53243 53244 :=
  OptReplay.advanceRup certDb 53243 [(53240,343), (7420,336), (53241,257), (41299,262), (53242,267), (7460,264), (7278,270), (45606,382), (3261,512)] (by decide +kernel)
private theorem r53244 : OptReplay.Span certDb 53244 53245 :=
  OptReplay.advanceRup certDb 53244 [(45765,353), (4473,313), (7431,358), (7500,314), (504,327), (45915,383), (447,375), (46848,335), (4186,319), (19460,271), (554,295), (48718,512)] (by decide +kernel)
private theorem r53245 : OptReplay.Span certDb 53245 53246 :=
  OptReplay.advanceRup certDb 53245 [(48709,3), (53243,259), (21378,256), (7267,262), (38966,265), (7460,266), (53244,337), (7420,342), (4221,319), (3751,375), (34710,271), (7315,314), (48705,512)] (by decide +kernel)
private theorem r53246 : OptReplay.Span certDb 53246 53247 :=
  OptReplay.advanceRup certDb 53246 [(21378,256), (38966,265), (49485,377), (7460,266), (477,371), (4412,315), (26894,299), (48399,339), (23039,347), (7500,312), (543,297), (4473,337), (7488,426), (45416,512)] (by decide +kernel)
private theorem r53247 : OptReplay.Span certDb 53247 53248 :=
  OptReplay.advanceRup certDb 53247 [(38966,265), (44873,321), (49485,377), (7460,266), (25125,291), (38506,355), (5271,315), (48399,339), (4411,323), (7500,312), (7502,450), (51653,289), (25637,353), (44657,512)] (by decide +kernel)
private theorem r53248 : OptReplay.Span certDb 53248 53249 :=
  OptReplay.advanceRup certDb 53248 [(7420,342), (53247,257), (41299,262), (53242,267), (34709,318), (7460,264), (4746,351), (50273,512)] (by decide +kernel)
private theorem r53249 : OptReplay.Span certDb 53249 53250 :=
  OptReplay.advanceRup certDb 53249 [(50131,177), (7350,152), (53245,367), (7339,362), (53246,258), (53248,336), (53241,257), (41299,262), (53242,267), (7460,264), (43848,305), (50273,350), (41271,310), (40019,512)] (by decide +kernel)
private theorem r53250 : OptReplay.Span certDb 53250 53251 :=
  OptReplay.advanceRup certDb 53250 [(21481,262), (504,327), (4186,319), (13973,512)] (by decide +kernel)
private theorem r53251 : OptReplay.Span certDb 53251 53252 :=
  OptReplay.advanceRup certDb 53251 [(21379,304), (36555,377), (43962,265), (25255,395), (51184,299), (23636,347), (25125,291), (751,283), (52911,363), (7339,366), (53250,359), (7431,352), (19541,256), (49417,337), (4450,273), (49847,313), (489,369), (28580,344), (582,281), (32275,297), (14103,402), (7476,410), (7488,426), (47022,483), (45785,467), (50207,419), (47707,512)] (by decide +kernel)
private theorem r53252 : OptReplay.Span certDb 53252 53253 :=
  OptReplay.advanceRup certDb 53252 [(53244,337), (53229,343), (7420,512)] (by decide +kernel)
private theorem r53253 : OptReplay.Span certDb 53253 53254 :=
  OptReplay.advanceRup certDb 53253 [(53181,501), (25834,429), (7543,412), (326,405), (323,437), (33,509), (47040,453), (53223,456), (2953,393), (27696,385), (25345,481), (7430,228), (49003,389), (7346,132), (47058,149), (1234,150), (863,239), (277,449), (901,197), (7408,192), (50131,177), (276,425), (2429,489), (2948,441), (7559,504), (2951,409), (7542,492), (280,433), (48709,3), (50041,115), (37206,459), (1263,498), (24934,443), (27812,90), (22389,507), (25255,395), (27345,59), (6798,107), (1158,67), (7037,51), (53238,360), (53249,307), (21379,304), (7312,310), (36555,377), (43962,265), (7460,266), (53251,259), (21378,256), (7267,262), (53252,367), (23553,359), (40019,351), (7431,352), (33943,343), (49417,337), (7420,512)] (by decide +kernel)
private theorem r53254 : OptReplay.Span certDb 53254 53255 :=
  OptReplay.advanceRup certDb 53254 [(7287,50), (23222,99), (20259,67), (1189,43), (23652,35), (1177,83), (1242,426), (7268,2), (7298,90), (48602,123), (37203,115), (23244,106), (45505,512)] (by decide +kernel)
private theorem r53255 : OptReplay.Span certDb 53255 53256 :=
  OptReplay.advanceRup certDb 53255 [(7279,106), (23651,512)] (by decide +kernel)
private theorem r53256 : OptReplay.Span certDb 53256 53257 :=
  OptReplay.advanceRup certDb 53256 [(53181,501), (25834,429), (7543,412), (49003,389), (7532,420), (326,405), (7542,492), (33,509), (323,437), (53253,19), (1233,402), (53254,58), (53255,114), (47561,2), (44045,99), (37203,91), (37163,51), (20260,512)] (by decide +kernel)
private theorem r53257 : OptReplay.Span certDb 53257 53258 :=
  OptReplay.advanceRup certDb 53257 [(21378,256), (7435,360), (7339,362), (38966,265), (44873,321), (53246,307), (7460,266), (7502,322), (30087,338), (52575,512)] (by decide +kernel)
private theorem r53258 : OptReplay.Span certDb 53258 53259 :=
  OptReplay.advanceRup certDb 53258 [(21379,304), (7312,310), (53228,360), (53252,512)] (by decide +kernel)
private theorem r53259 : OptReplay.Span certDb 53259 53260 :=
  OptReplay.advanceRup certDb 53259 [(53244,337), (53252,311), (7420,342), (41271,304), (49976,359), (4216,335), (7431,352), (40457,512)] (by decide +kernel)
private theorem r53260 : OptReplay.Span certDb 53260 53261 :=
  OptReplay.advanceRup certDb 53260 [(21378,256), (7267,262), (53257,366), (53258,306), (53259,361), (7520,362), (53225,314), (707,299), (42127,346), (46261,512)] (by decide +kernel)
private theorem r53261 : OptReplay.Span certDb 53261 53262 :=
  OptReplay.advanceRup certDb 53261 [(53228,305), (21379,306), (53237,343), (7420,336), (658,321), (23661,345), (7502,322), (7427,350), (690,275), (48847,346), (50411,512)] (by decide +kernel)
private theorem r53262 : OptReplay.Span certDb 53262 53263 :=
  OptReplay.advanceRup certDb 53262 [(41271,310), (42173,350), (50411,323), (53232,271), (7502,320), (7278,266), (27420,377), (40519,512)] (by decide +kernel)
private theorem r53263 : OptReplay.Span certDb 53263 53264 :=
  OptReplay.advanceRup certDb 53263 [(53262,304), (497,369), (36761,345), (7522,370), (48530,382), (48154,267), (4018,315), (23562,291), (3962,331), (45664,512)] (by decide +kernel)
private theorem r53264 : OptReplay.Span certDb 53264 53265 :=
  OptReplay.advanceRup certDb 53264 [(53263,347), (22674,267), (28379,379), (17188,291), (24265,331), (45664,383), (7345,512)] (by decide +kernel)
private theorem r53265 : OptReplay.Span certDb 53265 53266 :=
  OptReplay.advanceRup certDb 53265 [(41299,262), (53237,343), (7420,336), (53264,512)] (by decide +kernel)
private theorem r53266 : OptReplay.Span certDb 53266 53267 :=
  OptReplay.advanceRup certDb 53266 [(7520,362), (53261,257), (41299,262), (53265,307), (7312,310), (52911,267), (53229,343), (42173,350), (7278,270), (7420,336), (53232,512)] (by decide +kernel)
private theorem r53267 : OptReplay.Span certDb 53267 53268 :=
  OptReplay.advanceRup certDb 53267 [(53266,360), (53243,307), (21379,304), (52909,321), (36555,377), (7502,322), (43962,265), (31072,370), (7460,266), (42251,512)] (by decide +kernel)
private theorem r53268 : OptReplay.Span certDb 53268 53269 :=
  OptReplay.advanceRup certDb 53268 [(21379,304), (44596,323), (52909,321), (7502,512)] (by decide +kernel)
private theorem r53269 : OptReplay.Span certDb 53269 53270 :=
  OptReplay.advanceRup certDb 53269 [(1248,458), (50131,177), (7350,152), (7559,504), (46595,395), (19949,474), (19967,467), (23492,451), (32031,491), (46975,499), (22677,443), (32760,411), (48288,507), (32645,419), (53260,258), (53267,367), (7435,360), (7339,362), (53268,306), (53248,336), (53241,257), (41299,262), (53242,267), (7460,264), (43848,305), (50273,350), (41271,310), (40019,512)] (by decide +kernel)
private theorem r53270 : OptReplay.Span certDb 53270 53271 :=
  OptReplay.advanceRup certDb 53270 [(22399,507), (27344,451), (52949,426), (40318,512)] (by decide +kernel)
private theorem r53271 : OptReplay.Span certDb 53271 53272 :=
  OptReplay.advanceRup certDb 53271 [(53248,336), (53241,257), (41299,262), (53242,267), (7460,264), (43848,305), (50273,350), (41271,310), (40019,512)] (by decide +kernel)
private theorem r53272 : OptReplay.Span certDb 53272 53273 :=
  OptReplay.advanceRup certDb 53272 [(32026,395), (53271,307), (21379,304), (52911,267), (36555,377), (7460,264), (43962,512)] (by decide +kernel)
private theorem r53273 : OptReplay.Span certDb 53273 53274 :=
  OptReplay.advanceRup certDb 53273 [(52909,321), (36555,377), (7502,322), (43780,296), (38774,371), (26652,326), (48301,256), (40475,369), (7522,512)] (by decide +kernel)
private theorem r53274 : OptReplay.Span certDb 53274 53275 :=
  OptReplay.advanceRup certDb 53274 [(44873,321), (21890,297), (43780,512)] (by decide +kernel)
private theorem r53275 : OptReplay.Span certDb 53275 53276 :=
  OptReplay.advanceRup certDb 53275 [(22399,507), (7435,360), (7339,362), (53272,442), (19934,466), (39800,427), (23491,499), (19991,313), (267,451), (53268,306), (53273,305), (41271,310), (43946,273), (7471,280), (53274,257), (41299,262), (23553,359), (40019,351), (7431,352), (7427,344), (489,369), (50465,337), (32664,512)] (by decide +kernel)
private theorem r53276 : OptReplay.Span certDb 53276 53277 :=
  OptReplay.advanceRup certDb 53276 [(267,451), (19991,313), (7471,280), (53274,257), (41299,262), (53239,343), (44590,275), (42173,350), (7420,336), (31838,346), (50411,323), (7502,320), (28574,345), (27420,377), (49351,296), (50426,512)] (by decide +kernel)
private theorem r53277 : OptReplay.Span certDb 53277 53278 :=
  OptReplay.advanceRup certDb 53277 [(44646,323), (17704,267), (44642,379), (7278,270), (7345,382), (3261,512)] (by decide +kernel)
private theorem r53278 : OptReplay.Span certDb 53278 53279 :=
  OptReplay.advanceRup certDb 53278 [(53239,343), (7420,336), (53277,347), (17188,291), (7516,344), (53250,359), (50465,353), (7431,512)] (by decide +kernel)
private theorem r53279 : OptReplay.Span certDb 53279 53280 :=
  OptReplay.advanceRup certDb 53279 [(41271,310), (43946,273), (53276,363), (53278,263), (41299,256), (44107,279), (45731,319), (53274,281), (41281,512)] (by decide +kernel)
private theorem r53280 : OptReplay.Span certDb 53280 53281 :=
  OptReplay.advanceRup certDb 53280 [(267,451), (53279,304), (52909,321), (36555,377), (7502,322), (43780,296), (44662,283), (48301,256), (21890,281), (7476,512)] (by decide +kernel)
private theorem r53281 : OptReplay.Span certDb 53281 53282 :=
  OptReplay.advanceRup certDb 53281 [(37179,475), (22399,507), (19934,466), (39800,427), (49468,491), (23491,499), (267,451), (27290,411), (53266,360), (53280,307), (21379,304), (7312,310), (52909,321), (7502,322), (31072,370), (37735,379), (44670,291), (7345,382), (7296,294), (3253,512)] (by decide +kernel)
private theorem r53282 : OptReplay.Span certDb 53282 53283 :=
  OptReplay.advanceRup certDb 53282 [(53243,307), (21379,304), (7312,310), (36555,377), (43962,265), (7460,266), (23636,347), (25125,291), (7296,294), (32564,326), (32561,287), (3253,383), (23538,271), (681,263), (17728,512)] (by decide +kernel)
private theorem r53283 : OptReplay.Span certDb 53283 53284 :=
  OptReplay.advanceRup certDb 53283 [(21379,304), (52911,267), (38053,379), (53228,257), (7278,270), (7345,382), (41299,262), (3261,512)] (by decide +kernel)
private theorem r53284 : OptReplay.Span certDb 53284 53285 :=
  OptReplay.advanceRup certDb 53284 [(7420,336), (53228,257), (36069,329), (497,369), (41299,262), (36761,345), (41493,264), (48530,382), (7516,346), (5062,289), (3261,271), (35064,267), (7278,512)] (by decide +kernel)
private theorem r53285 : OptReplay.Span certDb 53285 53286 :=
  OptReplay.advanceRup certDb 53285 [(45904,319), (3253,295), (7315,314), (7296,290), (708,512)] (by decide +kernel)
private theorem r53286 : OptReplay.Span certDb 53286 53287 :=
  OptReplay.advanceRup certDb 53286 [(37179,475), (22399,507), (23437,59), (27817,123), (25633,35), (50131,177), (7350,152), (7559,504), (277,449), (280,433), (121,497), (27696,385), (53275,366), (53281,443), (32026,395), (25645,483), (53270,498), (24647,491), (22590,419), (53282,361), (7520,362), (53283,306), (53237,343), (53284,305), (41271,310), (53285,383), (7345,378), (37338,331), (3530,267), (35878,291), (7324,334), (7278,270), (7296,294), (5093,512)] (by decide +kernel)
private theorem r53287 : OptReplay.Span certDb 53287 53288 :=
  OptReplay.advanceRup certDb 53287 [(53228,305), (21379,306), (41271,310), (53285,383), (42173,350), (53229,343), (7345,378), (7420,336), (23661,345), (53232,271), (7516,346), (7278,266), (50411,323), (27312,512)] (by decide +kernel)
private theorem r53288 : OptReplay.Span certDb 53288 53289 :=
  OptReplay.advanceRup certDb 53288 [(49485,377), (44873,321), (41271,310), (43946,273), (44062,345), (7471,280), (49931,329), (53285,383), (53229,343), (48530,368), (21890,297), (7489,336), (23662,512)] (by decide +kernel)
private theorem r53289 : OptReplay.Span certDb 53289 53290 :=
  OptReplay.advanceRup certDb 53289 [(53229,311), (4182,359), (4216,335), (7431,352), (40457,512)] (by decide +kernel)
private theorem r53290 : OptReplay.Span certDb 53290 53291 :=
  OptReplay.advanceRup certDb 53290 [(53288,304), (53289,343), (7420,336), (661,297), (45765,353), (39962,369), (5065,281), (7488,298), (7431,358), (7522,370), (7476,282), (707,315), (504,327), (4186,319), (45630,512)] (by decide +kernel)
private theorem r53291 : OptReplay.Span certDb 53291 53292 :=
  OptReplay.advanceRup certDb 53291 [(27696,385), (21378,256), (37179,475), (276,425), (2429,489), (2948,441), (7559,504), (2951,409), (277,449), (280,433), (121,497), (53287,360), (44873,321), (53259,442), (19934,466), (39800,427), (49468,491), (23491,499), (267,451), (27290,411), (7502,322), (20036,313), (53290,307), (21379,304), (7312,310), (53289,343), (42173,350), (7420,336), (50411,347), (661,297), (45765,353), (39962,369), (5063,289), (7488,298), (7431,358), (19981,354), (32531,291), (53250,512)] (by decide +kernel)
private theorem r53292 : OptReplay.Span certDb 53292 53293 :=
  OptReplay.advanceRup certDb 53292 [(21379,304), (7312,310), (23553,359), (40019,351), (7431,352), (33943,343), (49417,337), (7420,512)] (by decide +kernel)
private theorem r53293 : OptReplay.Span certDb 53293 53294 :=
  OptReplay.advanceRup certDb 53293 [(38966,265), (7420,336), (4473,313), (45765,353), (39962,369), (7431,358), (14026,278), (46466,271), (383,383), (24431,327), (554,295), (3790,375), (4555,319), (4539,335), (48720,512)] (by decide +kernel)
private theorem r53294 : OptReplay.Span certDb 53294 53295 :=
  OptReplay.advanceRup certDb 53294 [(53181,501), (25834,429), (7543,412), (326,405), (323,437), (33,509), (47040,453), (53223,456), (2953,393), (27696,385), (25345,481), (7430,228), (49003,389), (7346,132), (47058,149), (1234,150), (863,239), (49959,143), (277,449), (901,197), (7408,192), (50131,177), (276,425), (2429,489), (2951,409), (2948,441), (280,433), (121,497), (53256,75), (1248,458), (40491,114), (7280,90), (25633,35), (27817,123), (23437,59), (37203,3), (7270,98), (43593,18), (36817,107), (1095,51), (37129,67), (53269,403), (53286,259), (21378,256), (7267,262), (53291,367), (7435,360), (7339,362), (53292,306), (53293,342), (36020,383), (631,327), (7345,378), (26652,323), (35802,275), (31790,512)] (by decide +kernel)
private theorem r53295 : OptReplay.Span certDb 53295 53296 :=
  OptReplay.advanceRup certDb 53295 [(21378,256), (44873,321), (38966,265), (1105,19), (1099,91), (1233,402), (1254,474), (35067,107), (46595,395), (37351,451), (7339,362), (7460,266), (7502,322), (19551,378), (23039,347), (535,275), (27313,306), (7333,350), (7286,278), (53246,442), (38409,283), (583,335), (633,311), (332,411), (7476,280), (45602,512)] (by decide +kernel)
private theorem r53296 : OptReplay.Span certDb 53296 53297 :=
  OptReplay.advanceRup certDb 53296 [(21378,256), (7435,360), (38966,265), (53295,115), (40491,74), (1263,498), (22115,3), (1121,107), (1191,43), (37210,91), (7267,262), (7339,362), (1242,426), (1254,474), (34709,318), (27415,467), (24256,443), (4746,351), (46540,395), (53246,307), (7333,346), (7460,266), (30087,338), (4371,512)] (by decide +kernel)
private theorem r53297 : OptReplay.Span certDb 53297 53298 :=
  OptReplay.advanceRup certDb 53297 [(44873,321), (38966,265), (40491,74), (1263,498), (22115,3), (1121,107), (1191,43), (37210,91), (7267,262), (1242,426), (52907,83), (1254,474), (4182,359), (27415,467), (35353,419), (41855,99), (7431,352), (7336,354), (46540,395), (1257,482), (34476,59), (582,281), (35212,289), (7460,266), (28486,451), (19518,402), (47022,411), (7476,282), (19550,298), (37809,371), (7502,322), (32596,347), (38693,339), (45742,512)] (by decide +kernel)
private theorem r53298 : OptReplay.Span certDb 53298 53299 :=
  OptReplay.advanceRup certDb 53298 [(44873,321), (7333,350), (583,335), (4201,279), (4174,359), (50937,313), (7286,274), (7431,352), (23548,306), (45399,299), (488,371), (25076,283), (24629,339), (5238,291), (535,363), (35172,329), (489,369), (25619,378), (49438,355), (46256,315), (7522,498), (23815,331), (52890,512)] (by decide +kernel)
private theorem r53299 : OptReplay.Span certDb 53299 53300 :=
  OptReplay.advanceRup certDb 53299 [(633,311), (3245,383), (635,263), (25262,335), (4181,359), (41271,304), (7431,352), (40457,512)] (by decide +kernel)
private theorem r53300 : OptReplay.Span certDb 53300 53301 :=
  OptReplay.advanceRup certDb 53300 [(46595,395), (27696,385), (21378,256), (582,281), (277,449), (121,497), (38966,265), (53297,114), (489,369), (7460,266), (1099,91), (488,371), (25076,283), (1254,474), (7522,498), (7476,410), (2025,512)] (by decide +kernel)
private theorem r53301 : OptReplay.Span certDb 53301 53302 :=
  OptReplay.advanceRup certDb 53301 [(53228,305), (14073,334), (41271,310), (628,512)] (by decide +kernel)
private theorem r53302 : OptReplay.Span certDb 53302 53303 :=
  OptReplay.advanceRup certDb 53302 [(27696,385), (21378,256), (277,449), (53297,114), (1105,19), (1233,402), (7286,274), (53300,512)] (by decide +kernel)
private theorem r53303 : OptReplay.Span certDb 53303 53304 :=
  OptReplay.advanceRup certDb 53303 [(27696,385), (21378,256), (53299,279), (578,321), (53302,361), (53228,305), (53301,358), (41271,310), (4179,512)] (by decide +kernel)
private theorem r53304 : OptReplay.Span certDb 53304 53305 :=
  OptReplay.advanceRup certDb 53304 [(27696,385), (21378,256), (276,425), (2429,489), (2948,441), (7559,504), (2953,393), (2951,409), (277,449), (53296,366), (53303,353), (7431,358), (45915,383), (4179,311), (46848,335), (4182,263), (45602,281), (13998,512)] (by decide +kernel)
private theorem r53305 : OptReplay.Span certDb 53305 53306 :=
  OptReplay.advanceRup certDb 53305 [(43837,263), (45602,281), (13998,512)] (by decide +kernel)
private theorem r53306 : OptReplay.Span certDb 53306 53307 :=
  OptReplay.advanceRup certDb 53306 [(46595,395), (7460,266), (488,371), (25076,283), (7522,498), (7476,410), (46975,459), (100,491), (22942,443), (2013,483), (2057,419), (22389,507), (1248,74), (7561,426), (47707,512)] (by decide +kernel)
private theorem r53307 : OptReplay.Span certDb 53307 53308 :=
  OptReplay.advanceRup certDb 53307 [(1233,18), (25150,59), (48719,99), (43201,107), (1105,115), (1257,482), (1263,498), (25389,512)] (by decide +kernel)
private theorem r53308 : OptReplay.Span certDb 53308 53309 :=
  OptReplay.advanceRup certDb 53308 [(21378,256), (658,321), (326,405), (53307,402), (46595,395), (33,509), (38043,289), (41281,304), (53228,360), (43848,265), (497,369), (53306,275), (7460,266), (7286,18), (25150,59), (48719,99), (44216,83), (46480,91), (1105,115), (47617,467), (7315,314), (1257,482), (1263,498), (40604,426), (28486,451), (47022,411), (18276,419), (7502,322), (7476,282), (14086,298), (610,347), (4052,371), (38693,339), (45742,512)] (by decide +kernel)
private theorem r53309 : OptReplay.Span certDb 53309 53310 :=
  OptReplay.advanceRup certDb 53309 [(21378,256), (7420,336), (661,297), (7431,358), (45915,383), (447,375), (46848,335), (7515,350), (4175,319), (53305,310), (4188,279), (21481,262), (53308,280), (754,265), (5065,305), (5061,313), (49274,369), (48531,344), (31121,512)] (by decide +kernel)
private theorem r53310 : OptReplay.Span certDb 53310 53311 :=
  OptReplay.advanceRup certDb 53310 [(7420,336), (21378,256), (53309,352), (582,281), (45765,361), (48257,305), (4103,369), (23661,345), (41271,310), (48530,382), (45904,319), (3255,279), (41281,512)] (by decide +kernel)
private theorem r53311 : OptReplay.Span certDb 53311 53312 :=
  OptReplay.advanceRup certDb 53311 [(23553,263), (3281,383), (13998,512)] (by decide +kernel)
private theorem r53312 : OptReplay.Span certDb 53312 53313 :=
  OptReplay.advanceRup certDb 53312 [(46975,459), (100,491), (22942,443), (1248,74), (27877,107), (7500,314), (7339,362), (24206,512)] (by decide +kernel)
private theorem r53313 : OptReplay.Span certDb 53313 53314 :=
  OptReplay.advanceRup certDb 53313 [(44255,98), (6771,107), (48746,58), (40566,512)] (by decide +kernel)
private theorem r53314 : OptReplay.Span certDb 53314 53315 :=
  OptReplay.advanceRup certDb 53314 [(25834,429), (53313,91), (1254,474), (326,405), (53307,402), (53312,499), (1263,114), (35067,107), (7339,362), (24206,315), (7500,442), (26809,459), (1248,74), (37173,426), (40577,512)] (by decide +kernel)
private theorem r53315 : OptReplay.Span certDb 53315 53316 :=
  OptReplay.advanceRup certDb 53315 [(44873,257), (52909,305), (36677,345), (41299,262), (41271,310), (7427,350), (40019,512)] (by decide +kernel)
private theorem r53316 : OptReplay.Span certDb 53316 53317 :=
  OptReplay.advanceRup certDb 53316 [(23553,359), (40019,351), (7431,352), (7427,344), (50465,512)] (by decide +kernel)
private theorem r53317 : OptReplay.Span certDb 53317 53318 :=
  OptReplay.advanceRup certDb 53317 [(544,273), (53315,321), (41299,262), (7448,336), (53316,311), (41271,304), (49417,353), (22888,512)] (by decide +kernel)
private theorem r53318 : OptReplay.Span certDb 53318 53319 :=
  OptReplay.advanceRup certDb 53318 [(7543,412), (326,405), (53307,402), (25834,429), (49003,389), (26549,468), (53313,91), (1254,474), (37351,451), (46595,395), (7532,420), (7542,492), (7435,360), (53315,321), (7502,322), (53314,312), (543,297), (434,377), (53317,256), (38966,265), (4473,337), (7460,266), (7420,342), (53296,258), (649,339), (51184,299), (29148,378), (49314,427), (7488,512)] (by decide +kernel)
private theorem r53319 : OptReplay.Span certDb 53319 53320 :=
  OptReplay.advanceRup certDb 53319 [(2953,393), (53307,402), (46595,395), (38966,265), (7460,266), (49485,377), (2948,441), (7420,342), (53304,258), (53299,279), (649,339), (690,275), (29148,378), (7286,18), (49314,427), (24249,43), (1242,512)] (by decide +kernel)
private theorem r53320 : OptReplay.Span certDb 53320 53321 :=
  OptReplay.advanceRup certDb 53320 [(649,339), (42251,371), (52743,315), (52750,512)] (by decide +kernel)
private theorem r53321 : OptReplay.Span certDb 53321 53322 :=
  OptReplay.advanceRup certDb 53321 [(27696,385), (277,449), (2948,441), (2951,409), (2953,393), (276,425), (25345,481), (7430,228), (7543,412), (49003,389), (7346,132), (47058,149), (1234,150), (863,239), (53318,366), (25834,429), (47040,453), (901,197), (7408,192), (326,405), (7542,492), (121,497), (53304,343), (53310,512)] (by decide +kernel)
private theorem r53322 : OptReplay.Span certDb 53322 53323 :=
  OptReplay.advanceRup certDb 53322 [(661,297), (51184,299), (751,283), (4411,363), (53320,312), (7488,426), (4473,361), (5061,281), (7520,490), (7476,410), (2393,512)] (by decide +kernel)
private theorem r53323 : OptReplay.Span certDb 53323 53324 :=
  OptReplay.advanceRup certDb 53323 [(46595,395), (26552,377), (661,297), (53322,267), (7460,264), (38966,361), (754,281), (25752,305), (7490,312), (21379,306), (48451,329), (44662,283), (38774,371), (50174,369), (7476,410), (7522,498), (2025,512)] (by decide +kernel)
private theorem r53324 : OptReplay.Span certDb 53324 53325 :=
  OptReplay.advanceRup certDb 53324 [(53307,402), (1254,474), (37351,451), (277,449), (7502,322), (276,425), (2429,489), (2953,393), (2951,409), (2948,441), (280,433), (121,497), (53323,337), (7420,342), (53319,361), (53301,358), (53228,305), (4179,311), (41271,512)] (by decide +kernel)
private theorem r53325 : OptReplay.Span certDb 53325 53326 :=
  OptReplay.advanceRup certDb 53325 [(635,279), (4182,359), (7286,18), (7336,98), (48719,512)] (by decide +kernel)
private theorem r53326 : OptReplay.Span certDb 53326 53327 :=
  OptReplay.advanceRup certDb 53326 [(48746,58), (48719,19), (41855,82), (48710,67), (38742,114), (6586,107), (52907,42), (42666,512)] (by decide +kernel)
private theorem r53327 : OptReplay.Span certDb 53327 53328 :=
  OptReplay.advanceRup certDb 53327 [(53307,402), (1254,474), (37351,451), (277,449), (7502,322), (649,339), (569,355), (690,275), (53324,257), (41299,262), (7336,358), (504,327), (4197,279), (4186,319), (7286,18), (25150,59), (25387,51), (20455,67), (7315,314), (20051,371), (40836,346), (610,512)] (by decide +kernel)
private theorem r53328 : OptReplay.Span certDb 53328 53329 :=
  OptReplay.advanceRup certDb 53328 [(45915,383), (41299,262), (4182,343), (7420,336), (28574,345), (48530,368), (4136,265), (24842,296), (31122,377), (497,305), (39917,313), (42759,512)] (by decide +kernel)
private theorem r53329 : OptReplay.Span certDb 53329 53330 :=
  OptReplay.advanceRup certDb 53329 [(276,425), (2429,489), (2948,441), (7559,504), (2953,393), (277,449), (280,433), (27696,385), (49316,329), (53328,256), (28492,265), (34915,296), (53128,512)] (by decide +kernel)
private theorem r53330 : OptReplay.Span certDb 53330 53331 :=
  OptReplay.advanceRup certDb 53330 [(37351,451), (26809,459), (48865,114), (40577,512)] (by decide +kernel)
private theorem r53331 : OptReplay.Span certDb 53331 53332 :=
  OptReplay.advanceRup certDb 53331 [(44219,43), (1242,426), (53313,91), (1105,19), (35067,107), (37178,458), (32782,122), (32760,411), (31529,50), (23488,3), (41795,35), (7476,280), (50767,75), (7296,294), (44664,305), (4257,279), (4229,335), (21379,306), (7286,274), (7324,330), (44120,512)] (by decide +kernel)
private theorem r53332 : OptReplay.Span certDb 53332 53333 :=
  OptReplay.advanceRup certDb 53332 [(53181,501), (25834,429), (7543,412), (326,405), (323,437), (33,509), (47040,453), (53223,456), (2953,393), (27696,385), (25345,481), (7430,228), (49003,389), (7346,132), (47058,149), (1234,150), (863,239), (277,449), (901,197), (7408,192), (50131,177), (276,425), (2951,409), (2948,441), (7532,420), (26549,468), (7542,492), (280,433), (53294,10), (53307,402), (46595,395), (53313,91), (1254,474), (37351,451), (53318,366), (53321,258), (53326,99), (1257,482), (44219,43), (40620,507), (1242,426), (53327,320), (53330,443), (53329,359), (7431,352), (7336,354), (578,257), (572,291), (569,323), (573,283), (41299,262), (53331,115), (40491,74), (1263,498), (22115,3), (2025,411), (50466,337), (34476,59), (7476,280), (7420,342), (44664,305), (37521,377), (4221,319), (21379,306), (7315,314), (40518,339), (22839,512)] (by decide +kernel)
private theorem r53333 : OptReplay.Span certDb 53333 53334 :=
  OptReplay.advanceRup certDb 53333 [(37706,115), (1192,75), (40491,512)] (by decide +kernel)
private theorem r53334 : OptReplay.Span certDb 53334 53335 :=
  OptReplay.advanceRup certDb 53334 [(53333,11), (40491,74), (27812,90), (47582,512)] (by decide +kernel)
private theorem r53335 : OptReplay.Span certDb 53335 53336 :=
  OptReplay.advanceRup certDb 53335 [(53181,501), (7543,412), (326,405), (53334,114), (53333,11), (49003,389), (26549,468), (7542,492), (33,509), (25834,429), (53253,19), (44045,99), (1190,51), (47582,91), (1233,402), (32777,512)] (by decide +kernel)
private theorem r53336 : OptReplay.Span certDb 53336 53337 :=
  OptReplay.advanceRup certDb 53336 [(572,291), (569,323), (573,283), (24480,379), (7296,294), (7502,320), (7476,280), (7345,382), (578,257), (44664,305), (41299,262), (41271,310), (3339,512)] (by decide +kernel)
private theorem r53337 : OptReplay.Span certDb 53337 53338 :=
  OptReplay.advanceRup certDb 53337 [(7431,352), (7336,354), (53336,259), (21378,256), (53257,366), (7267,262), (578,321), (582,281), (7502,322), (7476,282), (568,291), (418,379), (7296,294), (7345,382), (3257,512)] (by decide +kernel)
private theorem r53338 : OptReplay.Span certDb 53338 53339 :=
  OptReplay.advanceRup certDb 53338 [(53257,366), (7267,262), (46848,335), (4182,343), (4197,279), (4186,319), (46466,271), (7324,330), (7286,274), (7315,314), (7278,266), (48712,512)] (by decide +kernel)
private theorem r53339 : OptReplay.Span certDb 53339 53340 :=
  OptReplay.advanceRup certDb 53339 [(1048,127), (554,295), (383,383), (7296,290), (7345,378), (572,355), (25125,267), (22087,339), (35878,307), (7460,264), (7278,270), (46357,311), (46486,342), (21379,304), (754,257), (43879,377), (44072,512)] (by decide +kernel)
private theorem r53340 : OptReplay.Span certDb 53340 53341 :=
  OptReplay.advanceRup certDb 53340 [(1248,458), (49881,419), (47559,3), (52242,123), (34619,95), (1086,55), (24260,30), (25151,70), (32738,111), (1048,127), (25834,429), (32777,50), (1208,59), (40489,83), (1102,35), (53337,358), (53338,258), (49864,283), (7476,280), (53339,263), (41299,256), (754,265), (7460,266), (25125,291), (24540,275), (7296,294), (7286,278), (4193,367), (7435,360), (53272,363), (7339,512)] (by decide +kernel)
private theorem r53341 : OptReplay.Span certDb 53341 53342 :=
  OptReplay.advanceRup certDb 53341 [(7435,360), (53272,363), (7339,512)] (by decide +kernel)
private theorem r53342 : OptReplay.Span certDb 53342 53343 :=
  OptReplay.advanceRup certDb 53342 [(50131,177), (276,425), (2429,489), (2948,441), (7559,504), (2953,393), (27696,385), (25345,481), (2951,409), (277,449), (280,433), (121,497), (53338,258), (53341,366), (45915,383), (46848,335), (53329,321), (7345,378), (7324,330), (7502,322), (527,363), (31839,314), (3586,512)] (by decide +kernel)
private theorem r53343 : OptReplay.Span certDb 53343 53344 :=
  OptReplay.advanceRup certDb 53343 [(489,369), (53243,307), (14107,288), (21379,304), (48256,512)] (by decide +kernel)
private theorem r53344 : OptReplay.Span certDb 53344 53345 :=
  OptReplay.advanceRup certDb 53344 [(50131,177), (7350,152), (53341,366), (53336,355), (53343,361), (7520,362), (53261,257), (53283,306), (53265,512)] (by decide +kernel)
private theorem r53345 : OptReplay.Span certDb 53345 53346 :=
  OptReplay.advanceRup certDb 53345 [(31771,307), (20058,379), (527,331), (25096,512)] (by decide +kernel)
private theorem r53346 : OptReplay.Span certDb 53346 53347 :=
  OptReplay.advanceRup certDb 53346 [(1248,458), (53181,501), (7543,412), (326,405), (53334,114), (52242,123), (53333,11), (25834,429), (323,437), (33,509), (47040,453), (53223,456), (2953,393), (27696,385), (25345,481), (7430,228), (49003,389), (7346,132), (47058,149), (1234,150), (863,239), (32738,111), (34619,95), (1086,55), (24260,30), (1048,127), (277,449), (901,197), (7408,192), (50131,177), (7350,152), (276,425), (2429,489), (2948,441), (7559,504), (2951,409), (26549,468), (7542,492), (280,433), (121,497), (1254,474), (23043,443), (24952,107), (23392,42), (50183,19), (37179,402), (231,395), (37201,507), (37351,451), (2016,499), (31772,491), (32760,411), (34747,467), (47559,3), (49881,419), (53340,98), (38061,51), (38658,35), (6621,59), (53342,359), (7431,352), (53344,259), (21378,256), (53257,366), (7267,262), (582,281), (578,321), (7476,282), (7502,322), (52575,339), (53345,363), (7520,360), (38966,265), (45765,337), (7460,266), (7420,342), (32596,347), (53298,512)] (by decide +kernel)
private theorem r53347 : OptReplay.Span certDb 53347 53348 :=
  OptReplay.advanceRup certDb 53347 [(27696,385), (280,433), (277,449), (7543,412), (49003,389), (323,437), (53181,501), (25834,429), (47040,453), (121,497), (7438,240), (326,405), (33,509), (53223,456), (2953,393), (25345,481), (2951,409), (53224,225), (7430,228), (53222,205), (276,425), (2429,489), (7542,492), (7346,132), (48907,157), (53163,165), (53195,173), (785,253), (901,197), (47058,149), (53083,141), (7390,168), (7408,192), (14071,236), (7359,136), (7366,220), (53123,7), (52848,209), (52172,189), (34351,213), (843,233), (853,161), (49349,249), (848,217), (35474,185), (854,145), (47077,79), (40769,23), (1249,206), (1234,150), (47357,199), (45814,215), (40740,247), (40768,86), (50351,159), (1264,118), (43580,63), (40767,15), (40712,103), (34619,95), (1086,55), (1048,127), (24260,30), (36951,39), (32738,111), (1246,190), (25151,70), (1240,166), (40704,231), (40418,175), (6038,223), (40422,254), (53332,26), (53333,11), (53334,114), (52242,123), (53335,75), (53346,90), (25633,35), (37203,3), (20120,66), (7268,42), (37129,99), (37204,512)] (by decide +kernel)
private theorem r53348 : OptReplay.Span certDb 53348 53349 :=
  OptReplay.advanceRup certDb 53348 [(843,233), (51559,193), (7410,512)] (by decide +kernel)
private theorem r53349 : OptReplay.Span certDb 53349 53350 :=
  OptReplay.advanceRup certDb 53349 [(21815,217), (5769,177), (7426,220), (7400,180), (5960,213), (36413,512)] (by decide +kernel)
private theorem r53350 : OptReplay.Span certDb 53350 53351 :=
  OptReplay.advanceRup certDb 53350 [(7543,412), (49003,389), (53224,225), (7430,228), (53348,137), (7359,140), (53349,193), (7408,196), (7410,232), (901,133), (36811,213), (41532,153), (53124,221), (41552,169), (7424,252), (7390,172), (5439,512)] (by decide +kernel)
private theorem r53351 : OptReplay.Span certDb 53351 53352 :=
  OptReplay.advanceRup certDb 53351 [(53350,248), (811,169), (46925,512)] (by decide +kernel)
private theorem r53352 : OptReplay.Span certDb 53352 53353 :=
  OptReplay.advanceRup certDb 53352 [(53181,501), (121,497), (7438,240), (25834,429), (7543,412), (326,405), (323,437), (33,509), (47040,453), (53223,456), (276,425), (2429,489), (2953,393), (27696,385), (25345,481), (2951,409), (277,449), (280,433), (53347,128), (53351,512)] (by decide +kernel)
private theorem r53353 : OptReplay.Span certDb 53353 53354 :=
  OptReplay.advanceRup certDb 53353 [(796,225), (5480,177), (7430,228), (52807,512)] (by decide +kernel)
private theorem r53354 : OptReplay.Span certDb 53354 53355 :=
  OptReplay.advanceRup certDb 53354 [(7390,172), (40610,237), (1004,189), (14054,512)] (by decide +kernel)
private theorem r53355 : OptReplay.Span certDb 53355 53356 :=
  OptReplay.advanceRup certDb 53355 [(7430,228), (903,157), (53354,168), (5742,217), (39420,193), (46974,153), (7426,220), (7408,196), (53077,512)] (by decide +kernel)
private theorem r53356 : OptReplay.Span certDb 53356 53357 :=
  OptReplay.advanceRup certDb 53356 [(53353,249), (7430,228), (53355,181), (7400,176), (5741,217), (984,153), (21798,137), (5760,193), (7426,220), (7359,140), (7408,196), (936,157), (53077,512)] (by decide +kernel)
private theorem r53357 : OptReplay.Span certDb 53357 53358 :=
  OptReplay.advanceRup certDb 53357 [(53353,249), (53356,224), (844,177), (5733,169), (7400,180), (53354,512)] (by decide +kernel)
private theorem r53358 : OptReplay.Span certDb 53358 53359 :=
  OptReplay.advanceRup certDb 53358 [(53181,501), (25834,429), (7543,412), (326,405), (323,437), (33,509), (47040,453), (53223,456), (276,425), (2429,489), (2953,393), (27696,385), (25345,481), (2951,409), (2948,441), (49003,389), (277,449), (280,433), (121,497), (7438,240), (53352,200), (53357,129), (7346,132), (47057,225), (48907,157), (51567,180), (53195,173), (7430,228), (898,205), (7390,168), (53007,141), (46985,137), (7359,512)] (by decide +kernel)
private theorem r53359 : OptReplay.Span certDb 53359 53360 :=
  OptReplay.advanceRup certDb 53359 [(5681,221), (1004,189), (1027,141), (50032,512)] (by decide +kernel)
private theorem r53360 : OptReplay.Span certDb 53360 53361 :=
  OptReplay.advanceRup certDb 53360 [(7359,136), (50032,188), (6020,193), (5699,197), (7408,512)] (by decide +kernel)
private theorem r53361 : OptReplay.Span certDb 53361 53362 :=
  OptReplay.advanceRup certDb 53361 [(838,149), (830,229), (829,237), (33417,205), (52268,197), (7413,512)] (by decide +kernel)
private theorem r53362 : OptReplay.Span certDb 53362 53363 :=
  OptReplay.advanceRup certDb 53362 [(830,229), (50151,253), (7430,224), (53359,173), (7390,168), (53361,141), (7359,136), (53360,220), (6020,193), (53182,197), (7408,512)] (by decide +kernel)
private theorem r53363 : OptReplay.Span certDb 53363 53364 :=
  OptReplay.advanceRup certDb 53363 [(53362,181), (834,141), (832,213), (7359,136), (7396,204), (48861,225), (53212,229), (7430,512)] (by decide +kernel)
private theorem r53364 : OptReplay.Span certDb 53364 53365 :=
  OptReplay.advanceRup certDb 53364 [(971,209), (53363,221), (7426,216), (6091,193), (7408,196), (7349,144), (53187,253), (52268,141), (35116,137), (7359,512)] (by decide +kernel)
private theorem r53365 : OptReplay.Span certDb 53365 53366 :=
  OptReplay.advanceRup certDb 53365 [(53364,172), (5671,229), (1027,141), (7430,224), (7359,136), (48861,512)] (by decide +kernel)
private theorem r53366 : OptReplay.Span certDb 53366 53367 :=
  OptReplay.advanceRup certDb 53366 [(53365,169), (7390,172), (5671,229), (1027,141), (47770,237), (7430,224), (7359,136), (42507,217), (7426,220), (53182,197), (5674,205), (7413,512)] (by decide +kernel)
private theorem r53367 : OptReplay.Span certDb 53367 53368 :=
  OptReplay.advanceRup certDb 53367 [(7346,132), (53362,181), (7400,176), (53366,512)] (by decide +kernel)
private theorem r53368 : OptReplay.Span certDb 53368 53369 :=
  OptReplay.advanceRup certDb 53368 [(5671,229), (1027,141), (7430,224), (7359,136), (42502,512)] (by decide +kernel)
private theorem r53369 : OptReplay.Span certDb 53369 53370 :=
  OptReplay.advanceRup certDb 53369 [(53362,181), (7400,176), (53216,205), (53368,173), (7390,168), (53363,221), (7396,212), (7426,216), (961,197), (50882,193), (7408,512)] (by decide +kernel)
private theorem r53370 : OptReplay.Span certDb 53370 53371 :=
  OptReplay.advanceRup certDb 53370 [(811,249), (973,209), (1030,137), (53199,241), (7421,216), (7359,140), (50882,193), (7408,196), (52268,252), (49284,512)] (by decide +kernel)
private theorem r53371 : OptReplay.Span certDb 53371 53372 :=
  OptReplay.advanceRup certDb 53371 [(52268,252), (49284,512)] (by decide +kernel)
private theorem r53372 : OptReplay.Span certDb 53372 53373 :=
  OptReplay.advanceRup certDb 53372 [(52641,232), (23757,249), (23763,225), (7430,228), (827,237), (5668,189), (14054,512)] (by decide +kernel)
private theorem r53373 : OptReplay.Span certDb 53373 53374 :=
  OptReplay.advanceRup certDb 53373 [(53371,141), (7359,136), (53372,217), (42502,225), (7426,220), (7430,228), (5657,512)] (by decide +kernel)
private theorem r53374 : OptReplay.Span certDb 53374 53375 :=
  OptReplay.advanceRup certDb 53374 [(7408,192), (910,225), (997,145), (5769,241), (7430,228), (38842,185), (827,237), (41589,201), (14071,512)] (by decide +kernel)
private theorem r53375 : OptReplay.Span certDb 53375 53376 :=
  OptReplay.advanceRup certDb 53375 [(53370,169), (7390,172), (53373,512)] (by decide +kernel)
private theorem r53376 : OptReplay.Span certDb 53376 53377 :=
  OptReplay.advanceRup certDb 53376 [(53375,180), (830,229), (7430,224), (803,249), (52967,232), (53354,168), (5893,512)] (by decide +kernel)
private theorem r53377 : OptReplay.Span certDb 53377 53378 :=
  OptReplay.advanceRup certDb 53377 [(53374,196), (53376,512)] (by decide +kernel)
private theorem r53378 : OptReplay.Span certDb 53378 53379 :=
  OptReplay.advanceRup certDb 53378 [(53181,501), (25834,429), (277,449), (280,433), (27696,385), (7543,412), (326,405), (49003,389), (323,437), (33,509), (47040,453), (53223,456), (2948,441), (2953,393), (25345,481), (2429,489), (276,425), (53358,244), (53367,128), (53369,133), (53377,177), (7400,180), (830,229), (838,149), (835,213), (7430,224), (7354,196), (803,249), (910,193), (914,153), (5692,205), (5676,221), (48893,237), (53354,168), (7426,216), (973,209), (6095,185), (7371,144), (8649,201), (36002,233), (16719,512)] (by decide +kernel)
private theorem r53379 : OptReplay.Span certDb 53379 53380 :=
  OptReplay.advanceRup certDb 53379 [(780,213), (840,149), (49285,512)] (by decide +kernel)
private theorem r53380 : OptReplay.Span certDb 53380 53381 :=
  OptReplay.advanceRup certDb 53380 [(829,237), (840,149), (53371,197), (49939,213), (7354,132), (1039,512)] (by decide +kernel)
private theorem r53381 : OptReplay.Span certDb 53381 53382 :=
  OptReplay.advanceRup certDb 53381 [(53046,215), (37002,79), (53135,512)] (by decide +kernel)
private theorem r53382 : OptReplay.Span certDb 53382 53383 :=
  OptReplay.advanceRup certDb 53382 [(45662,127), (53381,119), (39539,31), (1237,158), (34439,71), (33253,110), (6207,175), (42023,47), (1243,512)] (by decide +kernel)
private theorem r53383 : OptReplay.Span certDb 53383 53384 :=
  OptReplay.advanceRup certDb 53383 [(50375,223), (50442,102), (1255,94), (48310,512)] (by decide +kernel)
private theorem r53384 : OptReplay.Span certDb 53384 53385 :=
  OptReplay.advanceRup certDb 53384 [(52296,254), (6711,47), (52059,175), (1243,512)] (by decide +kernel)
private theorem r53385 : OptReplay.Span certDb 53385 53386 :=
  OptReplay.advanceRup certDb 53385 [(1255,94), (46560,15), (7281,110), (53384,512)] (by decide +kernel)
private theorem r53386 : OptReplay.Span certDb 53386 53387 :=
  OptReplay.advanceRup certDb 53386 [(7374,188), (46560,95), (37900,47), (50480,119), (27738,111), (1224,31), (1255,222), (1243,174), (1261,238), (52306,215), (22848,86), (858,207), (35749,512)] (by decide +kernel)
private theorem r53387 : OptReplay.Span certDb 53387 53388 :=
  OptReplay.advanceRup certDb 53387 [(49853,255), (52306,215), (52299,174), (42061,207), (1252,86), (38785,79), (35638,512)] (by decide +kernel)
private theorem r53388 : OptReplay.Span certDb 53388 53389 :=
  OptReplay.advanceRup certDb 53388 [(35813,79), (36784,39), (45541,247), (27462,55), (1087,119), (1170,71), (24880,63), (25385,46), (1240,166), (39539,31), (47608,191), (53382,151), (37320,512)] (by decide +kernel)
private theorem r53389 : OptReplay.Span certDb 53389 53390 :=
  OptReplay.advanceRup certDb 53389 [(53386,15), (1261,238), (53387,223), (1255,94), (53388,87), (1252,214), (48361,39), (49928,175), (1240,166), (1243,46), (52401,247), (52384,127), (8904,512)] (by decide +kernel)
private theorem r53390 : OptReplay.Span certDb 53390 53391 :=
  OptReplay.advanceRup certDb 53390 [(7413,204), (53386,15), (53389,110), (1079,119), (44284,71), (52686,102), (35467,87), (40357,31), (45665,127), (1114,63), (44587,55), (1106,79), (37699,39), (1252,214), (1237,158), (33074,207), (35103,231), (7308,46), (44205,247), (1240,166), (44934,238), (51736,191), (48537,150), (8904,222), (5806,512)] (by decide +kernel)
private theorem r53391 : OptReplay.Span certDb 53391 53392 :=
  OptReplay.advanceRup certDb 53391 [(224,413), (25132,421), (1236,26), (25258,443), (21383,402), (45655,467), (46975,459), (46253,483), (19824,512)] (by decide +kernel)
private theorem r53392 : OptReplay.Span certDb 53392 53393 :=
  OptReplay.advanceRup certDb 53392 [(7532,388), (45723,451), (38363,411), (46595,403), (1236,26), (1233,18), (49006,512)] (by decide +kernel)
private theorem r53393 : OptReplay.Span certDb 53393 53394 :=
  OptReplay.advanceRup certDb 53393 [(7430,224), (5520,169), (7390,172), (50236,157), (53067,512)] (by decide +kernel)
private theorem r53394 : OptReplay.Span certDb 53394 53395 :=
  OptReplay.advanceRup certDb 53394 [(840,149), (839,165), (834,221), (53393,228), (778,253), (52268,197), (7408,192), (7387,188), (5549,169), (5668,173), (7390,512)] (by decide +kernel)
private theorem r53395 : OptReplay.Span certDb 53395 53396 :=
  OptReplay.advanceRup certDb 53395 [(5534,169), (5535,161), (7348,512)] (by decide +kernel)
private theorem r53396 : OptReplay.Span certDb 53396 53397 :=
  OptReplay.advanceRup certDb 53396 [(5490,241), (1021,145), (7361,512)] (by decide +kernel)
private theorem r53397 : OptReplay.Span certDb 53397 53398 :=
  OptReplay.advanceRup certDb 53397 [(47773,129), (53395,512)] (by decide +kernel)
private theorem r53398 : OptReplay.Span certDb 53398 53399 :=
  OptReplay.advanceRup certDb 53398 [(834,221), (839,165), (7426,476), (778,253), (830,181), (52268,197), (7408,452), (7387,188), (38501,389), (5668,173), (7346,132), (35220,512)] (by decide +kernel)
private theorem r53399 : OptReplay.Span certDb 53399 53400 :=
  OptReplay.advanceRup certDb 53399 [(48907,157), (53083,512)] (by decide +kernel)
private theorem r53400 : OptReplay.Span certDb 53400 53401 :=
  OptReplay.advanceRup certDb 53400 [(36811,213), (5984,189), (5986,181), (5439,253), (52022,157), (7424,220), (7374,148), (8640,512)] (by decide +kernel)
private theorem r53401 : OptReplay.Span certDb 53401 53402 :=
  OptReplay.advanceRup certDb 53401 [(36811,213), (897,205), (867,237), (53400,173), (50663,252), (7396,180), (52973,512)] (by decide +kernel)
private theorem r53402 : OptReplay.Span certDb 53402 53403 :=
  OptReplay.advanceRup certDb 53402 [(39768,477), (49960,421), (7426,220), (5657,197), (5658,189), (14039,512)] (by decide +kernel)
private theorem r53403 : OptReplay.Span certDb 53403 53404 :=
  OptReplay.advanceRup certDb 53403 [(46560,95), (1080,119), (27738,23), (37347,71), (34737,55), (43588,79), (34743,127), (42103,62), (7272,86), (19338,239), (36463,102), (47710,512)] (by decide +kernel)
private theorem r53404 : OptReplay.Span certDb 53404 53405 :=
  OptReplay.advanceRup certDb 53404 [(5642,213), (50374,7), (828,149), (829,141), (45678,95), (35467,23), (38355,127), (38423,103), (1234,150), (18587,30), (22854,191), (1258,230), (1246,62), (37254,119), (46216,247), (23600,55), (39339,206), (33178,512)] (by decide +kernel)
private theorem r53405 : OptReplay.Span certDb 53405 53406 :=
  OptReplay.advanceRup certDb 53405 [(5642,213), (5647,205), (5649,165), (5654,181), (5856,221), (45680,222), (50374,7), (49853,255), (828,149), (5652,189), (53403,15), (53404,87), (1252,214), (50447,151), (915,207), (1234,22), (1249,78), (44804,512)] (by decide +kernel)
private theorem r53406 : OptReplay.Span certDb 53406 53407 :=
  OptReplay.advanceRup certDb 53406 [(40102,119), (916,199), (818,247), (49928,175), (52687,38), (1258,230), (35812,31), (5929,167), (5776,239), (45797,159), (44242,190), (45484,512)] (by decide +kernel)
private theorem r53407 : OptReplay.Span certDb 53407 53408 :=
  OptReplay.advanceRup certDb 53407 [(5642,213), (828,149), (1252,214), (51346,207), (50447,151), (1249,78), (1234,22), (40102,119), (53406,102), (49163,31), (1129,55), (28826,63), (49038,158), (1246,190), (923,512)] (by decide +kernel)
private theorem r53408 : OptReplay.Span certDb 53408 53409 :=
  OptReplay.advanceRup certDb 53408 [(35813,79), (36784,39), (1249,206), (1240,166), (49854,512)] (by decide +kernel)
private theorem r53409 : OptReplay.Span certDb 53409 53410 :=
  OptReplay.advanceRup certDb 53409 [(52805,321), (49376,369), (7409,326), (7439,374), (40423,512)] (by decide +kernel)
private theorem r53410 : OptReplay.Span certDb 53410 53411 :=
  OptReplay.advanceRup certDb 53410 [(7460,266), (7360,270), (47079,512)] (by decide +kernel)
private theorem r53411 : OptReplay.Span certDb 53411 53412 :=
  OptReplay.advanceRup certDb 53411 [(392,287), (36020,343), (7377,280), (7420,336), (53409,512)] (by decide +kernel)
private theorem r53412 : OptReplay.Span certDb 53412 53413 :=
  OptReplay.advanceRup certDb 53412 [(988,191), (6153,207), (921,167), (6044,159), (1246,62), (1240,38), (46213,512)] (by decide +kernel)
private theorem r53413 : OptReplay.Span certDb 53413 53414 :=
  OptReplay.advanceRup certDb 53413 [(51567,180), (50153,237), (47440,213), (7413,196), (7424,252), (51474,512)] (by decide +kernel)
private theorem r53414 : OptReplay.Span certDb 53414 53415 :=
  OptReplay.advanceRup certDb 53414 [(7426,476), (20,509), (27224,469), (14075,512)] (by decide +kernel)
private theorem r53415 : OptReplay.Span certDb 53415 53416 :=
  OptReplay.advanceRup certDb 53415 [(840,149), (834,221), (981,205), (47566,181), (50236,157), (50215,188), (40354,228), (5668,512)] (by decide +kernel)
private theorem r53416 : OptReplay.Span certDb 53416 53417 :=
  OptReplay.advanceRup certDb 53416 [(1011,185), (1020,169), (7393,512)] (by decide +kernel)
private theorem r53417 : OptReplay.Span certDb 53417 53418 :=
  OptReplay.advanceRup certDb 53417 [(7346,388), (14002,420), (45711,512)] (by decide +kernel)
private theorem r53418 : OptReplay.Span certDb 53418 53419 :=
  OptReplay.advanceRup certDb 53418 [(53415,173), (50151,253), (53361,512)] (by decide +kernel)
private theorem r53419 : OptReplay.Span certDb 53419 53420 :=
  OptReplay.advanceRup certDb 53419 [(46969,421), (28004,397), (14002,132), (7359,140), (53399,512)] (by decide +kernel)
private theorem r53420 : OptReplay.Span certDb 53420 53421 :=
  OptReplay.advanceRup certDb 53420 [(7359,396), (40558,477), (35383,493), (52269,452), (31434,413), (49975,421), (14022,404), (36860,512)] (by decide +kernel)
private theorem r53421 : OptReplay.Span certDb 53421 53422 :=
  OptReplay.advanceRup certDb 53421 [(277,449), (7415,456), (14071,488), (2429,512)] (by decide +kernel)
private theorem r53422 : OptReplay.Span certDb 53422 53423 :=
  OptReplay.advanceRup certDb 53422 [(875,237), (981,205), (7426,220), (14039,188), (49548,213), (50025,512)] (by decide +kernel)
private theorem r53423 : OptReplay.Span certDb 53423 53424 :=
  OptReplay.advanceRup certDb 53423 [(47566,220), (962,213), (36413,512)] (by decide +kernel)
private theorem r53424 : OptReplay.Span certDb 53424 53425 :=
  OptReplay.advanceRup certDb 53424 [(48357,388), (46217,512)] (by decide +kernel)
private theorem r53425 : OptReplay.Span certDb 53425 53426 :=
  OptReplay.advanceRup certDb 53425 [(49284,253), (53371,245), (50369,157), (53401,229), (51567,133), (7355,512)] (by decide +kernel)
private theorem r53426 : OptReplay.Span certDb 53426 53427 :=
  OptReplay.advanceRup certDb 53426 [(48907,157), (53163,165), (53399,229), (1043,149), (52997,221), (35119,205), (53413,189), (49941,213), (50026,236), (52968,512)] (by decide +kernel)
private theorem r53427 : OptReplay.Span certDb 53427 53428 :=
  OptReplay.advanceRup certDb 53427 [(46013,460), (3037,512)] (by decide +kernel)
private theorem r53428 : OptReplay.Span certDb 53428 53429 :=
  OptReplay.advanceRup certDb 53428 [(50012,151), (52983,39), (818,247), (1234,22), (1240,166), (1264,118), (41797,63), (922,191), (1246,512)] (by decide +kernel)
private theorem r53429 : OptReplay.Span certDb 53429 53430 :=
  OptReplay.advanceRup certDb 53429 [(34619,119), (37117,63), (1264,246), (1246,190), (35088,23), (44857,151), (1234,512)] (by decide +kernel)
private theorem r53430 : OptReplay.Span certDb 53430 53431 :=
  OptReplay.advanceRup certDb 53430 [(7502,322), (569,355), (7460,264), (47030,361), (52720,329), (52455,330), (52721,512)] (by decide +kernel)
private theorem r53431 : OptReplay.Span certDb 53431 53432 :=
  OptReplay.advanceRup certDb 53431 [(51597,347), (3594,379), (32608,370), (5161,307), (52737,512)] (by decide +kernel)
private theorem r53432 : OptReplay.Span certDb 53432 53433 :=
  OptReplay.advanceRup certDb 53432 [(7460,264), (7278,270), (52720,329), (7508,330), (7416,334), (40745,311), (22428,374), (7312,306), (52106,512)] (by decide +kernel)
private theorem r53433 : OptReplay.Span certDb 53433 53434 :=
  OptReplay.advanceRup certDb 53433 [(7508,330), (7416,334), (51597,347), (3594,379), (32608,370), (7345,382), (50776,318), (42546,512)] (by decide +kernel)
private theorem r53434 : OptReplay.Span certDb 53434 53435 :=
  OptReplay.advanceRup certDb 53434 [(51184,299), (51597,347), (3594,379), (22674,363), (48254,512)] (by decide +kernel)
private theorem r53435 : OptReplay.Span certDb 53435 53436 :=
  OptReplay.advanceRup certDb 53435 [(49957,7), (49951,39), (50480,15), (1087,87), (1079,111), (41797,63), (1089,55), (48139,127), (1240,166), (1252,214), (1261,238), (1246,190), (36442,207), (33274,158), (19300,94), (50238,143), (51481,71), (33494,31), (49007,279), (53433,328), (52720,265), (7360,270), (729,303), (53434,331), (7324,334), (40745,311), (32220,383), (42398,327), (49136,379), (7345,512)] (by decide +kernel)
private theorem r53436 : OptReplay.Span certDb 53436 53437 :=
  OptReplay.advanceRup certDb 53436 [(41299,262), (21378,258), (52081,79), (53435,23), (1234,150), (47079,271), (49959,143), (50012,215), (7360,264), (1252,86), (52720,329), (40767,15), (47595,47), (38393,7), (40712,103), (7508,330), (7271,38), (52672,70), (6539,512)] (by decide +kernel)
private theorem r53437 : OptReplay.Span certDb 53437 53438 :=
  OptReplay.advanceRup certDb 53437 [(21378,258), (24540,275), (41299,262), (1234,150), (47079,271), (7286,278), (49959,143), (44857,191), (814,239), (7360,264), (1246,62), (1261,110), (47030,361), (47418,311), (7435,366), (42320,512)] (by decide +kernel)
private theorem r53438 : OptReplay.Span certDb 53438 53439 :=
  OptReplay.advanceRup certDb 53438 [(50012,215), (44857,191), (46155,512)] (by decide +kernel)
private theorem r53439 : OptReplay.Span certDb 53439 53440 :=
  OptReplay.advanceRup certDb 53439 [(49275,255), (41334,231), (42333,239), (1258,102), (39589,158), (46761,512)] (by decide +kernel)
private theorem r53440 : OptReplay.Span certDb 53440 53441 :=
  OptReplay.advanceRup certDb 53440 [(7524,376), (7345,382), (35062,345), (392,287), (32220,335), (14028,512)] (by decide +kernel)
private theorem r53441 : OptReplay.Span certDb 53441 53442 :=
  OptReplay.advanceRup certDb 53441 [(21378,258), (22389,507), (53439,191), (46155,214), (1246,62), (49928,175), (52983,39), (818,223), (39588,31), (19062,127), (51604,55), (36936,79), (1243,46), (45068,71), (47548,15), (49007,279), (53433,328), (52720,265), (7360,270), (53440,378), (50380,322), (3594,331), (28708,306), (3489,371), (23812,347), (7324,334), (52734,337), (7522,368), (40745,311), (14127,376), (31114,305), (41271,512)] (by decide +kernel)
private theorem r53442 : OptReplay.Span certDb 53442 53443 :=
  OptReplay.advanceRup certDb 53442 [(53441,142), (48822,175), (48823,214), (44228,190), (49047,158), (5618,512)] (by decide +kernel)
private theorem r53443 : OptReplay.Span certDb 53443 53444 :=
  OptReplay.advanceRup certDb 53443 [(41299,262), (53436,119), (1264,246), (49303,207), (53437,22), (53442,512)] (by decide +kernel)
private theorem r53444 : OptReplay.Span certDb 53444 53445 :=
  OptReplay.advanceRup certDb 53444 [(48822,175), (48823,214), (44228,190), (49047,158), (5618,512)] (by decide +kernel)
private theorem r53445 : OptReplay.Span certDb 53445 53446 :=
  OptReplay.advanceRup certDb 53445 [(49303,207), (45538,119), (7416,334), (53444,143), (53439,191), (46155,214), (1246,62), (49928,175), (52983,39), (39588,31), (19062,127), (51604,55), (36936,79), (1243,46), (45068,71), (47548,15), (7278,270), (40745,311), (32220,383), (22428,374), (42398,327), (7345,378), (52106,307), (49149,512)] (by decide +kernel)
private theorem r53446 : OptReplay.Span certDb 53446 53447 :=
  OptReplay.advanceRup certDb 53446 [(53445,247), (1264,118), (50480,15), (1087,87), (41797,63), (1089,55), (48139,127), (7278,270), (1252,214), (1246,190), (36442,207), (36922,94), (7416,334), (51481,71), (40745,311), (32220,383), (22428,374), (42398,327), (7345,378), (52106,307), (49149,512)] (by decide +kernel)
private theorem r53447 : OptReplay.Span certDb 53447 53448 :=
  OptReplay.advanceRup certDb 53447 [(50012,215), (1252,86), (41299,262), (21378,258), (40767,15), (47595,47), (43580,63), (40712,103), (7278,270), (1246,190), (729,303), (755,279), (36835,207), (7305,298), (7286,274), (52665,323), (427,379), (652,339), (4864,347), (33527,512)] (by decide +kernel)
private theorem r53448 : OptReplay.Span certDb 53448 53449 :=
  OptReplay.advanceRup certDb 53448 [(43514,43), (21378,258), (41299,262), (53443,267), (7460,264), (53430,320), (47030,361), (52720,329), (7508,330), (53446,23), (1234,150), (50012,215), (1252,86), (53429,95), (1255,222), (53447,119), (1264,246), (49303,207), (44857,191), (814,239), (5610,159), (7416,334), (1246,62), (1261,110), (7435,366), (1237,30), (45839,79), (44270,47), (51212,375), (505,327), (46848,359), (4229,295), (35775,15), (7486,310), (48428,512)] (by decide +kernel)
private theorem r53449 : OptReplay.Span certDb 53449 53450 :=
  OptReplay.advanceRup certDb 53449 [(49303,207), (49275,255), (53444,143), (50012,215), (814,239), (1252,86), (41269,174), (1261,110), (53429,95), (5633,167), (45839,79), (1255,222), (1240,38), (43827,265), (5604,199), (37699,103), (7360,270), (7409,326), (52668,331), (52667,328), (7324,334), (33499,287), (507,367), (50038,512)] (by decide +kernel)
private theorem r53450 : OptReplay.Span certDb 53450 53451 :=
  OptReplay.advanceRup certDb 53450 [(38692,351), (49956,7), (665,303), (5074,319), (5085,279), (28024,263), (19516,375), (7267,258), (37873,512)] (by decide +kernel)
private theorem r53451 : OptReplay.Span certDb 53451 53452 :=
  OptReplay.advanceRup certDb 53451 [(505,367), (53450,271), (7360,264), (45789,311), (25752,305), (41271,512)] (by decide +kernel)
private theorem r53452 : OptReplay.Span certDb 53452 53453 :=
  OptReplay.advanceRup certDb 53452 [(44651,123), (7270,26), (47582,75), (44255,11), (7279,106), (34971,43), (50532,51), (32445,34), (46599,82), (41819,444), (41820,507), (35665,405), (41822,459), (1233,402), (1248,460), (48573,501), (43561,477), (45487,509), (24142,512)] (by decide +kernel)
private theorem r53453 : OptReplay.Span certDb 53453 53454 :=
  OptReplay.advanceRup certDb 53453 [(44651,123), (7270,26), (53452,114), (20120,66), (45702,51), (44255,11), (25633,35), (7268,42), (47582,75), (48708,59), (1248,460), (45594,466), (43546,429), (40161,405), (49396,403), (1233,512)] (by decide +kernel)
private theorem r53454 : OptReplay.Span certDb 53454 53455 :=
  OptReplay.advanceRup certDb 53454 [(44651,123), (1257,482), (28486,451), (48708,59), (7270,26), (53452,114), (38485,83), (25633,35), (32445,107), (53453,458), (45023,411), (148,491), (48888,443), (1260,492), (1245,444), (51028,501), (38433,512)] (by decide +kernel)
private theorem r53455 : OptReplay.Span certDb 53455 53456 :=
  OptReplay.advanceRup certDb 53455 [(41778,405), (19952,421), (40623,507), (1239,418), (24205,512)] (by decide +kernel)
private theorem r53456 : OptReplay.Span certDb 53456 53457 :=
  OptReplay.advanceRup certDb 53456 [(24642,508), (47528,512)] (by decide +kernel)
private theorem r53457 : OptReplay.Span certDb 53457 53458 :=
  OptReplay.advanceRup certDb 53457 [(1239,418), (50418,512)] (by decide +kernel)
private theorem r53458 : OptReplay.Span certDb 53458 53459 :=
  OptReplay.advanceRup certDb 53458 [(32214,294), (3232,512)] (by decide +kernel)
private theorem r53459 : OptReplay.Span certDb 53459 53460 :=
  OptReplay.advanceRup certDb 53459 [(49928,175), (45814,151), (44227,311), (52159,287), (14036,512)] (by decide +kernel)
private theorem r53460 : OptReplay.Span certDb 53460 53461 :=
  OptReplay.advanceRup certDb 53460 [(36835,151), (49303,247), (36486,239), (51803,111), (1261,512)] (by decide +kernel)
private theorem r53461 : OptReplay.Span certDb 53461 53462 :=
  OptReplay.advanceRup certDb 53461 [(44676,473), (60,505), (16954,392), (115,497), (32145,512)] (by decide +kernel)
private theorem r53462 : OptReplay.Span certDb 53462 53463 :=
  OptReplay.advanceRup certDb 53462 [(47755,367), (48960,279), (41290,326), (34753,374), (40423,383), (36255,303), (14055,512)] (by decide +kernel)
private theorem r53463 : OptReplay.Span certDb 53463 53464 :=
  OptReplay.advanceRup certDb 53463 [(1261,236), (5640,157), (45485,512)] (by decide +kernel)
private theorem r53464 : OptReplay.Span certDb 53464 53465 :=
  OptReplay.advanceRup certDb 53464 [(5641,213), (30690,46), (1252,86), (1172,512)] (by decide +kernel)
private theorem r53465 : OptReplay.Span certDb 53465 53466 :=
  OptReplay.advanceRup certDb 53465 [(1261,236), (53463,221), (53464,205), (1249,206), (44790,156), (5626,247), (6162,175), (890,231), (918,223), (51875,512)] (by decide +kernel)
private theorem r53466 : OptReplay.Span certDb 53466 53467 :=
  OptReplay.advanceRup certDb 53466 [(47092,127), (45621,71), (1129,79), (1081,119), (1132,39), (44587,111), (1261,236), (53465,245), (7386,164), (1264,246), (5610,223), (5634,167), (5626,207), (1249,204), (33777,94), (19356,62), (45861,87), (46575,512)] (by decide +kernel)
private theorem r53467 : OptReplay.Span certDb 53467 53468 :=
  OptReplay.advanceRup certDb 53467 [(34610,189), (44857,191), (5610,223), (33777,94), (1246,62), (7389,198), (26696,71), (32550,31), (37196,87), (6856,79), (37031,119), (51232,512)] (by decide +kernel)
private theorem r53468 : OptReplay.Span certDb 53468 53469 :=
  OptReplay.advanceRup certDb 53468 [(5626,247), (6162,175), (890,231), (918,223), (1264,118), (40029,191), (40444,512)] (by decide +kernel)
private theorem r53469 : OptReplay.Span certDb 53469 53470 :=
  OptReplay.advanceRup certDb 53469 [(52157,253), (47012,149), (50255,15), (8883,140), (38292,94), (42329,181), (935,221), (46183,156), (49940,197), (44694,188), (48793,512)] (by decide +kernel)
private theorem r53470 : OptReplay.Span certDb 53470 53471 :=
  OptReplay.advanceRup certDb 53470 [(6005,169), (5515,249), (14055,512)] (by decide +kernel)
private theorem r53471 : OptReplay.Span certDb 53471 53472 :=
  OptReplay.advanceRup certDb 53471 [(4229,295), (3249,383), (27535,303), (53470,193), (47755,144), (972,177), (5518,249), (6009,161), (14055,168), (7381,288), (6144,185), (48256,305), (7405,318), (41271,310), (4225,512)] (by decide +kernel)
private theorem r53472 : OptReplay.Span certDb 53472 53473 :=
  OptReplay.advanceRup certDb 53472 [(433,361), (7435,366), (27535,303), (507,271), (35411,337), (48823,143), (41299,262), (3249,383), (4229,295), (53471,225), (7350,248), (807,169), (804,217), (47305,160), (5545,177), (47183,318), (43907,310), (4225,512)] (by decide +kernel)
private theorem r53473 : OptReplay.Span certDb 53473 53474 :=
  OptReplay.advanceRup certDb 53473 [(433,361), (7435,366), (46848,359), (505,327), (35411,337), (53472,128), (970,193), (808,249), (48609,217), (974,145), (46947,278), (39215,177), (47755,263), (4228,311), (44108,272), (41271,304), (3680,512)] (by decide +kernel)
private theorem r53474 : OptReplay.Span certDb 53474 53475 :=
  OptReplay.advanceRup certDb 53474 [(48823,143), (5548,193), (5551,137), (41290,144), (5488,241), (44623,273), (14015,512)] (by decide +kernel)
private theorem r53475 : OptReplay.Span certDb 53475 53476 :=
  OptReplay.advanceRup certDb 53475 [(430,369), (800,233), (805,217), (7427,344), (43907,176), (30923,305), (3663,289), (1011,161), (5524,225), (5486,241), (41278,512)] (by decide +kernel)
private theorem r53476 : OptReplay.Span certDb 53476 53477 :=
  OptReplay.advanceRup certDb 53476 [(942,193), (6078,209), (6095,169), (21599,145), (50383,303), (14055,512)] (by decide +kernel)
private theorem r53477 : OptReplay.Span certDb 53477 53478 :=
  OptReplay.advanceRup certDb 53477 [(43577,191), (33863,223), (39271,233), (6142,177), (41747,153), (41271,304), (575,329), (27347,264), (41974,320), (31210,345), (3680,273), (7427,350), (4211,287), (14036,150), (7377,158), (5626,512)] (by decide +kernel)
private theorem r53478 : OptReplay.Span certDb 53478 53479 :=
  OptReplay.advanceRup certDb 53478 [(41299,128), (35411,337), (37521,281), (43577,191), (33863,223), (40725,215), (32050,311), (53477,209), (7420,342), (7421,240), (4218,327), (4200,351), (4223,279), (52219,193), (46948,145), (41290,512)] (by decide +kernel)
private theorem r53479 : OptReplay.Span certDb 53479 53480 :=
  OptReplay.advanceRup certDb 53479 [(41299,128), (433,361), (35411,337), (43577,191), (33863,223), (40725,215), (48823,143), (53478,303), (14055,168), (884,233), (1010,177), (973,209), (48520,145), (1030,137), (7420,342), (7421,240), (5737,225), (43728,200), (6178,193), (46950,359), (50382,271), (7360,264), (41975,345), (3684,273), (7427,350), (44108,279), (584,327), (41290,512)] (by decide +kernel)
private theorem r53480 : OptReplay.Span certDb 53480 53481 :=
  OptReplay.advanceRup certDb 53480 [(48823,143), (1010,177), (973,209), (1030,137), (41271,310), (7420,342), (7360,270), (4222,512)] (by decide +kernel)
private theorem r53481 : OptReplay.Span certDb 53481 53482 :=
  OptReplay.advanceRup certDb 53481 [(35411,337), (7427,344), (41975,265), (30923,305), (53480,169), (433,361), (7420,342), (7421,240), (42825,311), (3242,335), (37787,279), (52219,193), (23500,327), (46948,145), (41290,512)] (by decide +kernel)
private theorem r53482 : OptReplay.Span certDb 53482 53483 :=
  OptReplay.advanceRup certDb 53482 [(43577,191), (7405,184), (41299,128), (37521,281), (33863,223), (40725,215), (53479,382), (18225,351), (7427,344), (30923,305), (53481,208), (974,145), (39271,233), (6142,177), (41747,153), (41271,310), (44107,279), (3254,287), (7377,158), (41287,150), (6156,199), (40094,512)] (by decide +kernel)
private theorem r53483 : OptReplay.Span certDb 53483 53484 :=
  OptReplay.advanceRup certDb 53483 [(41299,128), (433,361), (35411,337), (43577,191), (40725,215), (7405,184), (53482,216), (942,193), (6078,209), (6095,169), (21599,145), (53476,382), (7420,342), (42825,311), (3242,335), (37787,279), (23500,327), (41290,512)] (by decide +kernel)
private theorem r53484 : OptReplay.Span certDb 53484 53485 :=
  OptReplay.advanceRup certDb 53484 [(52217,193), (46948,145), (41290,512)] (by decide +kernel)
private theorem r53485 : OptReplay.Span certDb 53485 53486 :=
  OptReplay.advanceRup certDb 53485 [(14055,168), (43670,512)] (by decide +kernel)
private theorem r53486 : OptReplay.Span certDb 53486 53487 :=
  OptReplay.advanceRup certDb 53486 [(34914,257), (35411,337), (48340,327), (511,279), (22816,351), (53484,185), (46947,209), (510,303), (45904,383), (430,369), (433,361), (41290,192), (41589,201), (996,161), (910,225), (52219,241), (53485,248), (41930,217), (7427,344), (32268,321), (30923,305), (3663,289), (52252,294), (4184,359), (14073,198), (41278,166), (47501,512)] (by decide +kernel)
private theorem r53487 : OptReplay.Span certDb 53487 53488 :=
  OptReplay.advanceRup certDb 53487 [(997,193), (34914,257), (803,225), (48590,233), (44779,177), (7410,200), (41271,304), (52228,321), (575,329), (27347,264), (41974,512)] (by decide +kernel)
private theorem r53488 : OptReplay.Span certDb 53488 53489 :=
  OptReplay.advanceRup certDb 53488 [(510,303), (511,279), (45904,383), (48340,327), (433,361), (35411,337), (34914,257), (43577,191), (33863,223), (46163,231), (45880,239), (40725,215), (46947,209), (7420,342), (4214,335), (3749,375), (4220,311), (4199,351), (4221,263), (53486,144), (1041,153), (1044,137), (53487,249), (14055,168), (50410,161), (48520,216), (48511,201), (21816,241), (35380,177), (41271,304), (575,329), (27347,264), (41974,320), (3680,273), (4723,297), (48256,289), (14064,174), (5624,151), (5623,167), (14036,286), (14015,270), (7381,294), (23774,512)] (by decide +kernel)
private theorem r53489 : OptReplay.Span certDb 53489 53490 :=
  OptReplay.advanceRup certDb 53489 [(34914,257), (53488,129), (41299,262), (4244,295), (4186,359), (7486,374), (40725,215), (35411,337), (4221,343), (7420,208), (4246,287), (37521,281), (43577,191), (33863,223), (972,177), (41271,304), (46168,216), (3680,273), (6084,153), (14036,150), (7377,158), (5626,512)] (by decide +kernel)
private theorem r53490 : OptReplay.Span certDb 53490 53491 :=
  OptReplay.advanceRup certDb 53490 [(40725,215), (35411,337), (34914,257), (53488,129), (41299,262), (4221,343), (7420,208), (4244,295), (510,303), (43577,191), (33863,223), (43837,351), (7496,334), (53489,145), (47755,192), (46152,233), (40367,161), (938,217), (7427,344), (32268,321), (3663,289), (52252,512)] (by decide +kernel)
private theorem r53491 : OptReplay.Span certDb 53491 53492 :=
  OptReplay.advanceRup certDb 53491 [(433,361), (34914,257), (7448,272), (14073,198), (3684,265), (47501,167), (7360,136), (47305,168), (49326,176), (971,512)] (by decide +kernel)
private theorem r53492 : OptReplay.Span certDb 53492 53493 :=
  OptReplay.advanceRup certDb 53492 [(34914,257), (53488,129), (41299,262), (53490,310), (34704,271), (4225,335), (40725,215), (35411,337), (4221,343), (7420,208), (4244,295), (4186,359), (4246,287), (510,303), (511,279), (45904,383), (48340,327), (433,361), (37521,281), (48823,143), (43577,191), (45880,239), (41290,192), (46152,233), (40367,161), (47385,201), (53470,225), (53491,320), (32268,345), (3675,273), (22758,297), (7370,150), (5626,159), (5624,175), (7377,152), (52160,136), (6141,512)] (by decide +kernel)
private theorem r53493 : OptReplay.Span certDb 53493 53494 :=
  OptReplay.advanceRup certDb 53493 [(850,241), (972,177), (40725,215), (7382,224), (7381,166), (6010,153), (45817,150), (5634,159), (7377,512)] (by decide +kernel)
private theorem r53494 : OptReplay.Span certDb 53494 53495 :=
  OptReplay.advanceRup certDb 53494 [(850,241), (433,361), (34914,257), (37521,281), (43577,191), (45880,239), (32268,345), (35472,304), (3675,273), (22758,297), (48256,289), (53493,160), (6147,169), (14055,248), (7391,174), (47422,137), (5624,151), (14015,512)] (by decide +kernel)
private theorem r53495 : OptReplay.Span certDb 53495 53496 :=
  OptReplay.advanceRup certDb 53495 [(47422,249), (49821,512)] (by decide +kernel)
private theorem r53496 : OptReplay.Span certDb 53496 53497 :=
  OptReplay.advanceRup certDb 53496 [(35411,337), (34914,257), (43577,191), (33863,223), (40725,215), (48823,143), (48340,327), (45904,383), (510,303), (53488,129), (41299,262), (4246,287), (4221,343), (4244,295), (7420,208), (53490,310), (4225,335), (34704,271), (3758,375), (53492,144), (972,177), (969,193), (53494,321), (7448,272), (7409,198), (3684,265), (47501,167), (7360,136), (1040,153), (53495,161), (35734,201), (7381,288), (14028,344), (3663,512)] (by decide +kernel)
private theorem r53497 : OptReplay.Span certDb 53497 53498 :=
  OptReplay.advanceRup certDb 53497 [(34914,257), (37521,281), (43577,191), (33863,223), (40725,215), (48823,143), (45880,239), (7377,158), (53493,288), (5625,167), (3663,345), (53473,335), (14028,512)] (by decide +kernel)
private theorem r53498 : OptReplay.Span certDb 53498 53499 :=
  OptReplay.advanceRup certDb 53498 [(392,383), (4789,303), (14055,512)] (by decide +kernel)
private theorem r53499 : OptReplay.Span certDb 53499 53500 :=
  OptReplay.advanceRup certDb 53499 [(3257,383), (32175,303), (14055,512)] (by decide +kernel)
private theorem r53500 : OptReplay.Span certDb 53500 53501 :=
  OptReplay.advanceRup certDb 53500 [(43577,191), (53496,319), (7405,184), (433,361), (34914,257), (37521,281), (33863,223), (45880,239), (972,177), (974,129), (885,233), (1015,153), (5544,249), (6144,169), (6134,201), (6077,217), (41299,262), (43907,310), (42173,350), (53498,287), (7377,158), (5625,167), (53499,295), (7381,288), (53497,264), (3683,512)] (by decide +kernel)
private theorem r53501 : OptReplay.Span certDb 53501 53502 :=
  OptReplay.advanceRup certDb 53501 [(53496,319), (34914,257), (45880,239), (41299,128), (53483,248), (808,512)] (by decide +kernel)
private theorem r53502 : OptReplay.Span certDb 53502 53503 :=
  OptReplay.advanceRup certDb 53502 [(392,383), (25388,279), (3766,375), (4255,303), (39045,327), (41290,192), (53470,225), (6136,177), (5754,241), (7382,512)] (by decide +kernel)
private theorem r53503 : OptReplay.Span certDb 53503 53504 :=
  OptReplay.advanceRup certDb 53503 [(40725,215), (45880,239), (43577,191), (34914,257), (35411,337), (433,361), (53496,319), (7405,184), (53501,262), (53500,145), (53502,287), (37521,281), (48823,143), (46152,233), (970,129), (6136,177), (6137,153), (5754,241), (7361,136), (49326,224), (7377,158), (53470,382), (6016,169), (5625,167), (3261,271), (47305,512)] (by decide +kernel)
private theorem r53504 : OptReplay.Span certDb 53504 53505 :=
  OptReplay.advanceRup certDb 53504 [(47755,335), (53458,375), (3260,279), (3261,271), (38709,327), (41290,512)] (by decide +kernel)
private theorem r53505 : OptReplay.Span certDb 53505 53506 :=
  OptReplay.advanceRup certDb 53505 [(40725,215), (45880,239), (43577,191), (34914,257), (35411,337), (433,361), (53496,319), (7405,184), (53501,262), (53500,145), (53502,287), (37521,281), (33863,223), (48823,143), (53503,193), (47755,335), (53504,383), (44965,153), (7377,158), (5625,167), (7381,288), (3663,345), (3683,265), (14028,200), (968,169), (47768,249), (14055,512)] (by decide +kernel)
private theorem r53506 : OptReplay.Span certDb 53506 53507 :=
  OptReplay.advanceRup certDb 53506 [(40725,215), (45880,239), (43577,191), (34914,257), (35411,337), (433,361), (53496,319), (7405,184), (53501,262), (53500,145), (53502,287), (430,369), (37521,281), (33863,223), (391,383), (24342,343), (4256,279), (31042,310), (49015,327), (3764,375), (41290,192), (46152,233), (938,217), (6136,177), (6137,153), (5754,241), (7361,136), (49326,224), (7377,158), (5521,249), (5326,255), (5626,151), (16730,344), (41287,304), (30923,512)] (by decide +kernel)
private theorem r53507 : OptReplay.Span certDb 53507 53508 :=
  OptReplay.advanceRup certDb 53507 [(53501,262), (43577,191), (53496,319), (7405,184), (433,361), (35411,337), (34914,257), (45880,239), (40725,215), (53500,145), (53506,303), (53505,294), (3257,383), (4257,279), (681,327), (41290,192), (46152,233), (6136,177), (5754,241), (53470,225), (7361,136), (49326,512)] (by decide +kernel)
private theorem r53508 : OptReplay.Span certDb 53508 53509 :=
  OptReplay.advanceRup certDb 53508 [(43577,191), (53496,319), (7405,184), (433,361), (35411,337), (34914,257), (45880,239), (40725,215), (53501,262), (53507,160), (6145,145), (994,193), (53504,383), (47183,302), (4256,279), (31042,310), (49015,327), (41290,512)] (by decide +kernel)
private theorem r53509 : OptReplay.Span certDb 53509 53510 :=
  OptReplay.advanceRup certDb 53509 [(43577,191), (53496,319), (7405,184), (994,193), (40725,215), (35411,337), (53508,209), (7420,342), (433,361), (34914,257), (45880,239), (41917,249), (50383,303), (53483,262), (47190,382), (36020,512)] (by decide +kernel)
private theorem r53510 : OptReplay.Span certDb 53510 53511 :=
  OptReplay.advanceRup certDb 53510 [(40725,215), (35411,337), (53508,209), (7420,342), (43577,191), (53496,319), (7405,184), (433,361), (34914,257), (37521,281), (33863,223), (46163,231), (45880,239), (944,217), (1014,169), (1011,177), (7392,200), (5913,233), (6188,153), (53509,144), (5773,241), (43934,248), (37389,129), (41299,262), (4216,335), (635,279), (631,327), (4182,359), (32340,375), (34710,271), (43907,310), (53474,150), (4965,287), (5626,159), (7377,512)] (by decide +kernel)
private theorem r53511 : OptReplay.Span certDb 53511 53512 :=
  OptReplay.advanceRup certDb 53511 [(5556,137), (5526,225), (48824,512)] (by decide +kernel)
private theorem r53512 : OptReplay.Span certDb 53512 53513 :=
  OptReplay.advanceRup certDb 53512 [(43577,191), (53496,319), (7405,184), (53510,161), (53511,249), (1015,153), (1013,177), (40725,215), (35411,337), (53508,209), (7420,342), (433,361), (34914,257), (37521,281), (48823,143), (45880,239), (4216,335), (36020,383), (24342,303), (32340,375), (34710,271), (14055,168), (43641,216), (6187,201), (5771,241), (21786,137), (7360,264), (41975,345), (3684,273), (22758,297), (14015,150), (5626,159), (5624,175), (7377,286), (41297,294), (14064,310), (5293,512)] (by decide +kernel)
private theorem r53513 : OptReplay.Span certDb 53513 53514 :=
  OptReplay.advanceRup certDb 53513 [(53510,161), (43577,191), (53496,319), (7405,184), (34914,257), (45880,239), (53511,249), (53512,263), (53483,512)] (by decide +kernel)
private theorem r53514 : OptReplay.Span certDb 53514 53515 :=
  OptReplay.advanceRup certDb 53514 [(53513,145), (53510,161), (40725,215), (35411,337), (53508,209), (7420,342), (43577,191), (53496,319), (7405,184), (433,361), (34914,257), (33863,223), (45880,239), (53483,262), (635,279), (36020,383), (631,327), (24342,303), (34710,271), (41290,192), (14055,168), (942,217), (882,233), (40626,177), (6016,225), (43907,310), (39424,137), (4963,295), (52923,264), (3683,289), (41975,345), (7381,166), (22758,297), (5623,175), (41297,512)] (by decide +kernel)
private theorem r53515 : OptReplay.Span certDb 53515 53516 :=
  OptReplay.advanceRup certDb 53515 [(24342,303), (34914,257), (37521,281), (40725,215), (48823,143), (4965,287), (4963,295), (7377,158), (47305,166), (5625,512)] (by decide +kernel)
private theorem r53516 : OptReplay.Span certDb 53516 53517 :=
  OptReplay.advanceRup certDb 53516 [(805,217), (810,153), (809,169), (433,361), (34914,257), (43577,191), (33863,223), (46163,231), (45880,239), (40725,215), (4216,335), (635,279), (631,327), (4182,359), (32340,375), (34710,271), (41290,192), (5548,201), (49380,136), (5521,225), (21598,129), (53515,311), (43837,351), (7427,344), (53475,166), (32268,321), (47501,199), (14073,512)] (by decide +kernel)
private theorem r53517 : OptReplay.Span certDb 53517 53518 :=
  OptReplay.advanceRup certDb 53517 [(433,361), (34914,257), (30923,345), (3680,273), (7427,350), (44108,279), (22181,286), (48295,327), (41290,512)] (by decide +kernel)
private theorem r53518 : OptReplay.Span certDb 53518 53519 :=
  OptReplay.advanceRup certDb 53518 [(35411,337), (34914,257), (37521,281), (43577,191), (33863,223), (40725,215), (48823,143), (45880,239), (53496,319), (7405,184), (53508,209), (7420,342), (53510,161), (53513,145), (53514,248), (800,233), (805,217), (53516,263), (41299,128), (47469,137), (44778,177), (49380,193), (50383,303), (50381,359), (53517,305), (7471,272), (41271,310), (3684,265), (4222,271), (7360,512)] (by decide +kernel)
private theorem r53519 : OptReplay.Span certDb 53519 53520 :=
  OptReplay.advanceRup certDb 53519 [(40725,215), (35411,337), (45880,239), (433,361), (53518,367), (7435,232), (34914,257), (41299,128), (39271,209), (7420,342), (36575,153), (5923,137), (800,249), (884,169), (882,193), (885,145), (37521,281), (43577,191), (33863,223), (48823,143), (39249,295), (632,303), (633,279), (46968,359), (38460,287), (7457,270), (41290,326), (7377,158), (23657,319), (34911,351), (5625,167), (5626,151), (7381,288), (48256,305), (3663,345), (3683,265), (41287,176), (7427,216), (52397,200), (6085,512)] (by decide +kernel)
private theorem r53520 : OptReplay.Span certDb 53520 53521 :=
  OptReplay.advanceRup certDb 53520 [(433,361), (34914,257), (37521,281), (40725,215), (48823,143), (45880,239), (20475,287), (34628,375), (20124,319), (7377,158), (7475,278), (5626,151), (48275,271), (14015,272), (7360,264), (3684,512)] (by decide +kernel)
private theorem r53521 : OptReplay.Span certDb 53521 53522 :=
  OptReplay.advanceRup certDb 53521 [(45880,239), (433,361), (53518,367), (7435,232), (34914,257), (41299,128), (39271,209), (884,169), (5901,201), (7392,176), (5708,241), (53519,311), (40725,215), (35411,337), (7420,342), (36575,153), (5923,137), (800,249), (48823,143), (43577,191), (53520,383), (7459,286), (14055,302), (33500,271), (44865,335), (4957,319), (7360,264), (51394,345), (31251,295), (3683,289), (22758,297), (7381,166), (41297,174), (5623,512)] (by decide +kernel)
private theorem r53522 : OptReplay.Span certDb 53522 53523 :=
  OptReplay.advanceRup certDb 53522 [(34914,257), (37521,281), (40725,215), (48823,143), (4529,287), (4525,327), (4528,295), (7377,158), (41290,278), (5625,167), (4970,271), (7381,288), (7360,264), (3683,512)] (by decide +kernel)
private theorem r53523 : OptReplay.Span certDb 53523 53524 :=
  OptReplay.advanceRup certDb 53523 [(53519,311), (40725,215), (35411,337), (45880,239), (433,361), (53518,367), (7435,232), (34914,257), (41299,128), (39271,209), (7420,342), (36575,153), (5923,137), (800,249), (884,169), (882,193), (885,145), (43577,191), (33863,223), (53522,303), (14055,382), (384,351), (3271,279), (23500,327), (53484,512)] (by decide +kernel)
private theorem r53524 : OptReplay.Span certDb 53524 53525 :=
  OptReplay.advanceRup certDb 53524 [(45880,239), (433,361), (53518,367), (7435,232), (35411,337), (34914,257), (43577,191), (33863,223), (40725,215), (41299,128), (39271,209), (7420,342), (53519,311), (53523,359), (53521,217), (36878,177), (41271,304), (30923,345), (7427,350), (583,335), (584,327), (7507,512)] (by decide +kernel)
private theorem r53525 : OptReplay.Span certDb 53525 53526 :=
  OptReplay.advanceRup certDb 53525 [(635,279), (631,327), (41290,512)] (by decide +kernel)
private theorem r53526 : OptReplay.Span certDb 53526 53527 :=
  OptReplay.advanceRup certDb 53526 [(53518,367), (433,361), (35411,337), (34914,257), (37521,281), (43577,191), (45880,239), (40725,215), (41290,278), (48960,319), (755,271), (25388,287), (17588,311), (7377,158), (41271,304), (5626,151), (3680,273), (14036,512)] (by decide +kernel)
private theorem r53527 : OptReplay.Span certDb 53527 53528 :=
  OptReplay.advanceRup certDb 53527 [(46619,271), (41271,304), (34506,351), (30923,345), (7427,512)] (by decide +kernel)
private theorem r53528 : OptReplay.Span certDb 53528 53529 :=
  OptReplay.advanceRup certDb 53528 [(45880,239), (433,361), (53518,367), (7435,232), (35411,337), (34914,257), (43577,191), (33863,223), (40725,215), (885,145), (882,193), (884,169), (800,249), (53524,262), (53525,343), (7420,208), (5898,217), (39271,129), (5910,177), (7348,136), (45928,153), (53526,326), (681,295), (53527,310), (40019,351), (7427,344), (32268,321), (3663,289), (52252,512)] (by decide +kernel)
private theorem r53529 : OptReplay.Span certDb 53529 53530 :=
  OptReplay.advanceRup certDb 53529 [(7435,232), (631,343), (44966,311), (52161,383), (36255,303), (588,351), (7420,208), (52052,177), (40766,169), (41271,304), (14055,248), (30923,345), (808,129), (47776,217), (7427,512)] (by decide +kernel)
private theorem r53530 : OptReplay.Span certDb 53530 53531 :=
  OptReplay.advanceRup certDb 53530 [(40530,225), (798,241), (7382,512)] (by decide +kernel)
private theorem r53531 : OptReplay.Span certDb 53531 53532 :=
  OptReplay.advanceRup certDb 53531 [(7427,344), (32268,321), (3663,289), (52252,512)] (by decide +kernel)
private theorem r53532 : OptReplay.Span certDb 53532 53533 :=
  OptReplay.advanceRup certDb 53532 [(34914,257), (37521,281), (43577,191), (33863,223), (40725,215), (48823,143), (7377,158), (5625,167), (7381,288), (3663,345), (3683,265), (14028,512)] (by decide +kernel)
private theorem r53533 : OptReplay.Span certDb 53533 53534 :=
  OptReplay.advanceRup certDb 53533 [(38466,383), (4957,303), (14055,512)] (by decide +kernel)
private theorem r53534 : OptReplay.Span certDb 53534 53535 :=
  OptReplay.advanceRup certDb 53534 [(44824,201), (812,249), (36581,193), (41532,241), (36568,225), (7392,168), (44220,512)] (by decide +kernel)
private theorem r53535 : OptReplay.Span certDb 53535 53536 :=
  OptReplay.advanceRup certDb 53535 [(53534,153), (7371,144), (41523,201), (49936,224), (36002,512)] (by decide +kernel)
private theorem r53536 : OptReplay.Span certDb 53536 53537 :=
  OptReplay.advanceRup certDb 53536 [(3308,383), (699,303), (14055,512)] (by decide +kernel)
private theorem r53537 : OptReplay.Span certDb 53537 53538 :=
  OptReplay.advanceRup certDb 53537 [(53525,263), (53533,287), (14055,302), (7459,358), (4525,327), (4744,351), (44639,279), (41290,512)] (by decide +kernel)
private theorem r53538 : OptReplay.Span certDb 53538 53539 :=
  OptReplay.advanceRup certDb 53538 [(53536,295), (53537,382), (3307,311), (23500,327), (38789,279), (41290,512)] (by decide +kernel)
private theorem r53539 : OptReplay.Span certDb 53539 53540 :=
  OptReplay.advanceRup certDb 53539 [(7435,232), (5506,249), (1011,185), (1020,169), (5925,145), (5919,193), (7405,318), (53538,343), (7420,208), (6079,217), (36878,129), (41299,262), (53462,335), (32320,512)] (by decide +kernel)
private theorem r53540 : OptReplay.Span certDb 53540 53541 :=
  OptReplay.advanceRup certDb 53540 [(46163,231), (1258,228), (47501,167), (50224,255), (43577,191), (33863,223), (45880,239), (40725,215), (46000,23), (45998,148), (47012,213), (1252,86), (1086,119), (23600,63), (38623,39), (33488,31), (39656,512)] (by decide +kernel)
private theorem r53541 : OptReplay.Span certDb 53541 53542 :=
  OptReplay.advanceRup certDb 53541 [(50224,255), (40803,158), (46158,172), (46163,231), (1258,228), (47501,167), (45880,239), (40725,215), (53540,244), (46150,23), (827,237), (831,165), (5662,213), (1234,148), (1261,110), (1240,38), (1252,86), (43566,220), (37008,512)] (by decide +kernel)
private theorem r53542 : OptReplay.Span certDb 53542 53543 :=
  OptReplay.advanceRup certDb 53542 [(528,363), (39234,347), (45040,512)] (by decide +kernel)
private theorem r53543 : OptReplay.Span certDb 53543 53544 :=
  OptReplay.advanceRup certDb 53543 [(278,465), (38704,497), (7510,466), (7522,498), (19984,512)] (by decide +kernel)
private theorem r53544 : OptReplay.Span certDb 53544 53545 :=
  OptReplay.advanceRup certDb 53544 [(778,245), (781,237), (50134,157), (49876,148), (5443,189), (50215,512)] (by decide +kernel)
private theorem r53545 : OptReplay.Span certDb 53545 53546 :=
  OptReplay.advanceRup certDb 53545 [(53425,197), (53379,245), (43678,237), (51567,133), (50134,157), (51553,213), (7354,148), (43643,221), (50214,204), (43645,229), (34388,189), (50210,164), (49894,512)] (by decide +kernel)
private theorem r53546 : OptReplay.Span certDb 53546 53547 :=
  OptReplay.advanceRup certDb 53546 [(1260,106), (26675,59), (42080,34), (44774,90), (38984,512)] (by decide +kernel)
private theorem r53547 : OptReplay.Span certDb 53547 53548 :=
  OptReplay.advanceRup certDb 53547 [(38686,106), (38668,98), (49272,512)] (by decide +kernel)
private theorem r53548 : OptReplay.Span certDb 53548 53549 :=
  OptReplay.advanceRup certDb 53548 [(52968,212), (34114,512)] (by decide +kernel)
private theorem r53549 : OptReplay.Span certDb 53549 53550 :=
  OptReplay.advanceRup certDb 53549 [(48893,237), (50369,157), (52268,245), (45660,172), (53401,229), (981,205), (40354,512)] (by decide +kernel)
private theorem r53550 : OptReplay.Span certDb 53550 53551 :=
  OptReplay.advanceRup certDb 53550 [(879,201), (5505,153), (7362,512)] (by decide +kernel)
private theorem r53551 : OptReplay.Span certDb 53551 53552 :=
  OptReplay.advanceRup certDb 53551 [(53425,180), (53549,512)] (by decide +kernel)
private theorem r53552 : OptReplay.Span certDb 53552 53553 :=
  OptReplay.advanceRup certDb 53552 [(36060,405), (1233,18), (53546,492), (85,485), (1878,421), (53547,35), (1239,512)] (by decide +kernel)
private theorem r53553 : OptReplay.Span certDb 53553 53554 :=
  OptReplay.advanceRup certDb 53553 [(34317,145), (51560,129), (53395,217), (53550,233), (53396,153), (7361,240), (7362,200), (5479,512)] (by decide +kernel)
private theorem r53554 : OptReplay.Span certDb 53554 53555 :=
  OptReplay.advanceRup certDb 53554 [(87,493), (98,405), (53546,19), (1233,512)] (by decide +kernel)
private theorem r53555 : OptReplay.Span certDb 53555 53556 :=
  OptReplay.advanceRup certDb 53555 [(53545,180), (52973,229), (44743,173), (7430,224), (7390,168), (6020,512)] (by decide +kernel)
private theorem r53556 : OptReplay.Span certDb 53556 53557 :=
  OptReplay.advanceRup certDb 53556 [(53423,173), (50228,149), (7390,168), (7369,144), (5553,512)] (by decide +kernel)
private theorem r53557 : OptReplay.Span certDb 53557 53558 :=
  OptReplay.advanceRup certDb 53557 [(7416,334), (628,343), (663,303), (44188,512)] (by decide +kernel)
private theorem r53558 : OptReplay.Span certDb 53558 53559 :=
  OptReplay.advanceRup certDb 53558 [(21818,241), (49522,161), (17539,201), (7392,208), (7382,224), (5515,512)] (by decide +kernel)
private theorem r53559 : OptReplay.Span certDb 53559 53560 :=
  OptReplay.advanceRup certDb 53559 [(50237,133), (45994,244), (7355,156), (828,237), (50234,512)] (by decide +kernel)
private theorem r53560 : OptReplay.Span certDb 53560 53561 :=
  OptReplay.advanceRup certDb 53560 [(1252,86), (7420,342), (1168,55), (628,311), (7312,512)] (by decide +kernel)
private theorem r53561 : OptReplay.Span certDb 53561 53562 :=
  OptReplay.advanceRup certDb 53561 [(828,245), (40610,181), (869,205), (51537,191), (1246,62), (51540,126), (51539,512)] (by decide +kernel)
private theorem r53562 : OptReplay.Span certDb 53562 53563 :=
  OptReplay.advanceRup certDb 53562 [(36048,175), (53561,215), (48823,143), (45817,167), (41292,512)] (by decide +kernel)
private theorem r53563 : OptReplay.Span certDb 53563 53564 :=
  OptReplay.advanceRup certDb 53563 [(46831,201), (910,225), (14071,512)] (by decide +kernel)
private theorem r53564 : OptReplay.Span certDb 53564 53565 :=
  OptReplay.advanceRup certDb 53564 [(50242,222), (923,512)] (by decide +kernel)
private theorem r53565 : OptReplay.Span certDb 53565 53566 :=
  OptReplay.advanceRup certDb 53565 [(7365,148), (1237,158), (53564,191), (1246,62), (34211,54), (24962,512)] (by decide +kernel)
private theorem r53566 : OptReplay.Span certDb 53566 53567 :=
  OptReplay.advanceRup certDb 53566 [(1237,158), (7365,148), (53565,6), (53564,191), (45746,71), (49401,23), (1246,62), (34211,54), (23622,127), (47530,118), (1185,47), (16477,110), (38395,512)] (by decide +kernel)
private theorem r53567 : OptReplay.Span certDb 53567 53568 :=
  OptReplay.advanceRup certDb 53567 [(901,133), (900,165), (7353,512)] (by decide +kernel)
private theorem r53568 : OptReplay.Span certDb 53568 53569 :=
  OptReplay.advanceRup certDb 53568 [(47470,129), (41673,145), (13993,168), (48394,512)] (by decide +kernel)
private theorem r53569 : OptReplay.Span certDb 53569 53570 :=
  OptReplay.advanceRup certDb 53569 [(45692,232), (881,512)] (by decide +kernel)
private theorem r53570 : OptReplay.Span certDb 53570 53571 :=
  OptReplay.advanceRup certDb 53570 [(7419,212), (13995,148), (47012,512)] (by decide +kernel)
private theorem r53571 : OptReplay.Span certDb 53571 53572 :=
  OptReplay.advanceRup certDb 53571 [(1249,78), (7416,334), (40102,23), (5096,279), (7286,512)] (by decide +kernel)
private theorem r53572 : OptReplay.Span certDb 53572 53573 :=
  OptReplay.advanceRup certDb 53572 [(935,221), (53545,180), (53548,237), (35955,157), (49883,205), (50217,512)] (by decide +kernel)
private theorem r53573 : OptReplay.Span certDb 53573 53574 :=
  OptReplay.advanceRup certDb 53573 [(41778,469), (31661,421), (35376,453), (35665,445), (41733,512)] (by decide +kernel)
private theorem r53574 : OptReplay.Span certDb 53574 53575 :=
  OptReplay.advanceRup certDb 53574 [(53551,252), (49940,237), (51553,512)] (by decide +kernel)
private theorem r53575 : OptReplay.Span certDb 53575 53576 :=
  OptReplay.advanceRup certDb 53575 [(583,335), (7416,206), (50222,358), (918,159), (4508,287), (7377,512)] (by decide +kernel)
private theorem r53576 : OptReplay.Span certDb 53576 53577 :=
  OptReplay.advanceRup certDb 53576 [(27415,427), (1233,18), (24511,429), (25957,59), (31447,35), (1105,11), (1242,42), (40693,27), (7280,512)] (by decide +kernel)
private theorem r53577 : OptReplay.Span certDb 53577 53578 :=
  OptReplay.advanceRup certDb 53577 [(366,405), (36498,437), (1233,18), (48709,3), (31447,35), (48330,51), (23356,59), (1105,11), (7268,42), (1239,420), (40693,27), (3167,445), (21392,512)] (by decide +kernel)
private theorem r53578 : OptReplay.Span certDb 53578 53579 :=
  OptReplay.advanceRup certDb 53578 [(52242,123), (31447,35), (23356,59), (40693,43), (49126,512)] (by decide +kernel)
private theorem r53579 : OptReplay.Span certDb 53579 53580 :=
  OptReplay.advanceRup certDb 53579 [(34747,475), (22634,501), (27415,427), (19984,499), (2927,419), (21384,482), (40686,75), (49468,491), (19967,403), (27290,411), (37526,509), (21868,507), (53577,413), (1236,26), (53578,19), (1233,404), (23291,476), (41778,469), (38609,493), (35665,445), (39768,453), (1260,106), (27683,512)] (by decide +kernel)
private theorem r53580 : OptReplay.Span certDb 53580 53581 :=
  OptReplay.advanceRup certDb 53580 [(44689,188), (792,512)] (by decide +kernel)
private theorem r53581 : OptReplay.Span certDb 53581 53582 :=
  OptReplay.advanceRup certDb 53581 [(8625,201), (6146,177), (14060,512)] (by decide +kernel)
private theorem r53582 : OptReplay.Span certDb 53582 53583 :=
  OptReplay.advanceRup certDb 53582 [(7355,132), (7386,180), (53426,512)] (by decide +kernel)
private theorem r53583 : OptReplay.Span certDb 53583 53584 :=
  OptReplay.advanceRup certDb 53583 [(40745,335), (44102,359), (34704,319), (7324,78), (7336,102), (7315,62), (40102,119), (28826,512)] (by decide +kernel)
private theorem r53584 : OptReplay.Span certDb 53584 53585 :=
  OptReplay.advanceRup certDb 53584 [(7360,142), (7278,14), (53444,247), (50480,119), (1264,512)] (by decide +kernel)
private theorem r53585 : OptReplay.Span certDb 53585 53586 :=
  OptReplay.advanceRup certDb 53585 [(19984,499), (2927,419), (21384,482), (34747,475), (27415,427), (49468,491), (27290,411), (19967,403), (37579,476), (52082,512)] (by decide +kernel)
private theorem r53586 : OptReplay.Span certDb 53586 53587 :=
  OptReplay.advanceRup certDb 53586 [(7442,248), (804,217), (798,241), (14079,512)] (by decide +kernel)
private theorem r53587 : OptReplay.Span certDb 53587 53588 :=
  OptReplay.advanceRup certDb 53587 [(53579,397), (34747,475), (22634,501), (27415,427), (19984,499), (2927,419), (21384,482), (40686,75), (49468,491), (27290,411), (19967,403), (49552,453), (38609,405), (1233,18), (52104,98), (53578,27), (6618,67), (1236,412), (34688,512)] (by decide +kernel)
private theorem r53588 : OptReplay.Span certDb 53588 53589 :=
  OptReplay.advanceRup certDb 53588 [(33085,165), (1006,189), (35387,512)] (by decide +kernel)
private theorem r53589 : OptReplay.Span certDb 53589 53590 :=
  OptReplay.advanceRup certDb 53589 [(1255,222), (52983,39), (50375,151), (37191,191), (1234,22), (42064,512)] (by decide +kernel)
private theorem r53590 : OptReplay.Span certDb 53590 53591 :=
  OptReplay.advanceRup certDb 53590 [(48823,143), (7420,342), (7360,270), (34911,512)] (by decide +kernel)
private theorem r53591 : OptReplay.Span certDb 53591 53592 :=
  OptReplay.advanceRup certDb 53591 [(6203,193), (5926,233), (14067,512)] (by decide +kernel)
private theorem r53592 : OptReplay.Span certDb 53592 53593 :=
  OptReplay.advanceRup certDb 53592 [(5561,249), (6209,161), (1041,129), (7380,420), (13997,508), (49975,512)] (by decide +kernel)
private theorem r53593 : OptReplay.Span certDb 53593 53594 :=
  OptReplay.advanceRup certDb 53593 [(31434,509), (2910,453), (7442,248), (7408,192), (5553,512)] (by decide +kernel)
private theorem r53594 : OptReplay.Span certDb 53594 53595 :=
  OptReplay.advanceRup certDb 53594 [(41767,91), (218,477), (1254,512)] (by decide +kernel)
private theorem r53595 : OptReplay.Span certDb 53595 53596 :=
  OptReplay.advanceRup certDb 53595 [(36927,188), (5989,512)] (by decide +kernel)
private theorem r53596 : OptReplay.Span certDb 53596 53597 :=
  OptReplay.advanceRup certDb 53596 [(34747,475), (22634,501), (267,451), (7553,418), (32026,395), (27415,427), (21868,507), (7542,396), (24535,477), (49995,509), (40585,437), (350,429), (27578,444), (48383,412), (22497,512)] (by decide +kernel)
private theorem r53597 : OptReplay.Span certDb 53597 53598 :=
  OptReplay.advanceRup certDb 53597 [(40526,476), (24503,512)] (by decide +kernel)
private theorem r53598 : OptReplay.Span certDb 53598 53599 :=
  OptReplay.advanceRup certDb 53598 [(42029,83), (27224,469), (22433,485), (21322,122), (1257,98), (6407,512)] (by decide +kernel)
private theorem r53599 : OptReplay.Span certDb 53599 53600 :=
  OptReplay.advanceRup certDb 53599 [(32607,508), (34702,512)] (by decide +kernel)
private theorem r53600 : OptReplay.Span certDb 53600 53601 :=
  OptReplay.advanceRup certDb 53600 [(1233,18), (32026,395), (34512,490), (1245,58), (25645,483), (31782,476), (53598,512)] (by decide +kernel)
private theorem r53601 : OptReplay.Span certDb 53601 53602 :=
  OptReplay.advanceRup certDb 53601 [(27344,451), (42488,427), (22634,115), (21381,466), (1233,18), (53600,442), (49468,491), (2927,419), (27290,411), (53546,74), (37607,512)] (by decide +kernel)
private theorem r53602 : OptReplay.Span certDb 53602 53603 :=
  OptReplay.advanceRup certDb 53602 [(27344,451), (22634,115), (42488,427), (53601,402), (19967,467), (37976,506), (1251,82), (50332,91), (45588,443), (1254,476), (1245,58), (43724,437), (22433,485), (34369,461), (18503,411), (18236,27), (46571,483), (34959,512)] (by decide +kernel)
private theorem r53603 : OptReplay.Span certDb 53603 53604 :=
  OptReplay.advanceRup certDb 53603 [(22389,507), (7571,466), (47630,58), (47627,90), (46308,490), (49396,483), (50358,27), (45403,75), (156,443), (48926,512)] (by decide +kernel)
private theorem r53604 : OptReplay.Span certDb 53604 53605 :=
  OptReplay.advanceRup certDb 53604 [(53418,245), (53426,512)] (by decide +kernel)
private theorem r53605 : OptReplay.Span certDb 53605 53606 :=
  OptReplay.advanceRup certDb 53605 [(24540,259), (7516,346), (32170,298), (3568,379), (5038,339), (14128,512)] (by decide +kernel)
private theorem r53606 : OptReplay.Span certDb 53606 53607 :=
  OptReplay.advanceRup certDb 53606 [(37735,323), (50380,512)] (by decide +kernel)
private theorem r53607 : OptReplay.Span certDb 53607 53608 :=
  OptReplay.advanceRup certDb 53607 [(47444,473), (44829,489), (7516,474), (7520,490), (31772,512)] (by decide +kernel)
private theorem r53608 : OptReplay.Span certDb 53608 53609 :=
  OptReplay.advanceRup certDb 53608 [(1245,58), (41729,389), (1070,123), (8876,512)] (by decide +kernel)
private theorem r53609 : OptReplay.Span certDb 53609 53610 :=
  OptReplay.advanceRup certDb 53609 [(16942,509), (22389,458), (148,483), (28597,418), (2377,443), (22399,402), (2382,411), (34245,115), (24647,499), (38362,427), (21868,467), (23485,451), (34475,98), (46550,3), (46094,500), (31331,90), (2366,475), (25409,477), (32580,493), (53608,444), (43591,35), (25703,107), (31446,395), (46127,461), (8876,122), (19573,83), (23642,437), (17079,27), (1070,59), (47426,512)] (by decide +kernel)
private theorem r53610 : OptReplay.Span certDb 53610 53611 :=
  OptReplay.advanceRup certDb 53610 [(52812,51), (31613,83), (52811,512)] (by decide +kernel)
private theorem r53611 : OptReplay.Span certDb 53611 53612 :=
  OptReplay.advanceRup certDb 53611 [(53361,245), (7397,236), (52968,212), (5834,229), (42329,165), (47085,221), (32959,512)] (by decide +kernel)
private theorem r53612 : OptReplay.Span certDb 53612 53613 :=
  OptReplay.advanceRup certDb 53612 [(47566,220), (6070,157), (53067,228), (53423,512)] (by decide +kernel)
private theorem r53613 : OptReplay.Span certDb 53613 53614 :=
  OptReplay.advanceRup certDb 53613 [(53611,172), (53612,512)] (by decide +kernel)
private theorem r53614 : OptReplay.Span certDb 53614 53615 :=
  OptReplay.advanceRup certDb 53614 [(5705,165), (47592,237), (7380,160), (7434,232), (51530,512)] (by decide +kernel)
private theorem r53615 : OptReplay.Span certDb 53615 53616 :=
  OptReplay.advanceRup certDb 53615 [(51567,244), (36417,161), (5921,233), (7380,164), (7434,236), (52069,188), (5651,512)] (by decide +kernel)
private theorem r53616 : OptReplay.Span certDb 53616 53617 :=
  OptReplay.advanceRup certDb 53616 [(51567,244), (53614,157), (7376,152), (45827,201), (53615,193), (47468,233), (7410,224), (802,512)] (by decide +kernel)
private theorem r53617 : OptReplay.Span certDb 53617 53618 :=
  OptReplay.advanceRup certDb 53617 [(777,253), (827,229), (7355,512)] (by decide +kernel)
private theorem r53618 : OptReplay.Span certDb 53618 53619 :=
  OptReplay.advanceRup certDb 53618 [(1028,169), (36417,193), (49183,177), (48941,225), (48614,512)] (by decide +kernel)
private theorem r53619 : OptReplay.Span certDb 53619 53620 :=
  OptReplay.advanceRup certDb 53619 [(1025,141), (5703,245), (14022,512)] (by decide +kernel)
private theorem r53620 : OptReplay.Span certDb 53620 53621 :=
  OptReplay.advanceRup certDb 53620 [(44816,237), (47012,213), (53619,173), (7397,188), (933,221), (5702,245), (7424,512)] (by decide +kernel)
private theorem r53621 : OptReplay.Span certDb 53621 53622 :=
  OptReplay.advanceRup certDb 53621 [(53551,197), (981,205), (16721,512)] (by decide +kernel)
private theorem r53622 : OptReplay.Span certDb 53622 53623 :=
  OptReplay.advanceRup certDb 53622 [(843,241), (45609,177), (7382,512)] (by decide +kernel)
private theorem r53623 : OptReplay.Span certDb 53623 53624 :=
  OptReplay.advanceRup certDb 53623 [(163,457), (2399,481), (2425,449), (16721,512)] (by decide +kernel)
private theorem r53624 : OptReplay.Span certDb 53624 53625 :=
  OptReplay.advanceRup certDb 53624 [(44646,323), (44642,379), (42142,315), (7492,298), (5307,275), (37732,512)] (by decide +kernel)
private theorem r53625 : OptReplay.Span certDb 53625 53626 :=
  OptReplay.advanceRup certDb 53625 [(31446,395), (22399,402), (22389,458), (148,483), (2382,411), (7476,280), (582,353), (754,265), (21390,370), (14096,330), (45759,512)] (by decide +kernel)
private theorem r53626 : OptReplay.Span certDb 53626 53627 :=
  OptReplay.advanceRup certDb 53626 [(582,353), (754,265), (21390,370), (14096,330), (45759,512)] (by decide +kernel)
private theorem r53627 : OptReplay.Span certDb 53627 53628 :=
  OptReplay.advanceRup certDb 53627 [(38362,427), (23485,451), (38747,321), (7502,322), (607,331), (38552,264), (738,297), (52957,266), (7488,298), (4883,512)] (by decide +kernel)
private theorem r53628 : OptReplay.Span certDb 53628 53629 :=
  OptReplay.advanceRup certDb 53628 [(48192,291), (32199,283), (32207,298), (25780,354), (26677,512)] (by decide +kernel)
private theorem r53629 : OptReplay.Span certDb 53629 53630 :=
  OptReplay.advanceRup certDb 53629 [(754,281), (48788,377), (742,289), (738,297), (53627,507), (7478,418), (7524,378), (37931,427), (38388,355), (24283,299), (7488,512)] (by decide +kernel)
private theorem r53630 : OptReplay.Span certDb 53630 53631 :=
  OptReplay.advanceRup certDb 53630 [(163,457), (168,425), (7558,464), (2432,449), (33988,385), (21378,256), (1654,505), (169,401), (7516,346), (53628,331), (48192,291), (32199,283), (7551,440), (2459,409), (53629,265), (14096,394), (38552,280), (31446,507), (46595,403), (446,377), (753,273), (7524,378), (7470,274), (3568,267), (30253,512)] (by decide +kernel)
private theorem r53631 : OptReplay.Span certDb 53631 53632 :=
  OptReplay.advanceRup certDb 53631 [(46595,403), (31446,507), (53628,331), (446,377), (753,273), (7524,378), (7470,274), (3568,267), (30253,512)] (by decide +kernel)
private theorem r53632 : OptReplay.Span certDb 53632 53633 :=
  OptReplay.advanceRup certDb 53632 [(22749,451), (38363,411), (53631,281), (21389,274), (38747,321), (4869,323), (7502,512)] (by decide +kernel)
private theorem r53633 : OptReplay.Span certDb 53633 53634 :=
  OptReplay.advanceRup certDb 53633 [(7516,346), (42142,315), (486,371), (651,339), (32188,298), (4869,323), (26817,376), (52873,379), (7502,450), (26552,337), (23485,507), (27317,426), (34957,419), (27415,467), (14108,288), (16832,368), (3635,512)] (by decide +kernel)
private theorem r53634 : OptReplay.Span certDb 53634 53635 :=
  OptReplay.advanceRup certDb 53634 [(48192,291), (7451,338), (48298,298), (650,512)] (by decide +kernel)
private theorem r53635 : OptReplay.Span certDb 53635 53636 :=
  OptReplay.advanceRup certDb 53635 [(45436,370), (45392,267), (32600,512)] (by decide +kernel)
private theorem r53636 : OptReplay.Span certDb 53636 53637 :=
  OptReplay.advanceRup certDb 53636 [(21378,256), (28486,483), (34957,419), (7518,352), (35212,289), (7480,312), (14086,264), (4732,273), (23734,329), (7470,402), (7508,458), (23492,512)] (by decide +kernel)
private theorem r53637 : OptReplay.Span certDb 53637 53638 :=
  OptReplay.advanceRup certDb 53637 [(28597,507), (27421,467), (7571,498), (50248,512)] (by decide +kernel)
private theorem r53638 : OptReplay.Span certDb 53638 53639 :=
  OptReplay.advanceRup certDb 53638 [(7516,346), (21379,306), (42142,315), (21378,256), (53632,395), (53628,331), (48192,291), (32199,283), (38747,321), (53633,275), (21389,410), (53634,322), (606,339), (53635,299), (7492,378), (38388,355), (53636,451), (53637,418), (37931,427), (7488,296), (738,265), (661,337), (7462,328), (50453,273), (50180,402), (29729,353), (21404,466), (49396,483), (7518,512)] (by decide +kernel)
private theorem r53639 : OptReplay.Span certDb 53639 53640 :=
  OptReplay.advanceRup certDb 53639 [(21378,256), (753,273), (582,353), (48192,291), (32199,283), (42142,315), (53634,322), (7470,402), (606,339), (53635,299), (7492,378), (45036,371), (38388,355), (7518,482), (28486,451), (28559,411), (26495,499), (49396,467), (7541,458), (7522,368), (2608,443), (49274,337), (7500,312), (21404,320), (34562,512)] (by decide +kernel)
private theorem r53640 : OptReplay.Span certDb 53640 53641 :=
  OptReplay.advanceRup certDb 53640 [(7516,346), (21379,306), (53628,331), (42142,315), (163,457), (169,401), (168,425), (7558,464), (1654,505), (2432,449), (33988,385), (21378,256), (53630,416), (2457,441), (2414,481), (53632,395), (53638,280), (446,377), (582,353), (53639,274), (32188,298), (4869,323), (26817,320), (52873,379), (29419,329), (693,289), (34562,313), (44873,361), (7524,506), (7508,458), (14108,418), (7500,442), (23485,451), (22399,402), (2377,491), (2608,483), (16827,512)] (by decide +kernel)
private theorem r53641 : OptReplay.Span certDb 53641 53642 :=
  OptReplay.advanceRup certDb 53641 [(27489,377), (578,353), (29419,329), (693,289), (34562,313), (44873,361), (7500,442), (7520,490), (34250,466), (21868,507), (49468,459), (7524,504), (22418,449), (45760,483), (14124,512)] (by decide +kernel)
private theorem r53642 : OptReplay.Span certDb 53642 53643 :=
  OptReplay.advanceRup certDb 53642 [(371,409), (27380,401), (7546,512)] (by decide +kernel)
private theorem r53643 : OptReplay.Span certDb 53643 53644 :=
  OptReplay.advanceRup certDb 53643 [(22418,449), (38863,512)] (by decide +kernel)
private theorem r53644 : OptReplay.Span certDb 53644 53645 :=
  OptReplay.advanceRup certDb 53644 [(33576,449), (53633,512)] (by decide +kernel)
private theorem r53645 : OptReplay.Span certDb 53645 53646 :=
  OptReplay.advanceRup certDb 53645 [(7516,346), (32188,298), (52873,379), (4869,323), (651,339), (42142,315), (53642,385), (21378,256), (53641,321), (53644,504), (22418,449), (7551,416), (7502,450), (1721,465), (27317,426), (28486,483), (34957,419), (27415,467), (14108,288), (7510,336), (35212,353), (38038,329), (38043,280), (14124,458), (5285,313), (39800,443), (7500,512)] (by decide +kernel)
private theorem r53646 : OptReplay.Span certDb 53646 53647 :=
  OptReplay.advanceRup certDb 53646 [(21378,256), (22418,449), (1729,457), (38880,425), (1739,417), (36766,312), (34562,321), (7502,450), (22749,395), (28486,483), (34957,419), (48193,512)] (by decide +kernel)
private theorem r53647 : OptReplay.Span certDb 53647 53648 :=
  OptReplay.advanceRup certDb 53647 [(4869,323), (486,371), (7502,450), (26817,376), (22749,395), (28486,483), (48788,265), (34914,353), (21390,416), (3085,457), (2680,409), (14096,512)] (by decide +kernel)
private theorem r53648 : OptReplay.Span certDb 53648 53649 :=
  OptReplay.advanceRup certDb 53648 [(486,371), (19371,480), (53647,320), (27489,377), (28492,265), (44873,361), (7524,506), (7520,490), (22389,458), (31446,395), (148,483), (34582,416), (3085,457), (2680,409), (14096,512)] (by decide +kernel)
private theorem r53649 : OptReplay.Span certDb 53649 53650 :=
  OptReplay.advanceRup certDb 53649 [(21378,256), (21379,306), (7516,346), (32188,298), (52873,379), (4869,323), (486,371), (53628,331), (48192,291), (32199,283), (41460,395), (21390,352), (48193,418), (53626,281), (14096,264), (34914,377), (7476,410), (38966,361), (7524,506), (7520,490), (22399,402), (23825,512)] (by decide +kernel)
private theorem r53650 : OptReplay.Span certDb 53650 53651 :=
  OptReplay.advanceRup certDb 53650 [(28486,451), (754,281), (48788,377), (7476,410), (7524,506), (28559,403), (22399,512)] (by decide +kernel)
private theorem r53651 : OptReplay.Span certDb 53651 53652 :=
  OptReplay.advanceRup certDb 53651 [(21379,306), (53640,489), (53645,440), (7516,346), (32188,298), (52873,379), (4869,323), (486,371), (53628,331), (48192,291), (32199,283), (21378,256), (53646,505), (7570,464), (53648,448), (277,401), (18582,425), (24984,457), (19320,417), (2962,409), (53649,482), (53650,265), (14096,394), (38552,280), (53631,512)] (by decide +kernel)
private theorem r53652 : OptReplay.Span certDb 53652 53653 :=
  OptReplay.advanceRup certDb 53652 [(486,371), (36766,312), (53647,320), (34562,512)] (by decide +kernel)
private theorem r53653 : OptReplay.Span certDb 53653 53654 :=
  OptReplay.advanceRup certDb 53653 [(40822,289), (33575,329), (7478,418), (7508,458), (49155,395), (14096,264), (36684,361), (4156,369), (7520,490), (7522,498), (24647,512)] (by decide +kernel)
private theorem r53654 : OptReplay.Span certDb 53654 53655 :=
  OptReplay.advanceRup certDb 53654 [(53653,313), (34309,458), (14096,264), (36684,361), (28549,377), (7520,490), (7490,296), (148,483), (40797,353), (21390,512)] (by decide +kernel)
private theorem r53655 : OptReplay.Span certDb 53655 53656 :=
  OptReplay.advanceRup certDb 53655 [(53654,394), (31446,507), (38363,411), (46540,466), (7524,376), (7476,280), (3716,329), (37521,353), (3726,289), (7508,458), (20028,512)] (by decide +kernel)
private theorem r53656 : OptReplay.Span certDb 53656 53657 :=
  OptReplay.advanceRup certDb 53656 [(53640,489), (7516,346), (21379,306), (53628,331), (48192,291), (32199,283), (486,371), (32188,298), (4869,323), (52873,379), (53645,440), (53651,384), (3142,449), (371,409), (362,417), (36066,457), (24071,505), (7550,480), (53652,257), (53655,321), (7502,450), (26817,376), (22749,395), (28486,483), (34957,419), (14096,264), (21390,352), (7478,288), (39048,329), (47319,512)] (by decide +kernel)
private theorem r53657 : OptReplay.Span certDb 53657 53658 :=
  OptReplay.advanceRup certDb 53657 [(35172,361), (677,297), (44772,369), (678,281), (7488,426), (7490,312), (40824,289), (7476,410), (27415,467), (50207,419), (7478,512)] (by decide +kernel)
private theorem r53658 : OptReplay.Span certDb 53658 53659 :=
  OptReplay.advanceRup certDb 53658 [(24647,499), (37270,418), (7522,368), (37931,427), (42794,297), (7488,512)] (by decide +kernel)
private theorem r53659 : OptReplay.Span certDb 53659 53660 :=
  OptReplay.advanceRup certDb 53659 [(46540,466), (41460,482), (693,289), (44873,361), (7520,490), (33475,419), (99,499), (7478,416), (21409,480), (2681,512)] (by decide +kernel)
private theorem r53660 : OptReplay.Span certDb 53660 53661 :=
  OptReplay.advanceRup certDb 53660 [(7478,288), (21390,352), (35212,512)] (by decide +kernel)
private theorem r53661 : OptReplay.Span certDb 53661 53662 :=
  OptReplay.advanceRup certDb 53661 [(7488,426), (14086,418), (37931,512)] (by decide +kernel)
private theorem r53662 : OptReplay.Span certDb 53662 53663 :=
  OptReplay.advanceRup certDb 53662 [(3212,401), (2677,481), (19378,449), (7470,274), (7518,354), (7502,322), (52778,512)] (by decide +kernel)
private theorem r53663 : OptReplay.Span certDb 53663 53664 :=
  OptReplay.advanceRup certDb 53663 [(41460,395), (21380,426), (27415,467), (34250,443), (28597,507), (1233,18), (40660,509), (48259,512)] (by decide +kernel)
private theorem r53664 : OptReplay.Span certDb 53664 53665 :=
  OptReplay.advanceRup certDb 53664 [(53548,253), (53613,188), (5866,512)] (by decide +kernel)
private theorem r53665 : OptReplay.Span certDb 53665 53666 :=
  OptReplay.advanceRup certDb 53665 [(357,385), (337,441), (345,433), (42620,393), (7546,400), (7528,480), (49341,497), (32233,512)] (by decide +kernel)
private theorem r53666 : OptReplay.Span certDb 53666 53667 :=
  OptReplay.advanceRup certDb 53666 [(21791,137), (41746,225), (33729,233), (14006,152), (41747,512)] (by decide +kernel)
private theorem r53667 : OptReplay.Span certDb 53667 53668 :=
  OptReplay.advanceRup certDb 53667 [(16942,507), (22749,395), (27344,498), (27317,426), (28486,483), (34957,419), (45649,410), (22364,443), (31259,58), (41766,467), (48262,491), (27746,91), (1251,82), (1260,106), (38611,115), (36569,75), (36369,512)] (by decide +kernel)
private theorem r53668 : OptReplay.Span certDb 53668 53669 :=
  OptReplay.advanceRup certDb 53668 [(7553,474), (1245,58), (36364,115), (27746,91), (36369,512)] (by decide +kernel)
private theorem r53669 : OptReplay.Span certDb 53669 53670 :=
  OptReplay.advanceRup certDb 53669 [(34564,419), (1260,106), (36569,75), (53668,442), (22942,403), (42742,427), (34006,114), (1242,42), (19387,512)] (by decide +kernel)
private theorem r53670 : OptReplay.Span certDb 53670 53671 :=
  OptReplay.advanceRup certDb 53670 [(53667,451), (16942,507), (53669,490), (100,403), (99,483), (21381,466), (48262,418), (41766,442), (25311,512)] (by decide +kernel)
private theorem r53671 : OptReplay.Span certDb 53671 53672 :=
  OptReplay.advanceRup certDb 53671 [(28492,321), (48788,377), (24653,273), (7524,378), (7470,274), (19959,512)] (by decide +kernel)
private theorem r53672 : OptReplay.Span certDb 53672 53673 :=
  OptReplay.advanceRup certDb 53672 [(477,371), (27313,306), (44269,355), (3510,347), (44553,331), (7518,352), (7516,344), (7508,328), (39287,512)] (by decide +kernel)
private theorem r53673 : OptReplay.Span certDb 53673 53674 :=
  OptReplay.advanceRup certDb 53673 [(21378,258), (36019,377), (34849,379), (40519,307), (29148,323), (21379,304), (7502,320), (31210,512)] (by decide +kernel)
private theorem r53674 : OptReplay.Span certDb 53674 53675 :=
  OptReplay.advanceRup certDb 53674 [(21379,304), (39819,323), (42072,321), (7502,512)] (by decide +kernel)
private theorem r53675 : OptReplay.Span certDb 53675 53676 :=
  OptReplay.advanceRup certDb 53675 [(3638,377), (4130,345), (4116,353), (34306,312), (34795,315), (19969,363), (5283,297), (14116,512)] (by decide +kernel)
private theorem r53676 : OptReplay.Span certDb 53676 53677 :=
  OptReplay.advanceRup certDb 53676 [(5271,315), (4411,363), (14116,512)] (by decide +kernel)
private theorem r53677 : OptReplay.Span certDb 53677 53678 :=
  OptReplay.advanceRup certDb 53677 [(53604,181), (1039,157), (53425,197), (7400,176), (7376,152), (7408,192), (5920,512)] (by decide +kernel)
private theorem r53678 : OptReplay.Span certDb 53678 53679 :=
  OptReplay.advanceRup certDb 53678 [(33729,241), (39271,185), (7438,244), (7404,188), (48965,512)] (by decide +kernel)
private theorem r53679 : OptReplay.Span certDb 53679 53680 :=
  OptReplay.advanceRup certDb 53679 [(48907,244), (5690,512)] (by decide +kernel)
private theorem r53680 : OptReplay.Span certDb 53680 53681 :=
  OptReplay.advanceRup certDb 53680 [(52968,212), (829,245), (870,205), (53664,181), (7438,240), (7400,176), (849,209), (53199,169), (14052,512)] (by decide +kernel)
private theorem r53681 : OptReplay.Span certDb 53681 53682 :=
  OptReplay.advanceRup certDb 53681 [(53004,249), (42507,217), (7421,512)] (by decide +kernel)
private theorem r53682 : OptReplay.Span certDb 53682 53683 :=
  OptReplay.advanceRup certDb 53682 [(50131,248), (972,145), (39802,233), (6141,153), (5515,225), (14022,140), (14006,252), (53548,512)] (by decide +kernel)
private theorem r53683 : OptReplay.Span certDb 53683 53684 :=
  OptReplay.advanceRup certDb 53683 [(50131,248), (34905,225), (14006,152), (5490,241), (947,217), (6139,209), (45603,169), (14052,512)] (by decide +kernel)
private theorem r53684 : OptReplay.Span certDb 53684 53685 :=
  OptReplay.advanceRup certDb 53684 [(53612,173), (7354,148), (50228,229), (1019,157), (1007,189), (7413,204), (7355,252), (49894,165), (50210,512)] (by decide +kernel)
private theorem r53685 : OptReplay.Span certDb 53685 53686 :=
  OptReplay.advanceRup certDb 53685 [(48887,129), (7419,208), (22861,145), (5909,193), (14004,512)] (by decide +kernel)
private theorem r53686 : OptReplay.Span certDb 53686 53687 :=
  OptReplay.advanceRup certDb 53686 [(52059,175), (49853,223), (1243,46), (1255,94), (47637,119), (38291,512)] (by decide +kernel)
private theorem r53687 : OptReplay.Span certDb 53687 53688 :=
  OptReplay.advanceRup certDb 53687 [(50375,151), (818,247), (924,143), (52306,239), (7367,512)] (by decide +kernel)
private theorem r53688 : OptReplay.Span certDb 53688 53689 :=
  OptReplay.advanceRup certDb 53688 [(7419,212), (51508,205), (835,181), (14052,512)] (by decide +kernel)
private theorem r53689 : OptReplay.Span certDb 53689 53690 :=
  OptReplay.advanceRup certDb 53689 [(47592,157), (52968,212), (53083,229), (41773,189), (49941,512)] (by decide +kernel)
private theorem r53690 : OptReplay.Span certDb 53690 53691 :=
  OptReplay.advanceRup certDb 53690 [(7374,180), (48893,197), (42057,245), (46601,220), (37045,215), (40726,86), (47752,247), (1264,118), (49934,222), (45690,191), (43580,63), (1246,512)] (by decide +kernel)
private theorem r53691 : OptReplay.Span certDb 53691 53692 :=
  OptReplay.advanceRup certDb 53691 [(53690,228), (866,512)] (by decide +kernel)
private theorem r53692 : OptReplay.Span certDb 53692 53693 :=
  OptReplay.advanceRup certDb 53692 [(6010,225), (6135,201), (14071,512)] (by decide +kernel)
private theorem r53693 : OptReplay.Span certDb 53693 53694 :=
  OptReplay.advanceRup certDb 53693 [(7376,152), (53692,145), (14030,184), (5907,201), (5892,225), (14071,512)] (by decide +kernel)
private theorem r53694 : OptReplay.Span certDb 53694 53695 :=
  OptReplay.advanceRup certDb 53694 [(47440,244), (835,512)] (by decide +kernel)
private theorem r53695 : OptReplay.Span certDb 53695 53696 :=
  OptReplay.advanceRup certDb 53695 [(50132,193), (47525,161), (7383,184), (36568,153), (52001,512)] (by decide +kernel)
private theorem r53696 : OptReplay.Span certDb 53696 53697 :=
  OptReplay.advanceRup certDb 53696 [(53689,141), (47592,157), (47770,173), (47069,149), (47589,253), (7415,204), (7416,206), (5863,213), (47070,165), (53691,188), (5868,512)] (by decide +kernel)
private theorem r53697 : OptReplay.Span certDb 53697 53698 :=
  OptReplay.advanceRup certDb 53697 [(45001,255), (49928,175), (45814,151), (915,223), (40725,247), (7443,382), (7370,278), (49832,512)] (by decide +kernel)
private theorem r53698 : OptReplay.Span certDb 53698 53699 :=
  OptReplay.advanceRup certDb 53698 [(48823,143), (40422,167), (51754,512)] (by decide +kernel)
private theorem r53699 : OptReplay.Span certDb 53699 53700 :=
  OptReplay.advanceRup certDb 53699 [(870,141), (5647,245), (14022,512)] (by decide +kernel)
private theorem r53700 : OptReplay.Span certDb 53700 53701 :=
  OptReplay.advanceRup certDb 53700 [(1041,145), (1042,137), (7361,240), (914,225), (7415,204), (41748,185), (5861,189), (7404,512)] (by decide +kernel)
private theorem r53701 : OptReplay.Span certDb 53701 53702 :=
  OptReplay.advanceRup certDb 53701 [(46690,493), (27583,413), (7376,156), (44745,252), (792,512)] (by decide +kernel)
private theorem r53702 : OptReplay.Span certDb 53702 53703 :=
  OptReplay.advanceRup certDb 53702 [(792,253), (5690,213), (14079,512)] (by decide +kernel)
private theorem r53703 : OptReplay.Span certDb 53703 53704 :=
  OptReplay.advanceRup certDb 53703 [(664,287), (40745,263), (5093,295), (507,367), (48335,512)] (by decide +kernel)
private theorem r53704 : OptReplay.Span certDb 53704 53705 :=
  OptReplay.advanceRup certDb 53704 [(44102,359), (34704,319), (7431,230), (7405,190), (46163,247), (52530,512)] (by decide +kernel)
private theorem r53705 : OptReplay.Span certDb 53705 53706 :=
  OptReplay.advanceRup certDb 53705 [(52530,246), (43577,512)] (by decide +kernel)
private theorem r53706 : OptReplay.Span certDb 53706 53707 :=
  OptReplay.advanceRup certDb 53706 [(696,295), (38458,287), (34704,263), (4242,367), (48335,512)] (by decide +kernel)
private theorem r53707 : OptReplay.Span certDb 53707 53708 :=
  OptReplay.advanceRup certDb 53707 [(1021,177), (842,241), (5897,225), (7382,512)] (by decide +kernel)
private theorem r53708 : OptReplay.Span certDb 53708 53709 :=
  OptReplay.advanceRup certDb 53708 [(33076,165), (39858,512)] (by decide +kernel)
private theorem r53709 : OptReplay.Span certDb 53709 53710 :=
  OptReplay.advanceRup certDb 53709 [(47012,149), (7369,400), (14022,140), (19094,441), (26481,449), (53574,197), (44163,189), (14039,512)] (by decide +kernel)
private theorem r53710 : OptReplay.Span certDb 53710 53711 :=
  OptReplay.advanceRup certDb 53710 [(870,205), (53664,181), (14052,512)] (by decide +kernel)
private theorem r53711 : OptReplay.Span certDb 53711 53712 :=
  OptReplay.advanceRup certDb 53711 [(958,205), (48893,237), (44828,156), (6125,512)] (by decide +kernel)
private theorem r53712 : OptReplay.Span certDb 53712 53713 :=
  OptReplay.advanceRup certDb 53712 [(34006,499), (27344,451), (26607,475), (34250,466), (156,403), (49468,459), (25785,483), (1254,90), (19828,59), (1233,18), (1248,74), (1257,98), (48709,3), (32313,35), (26580,512)] (by decide +kernel)
private theorem r53713 : OptReplay.Span certDb 53713 53714 :=
  OptReplay.advanceRup certDb 53713 [(34006,499), (27344,451), (87,397), (40361,509), (53712,491), (7540,402), (28552,467), (1251,82), (45588,507), (19932,459), (32613,419), (1248,74), (1239,34), (27863,59), (37905,91), (34681,11), (53157,27), (49862,123), (38861,512)] (by decide +kernel)
private theorem r53714 : OptReplay.Span certDb 53714 53715 :=
  OptReplay.advanceRup certDb 53714 [(40361,509), (39024,461), (23508,469), (34006,499), (53713,394), (31446,507), (38363,411), (41460,482), (46595,403), (46540,466), (53597,459), (1233,18), (1248,74), (40685,27), (36076,107), (41803,83), (52776,475), (8903,122), (25667,98), (1254,90), (6389,512)] (by decide +kernel)
private theorem r53715 : OptReplay.Span certDb 53715 53716 :=
  OptReplay.advanceRup certDb 53715 [(23508,469), (53714,114), (22634,474), (232,451), (26607,491), (26809,459), (234,419), (52862,482), (26877,410), (34672,512)] (by decide +kernel)
private theorem r53716 : OptReplay.Span certDb 53716 53717 :=
  OptReplay.advanceRup certDb 53716 [(40361,509), (52855,83), (47019,74), (48478,18), (50041,512)] (by decide +kernel)
private theorem r53717 : OptReplay.Span certDb 53717 53718 :=
  OptReplay.advanceRup certDb 53717 [(1251,466), (7329,122), (52776,483), (47654,99), (1257,512)] (by decide +kernel)
private theorem r53718 : OptReplay.Span certDb 53718 53719 :=
  OptReplay.advanceRup certDb 53718 [(607,347), (565,355), (3481,371), (3586,315), (39134,283), (26742,512)] (by decide +kernel)
private theorem r53719 : OptReplay.Span certDb 53719 53720 :=
  OptReplay.advanceRup certDb 53719 [(19513,322), (28708,512)] (by decide +kernel)
private theorem r53720 : OptReplay.Span certDb 53720 53721 :=
  OptReplay.advanceRup certDb 53720 [(21382,482), (45649,451), (674,331), (571,355), (52455,458), (14123,320), (24205,419), (7478,288), (5054,337), (26790,369), (34256,512)] (by decide +kernel)
private theorem r53721 : OptReplay.Span certDb 53721 53722 :=
  OptReplay.advanceRup certDb 53721 [(115,481), (38704,449), (27310,409), (44058,291), (18291,472), (118,417), (2058,457), (21382,482), (53720,283), (7476,280), (26742,354), (36606,289), (678,329), (565,331), (7478,418), (7508,458), (24205,512)] (by decide +kernel)
private theorem r53722 : OptReplay.Span certDb 53722 53723 :=
  OptReplay.advanceRup certDb 53722 [(28551,467), (37976,426), (32645,419), (39800,443), (7478,288), (16812,296), (736,512)] (by decide +kernel)
private theorem r53723 : OptReplay.Span certDb 53723 53724 :=
  OptReplay.advanceRup certDb 53723 [(38704,449), (27310,409), (115,481), (26662,322), (53721,410), (38363,395), (44058,291), (7524,378), (34797,275), (18291,472), (118,417), (2058,457), (23727,441), (36418,425), (26742,354), (23638,299), (565,331), (4661,315), (53722,459), (7508,328), (29417,321), (678,281), (53657,353), (7449,512)] (by decide +kernel)
private theorem r53724 : OptReplay.Span certDb 53724 53725 :=
  OptReplay.advanceRup certDb 53724 [(115,481), (38704,449), (27310,409), (7524,378), (25294,339), (18291,472), (118,417), (2058,457), (23727,441), (36418,425), (26662,322), (44058,291), (53721,410), (38363,395), (53723,282), (426,315), (674,331), (23703,371), (45426,299), (571,355), (53722,459), (52455,450), (27317,426), (28486,483), (34957,419), (52756,512)] (by decide +kernel)
private theorem r53725 : OptReplay.Span certDb 53725 53726 :=
  OptReplay.advanceRup certDb 53725 [(7524,378), (53724,267), (49317,323), (30236,283), (20431,355), (26742,512)] (by decide +kernel)
private theorem r53726 : OptReplay.Span certDb 53726 53727 :=
  OptReplay.advanceRup certDb 53726 [(24023,339), (20431,355), (7502,450), (28486,483), (34957,419), (7518,352), (7478,290), (723,299), (708,315), (20057,512)] (by decide +kernel)
private theorem r53727 : OptReplay.Span certDb 53727 53728 :=
  OptReplay.advanceRup certDb 53727 [(7524,378), (3582,339), (5146,331), (733,299), (23805,275), (23563,315), (20473,363), (14123,450), (7470,402), (16812,442), (27344,498), (22942,512)] (by decide +kernel)
private theorem r53728 : OptReplay.Span certDb 53728 53729 :=
  OptReplay.advanceRup certDb 53728 [(7524,378), (49317,266), (53727,291), (7478,418), (34957,451), (14123,330), (672,283), (671,299), (23815,275), (7476,410), (7488,426), (7470,402), (3211,512)] (by decide +kernel)
private theorem r53729 : OptReplay.Span certDb 53729 53730 :=
  OptReplay.advanceRup certDb 53729 [(25749,505), (7524,378), (47322,465), (18291,472), (45741,384), (118,417), (2058,457), (2062,409), (2060,441), (36794,425), (23590,449), (123,401), (115,481), (25752,305), (28492,321), (754,281), (24653,273), (742,289), (738,297), (7471,312), (53726,322), (49317,266), (53728,354), (526,363), (568,291), (49438,275), (49445,410), (4661,315), (3553,299), (7478,418), (7470,402), (2057,499), (25320,443), (16812,512)] (by decide +kernel)
private theorem r53730 : OptReplay.Span certDb 53730 53731 :=
  OptReplay.advanceRup certDb 53730 [(25749,505), (7524,378), (47322,465), (18291,472), (45741,384), (2062,409), (115,481), (53729,257), (25294,339), (53725,362), (44269,355), (20058,283), (26742,512)] (by decide +kernel)
private theorem r53731 : OptReplay.Span certDb 53731 53732 :=
  OptReplay.advanceRup certDb 53731 [(28426,419), (32679,459), (7478,288), (7508,328), (31926,512)] (by decide +kernel)
private theorem r53732 : OptReplay.Span certDb 53732 53733 :=
  OptReplay.advanceRup certDb 53732 [(671,307), (47655,355), (47324,371), (7481,512)] (by decide +kernel)
private theorem r53733 : OptReplay.Span certDb 53733 53734 :=
  OptReplay.advanceRup certDb 53733 [(44184,400), (23194,512)] (by decide +kernel)
private theorem r53734 : OptReplay.Span certDb 53734 53735 :=
  OptReplay.advanceRup certDb 53734 [(31447,115), (224,477), (22948,492), (31581,396), (2322,512)] (by decide +kernel)
private theorem r53735 : OptReplay.Span certDb 53735 53736 :=
  OptReplay.advanceRup certDb 53735 [(357,425), (7400,432), (14060,464), (31809,512)] (by decide +kernel)
private theorem r53736 : OptReplay.Span certDb 53736 53737 :=
  OptReplay.advanceRup certDb 53736 [(5707,217), (5719,161), (49071,512)] (by decide +kernel)
private theorem r53737 : OptReplay.Span certDb 53737 53738 :=
  OptReplay.advanceRup certDb 53737 [(2458,441), (49091,497), (41778,405), (362,393), (34786,493), (17098,477), (43681,421), (53736,233), (14022,144), (5770,161), (5745,217), (49071,512)] (by decide +kernel)
private theorem r53738 : OptReplay.Span certDb 53738 53739 :=
  OptReplay.advanceRup certDb 53738 [(2458,441), (49091,497), (7438,240), (41778,405), (362,393), (5762,145), (939,217), (5761,161), (879,233), (14022,492), (24597,477), (2274,413), (34571,421), (49071,512)] (by decide +kernel)
private theorem r53739 : OptReplay.Span certDb 53739 53740 :=
  OptReplay.advanceRup certDb 53739 [(24824,509), (41778,405), (1233,18), (50194,389), (48114,461), (22399,507), (49552,493), (18404,429), (221,477), (52048,421), (47052,59), (1239,34), (31447,115), (49005,43), (22948,443), (1263,498), (1242,426), (21383,410), (48202,491), (36870,459), (40576,483), (31588,474), (22465,450), (47053,512)] (by decide +kernel)
private theorem r53740 : OptReplay.Span certDb 53740 53741 :=
  OptReplay.advanceRup certDb 53740 [(4697,257), (25226,377), (21388,512)] (by decide +kernel)
private theorem r53741 : OptReplay.Span certDb 53741 53742 :=
  OptReplay.advanceRup certDb 53741 [(671,299), (565,323), (17734,347), (29321,291), (7482,512)] (by decide +kernel)
private theorem r53742 : OptReplay.Span certDb 53742 53743 :=
  OptReplay.advanceRup certDb 53742 [(854,145), (843,233), (14022,512)] (by decide +kernel)
private theorem r53743 : OptReplay.Span certDb 53743 53744 :=
  OptReplay.advanceRup certDb 53743 [(7434,232), (52922,500), (31284,460), (45711,421), (801,249), (886,137), (14002,160), (5725,241), (5895,225), (5926,145), (43987,217), (7430,484), (45717,469), (37478,405), (2575,429), (19786,477), (16669,148), (7426,220), (48374,512)] (by decide +kernel)
private theorem r53744 : OptReplay.Span certDb 53744 53745 :=
  OptReplay.advanceRup certDb 53744 [(48893,237), (7434,232), (52922,500), (53743,169), (7390,428), (1958,405), (1908,485), (44143,413), (49345,477), (7430,224), (7376,152), (5886,217), (5897,145), (841,241), (5892,185), (44225,137), (7426,220), (16669,148), (6068,512)] (by decide +kernel)
private theorem r53745 : OptReplay.Span certDb 53745 53746 :=
  OptReplay.advanceRup certDb 53745 [(52922,500), (53401,229), (53425,180), (53551,252), (48893,237), (53612,173), (53604,133), (49287,157), (53572,165), (7434,232), (53744,396), (352,429), (1962,413), (1912,485), (7376,152), (7430,224), (50162,161), (878,193), (36568,512)] (by decide +kernel)
private theorem r53746 : OptReplay.Span certDb 53746 53747 :=
  OptReplay.advanceRup certDb 53746 [(53664,213), (52968,512)] (by decide +kernel)
private theorem r53747 : OptReplay.Span certDb 53747 53748 :=
  OptReplay.advanceRup certDb 53747 [(46217,477), (352,429), (1953,453), (1424,509), (7390,168), (7408,192), (5918,177), (801,249), (878,225), (39429,240), (52783,209), (5709,217), (53414,512)] (by decide +kernel)
private theorem r53748 : OptReplay.Span certDb 53748 53749 :=
  OptReplay.advanceRup certDb 53748 [(7434,232), (45711,421), (886,137), (14002,160), (5725,241), (5926,145), (40368,193), (16669,404), (7408,452), (306,512)] (by decide +kernel)
private theorem r53749 : OptReplay.Span certDb 53749 53750 :=
  OptReplay.advanceRup certDb 53749 [(52922,500), (53612,173), (53604,133), (53746,237), (7434,232), (53684,212), (47012,149), (49939,228), (51553,253), (903,157), (5960,221), (53747,397), (53748,169), (7390,428), (40786,453), (44143,413), (49345,477), (7408,192), (7376,152), (7426,216), (5903,512)] (by decide +kernel)
private theorem r53750 : OptReplay.Span certDb 53750 53751 :=
  OptReplay.advanceRup certDb 53750 [(52922,500), (7434,232), (53425,197), (321,437), (1958,405), (40786,453), (44143,413), (49345,477), (7400,176), (7408,192), (5718,241), (5920,153), (883,145), (7376,156), (16669,136), (936,221), (50131,248), (48556,129), (7426,216), (47776,512)] (by decide +kernel)
private theorem r53751 : OptReplay.Span certDb 53751 53752 :=
  OptReplay.advanceRup certDb 53751 [(53748,169), (7390,512)] (by decide +kernel)
private theorem r53752 : OptReplay.Span certDb 53752 53753 :=
  OptReplay.advanceRup certDb 53752 [(7434,232), (883,145), (879,201), (938,209), (5496,249), (5903,153), (5707,241), (7392,176), (50131,137), (7376,412), (16669,404), (326,512)] (by decide +kernel)
private theorem r53753 : OptReplay.Span certDb 53753 53754 :=
  OptReplay.advanceRup certDb 53753 [(7434,232), (53752,217), (7426,476), (23624,405), (224,413), (43724,437), (7376,152), (7400,176), (5920,512)] (by decide +kernel)
private theorem r53754 : OptReplay.Span certDb 53754 53755 :=
  OptReplay.advanceRup certDb 53754 [(221,477), (34708,469), (1512,509), (47491,437), (47441,413), (7426,216), (7400,176), (7376,152), (806,249), (52049,128), (6146,209), (14075,512)] (by decide +kernel)
private theorem r53755 : OptReplay.Span certDb 53755 53756 :=
  OptReplay.advanceRup certDb 53755 [(52922,500), (7434,232), (51567,133), (47012,149), (53425,197), (53750,429), (53751,172), (50236,157), (49548,221), (53754,453), (7408,192), (878,225), (53753,168), (5918,177), (7400,436), (39429,240), (23576,477), (5709,217), (7426,512)] (by decide +kernel)
private theorem r53756 : OptReplay.Span certDb 53756 53757 :=
  OptReplay.advanceRup certDb 53756 [(7434,232), (47012,149), (53425,197), (52922,500), (31284,460), (53755,396), (3037,437), (352,429), (1962,413), (1953,453), (7400,176), (7408,192), (5918,169), (5920,153), (7390,172), (7376,156), (50236,512)] (by decide +kernel)
private theorem r53757 : OptReplay.Span certDb 53757 53758 :=
  OptReplay.advanceRup certDb 53757 [(882,185), (879,201), (970,209), (996,161), (36581,153), (53535,176), (7376,412), (5718,241), (1962,501), (7438,512)] (by decide +kernel)
private theorem r53758 : OptReplay.Span certDb 53758 53759 :=
  OptReplay.advanceRup certDb 53758 [(7434,232), (49939,228), (53399,133), (53574,197), (47012,149), (962,181), (50236,157), (49548,221), (53756,389), (7346,128), (53757,193), (7408,452), (221,477), (1953,501), (3116,413), (7426,216), (7438,240), (7376,152), (5710,512)] (by decide +kernel)
private theorem r53759 : OptReplay.Span certDb 53759 53760 :=
  OptReplay.advanceRup certDb 53759 [(3118,389), (1953,501), (3114,429), (7346,128), (7438,240), (7390,168), (842,145), (843,137), (41532,153), (880,201), (40122,512)] (by decide +kernel)
private theorem r53760 : OptReplay.Span certDb 53760 53761 :=
  OptReplay.advanceRup certDb 53760 [(51567,180), (53604,512)] (by decide +kernel)
private theorem r53761 : OptReplay.Span certDb 53761 53762 :=
  OptReplay.advanceRup certDb 53761 [(882,185), (7346,128), (970,209), (996,161), (53535,176), (5918,169), (5718,241), (7390,428), (7438,500), (47492,512)] (by decide +kernel)
private theorem r53762 : OptReplay.Span certDb 53762 53763 :=
  OptReplay.advanceRup certDb 53762 [(27696,385), (121,497), (34723,425), (1653,489), (7434,232), (53760,133), (53759,453), (1679,481), (1722,409), (1724,393), (62,473), (277,449), (280,433), (878,225), (53761,388), (52922,500), (53745,197), (53749,181), (1912,485), (53545,253), (53756,213), (7430,228), (53747,220), (38839,512)] (by decide +kernel)
private theorem r53763 : OptReplay.Span certDb 53763 53764 :=
  OptReplay.advanceRup certDb 53763 [(1962,413), (1959,429), (7376,152), (7390,168), (41532,241), (1029,161), (5904,217), (41910,512)] (by decide +kernel)
private theorem r53764 : OptReplay.Span certDb 53764 53765 :=
  OptReplay.advanceRup certDb 53764 [(1653,489), (7434,232), (1679,481), (1718,441), (1722,409), (1724,393), (34723,425), (62,473), (53760,133), (121,497), (277,449), (27696,385), (280,433), (53759,453), (53762,193), (7408,196), (53401,229), (53425,180), (53551,252), (53745,389), (49287,157), (53572,165), (7346,128), (53763,501), (7438,240), (795,249), (841,225), (34376,161), (41532,153), (7376,412), (323,437), (33,509), (3163,429), (3167,421), (53354,168), (16685,176), (45005,512)] (by decide +kernel)
private theorem r53765 : OptReplay.Span certDb 53765 53766 :=
  OptReplay.advanceRup certDb 53765 [(53757,193), (7408,452), (1953,501), (3116,413), (7438,240), (7376,152), (41532,512)] (by decide +kernel)
private theorem r53766 : OptReplay.Span certDb 53766 53767 :=
  OptReplay.advanceRup certDb 53766 [(1653,489), (7434,232), (1722,409), (1724,393), (34723,425), (62,473), (53760,133), (121,497), (277,449), (27696,385), (280,433), (53764,172), (53612,181), (53758,213), (53425,197), (7354,148), (1037,157), (53765,129), (7346,388), (52922,500), (3162,437), (368,413), (1956,453), (7400,176), (7376,152), (7408,192), (5920,512)] (by decide +kernel)
private theorem r53767 : OptReplay.Span certDb 53767 53768 :=
  OptReplay.advanceRup certDb 53767 [(52922,500), (7434,232), (45711,421), (878,225), (5920,177), (5505,249), (5903,217), (7400,436), (37476,429), (23576,477), (1401,509), (14054,168), (14039,160), (39429,240), (5725,512)] (by decide +kernel)
private theorem r53768 : OptReplay.Span certDb 53768 53769 :=
  OptReplay.advanceRup certDb 53768 [(52922,500), (31284,460), (7434,232), (53767,193), (7408,452), (1405,509), (40786,429), (47491,437), (32820,145), (7400,176), (7349,208), (5507,249), (971,169), (14054,512)] (by decide +kernel)
private theorem r53769 : OptReplay.Span certDb 53769 53770 :=
  OptReplay.advanceRup certDb 53769 [(52922,500), (7434,232), (7408,452), (36060,405), (221,477), (47491,437), (7400,176), (38542,217), (1021,145), (45609,137), (5724,241), (53398,245), (7426,220), (16669,148), (43563,512)] (by decide +kernel)
private theorem r53770 : OptReplay.Span certDb 53770 53771 :=
  OptReplay.advanceRup certDb 53770 [(52922,500), (7434,232), (53545,253), (7355,228), (53769,192), (5920,177), (5903,217), (7400,436), (23576,477), (7426,220), (834,245), (930,205), (53756,213), (50025,512)] (by decide +kernel)
private theorem r53771 : OptReplay.Span certDb 53771 53772 :=
  OptReplay.advanceRup certDb 53771 [(5921,193), (45609,177), (7408,452), (7400,436), (47491,512)] (by decide +kernel)
private theorem r53772 : OptReplay.Span certDb 53772 53773 :=
  OptReplay.advanceRup certDb 53772 [(53770,156), (982,205), (1037,149), (7413,228), (7354,212), (5663,245), (53756,512)] (by decide +kernel)
private theorem r53773 : OptReplay.Span certDb 53773 53774 :=
  OptReplay.advanceRup certDb 53773 [(7434,232), (53768,188), (53771,137), (7359,140), (53772,512)] (by decide +kernel)
private theorem r53774 : OptReplay.Span certDb 53774 53775 :=
  OptReplay.advanceRup certDb 53774 [(41729,444), (982,205), (1037,149), (7413,228), (7354,212), (5663,245), (53756,512)] (by decide +kernel)
private theorem r53775 : OptReplay.Span certDb 53775 53776 :=
  OptReplay.advanceRup certDb 53775 [(45711,421), (44143,429), (224,477), (47040,453), (323,437), (7408,192), (7400,176), (5918,169), (5919,161), (52049,217), (7390,172), (53422,512)] (by decide +kernel)
private theorem r53776 : OptReplay.Span certDb 53776 53777 :=
  OptReplay.advanceRup certDb 53776 [(1039,133), (53774,512)] (by decide +kernel)
private theorem r53777 : OptReplay.Span certDb 53777 53778 :=
  OptReplay.advanceRup certDb 53777 [(27696,385), (36854,441), (7434,232), (40238,409), (41729,444), (52922,500), (121,497), (277,449), (280,433), (62,473), (34723,425), (1679,481), (53776,157), (7376,412), (44143,429), (326,405), (47040,453), (323,437), (1941,469), (33,509), (20414,485), (53775,128), (7408,192), (7400,176), (970,209), (878,225), (883,145), (5918,169), (5718,241), (48556,137), (7430,228), (7390,172), (53553,249), (53084,189), (14054,512)] (by decide +kernel)
private theorem r53778 : OptReplay.Span certDb 53778 53779 :=
  OptReplay.advanceRup certDb 53778 [(53545,253), (41729,444), (52922,500), (45711,421), (44143,429), (224,477), (47040,453), (323,437), (1941,469), (33,509), (7408,192), (7400,176), (7442,248), (5918,169), (5909,209), (5919,161), (5496,217), (14052,204), (7380,164), (14039,188), (45504,512)] (by decide +kernel)
private theorem r53779 : OptReplay.Span certDb 53779 53780 :=
  OptReplay.advanceRup certDb 53779 [(5920,177), (5505,249), (7400,436), (7442,508), (1401,512)] (by decide +kernel)
private theorem r53780 : OptReplay.Span certDb 53780 53781 :=
  OptReplay.advanceRup certDb 53780 [(41729,444), (52922,500), (31284,460), (53779,193), (7408,452), (1405,509), (47491,437), (7442,248), (7400,176), (5507,512)] (by decide +kernel)
private theorem r53781 : OptReplay.Span certDb 53781 53782 :=
  OptReplay.advanceRup certDb 53781 [(41729,444), (52922,500), (45711,421), (1405,509), (47491,437), (183,485), (7442,248), (53162,512)] (by decide +kernel)
private theorem r53782 : OptReplay.Span certDb 53782 53783 :=
  OptReplay.advanceRup certDb 53782 [(45711,421), (1039,133), (982,205), (1037,149), (7413,228), (7354,212), (53595,165), (5663,245), (7380,160), (53781,453), (7408,192), (878,225), (996,129), (5504,249), (7350,512)] (by decide +kernel)
private theorem r53783 : OptReplay.Span certDb 53783 53784 :=
  OptReplay.advanceRup certDb 53783 [(53425,197), (53545,253), (7434,232), (40238,409), (41729,444), (121,497), (277,449), (27696,385), (280,433), (45711,421), (7528,480), (53780,153), (2648,417), (2640,457), (53782,157), (7376,412), (44143,429), (47040,453), (323,437), (53778,440), (7408,192), (7400,176), (2965,425), (5918,169), (5919,161), (7390,172), (7380,164), (1025,512)] (by decide +kernel)
private theorem r53784 : OptReplay.Span certDb 53784 53785 :=
  OptReplay.advanceRup certDb 53784 [(53783,504), (1718,441), (1724,393), (34723,425), (62,473), (53425,197), (7434,232), (40238,409), (41729,444), (121,497), (277,449), (27696,385), (280,433), (53760,133), (53766,397), (53777,152), (39282,129), (53773,512)] (by decide +kernel)
private theorem r53785 : OptReplay.Span certDb 53785 53786 :=
  OptReplay.advanceRup certDb 53785 [(5920,177), (5903,217), (7400,436), (7426,476), (23576,512)] (by decide +kernel)
private theorem r53786 : OptReplay.Span certDb 53786 53787 :=
  OptReplay.advanceRup certDb 53786 [(280,433), (27696,385), (277,449), (121,497), (40238,409), (53425,197), (53783,504), (1724,393), (62,473), (34723,425), (53776,157), (53777,396), (7376,412), (368,512)] (by decide +kernel)
private theorem r53787 : OptReplay.Span certDb 53787 53788 :=
  OptReplay.advanceRup certDb 53787 [(53786,152), (53783,504), (62,473), (7434,232), (52922,500), (280,433), (53784,244), (53785,220), (834,512)] (by decide +kernel)
private theorem r53788 : OptReplay.Span certDb 53788 53789 :=
  OptReplay.advanceRup certDb 53788 [(7434,232), (40238,409), (41729,444), (52922,500), (121,497), (277,449), (27696,385), (280,433), (45711,421), (53425,197), (53783,504), (62,473), (34723,425), (1724,393), (1718,441), (1679,481), (53776,157), (53786,152), (53771,137), (53787,193), (7408,452), (36060,405), (3118,397), (1405,509), (40786,429), (262,469), (47491,437), (183,485), (7400,176), (5507,249), (1021,145), (912,225), (5724,241), (7430,228), (53083,133), (53773,128), (36878,216), (6146,209), (44702,161), (5904,169), (14002,172), (14054,188), (53084,512)] (by decide +kernel)
private theorem r53789 : OptReplay.Span certDb 53789 53790 :=
  OptReplay.advanceRup certDb 53789 [(7408,452), (53771,137), (3118,397), (7359,512)] (by decide +kernel)
private theorem r53790 : OptReplay.Span certDb 53790 53791 :=
  OptReplay.advanceRup certDb 53790 [(7434,232), (41729,444), (52922,500), (31284,460), (1042,129), (1040,145), (886,169), (45609,177), (47468,249), (7349,208), (7400,436), (45928,185), (37476,429), (1401,509), (180,485), (44225,225), (14054,188), (7390,172), (7430,228), (5984,512)] (by decide +kernel)
private theorem r53791 : OptReplay.Span certDb 53791 53792 :=
  OptReplay.advanceRup certDb 53791 [(53788,141), (7434,232), (41729,444), (52922,500), (277,449), (280,433), (34723,425), (1724,393), (1718,441), (1679,481), (53789,196), (53790,137), (7359,396), (3162,437), (352,429), (1424,509), (1912,485), (7400,176), (5507,249), (912,225), (5724,241), (7430,228), (53567,172), (5984,189), (14054,168), (971,209), (44220,512)] (by decide +kernel)
private theorem r53792 : OptReplay.Span certDb 53792 53793 :=
  OptReplay.advanceRup certDb 53792 [(7434,232), (41729,444), (52922,500), (3162,437), (352,429), (1424,509), (7400,176), (5507,249), (912,225), (5724,241), (7442,252), (49282,189), (14054,168), (971,209), (44220,512)] (by decide +kernel)
private theorem r53793 : OptReplay.Span certDb 53793 53794 :=
  OptReplay.advanceRup certDb 53793 [(53791,505), (53788,141), (7434,232), (41729,444), (52922,500), (31284,460), (277,449), (27696,385), (280,433), (36854,441), (53789,196), (53792,397), (7359,136), (1042,129), (886,169), (45609,177), (47468,249), (7400,436), (37476,429), (1401,509), (14054,188), (7442,252), (49282,512)] (by decide +kernel)
private theorem r53794 : OptReplay.Span certDb 53794 53795 :=
  OptReplay.advanceRup certDb 53794 [(1260,106), (52922,500), (41729,444), (31284,460), (1401,509), (93,469), (37476,429), (34512,467), (40692,395), (38359,402), (1251,82), (40847,459), (43080,123), (32663,43), (8888,512)] (by decide +kernel)
private theorem r53795 : OptReplay.Span certDb 53795 53796 :=
  OptReplay.advanceRup certDb 53795 [(52922,500), (41729,444), (31284,460), (1401,509), (93,469), (23576,477), (37476,429), (1260,106), (53794,442), (234,475), (34005,42), (1254,90), (24048,512)] (by decide +kernel)
private theorem r53796 : OptReplay.Span certDb 53796 53797 :=
  OptReplay.advanceRup certDb 53796 [(234,475), (2377,459), (156,403), (2342,483), (24895,115), (1254,90), (1233,18), (1257,98), (18532,75), (17962,27), (24048,107), (24047,67), (18534,123), (25326,82), (38351,512)] (by decide +kernel)
private theorem r53797 : OptReplay.Span certDb 53797 53798 :=
  OptReplay.advanceRup certDb 53797 [(789,213), (44743,181), (53545,141), (44738,205), (7366,156), (38859,165), (783,237), (50134,244), (5412,149), (791,189), (1252,86), (52659,207), (44740,512)] (by decide +kernel)
private theorem r53798 : OptReplay.Span certDb 53798 53799 :=
  OptReplay.advanceRup certDb 53798 [(31451,397), (40120,405), (1950,501), (7542,512)] (by decide +kernel)
private theorem r53799 : OptReplay.Span certDb 53799 53800 :=
  OptReplay.advanceRup certDb 53799 [(2453,449), (2459,441), (7551,512)] (by decide +kernel)
private theorem r53800 : OptReplay.Span certDb 53800 53801 :=
  OptReplay.advanceRup certDb 53800 [(182,453), (2577,445), (14047,512)] (by decide +kernel)
private theorem r53801 : OptReplay.Span certDb 53801 53802 :=
  OptReplay.advanceRup certDb 53801 [(46560,95), (1080,111), (1090,39), (35075,127), (46556,71), (7300,512)] (by decide +kernel)
private theorem r53802 : OptReplay.Span certDb 53802 53803 :=
  OptReplay.advanceRup certDb 53802 [(50733,256), (24790,512)] (by decide +kernel)
private theorem r53803 : OptReplay.Span certDb 53803 53804 :=
  OptReplay.advanceRup certDb 53803 [(46540,395), (7510,464), (35658,489), (277,401), (7520,360), (42274,328), (41666,512)] (by decide +kernel)
private theorem r53804 : OptReplay.Span certDb 53804 53805 :=
  OptReplay.advanceRup certDb 53804 [(46540,395), (38893,448), (53803,336), (49274,369), (658,321), (5061,313), (40838,512)] (by decide +kernel)
private theorem r53805 : OptReplay.Span certDb 53805 53806 :=
  OptReplay.advanceRup certDb 53805 [(738,265), (7462,328), (7516,474), (50453,273), (2809,403), (7470,512)] (by decide +kernel)
private theorem r53806 : OptReplay.Span certDb 53806 53807 :=
  OptReplay.advanceRup certDb 53806 [(27415,467), (50207,512)] (by decide +kernel)
private theorem r53807 : OptReplay.Span certDb 53807 53808 :=
  OptReplay.advanceRup certDb 53807 [(445,377), (738,265), (4925,345), (5283,273), (39862,368), (53805,472), (24300,353), (7470,402), (40732,481), (2622,483), (7518,512)] (by decide +kernel)
private theorem r53808 : OptReplay.Span certDb 53808 53809 :=
  OptReplay.advanceRup certDb 53808 [(22399,507), (7524,504), (1718,465), (1631,497), (14087,384), (24071,512)] (by decide +kernel)
private theorem r53809 : OptReplay.Span certDb 53809 53810 :=
  OptReplay.advanceRup certDb 53809 [(2100,497), (23726,512)] (by decide +kernel)
private theorem r53810 : OptReplay.Span certDb 53810 53811 :=
  OptReplay.advanceRup certDb 53810 [(53612,181), (875,237), (7400,436), (7434,492), (50221,512)] (by decide +kernel)
private theorem r53811 : OptReplay.Span certDb 53811 53812 :=
  OptReplay.advanceRup certDb 53811 [(36413,212), (5960,512)] (by decide +kernel)
private theorem r53812 : OptReplay.Span certDb 53812 53813 :=
  OptReplay.advanceRup certDb 53812 [(935,165), (936,157), (930,205), (834,245), (7386,180), (53582,252), (53746,237), (36480,118), (51553,213), (5453,149), (52083,207), (52081,79), (1249,512)] (by decide +kernel)
private theorem r53813 : OptReplay.Span certDb 53813 53814 :=
  OptReplay.advanceRup certDb 53813 [(2366,403), (2336,483), (1233,18), (1257,98), (46099,11), (24607,512)] (by decide +kernel)
private theorem r53814 : OptReplay.Span certDb 53814 53815 :=
  OptReplay.advanceRup certDb 53814 [(1254,474), (234,443), (38358,499), (53813,491), (34512,467), (38359,402), (34818,411), (1251,82), (1236,26), (44179,123), (49157,99), (31996,42), (1257,482), (44219,11), (17742,512)] (by decide +kernel)
private theorem r53815 : OptReplay.Span certDb 53815 53816 :=
  OptReplay.advanceRup certDb 53815 [(49360,484), (49138,83), (45717,469), (1251,512)] (by decide +kernel)
private theorem r53816 : OptReplay.Span certDb 53816 53817 :=
  OptReplay.advanceRup certDb 53816 [(31771,283), (40611,512)] (by decide +kernel)
private theorem r53817 : OptReplay.Span certDb 53817 53818 :=
  OptReplay.advanceRup certDb 53817 [(46308,467), (45723,451), (7567,458), (46542,418), (49881,506), (38362,427), (53815,499), (52913,42), (16942,509), (50193,469), (234,443), (2809,411), (1251,82), (48288,58), (1181,51), (1178,75), (23629,10), (41936,27), (37646,512)] (by decide +kernel)
private theorem r53818 : OptReplay.Span certDb 53818 53819 :=
  OptReplay.advanceRup certDb 53818 [(4868,283), (4869,275), (53816,363), (53635,512)] (by decide +kernel)
private theorem r53819 : OptReplay.Span certDb 53819 53820 :=
  OptReplay.advanceRup certDb 53819 [(7365,148), (47058,133), (7353,172), (14045,176), (53158,249), (6201,193), (1020,169), (49183,137), (14054,188), (5988,157), (5963,205), (14016,512)] (by decide +kernel)
private theorem r53820 : OptReplay.Span certDb 53820 53821 :=
  OptReplay.advanceRup certDb 53820 [(53819,164), (933,189), (5964,205), (5968,157), (40736,193), (14016,136), (1042,129), (53618,232), (47468,249), (1028,169), (14054,512)] (by decide +kernel)
private theorem r53821 : OptReplay.Span certDb 53821 53822 :=
  OptReplay.advanceRup certDb 53821 [(7365,148), (53820,153), (7376,156), (5993,165), (14045,176), (53158,249), (39215,129), (7350,512)] (by decide +kernel)
private theorem r53822 : OptReplay.Span certDb 53822 53823 :=
  OptReplay.advanceRup certDb 53822 [(7365,148), (47012,213), (7419,208), (53821,161), (7380,164), (5964,205), (5968,157), (7376,152), (14016,136), (45827,201), (6141,193), (53622,233), (7410,512)] (by decide +kernel)
private theorem r53823 : OptReplay.Span certDb 53823 53824 :=
  OptReplay.advanceRup certDb 53823 [(53822,244), (5658,189), (5659,157), (831,165), (5656,205), (7376,152), (14016,136), (7380,160), (53618,232), (51530,249), (1028,169), (14054,512)] (by decide +kernel)
private theorem r53824 : OptReplay.Span certDb 53824 53825 :=
  OptReplay.advanceRup certDb 53824 [(53823,236), (5832,157), (5831,165), (827,245), (866,205), (7376,152), (14016,136), (7380,160), (14045,176), (40736,193), (49183,512)] (by decide +kernel)
private theorem r53825 : OptReplay.Span certDb 53825 53826 :=
  OptReplay.advanceRup certDb 53825 [(5829,213), (5832,157), (5831,165), (827,245), (7419,208), (7376,152), (14045,176), (6080,512)] (by decide +kernel)
private theorem r53826 : OptReplay.Span certDb 53826 53827 :=
  OptReplay.advanceRup certDb 53826 [(831,165), (42045,213), (32948,149), (7380,160), (7419,208), (7369,144), (6083,512)] (by decide +kernel)
private theorem r53827 : OptReplay.Span certDb 53827 53828 :=
  OptReplay.advanceRup certDb 53827 [(846,241), (937,201), (5900,233), (21809,512)] (by decide +kernel)
private theorem r53828 : OptReplay.Span certDb 53828 53829 :=
  OptReplay.advanceRup certDb 53828 [(14075,248), (7438,240), (52921,512)] (by decide +kernel)
private theorem r53829 : OptReplay.Span certDb 53829 53830 :=
  OptReplay.advanceRup certDb 53829 [(7438,240), (14045,176), (852,512)] (by decide +kernel)
private theorem r53830 : OptReplay.Span certDb 53830 53831 :=
  OptReplay.advanceRup certDb 53830 [(983,177), (5765,241), (7382,512)] (by decide +kernel)
private theorem r53831 : OptReplay.Span certDb 53831 53832 :=
  OptReplay.advanceRup certDb 53831 [(53827,209), (5532,249), (5745,241), (43670,512)] (by decide +kernel)
private theorem r53832 : OptReplay.Span certDb 53832 53833 :=
  OptReplay.advanceRup certDb 53832 [(53830,201), (53831,193), (7410,232), (5924,177), (5906,153), (49936,512)] (by decide +kernel)
private theorem r53833 : OptReplay.Span certDb 53833 53834 :=
  OptReplay.advanceRup certDb 53833 [(200,481), (929,157), (45711,389), (36565,441), (7404,188), (5963,229), (7430,484), (13997,508), (24488,512)] (by decide +kernel)
private theorem r53834 : OptReplay.Span certDb 53834 53835 :=
  OptReplay.advanceRup certDb 53834 [(926,213), (930,141), (278,465), (7419,468), (53833,408), (371,393), (35181,441), (24397,505), (7359,396), (7404,188), (35383,509), (787,253), (7442,512)] (by decide +kernel)
private theorem r53835 : OptReplay.Span certDb 53835 53836 :=
  OptReplay.advanceRup certDb 53835 [(45662,87), (1252,214), (49928,175), (52983,39), (1243,46), (20166,512)] (by decide +kernel)
private theorem r53836 : OptReplay.Span certDb 53836 53837 :=
  OptReplay.advanceRup certDb 53836 [(5852,237), (926,213), (6061,173), (1243,174), (49928,215), (1252,86), (45662,127), (6062,149), (1234,150), (34390,244), (5963,229), (6060,181), (933,165), (929,157), (930,141), (51804,207), (33923,190), (51779,222), (51792,512)] (by decide +kernel)
private theorem r53837 : OptReplay.Span certDb 53837 53838 :=
  OptReplay.advanceRup certDb 53837 [(48788,377), (28492,321), (754,281), (7524,504), (7502,448), (7476,408), (1715,512)] (by decide +kernel)
private theorem r53838 : OptReplay.Span certDb 53838 53839 :=
  OptReplay.advanceRup certDb 53838 [(974,145), (970,193), (7369,400), (7408,448), (277,512)] (by decide +kernel)
private theorem r53839 : OptReplay.Span certDb 53839 53840 :=
  OptReplay.advanceRup certDb 53839 [(102,499), (23230,491), (40637,512)] (by decide +kernel)
private theorem r53840 : OptReplay.Span certDb 53840 53841 :=
  OptReplay.advanceRup certDb 53840 [(53551,141), (50157,181), (6164,173), (52598,512)] (by decide +kernel)
private theorem r53841 : OptReplay.Span certDb 53841 53842 :=
  OptReplay.advanceRup certDb 53841 [(26233,428), (26230,512)] (by decide +kernel)
private theorem r53842 : OptReplay.Span certDb 53842 53843 :=
  OptReplay.advanceRup certDb 53842 [(52235,123), (50454,35), (7345,126), (7296,38), (46259,512)] (by decide +kernel)
private theorem r53843 : OptReplay.Span certDb 53843 53844 :=
  OptReplay.advanceRup certDb 53843 [(50041,19), (52553,26), (7269,66), (48810,35), (6446,123), (7296,38), (7345,126), (37475,512)] (by decide +kernel)
private theorem r53844 : OptReplay.Span certDb 53844 53845 :=
  OptReplay.advanceRup certDb 53844 [(682,263), (720,287), (17728,512)] (by decide +kernel)
private theorem r53845 : OptReplay.Span certDb 53845 53846 :=
  OptReplay.advanceRup certDb 53845 [(1100,51), (1063,123), (26022,75), (7345,126), (7324,78), (48800,87), (13981,46), (49464,39), (20166,512)] (by decide +kernel)
private theorem r53846 : OptReplay.Span certDb 53846 53847 :=
  OptReplay.advanceRup certDb 53846 [(49464,39), (7296,34), (20166,127), (47164,123), (7345,512)] (by decide +kernel)
private theorem r53847 : OptReplay.Span certDb 53847 53848 :=
  OptReplay.advanceRup certDb 53847 [(7278,14), (7280,26), (6316,63), (1208,59), (7315,512)] (by decide +kernel)
private theorem r53848 : OptReplay.Span certDb 53848 53849 :=
  OptReplay.advanceRup certDb 53848 [(41423,418), (48766,512)] (by decide +kernel)
private theorem r53849 : OptReplay.Span certDb 53849 53850 :=
  OptReplay.advanceRup certDb 53849 [(27344,451), (1263,500), (86,493), (1260,490), (156,443), (53609,507), (53848,411), (45655,467), (21382,482), (1236,412), (37976,426), (51650,509), (46570,512)] (by decide +kernel)
private theorem r53850 : OptReplay.Span certDb 53850 53851 :=
  OptReplay.advanceRup certDb 53850 [(41778,469), (1178,43), (34678,3), (39265,107), (48762,389), (7268,10), (47089,58), (41936,27), (37905,91), (53849,498), (100,491), (1260,492), (48452,413), (41935,501), (49772,437), (50149,477), (36963,512)] (by decide +kernel)
private theorem r53851 : OptReplay.Span certDb 53851 53852 :=
  OptReplay.advanceRup certDb 53851 [(22399,507), (41778,469), (48762,389), (34006,443), (34578,491), (1260,492), (7561,426), (48452,413), (49772,437), (26251,512)] (by decide +kernel)
private theorem r53852 : OptReplay.Span certDb 53852 53853 :=
  OptReplay.advanceRup certDb 53852 [(1178,43), (49100,19), (34678,3), (7268,10), (47089,58), (41936,27), (38742,445), (1177,51), (7297,98), (39265,107), (37905,91), (53850,403), (53851,499), (27344,451), (1263,500), (21381,466), (86,493), (36060,453), (27415,427), (1242,428), (46861,476), (1949,461), (44214,412), (34473,512)] (by decide +kernel)
private theorem r53853 : OptReplay.Span certDb 53853 53854 :=
  OptReplay.advanceRup certDb 53853 [(47012,213), (828,245), (876,141), (49343,157), (40718,181), (1252,214), (1264,246), (44205,512)] (by decide +kernel)
private theorem r53854 : OptReplay.Span certDb 53854 53855 :=
  OptReplay.advanceRup certDb 53854 [(37191,220), (52983,172), (38989,189), (49548,213), (5858,157), (47090,229), (869,205), (37041,512)] (by decide +kernel)
private theorem r53855 : OptReplay.Span certDb 53855 53856 :=
  OptReplay.advanceRup certDb 53855 [(49548,173), (832,245), (5829,229), (1243,174), (1264,246), (1258,230), (5594,512)] (by decide +kernel)
private theorem r53856 : OptReplay.Span certDb 53856 53857 :=
  OptReplay.advanceRup certDb 53856 [(53853,149), (53854,215), (1252,212), (53855,221), (1255,222), (53705,207), (38779,512)] (by decide +kernel)
private theorem r53857 : OptReplay.Span certDb 53857 53858 :=
  OptReplay.advanceRup certDb 53857 [(40102,119), (44248,31), (49401,7), (24308,55), (53853,149), (42189,71), (37018,111), (6878,103), (45001,255), (49928,175), (52983,172), (50442,151), (7399,238), (41280,158), (49110,247), (1264,244), (49215,512)] (by decide +kernel)
private theorem r53858 : OptReplay.Span certDb 53858 53859 :=
  OptReplay.advanceRup certDb 53858 [(40102,119), (49275,255), (49224,214), (41279,230), (49928,175), (50442,151), (49050,247), (1243,172), (41280,190), (35984,220), (1264,244), (47521,142), (38836,167), (49035,149), (48980,512)] (by decide +kernel)
private theorem r53859 : OptReplay.Span certDb 53859 53860 :=
  OptReplay.advanceRup certDb 53859 [(1237,156), (41329,199), (53858,206), (35889,151), (40795,215), (41285,512)] (by decide +kernel)
private theorem r53860 : OptReplay.Span certDb 53860 53861 :=
  OptReplay.advanceRup certDb 53860 [(1178,43), (49100,19), (53852,405), (1233,402), (1177,51), (7297,98), (37905,91), (47627,467), (37976,426), (52886,512)] (by decide +kernel)
private theorem r53861 : OptReplay.Span certDb 53861 53862 :=
  OptReplay.advanceRup certDb 53861 [(742,289), (24790,345), (25752,305), (7480,312), (7427,216), (41271,176), (48451,329), (5530,201), (7416,512)] (by decide +kernel)
private theorem r53862 : OptReplay.Span certDb 53862 53863 :=
  OptReplay.advanceRup certDb 53862 [(805,185), (41921,176), (7404,440), (44779,145), (312,401), (7369,512)] (by decide +kernel)
private theorem r53863 : OptReplay.Span certDb 53863 53864 :=
  OptReplay.advanceRup certDb 53863 [(49043,233), (44681,512)] (by decide +kernel)
private theorem r53864 : OptReplay.Span certDb 53864 53865 :=
  OptReplay.advanceRup certDb 53864 [(50442,151), (818,223), (49110,148), (51591,191), (42318,196), (1255,220), (34211,512)] (by decide +kernel)
private theorem r53865 : OptReplay.Span certDb 53865 53866 :=
  OptReplay.advanceRup certDb 53865 [(41269,174), (38784,247), (5827,151), (38558,512)] (by decide +kernel)
private theorem r53866 : OptReplay.Span certDb 53866 53867 :=
  OptReplay.advanceRup certDb 53866 [(1178,43), (49100,19), (34678,3), (7268,10), (47089,58), (41936,27), (38742,445), (1177,51), (7297,98), (21868,467), (22389,458), (52885,512)] (by decide +kernel)
private theorem r53867 : OptReplay.Span certDb 53867 53868 :=
  OptReplay.advanceRup certDb 53867 [(49106,10), (35790,512)] (by decide +kernel)
private theorem r53868 : OptReplay.Span certDb 53868 53869 :=
  OptReplay.advanceRup certDb 53868 [(48800,127), (1167,71), (7345,122), (7319,66), (31433,512)] (by decide +kernel)
private theorem r53869 : OptReplay.Span certDb 53869 53870 :=
  OptReplay.advanceRup certDb 53869 [(1178,43), (49100,19), (31686,59), (48885,512)] (by decide +kernel)
private theorem r53870 : OptReplay.Span certDb 53870 53871 :=
  OptReplay.advanceRup certDb 53870 [(938,217), (47385,201), (969,145), (798,241), (807,169), (5540,161), (5499,233), (5515,225), (7382,176), (49090,184), (5542,512)] (by decide +kernel)
private theorem r53871 : OptReplay.Span certDb 53871 53872 :=
  OptReplay.advanceRup certDb 53871 [(29417,265), (28524,305), (7360,136), (41271,176), (23959,512)] (by decide +kernel)
private theorem r53872 : OptReplay.Span certDb 53872 53873 :=
  OptReplay.advanceRup certDb 53872 [(997,145), (46831,249), (41589,184), (48447,512)] (by decide +kernel)
private theorem r53873 : OptReplay.Span certDb 53873 53874 :=
  OptReplay.advanceRup certDb 53873 [(7443,376), (51559,137), (48788,265), (7360,512)] (by decide +kernel)
private theorem r53874 : OptReplay.Span certDb 53874 53875 :=
  OptReplay.advanceRup certDb 53874 [(27415,467), (21381,402), (47022,483), (2393,491), (7567,512)] (by decide +kernel)
private theorem r53875 : OptReplay.Span certDb 53875 53876 :=
  OptReplay.advanceRup certDb 53875 [(45001,215), (52059,175), (1252,212), (1243,172), (49548,512)] (by decide +kernel)
private theorem r53876 : OptReplay.Span certDb 53876 53877 :=
  OptReplay.advanceRup certDb 53876 [(7443,376), (50131,177), (35985,305), (41271,512)] (by decide +kernel)
private theorem r53877 : OptReplay.Span certDb 53877 53878 :=
  OptReplay.advanceRup certDb 53877 [(50399,223), (53875,221), (1255,512)] (by decide +kernel)
private theorem r53878 : OptReplay.Span certDb 53878 53879 :=
  OptReplay.advanceRup certDb 53878 [(25752,305), (4117,353), (41268,512)] (by decide +kernel)
private theorem r53879 : OptReplay.Span certDb 53879 53880 :=
  OptReplay.advanceRup certDb 53879 [(24984,449), (1712,393), (7502,450), (7460,394), (22749,512)] (by decide +kernel)
private theorem r53880 : OptReplay.Span certDb 53880 53881 :=
  OptReplay.advanceRup certDb 53880 [(7409,192), (23607,249), (5769,177), (7443,376), (41271,304), (41974,512)] (by decide +kernel)
private theorem r53881 : OptReplay.Span certDb 53881 53882 :=
  OptReplay.advanceRup certDb 53881 [(41271,304), (50133,193), (42072,257), (47470,249), (28524,329), (7443,376), (27347,512)] (by decide +kernel)
private theorem r53882 : OptReplay.Span certDb 53882 53883 :=
  OptReplay.advanceRup certDb 53882 [(23959,201), (38612,185), (7416,328), (7405,312), (33575,512)] (by decide +kernel)
private theorem r53883 : OptReplay.Span certDb 53883 53884 :=
  OptReplay.advanceRup certDb 53883 [(979,181), (49022,153), (53870,512)] (by decide +kernel)
private theorem r53884 : OptReplay.Span certDb 53884 53885 :=
  OptReplay.advanceRup certDb 53884 [(21818,241), (53558,168), (23900,208), (807,512)] (by decide +kernel)
private theorem r53885 : OptReplay.Span certDb 53885 53886 :=
  OptReplay.advanceRup certDb 53885 [(7409,192), (45793,150), (49959,143), (7360,136), (53884,512)] (by decide +kernel)
private theorem r53886 : OptReplay.Span certDb 53886 53887 :=
  OptReplay.advanceRup certDb 53886 [(53885,198), (916,215), (921,167), (47467,151), (1252,212), (1234,148), (47012,512)] (by decide +kernel)
private theorem r53887 : OptReplay.Span certDb 53887 53888 :=
  OptReplay.advanceRup certDb 53887 [(49852,207), (1249,204), (52678,245), (926,213), (1264,246), (1252,214), (49021,512)] (by decide +kernel)
private theorem r53888 : OptReplay.Span certDb 53888 53889 :=
  OptReplay.advanceRup certDb 53888 [(916,215), (921,167), (1252,212), (47467,151), (47012,149), (1234,512)] (by decide +kernel)
private theorem r53889 : OptReplay.Span certDb 53889 53890 :=
  OptReplay.advanceRup certDb 53889 [(50442,215), (34438,207), (51373,512)] (by decide +kernel)
private theorem r53890 : OptReplay.Span certDb 53890 53891 :=
  OptReplay.advanceRup certDb 53890 [(41271,304), (14036,312), (26477,512)] (by decide +kernel)
private theorem r53891 : OptReplay.Span certDb 53891 53892 :=
  OptReplay.advanceRup certDb 53891 [(52852,22), (46591,110), (35467,512)] (by decide +kernel)
private theorem r53892 : OptReplay.Span certDb 53892 53893 :=
  OptReplay.advanceRup certDb 53892 [(7315,62), (13983,46), (45453,512)] (by decide +kernel)
private theorem r53893 : OptReplay.Span certDb 53893 53894 :=
  OptReplay.advanceRup certDb 53893 [(754,281), (742,289), (48788,377), (7476,408), (7478,416), (7524,504), (1736,512)] (by decide +kernel)
private theorem r53894 : OptReplay.Span certDb 53894 53895 :=
  OptReplay.advanceRup certDb 53894 [(2962,465), (3140,441), (40738,457), (7510,336), (7500,312), (7508,328), (31926,512)] (by decide +kernel)
private theorem r53895 : OptReplay.Span certDb 53895 53896 :=
  OptReplay.advanceRup certDb 53895 [(3151,417), (53894,289), (7478,512)] (by decide +kernel)
private theorem r53896 : OptReplay.Span certDb 53896 53897 :=
  OptReplay.advanceRup certDb 53896 [(47083,425), (3085,441), (2949,465), (7500,312), (21391,304), (34562,257), (50195,512)] (by decide +kernel)
private theorem r53897 : OptReplay.Span certDb 53897 53898 :=
  OptReplay.advanceRup certDb 53897 [(52242,115), (43463,19), (49107,107), (48864,512)] (by decide +kernel)
private theorem r53898 : OptReplay.Span certDb 53898 53899 :=
  OptReplay.advanceRup certDb 53898 [(7219,51), (7174,75), (13981,512)] (by decide +kernel)
private theorem r53899 : OptReplay.Span certDb 53899 53900 :=
  OptReplay.advanceRup certDb 53899 [(31433,67), (42095,512)] (by decide +kernel)
private theorem r53900 : OptReplay.Span certDb 53900 53901 :=
  OptReplay.advanceRup certDb 53900 [(19062,63), (50071,512)] (by decide +kernel)
private theorem r53901 : OptReplay.Span certDb 53901 53902 :=
  OptReplay.advanceRup certDb 53901 [(22416,305), (3725,377), (21391,328), (44960,512)] (by decide +kernel)
private theorem r53902 : OptReplay.Span certDb 53902 53903 :=
  OptReplay.advanceRup certDb 53902 [(7488,424), (21386,416), (337,512)] (by decide +kernel)
private theorem r53903 : OptReplay.Span certDb 53903 53904 :=
  OptReplay.advanceRup certDb 53903 [(48788,377), (52827,505), (7524,512)] (by decide +kernel)
private theorem r53904 : OptReplay.Span certDb 53904 53905 :=
  OptReplay.advanceRup certDb 53904 [(738,257), (43470,129), (41299,512)] (by decide +kernel)
private theorem r53905 : OptReplay.Span certDb 53905 53906 :=
  OptReplay.advanceRup certDb 53905 [(25752,305), (41271,176), (7409,192), (48788,377), (7443,248), (53553,136), (38966,361), (53880,241), (996,161), (48556,233), (7439,368), (53878,230), (7435,238), (33717,512)] (by decide +kernel)
private theorem r53906 : OptReplay.Span certDb 53906 53907 :=
  OptReplay.advanceRup certDb 53906 [(5769,177), (23607,249), (41271,304), (7443,376), (35985,512)] (by decide +kernel)
private theorem r53907 : OptReplay.Span certDb 53907 53908 :=
  OptReplay.advanceRup certDb 53907 [(3079,457), (3149,425), (369,409), (7508,328), (7488,296), (14096,344), (32516,512)] (by decide +kernel)
private theorem r53908 : OptReplay.Span certDb 53908 53909 :=
  OptReplay.advanceRup certDb 53908 [(34424,205), (915,207), (1249,512)] (by decide +kernel)
private theorem r53909 : OptReplay.Span certDb 53909 53910 :=
  OptReplay.advanceRup certDb 53909 [(22389,507), (32449,377), (4915,329), (7524,504), (7508,456), (1712,512)] (by decide +kernel)
private theorem r53910 : OptReplay.Span certDb 53910 53911 :=
  OptReplay.advanceRup certDb 53910 [(33588,247), (7425,222), (48533,174), (40422,207), (34425,239), (922,191), (1249,204), (1261,236), (1246,188), (51503,512)] (by decide +kernel)
private theorem r53911 : OptReplay.Span certDb 53911 53912 :=
  OptReplay.advanceRup certDb 53911 [(5540,209), (6202,145), (851,241), (996,129), (36494,272), (7439,368), (4130,512)] (by decide +kernel)
private theorem r53912 : OptReplay.Span certDb 53912 53913 :=
  OptReplay.advanceRup certDb 53912 [(39029,192), (21689,512)] (by decide +kernel)
private theorem r53913 : OptReplay.Span certDb 53913 53914 :=
  OptReplay.advanceRup certDb 53913 [(7439,240), (7461,272), (849,177), (22416,305), (41271,512)] (by decide +kernel)
private theorem r53914 : OptReplay.Span certDb 53914 53915 :=
  OptReplay.advanceRup certDb 53914 [(7360,142), (52927,149), (49959,151), (1234,512)] (by decide +kernel)
private theorem r53915 : OptReplay.Span certDb 53915 53916 :=
  OptReplay.advanceRup certDb 53915 [(53887,221), (53888,223), (1255,512)] (by decide +kernel)
private theorem r53916 : OptReplay.Span certDb 53916 53917 :=
  OptReplay.advanceRup certDb 53916 [(45793,150), (42061,207), (34409,205), (1249,512)] (by decide +kernel)
private theorem r53917 : OptReplay.Span certDb 53917 53918 :=
  OptReplay.advanceRup certDb 53917 [(27426,59), (6648,67), (13973,512)] (by decide +kernel)
private theorem r53918 : OptReplay.Span certDb 53918 53919 :=
  OptReplay.advanceRup certDb 53918 [(26022,75), (27426,59), (7324,78), (7315,62), (44870,512)] (by decide +kernel)
private theorem r53919 : OptReplay.Span certDb 53919 53920 :=
  OptReplay.advanceRup certDb 53919 [(36480,221), (1255,222), (818,247), (50375,151), (1264,244), (48351,204), (52465,512)] (by decide +kernel)
private theorem r53920 : OptReplay.Span certDb 53920 53921 :=
  OptReplay.advanceRup certDb 53920 [(996,161), (39420,169), (40339,512)] (by decide +kernel)
private theorem r53921 : OptReplay.Span certDb 53921 53922 :=
  OptReplay.advanceRup certDb 53921 [(7443,376), (14076,344), (25226,512)] (by decide +kernel)
private theorem r53922 : OptReplay.Span certDb 53922 53923 :=
  OptReplay.advanceRup certDb 53922 [(502,369), (40115,297), (41975,345), (41297,294), (14076,382), (3293,512)] (by decide +kernel)
private theorem r53923 : OptReplay.Span certDb 53923 53924 :=
  OptReplay.advanceRup certDb 53923 [(970,209), (996,161), (882,185), (53535,512)] (by decide +kernel)
private theorem r53924 : OptReplay.Span certDb 53924 53925 :=
  OptReplay.advanceRup certDb 53924 [(23607,249), (34710,263), (4222,311), (3246,383), (38967,351), (52219,377), (7443,512)] (by decide +kernel)
private theorem r53925 : OptReplay.Span certDb 53925 53926 :=
  OptReplay.advanceRup certDb 53925 [(23607,249), (633,311), (4970,303), (48275,383), (38059,351), (7443,376), (52219,512)] (by decide +kernel)
private theorem r53926 : OptReplay.Span certDb 53926 53927 :=
  OptReplay.advanceRup certDb 53926 [(5769,177), (53923,233), (21815,217), (21689,137), (997,145), (996,161), (7360,270), (53924,367), (53925,279), (7370,272), (14026,368), (31091,305), (41271,310), (40762,263), (34911,351), (39249,295), (7427,344), (14040,320), (4121,512)] (by decide +kernel)
private theorem r53927 : OptReplay.Span certDb 53927 53928 :=
  OptReplay.advanceRup certDb 53927 [(7427,344), (36803,305), (40796,321), (41271,310), (14040,294), (4222,367), (37208,383), (32038,512)] (by decide +kernel)
private theorem r53928 : OptReplay.Span certDb 53928 53929 :=
  OptReplay.advanceRup certDb 53928 [(35883,78), (35891,512)] (by decide +kernel)
private theorem r53929 : OptReplay.Span certDb 53929 53930 :=
  OptReplay.advanceRup certDb 53929 [(5849,221), (5866,181), (1255,94), (40445,512)] (by decide +kernel)
private theorem r53930 : OptReplay.Span certDb 53930 53931 :=
  OptReplay.advanceRup certDb 53930 [(42150,94), (50260,512)] (by decide +kernel)
private theorem r53931 : OptReplay.Span certDb 53931 53932 :=
  OptReplay.advanceRup certDb 53931 [(49163,79), (35880,512)] (by decide +kernel)
private theorem r53932 : OptReplay.Span certDb 53932 53933 :=
  OptReplay.advanceRup certDb 53932 [(35876,111), (1046,127), (1081,55), (53928,63), (1246,188), (7309,46), (40667,87), (34845,39), (1252,212), (53931,31), (1237,156), (32668,79), (33087,512)] (by decide +kernel)
private theorem r53933 : OptReplay.Span certDb 53933 53934 :=
  OptReplay.advanceRup certDb 53933 [(5962,221), (37362,126), (1255,94), (40008,512)] (by decide +kernel)
private theorem r53934 : OptReplay.Span certDb 53934 53935 :=
  OptReplay.advanceRup certDb 53934 [(1258,228), (53933,157), (36811,197), (47012,149), (49876,253), (52207,95), (8877,132), (1255,220), (964,173), (34351,237), (53694,181), (33956,205), (41478,189), (36954,512)] (by decide +kernel)
private theorem r53935 : OptReplay.Span certDb 53935 53936 :=
  OptReplay.advanceRup certDb 53935 [(1258,228), (53933,157), (1237,30), (52810,15), (53934,126), (51036,512)] (by decide +kernel)
private theorem r53936 : OptReplay.Span certDb 53936 53937 :=
  OptReplay.advanceRup certDb 53936 [(7425,254), (50224,199), (41285,150), (35876,111), (35490,159), (763,231), (52059,175), (53932,103), (35889,79), (49400,7), (7321,70), (40336,23), (53935,213), (1252,86), (34619,95), (6538,63), (44981,221), (1255,512)] (by decide +kernel)
private theorem r53937 : OptReplay.Span certDb 53937 53938 :=
  OptReplay.advanceRup certDb 53937 [(7425,254), (50224,199), (41285,150), (35876,111), (35490,159), (763,231), (52059,175), (35889,79), (7321,70), (41509,95), (34277,31), (35359,512)] (by decide +kernel)
private theorem r53938 : OptReplay.Span certDb 53938 53939 :=
  OptReplay.advanceRup certDb 53938 [(48877,15), (40336,23), (7281,512)] (by decide +kernel)
private theorem r53939 : OptReplay.Span certDb 53939 53940 :=
  OptReplay.advanceRup certDb 53939 [(49955,7), (7425,254), (52059,175), (48310,95), (7272,86), (39471,31), (35359,512)] (by decide +kernel)
private theorem r53940 : OptReplay.Span certDb 53940 53941 :=
  OptReplay.advanceRup certDb 53940 [(7470,402), (7369,404), (46595,395), (41778,469), (1251,466), (21868,507), (27415,427), (50358,27), (46308,490), (19967,459), (49396,483), (21380,418), (156,443), (100,499), (2357,475), (21382,410), (47627,90), (50136,75), (44651,123), (43492,11), (43593,99), (48924,115), (7270,2), (31519,508), (48480,106), (28588,43), (1263,500), (21534,58), (25771,512)] (by decide +kernel)
private theorem r53941 : OptReplay.Span certDb 53941 53942 :=
  OptReplay.advanceRup certDb 53941 [(21868,507), (27415,427), (46308,490), (19967,459), (49396,483), (37733,475), (156,443), (21382,410), (47627,90), (50136,75), (44651,123), (48924,115), (44496,67), (7324,330), (7345,378), (7342,370), (7319,322), (3481,512)] (by decide +kernel)
private theorem r53942 : OptReplay.Span certDb 53942 53943 :=
  OptReplay.advanceRup certDb 53942 [(7267,2), (38290,338), (37808,67), (7319,322), (38303,267), (52884,282), (23801,371), (13954,512)] (by decide +kernel)
private theorem r53943 : OptReplay.Span certDb 53943 53944 :=
  OptReplay.advanceRup certDb 53943 [(53942,258), (25125,267), (38969,371), (13954,512)] (by decide +kernel)
private theorem r53944 : OptReplay.Span certDb 53944 53945 :=
  OptReplay.advanceRup certDb 53944 [(7342,114), (52243,512)] (by decide +kernel)
private theorem r53945 : OptReplay.Span certDb 53945 53946 :=
  OptReplay.advanceRup certDb 53945 [(53944,370), (43511,379), (3977,323), (7345,122), (7319,66), (52203,2), (37808,512)] (by decide +kernel)
private theorem r53946 : OptReplay.Span certDb 53946 53947 :=
  OptReplay.advanceRup certDb 53946 [(48709,3), (44670,291), (50768,42), (7296,34), (49005,512)] (by decide +kernel)
private theorem r53947 : OptReplay.Span certDb 53947 53948 :=
  OptReplay.advanceRup certDb 53947 [(46560,15), (7342,114), (52244,123), (52247,512)] (by decide +kernel)
private theorem r53948 : OptReplay.Span certDb 53948 53949 :=
  OptReplay.advanceRup certDb 53948 [(7267,2), (37808,67), (7319,322), (13944,338), (53947,370), (23137,298), (414,379), (3994,355), (22783,282), (23802,291), (4387,363), (7345,122), (53842,114), (7339,106), (26333,512)] (by decide +kernel)
private theorem r53949 : OptReplay.Span certDb 53949 53950 :=
  OptReplay.advanceRup certDb 53949 [(38774,307), (3489,379), (3977,363), (7312,50), (7345,122), (7339,106), (35076,512)] (by decide +kernel)
private theorem r53950 : OptReplay.Span certDb 53950 53951 :=
  OptReplay.advanceRup certDb 53950 [(7319,322), (53949,371), (7342,114), (52250,123), (31072,306), (7345,378), (37338,331), (48603,42), (44533,363), (7324,74), (1120,107), (7339,512)] (by decide +kernel)
private theorem r53951 : OptReplay.Span certDb 53951 53952 :=
  OptReplay.advanceRup certDb 53951 [(53950,66), (37808,3), (46560,15), (7342,114), (52250,123), (7345,378), (49133,11), (52240,27), (7270,98), (43593,91), (27424,43), (49118,512)] (by decide +kernel)
private theorem r53952 : OptReplay.Span certDb 53952 53953 :=
  OptReplay.advanceRup certDb 53952 [(53949,323), (37808,3), (7345,378), (45008,267), (3501,291), (43511,363), (42395,42), (7296,34), (7339,106), (6830,512)] (by decide +kernel)
private theorem r53953 : OptReplay.Span certDb 53953 53954 :=
  OptReplay.advanceRup certDb 53953 [(39539,87), (7300,94), (46560,15), (53948,258), (53950,66), (37808,3), (53951,370), (53952,122), (31433,83), (52203,35), (52234,11), (52202,43), (7268,512)] (by decide +kernel)
private theorem r53954 : OptReplay.Span certDb 53954 53955 :=
  OptReplay.advanceRup certDb 53954 [(48709,3), (7267,258), (53946,323), (7319,66), (43463,123), (53952,512)] (by decide +kernel)
private theorem r53955 : OptReplay.Span certDb 53955 53956 :=
  OptReplay.advanceRup certDb 53955 [(7468,374), (52770,311), (18403,359), (41271,304), (36803,345), (7427,350), (583,335), (584,327), (7507,512)] (by decide +kernel)
private theorem r53956 : OptReplay.Span certDb 53956 53957 :=
  OptReplay.advanceRup certDb 53956 [(49163,31), (24483,87), (1237,156), (1252,212), (5690,512)] (by decide +kernel)
private theorem r53957 : OptReplay.Span certDb 53957 53958 :=
  OptReplay.advanceRup certDb 53957 [(7342,114), (50041,75), (23356,59), (7324,330), (7315,314), (36522,512)] (by decide +kernel)
private theorem r53958 : OptReplay.Span certDb 53958 53959 :=
  OptReplay.advanceRup certDb 53958 [(42251,323), (488,275), (46246,512)] (by decide +kernel)
private theorem r53959 : OptReplay.Span certDb 53959 53960 :=
  OptReplay.advanceRup certDb 53959 [(7300,94), (46560,15), (48709,3), (7267,258), (53957,370), (53958,267), (7278,10), (46240,43), (46099,34), (50768,323), (7226,67), (7319,512)] (by decide +kernel)
private theorem r53960 : OptReplay.Span certDb 53960 53961 :=
  OptReplay.advanceRup certDb 53960 [(37808,67), (7319,322), (645,339), (607,347), (7512,378), (7315,58), (527,363), (7342,114), (7300,94), (46560,15), (7278,266), (5146,291), (23676,275), (16569,106), (39267,35), (38302,99), (35078,51), (23669,74), (16596,90), (48605,512)] (by decide +kernel)
private theorem r53961 : OptReplay.Span certDb 53961 53962 :=
  OptReplay.advanceRup certDb 53961 [(37808,67), (7319,322), (36525,315), (527,363), (53960,10), (46240,43), (23488,123), (13979,512)] (by decide +kernel)
private theorem r53962 : OptReplay.Span certDb 53962 53963 :=
  OptReplay.advanceRup certDb 53962 [(7278,266), (25076,275), (32596,347), (23106,299), (38693,339), (7491,306), (42096,378), (709,315), (48751,59), (7315,512)] (by decide +kernel)
private theorem r53963 : OptReplay.Span certDb 53963 53964 :=
  OptReplay.advanceRup certDb 53963 [(44651,123), (32485,43), (13979,512)] (by decide +kernel)
private theorem r53964 : OptReplay.Span certDb 53964 53965 :=
  OptReplay.advanceRup certDb 53964 [(37808,67), (23488,123), (7319,322), (7345,378), (3481,512)] (by decide +kernel)
private theorem r53965 : OptReplay.Span certDb 53965 53966 :=
  OptReplay.advanceRup certDb 53965 [(7267,258), (50768,323), (35766,267), (42395,512)] (by decide +kernel)
private theorem r53966 : OptReplay.Span certDb 53966 53967 :=
  OptReplay.advanceRup certDb 53966 [(41928,259), (7267,2), (37808,67), (7319,322), (13944,338), (52952,355), (23618,512)] (by decide +kernel)
private theorem r53967 : OptReplay.Span certDb 53967 53968 :=
  OptReplay.advanceRup certDb 53967 [(46240,43), (1192,27), (6662,67), (52553,2), (7319,322), (23488,123), (7345,378), (49136,267), (48603,307), (43317,339), (37735,259), (13944,512)] (by decide +kernel)
private theorem r53968 : OptReplay.Span certDb 53968 53969 :=
  OptReplay.advanceRup certDb 53968 [(37808,67), (7278,266), (44533,363), (49136,122), (16569,106), (35800,512)] (by decide +kernel)
private theorem r53969 : OptReplay.Span certDb 53969 53970 :=
  OptReplay.advanceRup certDb 53969 [(37808,67), (7319,322), (7278,266), (53968,379), (19551,363), (7345,122), (16569,106), (35800,512)] (by decide +kernel)
private theorem r53970 : OptReplay.Span certDb 53970 53971 :=
  OptReplay.advanceRup certDb 53970 [(24629,339), (690,259), (13944,512)] (by decide +kernel)
private theorem r53971 : OptReplay.Span certDb 53971 53972 :=
  OptReplay.advanceRup certDb 53971 [(7342,114), (37808,67), (7319,322), (53970,275), (53969,42), (1076,123), (6601,107), (7345,378), (16569,362), (44533,512)] (by decide +kernel)
private theorem r53972 : OptReplay.Span certDb 53972 53973 :=
  OptReplay.advanceRup certDb 53972 [(34619,95), (6538,63), (44981,221), (1255,512)] (by decide +kernel)
private theorem r53973 : OptReplay.Span certDb 53973 53974 :=
  OptReplay.advanceRup certDb 53973 [(52893,31), (1047,95), (40779,47), (41831,512)] (by decide +kernel)
private theorem r53974 : OptReplay.Span certDb 53974 53975 :=
  OptReplay.advanceRup certDb 53974 [(4866,347), (44120,307), (7333,90), (7312,50), (43598,512)] (by decide +kernel)
private theorem r53975 : OptReplay.Span certDb 53975 53976 :=
  OptReplay.advanceRup certDb 53975 [(24540,267), (47018,283), (53974,331), (7324,74), (7464,346), (1191,43), (36741,299), (48467,291), (13938,512)] (by decide +kernel)
private theorem r53976 : OptReplay.Span certDb 53976 53977 :=
  OptReplay.advanceRup certDb 53976 [(48709,19), (7286,274), (37808,67), (37827,259), (40528,512)] (by decide +kernel)
private theorem r53977 : OptReplay.Span certDb 53977 53978 :=
  OptReplay.advanceRup certDb 53977 [(43593,91), (38400,114), (1061,123), (7333,346), (7345,378), (3569,512)] (by decide +kernel)
private theorem r53978 : OptReplay.Span certDb 53978 53979 :=
  OptReplay.advanceRup certDb 53978 [(26481,449), (52910,427), (7502,450), (27317,512)] (by decide +kernel)
private theorem r53979 : OptReplay.Span certDb 53979 53980 :=
  OptReplay.advanceRup certDb 53979 [(7470,402), (7369,404), (41778,469), (1251,466), (45776,410), (47628,512)] (by decide +kernel)
private theorem r53980 : OptReplay.Span certDb 53980 53981 :=
  OptReplay.advanceRup certDb 53980 [(26479,458), (23491,512)] (by decide +kernel)
private theorem r53981 : OptReplay.Span certDb 53981 53982 :=
  OptReplay.advanceRup certDb 53981 [(32916,362), (525,512)] (by decide +kernel)
private theorem r53982 : OptReplay.Span certDb 53982 53983 :=
  OptReplay.advanceRup certDb 53982 [(49005,35), (47149,512)] (by decide +kernel)
private theorem r53983 : OptReplay.Span certDb 53983 53984 :=
  OptReplay.advanceRup certDb 53983 [(45746,7), (47637,39), (51481,23), (52837,55), (52209,512)] (by decide +kernel)
private theorem r53984 : OptReplay.Span certDb 53984 53985 :=
  OptReplay.advanceRup certDb 53984 [(4026,347), (53977,99), (22544,355), (7336,512)] (by decide +kernel)
private theorem r53985 : OptReplay.Span certDb 53985 53986 :=
  OptReplay.advanceRup certDb 53985 [(39203,99), (7336,354), (412,379), (7345,122), (44651,91), (35800,107), (50513,512)] (by decide +kernel)
private theorem r53986 : OptReplay.Span certDb 53986 53987 :=
  OptReplay.advanceRup certDb 53986 [(7336,98), (48414,91), (23487,11), (1068,123), (39203,51), (7333,346), (7345,378), (7312,306), (48441,330), (4885,291), (24174,512)] (by decide +kernel)
private theorem r53987 : OptReplay.Span certDb 53987 53988 :=
  OptReplay.advanceRup certDb 53987 [(48414,91), (1068,123), (39203,51), (7333,346), (7345,378), (7312,306), (38388,512)] (by decide +kernel)
private theorem r53988 : OptReplay.Span certDb 53988 53989 :=
  OptReplay.advanceRup certDb 53988 [(44651,91), (35800,107), (50513,512)] (by decide +kernel)
private theorem r53989 : OptReplay.Span certDb 53989 53990 :=
  OptReplay.advanceRup certDb 53989 [(52054,166), (50224,199), (5340,239), (42847,231), (769,191), (50937,313), (7405,512)] (by decide +kernel)
private theorem r53990 : OptReplay.Span certDb 53990 53991 :=
  OptReplay.advanceRup certDb 53990 [(23548,267), (7278,10), (23488,123), (23487,99), (7345,378), (7336,354), (29086,512)] (by decide +kernel)
private theorem r53991 : OptReplay.Span certDb 53991 53992 :=
  OptReplay.advanceRup certDb 53991 [(53990,306), (4869,347), (49438,355), (7333,90), (7336,98), (48414,512)] (by decide +kernel)
private theorem r53992 : OptReplay.Span certDb 53992 53993 :=
  OptReplay.advanceRup certDb 53992 [(23487,11), (1068,123), (7278,266), (7345,378), (27312,512)] (by decide +kernel)
private theorem r53993 : OptReplay.Span certDb 53993 53994 :=
  OptReplay.advanceRup certDb 53993 [(53992,99), (7336,354), (29321,291), (20431,379), (27308,267), (7345,122), (7278,10), (23488,512)] (by decide +kernel)
private theorem r53994 : OptReplay.Span certDb 53994 53995 :=
  OptReplay.advanceRup certDb 53994 [(27415,427), (19984,459), (27317,451), (7508,456), (7502,448), (24984,512)] (by decide +kernel)
private theorem r53995 : OptReplay.Span certDb 53995 53996 :=
  OptReplay.advanceRup certDb 53995 [(50399,223), (49275,206), (45001,215), (763,231), (35490,159), (764,191), (45880,247), (53937,118), (53972,512)] (by decide +kernel)
private theorem r53996 : OptReplay.Span certDb 53996 53997 :=
  OptReplay.advanceRup certDb 53996 [(48709,19), (44633,91), (52235,114), (37883,58), (37808,67), (35800,107), (37797,35), (41918,443), (51629,83), (23488,11), (1076,43), (53988,51), (41924,507), (7320,74), (1077,27), (34564,490), (35353,427), (102,483), (22829,459), (100,403), (1242,428), (1257,484), (34302,493), (50078,453), (18523,512)] (by decide +kernel)
private theorem r53997 : OptReplay.Span certDb 53997 53998 :=
  OptReplay.advanceRup certDb 53997 [(438,377), (616,329), (36761,305), (21378,384), (21379,432), (25081,512)] (by decide +kernel)
private theorem r53998 : OptReplay.Span certDb 53998 53999 :=
  OptReplay.advanceRup certDb 53998 [(854,137), (42789,360), (7360,264), (38966,512)] (by decide +kernel)
private theorem r53999 : OptReplay.Span certDb 53999 54000 :=
  OptReplay.advanceRup certDb 53999 [(49275,206), (5326,159), (50400,512)] (by decide +kernel)
private theorem r54000 : OptReplay.Span certDb 54000 54001 :=
  OptReplay.advanceRup certDb 54000 [(36624,321), (45001,215), (41495,143), (50224,199), (681,327), (554,359), (3765,375), (4229,335), (7409,192), (7439,240), (53998,512)] (by decide +kernel)
private theorem r54001 : OptReplay.Span certDb 54001 54002 :=
  OptReplay.advanceRup certDb 54001 [(1148,79), (53983,512)] (by decide +kernel)
private theorem r54002 : OptReplay.Span certDb 54002 54003 :=
  OptReplay.advanceRup certDb 54002 [(51036,127), (48709,19), (37808,67), (44651,123), (48414,99), (44255,11), (7345,378), (7278,266), (51194,338), (5039,291), (43324,512)] (by decide +kernel)
private theorem r54003 : OptReplay.Span certDb 54003 54004 :=
  OptReplay.advanceRup certDb 54003 [(52806,15), (51036,127), (52059,175), (45001,215), (1170,87), (39253,103), (24439,79), (44284,111), (39588,63), (42086,55), (50063,512)] (by decide +kernel)
private theorem r54004 : OptReplay.Span certDb 54004 54005 :=
  OptReplay.advanceRup certDb 54004 [(552,359), (4785,287), (47656,512)] (by decide +kernel)
private theorem r54005 : OptReplay.Span certDb 54005 54006 :=
  OptReplay.advanceRup certDb 54005 [(40581,200), (5742,512)] (by decide +kernel)
private theorem r54006 : OptReplay.Span certDb 54006 54007 :=
  OptReplay.advanceRup certDb 54006 [(1086,55), (6539,39), (37404,512)] (by decide +kernel)
private theorem r54007 : OptReplay.Span certDb 54007 54008 :=
  OptReplay.advanceRup certDb 54007 [(1077,27), (1068,99), (13946,512)] (by decide +kernel)
private theorem r54008 : OptReplay.Span certDb 54008 54009 :=
  OptReplay.advanceRup certDb 54008 [(7278,10), (7450,298), (39263,107), (4349,363), (7339,512)] (by decide +kernel)
private theorem r54009 : OptReplay.Span certDb 54009 54010 :=
  OptReplay.advanceRup certDb 54009 [(3530,363), (3570,347), (7339,106), (7333,90), (52842,512)] (by decide +kernel)
private theorem r54010 : OptReplay.Span certDb 54010 54011 :=
  OptReplay.advanceRup certDb 54010 [(44642,322), (44646,512)] (by decide +kernel)
private theorem r54011 : OptReplay.Span certDb 54011 54012 :=
  OptReplay.advanceRup certDb 54011 [(7339,106), (6771,91), (7333,346), (54010,512)] (by decide +kernel)
private theorem r54012 : OptReplay.Span certDb 54012 54013 :=
  OptReplay.advanceRup certDb 54012 [(20120,115), (35313,512)] (by decide +kernel)
private theorem r54013 : OptReplay.Span certDb 54013 54014 :=
  OptReplay.advanceRup certDb 54013 [(7267,2), (7450,266), (48709,19), (32170,275), (7286,512)] (by decide +kernel)
private theorem r54014 : OptReplay.Span certDb 54014 54015 :=
  OptReplay.advanceRup certDb 54014 [(7298,90), (7315,62), (40816,50), (44870,79), (41471,119), (7324,74), (7342,114), (44650,512)] (by decide +kernel)
private theorem r54015 : OptReplay.Span certDb 54015 54016 :=
  OptReplay.advanceRup certDb 54015 [(589,327), (54004,512)] (by decide +kernel)
private theorem r54016 : OptReplay.Span certDb 54016 54017 :=
  OptReplay.advanceRup certDb 54016 [(46560,95), (7300,62), (45066,31), (25334,7), (38662,102), (35467,111), (19062,127), (42044,119), (6883,79), (23557,47), (42059,190), (6903,55), (40516,255), (47699,159), (41279,230), (1237,156), (47700,247), (1264,244), (47701,206), (36486,239), (5948,167), (40418,175), (48852,143), (41292,512)] (by decide +kernel)
private theorem r54017 : OptReplay.Span certDb 54017 54018 :=
  OptReplay.advanceRup certDb 54017 [(41267,166), (17280,172), (17270,205), (1249,206), (49854,223), (45814,215), (53939,158), (47105,512)] (by decide +kernel)
private theorem r54018 : OptReplay.Span certDb 54018 54019 :=
  OptReplay.advanceRup certDb 54018 [(45640,191), (7300,62), (46450,156), (43539,149), (1234,150), (46383,231), (54017,246), (814,239), (33770,204), (1261,236), (17617,512)] (by decide +kernel)
private theorem r54019 : OptReplay.Span certDb 54019 54020 :=
  OptReplay.advanceRup certDb 54019 [(4026,275), (50173,323), (13939,512)] (by decide +kernel)
private theorem r54020 : OptReplay.Span certDb 54020 54021 :=
  OptReplay.advanceRup certDb 54020 [(3569,275), (3561,323), (13939,512)] (by decide +kernel)
private theorem r54021 : OptReplay.Span certDb 54021 54022 :=
  OptReplay.advanceRup certDb 54021 [(5747,185), (5709,233), (7405,312), (7435,360), (714,305), (34673,257), (544,273), (41299,128), (7370,144), (21816,512)] (by decide +kernel)
private theorem r54022 : OptReplay.Span certDb 54022 54023 :=
  OptReplay.advanceRup certDb 54022 [(46163,231), (47054,225), (53532,353), (7431,512)] (by decide +kernel)
private theorem r54023 : OptReplay.Span certDb 54023 54024 :=
  OptReplay.advanceRup certDb 54023 [(21816,145), (48526,153), (797,249), (847,161), (46163,231), (45880,239), (54022,200), (5706,233), (5726,225), (7435,360), (7431,352), (433,512)] (by decide +kernel)
private theorem r54024 : OptReplay.Span certDb 54024 54025 :=
  OptReplay.advanceRup certDb 54024 [(21816,145), (7370,272), (54023,377), (40834,257), (48403,512)] (by decide +kernel)
private theorem r54025 : OptReplay.Span certDb 54025 54026 :=
  OptReplay.advanceRup certDb 54025 [(45880,239), (848,137), (847,161), (7381,288), (54024,129), (7348,168), (41299,256), (5709,233), (54021,368), (7435,360), (4092,512)] (by decide +kernel)
private theorem r54026 : OptReplay.Span certDb 54026 54027 :=
  OptReplay.advanceRup certDb 54026 [(7381,288), (742,265), (35212,353), (41268,304), (5318,273), (499,369), (714,313), (7370,144), (7405,184), (885,233), (21786,137), (16666,512)] (by decide +kernel)
private theorem r54027 : OptReplay.Span certDb 54027 54028 :=
  OptReplay.advanceRup certDb 54027 [(54026,160), (6090,201), (1014,185), (5537,249), (1028,137), (6099,153), (7405,312), (43987,233), (7435,360), (544,273), (38966,265), (14028,344), (16666,368), (4073,512)] (by decide +kernel)
private theorem r54028 : OptReplay.Span certDb 54028 54029 :=
  OptReplay.advanceRup certDb 54028 [(54027,257), (41299,128), (973,209), (1029,161), (6095,185), (7381,288), (7405,312), (714,305), (41268,352), (23594,264), (4731,273), (4447,361), (7370,144), (7435,232), (53832,224), (36002,512)] (by decide +kernel)
private theorem r54029 : OptReplay.Span certDb 54029 54030 :=
  OptReplay.advanceRup certDb 54029 [(7370,144), (1041,153), (974,209), (21599,185), (36002,225), (7405,312), (41282,376), (26706,512)] (by decide +kernel)
private theorem r54030 : OptReplay.Span certDb 54030 54031 :=
  OptReplay.advanceRup certDb 54030 [(714,305), (4731,353), (41268,512)] (by decide +kernel)
private theorem r54031 : OptReplay.Span certDb 54031 54032 :=
  OptReplay.advanceRup certDb 54031 [(46163,231), (54029,272), (54030,313), (7405,184), (35183,153), (5884,225), (7431,352), (41282,376), (53528,512)] (by decide +kernel)
private theorem r54032 : OptReplay.Span certDb 54032 54033 :=
  OptReplay.advanceRup certDb 54032 [(7381,288), (54031,233), (52641,177), (47773,249), (7393,184), (37416,201), (17541,512)] (by decide +kernel)
private theorem r54033 : OptReplay.Span certDb 54033 54034 :=
  OptReplay.advanceRup certDb 54033 [(46163,231), (41299,128), (54032,160), (44821,225), (44681,232), (944,185), (44702,153), (7431,352), (41282,376), (5905,145), (7405,312), (3678,273), (7370,512)] (by decide +kernel)
private theorem r54034 : OptReplay.Span certDb 54034 54035 :=
  OptReplay.advanceRup certDb 54034 [(5905,145), (5885,225), (7370,272), (7431,352), (4732,512)] (by decide +kernel)
private theorem r54035 : OptReplay.Span certDb 54035 54036 :=
  OptReplay.advanceRup certDb 54035 [(46163,231), (33863,223), (45880,239), (54025,241), (54028,169), (54033,256), (54026,160), (944,185), (7405,312), (54034,233), (44681,129), (7435,360), (49485,377), (51653,289), (38966,265), (13994,512)] (by decide +kernel)
private theorem r54036 : OptReplay.Span certDb 54036 54037 :=
  OptReplay.advanceRup certDb 54036 [(7370,144), (32297,377), (1041,153), (5739,225), (41282,512)] (by decide +kernel)
private theorem r54037 : OptReplay.Span certDb 54037 54038 :=
  OptReplay.advanceRup certDb 54037 [(625,265), (4430,361), (23594,313), (7435,232), (7405,184), (5922,512)] (by decide +kernel)
private theorem r54038 : OptReplay.Span certDb 54038 54039 :=
  OptReplay.advanceRup certDb 54038 [(44821,225), (996,193), (7435,360), (7410,200), (26665,377), (52253,512)] (by decide +kernel)
private theorem r54039 : OptReplay.Span certDb 54039 54040 :=
  OptReplay.advanceRup certDb 54039 [(26665,377), (48315,512)] (by decide +kernel)
private theorem r54040 : OptReplay.Span certDb 54040 54041 :=
  OptReplay.advanceRup certDb 54040 [(4092,361), (47454,281), (7435,232), (7377,152), (5904,512)] (by decide +kernel)
private theorem r54041 : OptReplay.Span certDb 54041 54042 :=
  OptReplay.advanceRup certDb 54041 [(1014,185), (5725,233), (14065,512)] (by decide +kernel)
private theorem r54042 : OptReplay.Span certDb 54042 54043 :=
  OptReplay.advanceRup certDb 54042 [(7342,370), (41978,355), (4062,307), (13967,512)] (by decide +kernel)
private theorem r54043 : OptReplay.Span certDb 54043 54044 :=
  OptReplay.advanceRup certDb 54043 [(7524,506), (23485,451), (31446,395), (7502,448), (7460,392), (33818,512)] (by decide +kernel)
private theorem r54044 : OptReplay.Span certDb 54044 54045 :=
  OptReplay.advanceRup certDb 54044 [(16942,509), (21868,467), (23485,451), (22399,402), (31446,395), (38362,427), (31974,468), (19790,512)] (by decide +kernel)
private theorem r54045 : OptReplay.Span certDb 54045 54046 :=
  OptReplay.advanceRup certDb 54045 [(27344,498), (34957,419), (50321,453), (24935,444), (1239,420), (325,512)] (by decide +kernel)
private theorem r54046 : OptReplay.Span certDb 54046 54047 :=
  OptReplay.advanceRup certDb 54046 [(7502,450), (7408,452), (50321,512)] (by decide +kernel)
private theorem r54047 : OptReplay.Span certDb 54047 54048 :=
  OptReplay.advanceRup certDb 54047 [(24310,416), (345,512)] (by decide +kernel)
private theorem r54048 : OptReplay.Span certDb 54048 54049 :=
  OptReplay.advanceRup certDb 54048 [(27415,427), (35787,441), (7488,424), (54047,512)] (by decide +kernel)
private theorem r54049 : OptReplay.Span certDb 54049 54050 :=
  OptReplay.advanceRup certDb 54049 [(46540,466), (27415,427), (31446,507), (40164,489), (36659,441), (14116,512)] (by decide +kernel)
private theorem r54050 : OptReplay.Span certDb 54050 54051 :=
  OptReplay.advanceRup certDb 54050 [(40834,289), (50039,329), (7478,418), (7508,458), (49155,512)] (by decide +kernel)
private theorem r54051 : OptReplay.Span certDb 54051 54052 :=
  OptReplay.advanceRup certDb 54051 [(46540,466), (490,369), (43675,353), (54050,257), (32291,345), (7449,280), (7516,474), (44624,305), (4483,329), (34747,459), (45495,512)] (by decide +kernel)
private theorem r54052 : OptReplay.Span certDb 54052 54053 :=
  OptReplay.advanceRup certDb 54052 [(46540,466), (27415,427), (41460,482), (31446,507), (14116,440), (243,473), (54051,361), (7490,312), (7520,490), (2338,475), (33475,419), (7516,344), (7478,288), (25216,512)] (by decide +kernel)
private theorem r54053 : OptReplay.Span certDb 54053 54054 :=
  OptReplay.advanceRup certDb 54053 [(38893,448), (31446,507), (38363,411), (46595,403), (46540,466), (27415,427), (34855,401), (32468,465), (46431,425), (32467,457), (7470,272), (54049,417), (54052,488), (58,441), (35094,409), (1649,473), (54051,361), (7490,312), (716,305), (50204,280), (753,257), (28622,345), (38923,512)] (by decide +kernel)
private theorem r54054 : OptReplay.Span certDb 54054 54055 :=
  OptReplay.advanceRup certDb 54054 [(34747,459), (2334,483), (7508,328), (7518,352), (44602,256), (4719,512)] (by decide +kernel)
private theorem r54055 : OptReplay.Span certDb 54055 54056 :=
  OptReplay.advanceRup certDb 54055 [(25216,289), (4927,257), (4926,265), (7447,512)] (by decide +kernel)
private theorem r54056 : OptReplay.Span certDb 54056 54057 :=
  OptReplay.advanceRup certDb 54056 [(1649,489), (243,441), (14116,512)] (by decide +kernel)
private theorem r54057 : OptReplay.Span certDb 54057 54058 :=
  OptReplay.advanceRup certDb 54057 [(37733,403), (54054,273), (7470,512)] (by decide +kernel)
private theorem r54058 : OptReplay.Span certDb 54058 54059 :=
  OptReplay.advanceRup certDb 54058 [(52878,305), (54055,273), (7470,402), (19967,459), (7508,328), (32587,336), (616,512)] (by decide +kernel)
private theorem r54059 : OptReplay.Span certDb 54059 54060 :=
  OptReplay.advanceRup certDb 54059 [(54057,475), (7516,344), (54058,360), (39421,329), (20036,459), (7508,512)] (by decide +kernel)
private theorem r54060 : OptReplay.Span certDb 54060 54061 :=
  OptReplay.advanceRup certDb 54060 [(36677,321), (14110,442), (156,403), (19933,459), (7470,272), (7508,328), (32588,512)] (by decide +kernel)
private theorem r54061 : OptReplay.Span certDb 54061 54062 :=
  OptReplay.advanceRup certDb 54061 [(21380,418), (27317,451), (37976,466), (34855,401), (32468,465), (32467,457), (32466,425), (28552,490), (46517,481), (54056,473), (54059,313), (7490,360), (54060,345), (7516,474), (37733,403), (26607,443), (7470,272), (14110,320), (542,512)] (by decide +kernel)
private theorem r54062 : OptReplay.Span certDb 54062 54063 :=
  OptReplay.advanceRup certDb 54062 [(26809,443), (7490,360), (26808,320), (7500,440), (542,273), (34915,257), (36684,265), (31725,368), (24841,336), (24842,512)] (by decide +kernel)
private theorem r54063 : OptReplay.Span certDb 54063 54064 :=
  OptReplay.advanceRup certDb 54063 [(34562,257), (40822,289), (36684,265), (7447,512)] (by decide +kernel)
private theorem r54064 : OptReplay.Span certDb 54064 54065 :=
  OptReplay.advanceRup certDb 54064 [(7447,288), (23594,353), (7518,480), (27843,489), (1694,401), (14095,512)] (by decide +kernel)
private theorem r54065 : OptReplay.Span certDb 54065 54066 :=
  OptReplay.advanceRup certDb 54065 [(21868,467), (16942,509), (37600,476), (23437,115), (27224,501), (1263,512)] (by decide +kernel)
private theorem r54066 : OptReplay.Span certDb 54066 54067 :=
  OptReplay.advanceRup certDb 54066 [(21868,467), (16942,509), (50317,99), (44179,123), (37271,42), (34876,19), (48864,114), (8876,2), (47559,512)] (by decide +kernel)
private theorem r54067 : OptReplay.Span certDb 54067 54068 :=
  OptReplay.advanceRup certDb 54067 [(1236,412), (21868,467), (16942,509), (37646,50), (19528,512)] (by decide +kernel)
private theorem r54068 : OptReplay.Span certDb 54068 54069 :=
  OptReplay.advanceRup certDb 54068 [(1260,492), (22389,458), (16942,509), (54066,27), (1236,412), (48452,405), (54067,11), (7280,90), (23437,115), (54065,469), (31330,512)] (by decide +kernel)
private theorem r54069 : OptReplay.Span certDb 54069 54070 :=
  OptReplay.advanceRup certDb 54069 [(21868,467), (16942,509), (37600,476), (6915,99), (27345,114), (19908,512)] (by decide +kernel)
private theorem r54070 : OptReplay.Span certDb 54070 54071 :=
  OptReplay.advanceRup certDb 54070 [(35810,23), (46259,127), (7286,278), (7345,382), (3281,512)] (by decide +kernel)
private theorem r54071 : OptReplay.Span certDb 54071 54072 :=
  OptReplay.advanceRup certDb 54071 [(50068,127), (22561,15), (49864,512)] (by decide +kernel)
private theorem r54072 : OptReplay.Span certDb 54072 54073 :=
  OptReplay.advanceRup certDb 54072 [(31072,370), (42251,267), (50173,347), (3977,363), (37735,379), (649,339), (690,275), (7299,38), (7312,310), (54070,78), (54071,22), (42192,126), (35813,87), (48051,95), (7328,342), (7333,350), (4506,512)] (by decide +kernel)
private theorem r54073 : OptReplay.Span certDb 54073 54074 :=
  OptReplay.advanceRup certDb 54073 [(49401,7), (23555,111), (6988,95), (7339,366), (7333,350), (4174,512)] (by decide +kernel)
private theorem r54074 : OptReplay.Span certDb 54074 54075 :=
  OptReplay.advanceRup certDb 54074 [(1168,87), (7328,342), (54073,23), (49193,39), (7286,278), (7296,294), (4530,512)] (by decide +kernel)
private theorem r54075 : OptReplay.Span certDb 54075 54076 :=
  OptReplay.advanceRup certDb 54075 [(7286,278), (48319,127), (7345,382), (49864,14), (45915,367), (34737,111), (7339,512)] (by decide +kernel)
private theorem r54076 : OptReplay.Span certDb 54076 54077 :=
  OptReplay.advanceRup certDb 54076 [(31072,370), (50173,347), (44670,291), (3977,363), (37735,379), (649,339), (690,275), (54072,54), (54074,79), (54075,22), (35810,39), (51604,63), (27462,87), (7296,294), (50071,127), (7328,342), (7345,382), (3270,512)] (by decide +kernel)
private theorem r54077 : OptReplay.Span certDb 54077 54078 :=
  OptReplay.advanceRup certDb 54077 [(1089,23), (54075,512)] (by decide +kernel)
private theorem r54078 : OptReplay.Span certDb 54078 54079 :=
  OptReplay.advanceRup certDb 54078 [(31072,370), (50173,347), (44670,291), (3977,363), (37735,379), (569,355), (649,339), (690,275), (7336,358), (54076,118), (36108,87), (7328,342), (54077,55), (7312,310), (552,295), (633,279), (7296,38), (7286,22), (49951,512)] (by decide +kernel)
private theorem r54079 : OptReplay.Span certDb 54079 54080 :=
  OptReplay.advanceRup certDb 54079 [(1046,127), (44557,111), (36108,87), (7345,382), (7339,366), (7328,342), (48076,512)] (by decide +kernel)
private theorem r54080 : OptReplay.Span certDb 54080 54081 :=
  OptReplay.advanceRup certDb 54080 [(7345,382), (7330,94), (46560,15), (41374,39), (52843,512)] (by decide +kernel)
private theorem r54081 : OptReplay.Span certDb 54081 54082 :=
  OptReplay.advanceRup certDb 54081 [(49955,7), (31072,370), (42251,267), (3977,363), (37735,379), (54080,126), (47092,55), (47681,71), (44532,111), (7312,310), (7272,22), (7339,366), (4222,271), (42033,15), (7278,512)] (by decide +kernel)
private theorem r54082 : OptReplay.Span certDb 54082 54083 :=
  OptReplay.advanceRup certDb 54082 [(49955,7), (37949,31), (34439,71), (1053,95), (38355,111), (45662,236), (48800,79), (37475,39), (47092,55), (38794,23), (1056,47), (17273,228), (19043,512)] (by decide +kernel)
private theorem r54083 : OptReplay.Span certDb 54083 54084 :=
  OptReplay.advanceRup certDb 54083 [(31072,370), (42251,267), (50173,347), (3977,363), (37735,379), (54081,86), (54082,127), (7345,382), (384,351), (48076,367), (7333,94), (7339,110), (48310,22), (35467,512)] (by decide +kernel)
private theorem r54084 : OptReplay.Span certDb 54084 54085 :=
  OptReplay.advanceRup certDb 54084 [(35467,23), (44587,55), (7286,278), (48310,95), (7312,310), (7333,350), (3294,512)] (by decide +kernel)
private theorem r54085 : OptReplay.Span certDb 54085 54086 :=
  OptReplay.advanceRup certDb 54085 [(45915,359), (26669,375), (7286,278), (3255,311), (49167,512)] (by decide +kernel)
private theorem r54086 : OptReplay.Span certDb 54086 54087 :=
  OptReplay.advanceRup certDb 54086 [(690,275), (649,339), (37735,379), (31072,370), (3977,363), (50173,347), (42251,267), (54078,102), (54079,119), (569,355), (54083,343), (7328,86), (54082,127), (7345,382), (54084,111), (7339,366), (54085,22), (20258,294), (27462,55), (52748,512)] (by decide +kernel)
private theorem r54087 : OptReplay.Span certDb 54087 54088 :=
  OptReplay.advanceRup certDb 54087 [(31072,370), (42251,267), (50173,347), (3977,363), (569,355), (649,339), (690,275), (7339,366), (48076,343), (54085,22), (7328,86), (20258,294), (27462,55), (52748,512)] (by decide +kernel)
private theorem r54088 : OptReplay.Span certDb 54088 54089 :=
  OptReplay.advanceRup certDb 54088 [(690,275), (649,339), (37735,379), (31072,370), (3977,363), (50173,347), (42251,267), (54078,102), (54079,119), (7345,382), (54087,110), (54084,87), (7328,342), (54080,512)] (by decide +kernel)
private theorem r54089 : OptReplay.Span certDb 54089 54090 :=
  OptReplay.advanceRup certDb 54089 [(26022,83), (1251,468), (41778,405), (50041,19), (1260,492), (48478,453), (46565,11), (31072,370), (42251,267), (44670,291), (3977,363), (649,339), (690,275), (19908,477), (1257,484), (31524,27), (36796,429), (1236,412), (1242,42), (23826,445), (36790,35), (1206,51), (1074,123), (54078,102), (54086,173), (7390,168), (54088,126), (1052,31), (47681,71), (48051,95), (44532,111), (33558,47), (54087,383), (1243,174), (52059,255), (7443,248), (811,129), (48394,144), (809,185), (41299,262), (7346,132), (5492,241), (52744,327), (7438,244), (7409,198), (29542,236), (47592,157), (44799,204), (5636,221), (5646,165), (14047,512)] (by decide +kernel)
private theorem r54090 : OptReplay.Span certDb 54090 54091 :=
  OptReplay.advanceRup certDb 54090 [(7328,86), (48800,79), (37475,39), (13977,302), (7296,294), (719,512)] (by decide +kernel)
private theorem r54091 : OptReplay.Span certDb 54091 54092 :=
  OptReplay.advanceRup certDb 54091 [(31072,370), (50173,347), (3977,363), (42251,267), (649,339), (48051,95), (7333,350), (44670,291), (37735,379), (690,275), (54079,119), (1052,31), (47092,55), (7312,310), (54090,342), (54081,86), (628,335), (4222,271), (4748,287), (48800,79), (16576,512)] (by decide +kernel)
private theorem r54092 : OptReplay.Span certDb 54092 54093 :=
  OptReplay.advanceRup certDb 54092 [(31072,370), (50173,347), (3977,363), (42251,267), (649,339), (48051,95), (7333,350), (40829,282), (5148,331), (5231,315), (690,275), (54091,103), (37950,87), (7328,342), (4200,303), (4174,359), (4201,279), (48501,271), (7286,22), (7278,14), (384,383), (51160,512)] (by decide +kernel)
private theorem r54093 : OptReplay.Span certDb 54093 54094 :=
  OptReplay.advanceRup certDb 54093 [(40829,282), (31072,370), (42251,267), (50173,347), (3977,363), (649,339), (48051,95), (7333,350), (54092,367), (7339,110), (38355,87), (1045,119), (44532,103), (7328,342), (54076,359), (584,327), (583,335), (7507,512)] (by decide +kernel)
private theorem r54094 : OptReplay.Span certDb 54094 54095 :=
  OptReplay.advanceRup certDb 54094 [(42251,267), (50173,347), (690,275), (384,351), (7333,94), (46560,15), (7278,270), (52843,38), (48275,279), (42192,23), (7286,512)] (by decide +kernel)
private theorem r54095 : OptReplay.Span certDb 54095 54096 :=
  OptReplay.advanceRup certDb 54095 [(46560,15), (37117,63), (1145,79), (7278,270), (43495,110), (35467,23), (7286,278), (743,287), (3344,303), (13961,310), (13977,54), (5294,295), (6974,31), (33286,39), (7296,512)] (by decide +kernel)
private theorem r54096 : OptReplay.Span certDb 54096 54097 :=
  OptReplay.advanceRup certDb 54096 [(37735,379), (31072,370), (50173,347), (690,275), (39203,51), (1068,123), (649,339), (19685,43), (54093,127), (7345,382), (54094,343), (7328,86), (36108,119), (40829,282), (5148,331), (5231,315), (42251,267), (44670,291), (569,355), (54076,359), (54095,95), (7333,350), (50344,7), (7273,30), (39539,38), (38596,110), (40357,23), (7286,278), (38970,54), (3240,367), (47952,327), (1168,79), (48406,512)] (by decide +kernel)
private theorem r54097 : OptReplay.Span certDb 54097 54098 :=
  OptReplay.advanceRup certDb 54097 [(7345,382), (24330,310), (3240,279), (48292,23), (7286,512)] (by decide +kernel)
private theorem r54098 : OptReplay.Span certDb 54098 54099 :=
  OptReplay.advanceRup certDb 54098 [(40829,282), (5148,331), (31072,370), (50173,347), (44670,291), (3977,363), (37735,379), (649,339), (690,275), (50041,19), (26022,83), (47561,2), (46565,11), (22673,501), (54089,98), (19685,43), (1068,123), (39203,51), (1096,35), (6621,27), (54093,127), (7345,382), (54094,343), (7328,86), (54096,102), (20463,7), (37949,31), (54084,111), (7339,366), (54097,351), (7333,94), (46560,15), (48310,22), (1145,79), (33941,55), (34835,303), (13977,512)] (by decide +kernel)
private theorem r54099 : OptReplay.Span certDb 54099 54100 :=
  OptReplay.advanceRup certDb 54099 [(48288,58), (32168,483), (22399,402), (22389,458), (16942,509), (1263,500), (25408,485), (34405,3), (1257,98), (8876,122), (6399,512)] (by decide +kernel)
private theorem r54100 : OptReplay.Span certDb 54100 54101 :=
  OptReplay.advanceRup certDb 54100 [(50041,19), (47561,2), (26022,83), (40829,282), (5148,331), (31072,370), (42251,267), (50173,347), (44670,291), (3977,363), (37735,379), (649,339), (690,275), (19685,43), (1068,123), (39203,51), (1096,35), (6621,27), (54093,127), (54096,102), (7345,382), (54079,119), (54094,343), (49955,7), (7328,86), (37949,31), (54084,111), (7339,366), (54097,351), (7333,94), (46560,15), (48310,22), (1145,79), (33941,55), (34835,303), (13977,512)] (by decide +kernel)
private theorem r54101 : OptReplay.Span certDb 54101 54102 :=
  OptReplay.advanceRup certDb 54101 [(26022,83), (1251,468), (41778,405), (1260,492), (46565,11), (54100,99), (1257,484), (36796,429), (40829,282), (50041,19), (1242,42), (36790,35), (1206,51), (1074,123), (54086,173), (7390,168), (54078,102), (54088,126), (44532,111), (54087,383), (1052,31), (31072,370), (3977,363), (42251,267), (649,339), (48051,95), (33558,47), (1243,174), (52059,255), (7443,248), (811,129), (7346,132), (809,185), (19908,477), (31524,27), (1236,412), (23826,445), (22673,501), (48478,453), (54098,196), (48394,144), (5492,241), (992,165), (7438,244), (14047,220), (53182,512)] (by decide +kernel)
private theorem r54102 : OptReplay.Span certDb 54102 54103 :=
  OptReplay.advanceRup certDb 54102 [(22399,402), (2366,491), (32168,483), (53817,389), (2809,411), (48288,58), (22389,458), (26809,443), (25186,499), (21868,467), (16942,509), (40829,282), (31072,370), (42251,267), (3977,363), (649,339), (690,275), (1260,492), (54068,74), (54069,91), (54099,114), (50041,19), (26022,83), (1251,468), (46565,11), (41778,405), (54100,99), (19908,477), (1257,484), (24171,461), (36796,429), (1242,42), (36790,35), (1206,51), (1074,123), (54078,102), (54086,173), (54088,126), (1052,31), (44532,111), (7390,168), (48051,95), (54087,383), (33558,47), (1243,174), (52059,255), (7443,248), (811,129), (7346,132), (54101,192), (5549,201), (5553,145), (5532,217), (7415,204), (48454,148), (7426,220), (48832,188), (5675,245), (34390,512)] (by decide +kernel)
private theorem r54103 : OptReplay.Span certDb 54103 54104 :=
  OptReplay.advanceRup certDb 54103 [(22399,402), (2366,491), (32168,483), (53817,389), (2809,411), (48288,58), (25186,499), (21868,467), (16942,509), (1124,43), (1065,123), (8876,2), (49148,83), (38302,99), (34406,501), (6840,27), (1251,468), (1257,484), (1263,114), (19892,91), (16922,74), (48768,512)] (by decide +kernel)
private theorem r54104 : OptReplay.Span certDb 54104 54105 :=
  OptReplay.advanceRup certDb 54104 [(40829,282), (16942,509), (22389,458), (26809,443), (22399,402), (2366,491), (54103,107), (25186,499), (2809,411), (32168,483), (48288,58), (53817,389), (54068,74), (54069,91), (54099,114), (50041,19), (26022,83), (21868,467), (46565,11), (54100,99), (1251,468), (41778,405), (1260,492), (1257,484), (36796,429), (1242,42), (36790,35), (1074,123), (1206,51), (54078,102), (54088,126), (44532,111), (54087,383), (54086,173), (1052,31), (31072,370), (3977,363), (42251,267), (649,339), (48051,95), (33558,47), (1243,174), (52059,255), (7443,248), (7390,168), (809,185), (47681,71), (19908,477), (31524,27), (1236,412), (23826,445), (24099,461), (54102,400), (54101,192), (40381,441), (5532,217), (5549,201), (7404,188), (7426,220), (7415,204), (934,157), (5852,237), (931,197), (34390,244), (53463,238), (1237,158), (34904,230), (5790,512)] (by decide +kernel)
private theorem r54105 : OptReplay.Span certDb 54105 54106 :=
  OptReplay.advanceRup certDb 54105 [(123,401), (40805,441), (21389,512)] (by decide +kernel)
private theorem r54106 : OptReplay.Span certDb 54106 54107 :=
  OptReplay.advanceRup certDb 54106 [(690,275), (31072,370), (3977,363), (44670,291), (50173,347), (42251,267), (5231,315), (649,339), (37735,379), (40829,282), (5148,331), (54053,395), (38893,448), (569,355), (54061,506), (22389,458), (22399,402), (25186,499), (54062,312), (54063,321), (544,273), (32168,483), (21380,418), (2809,411), (7448,336), (45412,329), (45373,369), (54064,264), (43848,305), (4493,281), (23325,385), (34675,457), (54105,497), (54104,424), (44123,401), (67,441), (21389,512)] (by decide +kernel)
private theorem r54107 : OptReplay.Span certDb 54107 54108 :=
  OptReplay.advanceRup certDb 54107 [(690,275), (31072,370), (3977,363), (44670,291), (50173,347), (42251,267), (5231,315), (649,339), (37735,379), (40829,282), (5148,331), (54053,395), (38893,448), (569,355), (54061,506), (22389,458), (22399,402), (7516,474), (25186,499), (54062,312), (21380,418), (2366,491), (2809,411), (26809,443), (21868,467), (27317,451), (54106,256), (38966,265), (4473,337), (53804,281), (7510,464), (34693,305), (1713,441), (31718,512)] (by decide +kernel)
private theorem r54108 : OptReplay.Span certDb 54108 54109 :=
  OptReplay.advanceRup certDb 54108 [(38893,448), (690,275), (649,339), (569,355), (31072,370), (3977,363), (44670,291), (50173,347), (5231,315), (40829,282), (5148,331), (37735,379), (54053,395), (54061,506), (22399,402), (22389,458), (21868,467), (21380,418), (27317,451), (42251,267), (7516,474), (25186,499), (2809,411), (2366,491), (54062,312), (54107,361), (7520,488), (23435,320), (169,401), (58,441), (35658,465), (35094,409), (34562,257), (40822,289), (7510,336), (26477,305), (50206,368), (7447,264), (4136,512)] (by decide +kernel)
private theorem r54109 : OptReplay.Span certDb 54109 54110 :=
  OptReplay.advanceRup certDb 54109 [(22399,402), (22389,458), (26809,443), (2366,491), (32168,483), (7500,312), (7520,360), (7518,352), (52751,257), (19541,305), (39430,281), (21389,512)] (by decide +kernel)
private theorem r54110 : OptReplay.Span certDb 54110 54111 :=
  OptReplay.advanceRup certDb 54110 [(1671,481), (39430,353), (4493,265), (7518,482), (33474,498), (102,512)] (by decide +kernel)
private theorem r54111 : OptReplay.Span certDb 54111 54112 :=
  OptReplay.advanceRup certDb 54111 [(45412,329), (45373,369), (54110,281), (34693,305), (52261,512)] (by decide +kernel)
private theorem r54112 : OptReplay.Span certDb 54112 54113 :=
  OptReplay.advanceRup certDb 54112 [(25113,83), (17955,469), (1251,512)] (by decide +kernel)
private theorem r54113 : OptReplay.Span certDb 54113 54114 :=
  OptReplay.advanceRup certDb 54113 [(828,149), (827,229), (7369,144), (7430,224), (6203,161), (6200,177), (6021,153), (7380,164), (14034,188), (5651,512)] (by decide +kernel)
private theorem r54114 : OptReplay.Span certDb 54114 54115 :=
  OptReplay.advanceRup certDb 54114 [(54113,237), (7434,232), (886,137), (878,225), (883,145), (5918,177), (7430,228), (7369,148), (39429,240), (5672,157), (5665,205), (5707,217), (14016,512)] (by decide +kernel)
private theorem r54115 : OptReplay.Span certDb 54115 54116 :=
  OptReplay.advanceRup certDb 54115 [(886,137), (878,225), (883,145), (5918,177), (7430,228), (14045,164), (7369,148), (39429,240), (47058,133), (43535,157), (5707,217), (5719,161), (14002,172), (14016,204), (42167,512)] (by decide +kernel)
private theorem r54116 : OptReplay.Span certDb 54116 54117 :=
  OptReplay.advanceRup certDb 54116 [(49343,157), (866,205), (5845,165), (40736,161), (7380,512)] (by decide +kernel)
private theorem r54117 : OptReplay.Span certDb 54117 54118 :=
  OptReplay.advanceRup certDb 54117 [(47069,133), (49343,157), (7376,152), (54116,229), (45994,173), (7430,224), (49324,512)] (by decide +kernel)
private theorem r54118 : OptReplay.Span certDb 54118 54119 :=
  OptReplay.advanceRup certDb 54118 [(54114,245), (54115,233), (7434,236), (54117,149), (7369,144), (6203,161), (6200,177), (7380,164), (48895,137), (53163,133), (14002,172), (873,189), (5843,229), (14034,152), (7430,224), (6021,512)] (by decide +kernel)
private theorem r54119 : OptReplay.Span certDb 54119 54120 :=
  OptReplay.advanceRup certDb 54119 [(995,185), (883,233), (7393,248), (5523,225), (5555,153), (7430,228), (7376,156), (5844,512)] (by decide +kernel)
private theorem r54120 : OptReplay.Span certDb 54120 54121 :=
  OptReplay.advanceRup certDb 54120 [(54119,145), (7369,148), (828,245), (49343,157), (45994,228), (7376,152), (54116,512)] (by decide +kernel)
private theorem r54121 : OptReplay.Span certDb 54121 54122 :=
  OptReplay.advanceRup certDb 54121 [(43566,220), (878,225), (879,201), (5505,249), (5903,217), (5920,177), (40340,160), (14054,188), (7392,208), (5700,245), (43563,141), (53821,512)] (by decide +kernel)
private theorem r54122 : OptReplay.Span certDb 54122 54123 :=
  OptReplay.advanceRup certDb 54122 [(54118,169), (7390,172), (54120,237), (7434,232), (878,225), (882,185), (883,145), (7430,228), (7369,148), (54121,153), (7371,176), (7376,156), (5919,161), (5993,165), (7380,512)] (by decide +kernel)
private theorem r54123 : OptReplay.Span certDb 54123 54124 :=
  OptReplay.advanceRup certDb 54123 [(7369,148), (47012,213), (14004,132), (50237,173), (47058,229), (1038,157), (7390,168), (7430,224), (7376,152), (5895,161), (36568,512)] (by decide +kernel)
private theorem r54124 : OptReplay.Span certDb 54124 54125 :=
  OptReplay.advanceRup certDb 54124 [(5894,177), (5897,153), (5896,161), (7376,156), (7380,164), (43535,149), (52073,205), (14034,188), (34053,512)] (by decide +kernel)
private theorem r54125 : OptReplay.Span certDb 54125 54126 :=
  OptReplay.advanceRup certDb 54125 [(905,133), (7380,164), (14002,172), (5992,512)] (by decide +kernel)
private theorem r54126 : OptReplay.Span certDb 54126 54127 :=
  OptReplay.advanceRup certDb 54126 [(887,137), (7376,156), (54125,160), (5926,169), (5925,177), (17511,129), (7390,172), (7350,248), (5992,165), (5988,189), (53162,244), (14034,148), (5672,512)] (by decide +kernel)
private theorem r54127 : OptReplay.Span certDb 54127 54128 :=
  OptReplay.advanceRup certDb 54127 [(7434,232), (54123,144), (54124,225), (7430,228), (54126,152), (1021,177), (53707,160), (32820,188), (6209,169), (7390,172), (1008,165), (5668,245), (14045,512)] (by decide +kernel)
private theorem r54128 : OptReplay.Span certDb 54128 54129 :=
  OptReplay.advanceRup certDb 54128 [(1040,137), (866,205), (5906,217), (53707,160), (14016,156), (6209,169), (5844,173), (7390,512)] (by decide +kernel)
private theorem r54129 : OptReplay.Span certDb 54129 54130 :=
  OptReplay.advanceRup certDb 54129 [(1040,137), (866,205), (6209,169), (6100,217), (7390,172), (14016,156), (5844,512)] (by decide +kernel)
private theorem r54130 : OptReplay.Span certDb 54130 54131 :=
  OptReplay.advanceRup certDb 54130 [(866,205), (1040,137), (54129,161), (7380,164), (54125,157), (5846,141), (5831,221), (7366,512)] (by decide +kernel)
private theorem r54131 : OptReplay.Span certDb 54131 54132 :=
  OptReplay.advanceRup certDb 54131 [(781,253), (54130,153), (7376,156), (49343,149), (47592,133), (5839,189), (5844,173), (14034,176), (49378,185), (7390,168), (5558,249), (5924,233), (16712,512)] (by decide +kernel)
private theorem r54132 : OptReplay.Span certDb 54132 54133 :=
  OptReplay.advanceRup certDb 54132 [(48790,164), (7390,168), (49343,149), (14067,204), (42775,212), (6117,189), (5422,253), (14034,176), (16712,248), (5558,512)] (by decide +kernel)
private theorem r54133 : OptReplay.Span certDb 54133 54134 :=
  OptReplay.advanceRup certDb 54133 [(47592,133), (49378,185), (54132,232), (887,137), (5896,161), (14002,512)] (by decide +kernel)
private theorem r54134 : OptReplay.Span certDb 54134 54135 :=
  OptReplay.advanceRup certDb 54134 [(7376,156), (49343,149), (54133,172), (869,205), (873,189), (14067,232), (14034,176), (5894,512)] (by decide +kernel)
private theorem r54135 : OptReplay.Span certDb 54135 54136 :=
  OptReplay.advanceRup certDb 54135 [(54131,229), (7430,224), (54134,152), (1015,185), (802,249), (5897,233), (6026,161), (7393,168), (14067,204), (7380,164), (869,173), (5646,245), (53163,133), (49324,512)] (by decide +kernel)
private theorem r54136 : OptReplay.Span certDb 54136 54137 :=
  OptReplay.advanceRup certDb 54136 [(1251,468), (25708,413), (34540,453), (41778,405), (54122,193), (54127,236), (54135,145), (7369,148), (47012,213), (47069,133), (14004,512)] (by decide +kernel)
private theorem r54137 : OptReplay.Span certDb 54137 54138 :=
  OptReplay.advanceRup certDb 54137 [(50237,173), (47069,237), (47058,229), (7390,168), (7434,232), (7430,224), (5888,512)] (by decide +kernel)
private theorem r54138 : OptReplay.Span certDb 54138 54139 :=
  OptReplay.advanceRup certDb 54138 [(47012,213), (7419,208), (54137,133), (14004,192), (7434,232), (53685,177), (878,225), (882,185), (5499,249), (5712,241), (7371,152), (39429,169), (49060,160), (7430,228), (14054,188), (7390,172), (1008,165), (5978,205), (5668,245), (1009,157), (46123,512)] (by decide +kernel)
private theorem r54139 : OptReplay.Span certDb 54139 54140 :=
  OptReplay.advanceRup certDb 54139 [(49343,157), (938,217), (866,205), (5845,165), (14016,136), (7380,160), (49522,176), (47529,512)] (by decide +kernel)
private theorem r54140 : OptReplay.Span certDb 54140 54141 :=
  OptReplay.advanceRup certDb 54140 [(45711,421), (7369,148), (47012,213), (7419,208), (54137,133), (14004,192), (54138,236), (828,245), (54139,229), (7430,224), (45994,173), (6005,169), (7390,512)] (by decide +kernel)
private theorem r54141 : OptReplay.Span certDb 54141 54142 :=
  OptReplay.advanceRup certDb 54141 [(969,209), (7419,212), (41970,129), (7430,224), (909,161), (5736,241), (47020,177), (7380,164), (48895,137), (53417,172), (40610,181), (5691,245), (16692,512)] (by decide +kernel)
private theorem r54142 : OptReplay.Span certDb 54142 54143 :=
  OptReplay.advanceRup certDb 54142 [(969,209), (7419,212), (54141,228), (5835,173), (7390,168), (49366,512)] (by decide +kernel)
private theorem r54143 : OptReplay.Span certDb 54143 54144 :=
  OptReplay.advanceRup certDb 54143 [(995,185), (969,209), (883,233), (7419,212), (7434,236), (47012,149), (54142,132), (47770,173), (47589,253), (47592,157), (34351,229), (41773,189), (50017,249), (16712,512)] (by decide +kernel)
private theorem r54144 : OptReplay.Span certDb 54144 54145 :=
  OptReplay.advanceRup certDb 54144 [(47592,157), (47589,253), (47069,149), (34351,229), (5863,205), (34186,165), (53591,161), (7380,512)] (by decide +kernel)
private theorem r54145 : OptReplay.Span certDb 54145 54146 :=
  OptReplay.advanceRup certDb 54145 [(47770,173), (47589,253), (7390,168), (54144,213), (7419,208), (807,249), (6144,185), (5911,233), (6147,161), (16712,188), (7380,164), (5840,229), (5869,205), (5651,245), (933,221), (53413,512)] (by decide +kernel)
private theorem r54146 : OptReplay.Span certDb 54146 54147 :=
  OptReplay.advanceRup certDb 54146 [(972,177), (850,241), (7430,224), (5889,233), (6009,161), (14067,204), (7380,164), (5646,245), (5871,181), (16692,512)] (by decide +kernel)
private theorem r54147 : OptReplay.Span certDb 54147 54148 :=
  OptReplay.advanceRup certDb 54147 [(7419,208), (54146,228), (867,197), (866,205), (827,245), (33008,220), (7354,148), (49344,157), (5859,165), (34266,217), (7380,160), (14016,136), (53495,512)] (by decide +kernel)
private theorem r54148 : OptReplay.Span certDb 54148 54149 :=
  OptReplay.advanceRup certDb 54148 [(6147,209), (1029,129), (16635,512)] (by decide +kernel)
private theorem r54149 : OptReplay.Span certDb 54149 54150 :=
  OptReplay.advanceRup certDb 54149 [(47012,149), (867,197), (781,253), (5835,173), (49378,185), (7390,168), (54148,161), (7380,164), (14002,136), (5838,189), (887,233), (48826,249), (16712,512)] (by decide +kernel)
private theorem r54150 : OptReplay.Span certDb 54150 54151 :=
  OptReplay.advanceRup certDb 54150 [(803,249), (36002,233), (52080,172), (14067,204), (869,512)] (by decide +kernel)
private theorem r54151 : OptReplay.Span certDb 54151 54152 :=
  OptReplay.advanceRup certDb 54151 [(54143,193), (54145,133), (54147,212), (47012,149), (54149,229), (7430,224), (54146,209), (54150,129), (16635,196), (868,205), (14067,232), (887,137), (5865,173), (5897,153), (877,201), (53173,217), (7362,512)] (by decide +kernel)
private theorem r54152 : OptReplay.Span certDb 54152 54153 :=
  OptReplay.advanceRup certDb 54152 [(47012,149), (887,137), (7430,224), (49939,141), (5889,209), (5897,153), (877,201), (5896,161), (7365,244), (7362,216), (7380,164), (5691,173), (832,221), (5689,189), (53173,132), (52093,512)] (by decide +kernel)
private theorem r54153 : OptReplay.Span certDb 54153 54154 :=
  OptReplay.advanceRup certDb 54153 [(964,173), (904,165), (7390,168), (7380,160), (5926,512)] (by decide +kernel)
private theorem r54154 : OptReplay.Span certDb 54154 54155 :=
  OptReplay.advanceRup certDb 54154 [(7390,168), (14002,160), (54148,512)] (by decide +kernel)
private theorem r54155 : OptReplay.Span certDb 54155 54156 :=
  OptReplay.advanceRup certDb 54155 [(887,137), (47012,149), (54152,228), (36811,197), (54153,133), (54154,172), (5975,157), (959,205), (5974,165), (14016,216), (7380,160), (5905,512)] (by decide +kernel)
private theorem r54156 : OptReplay.Span certDb 54156 54157 :=
  OptReplay.advanceRup certDb 54156 [(22399,402), (22389,458), (21868,467), (16942,509), (27317,451), (34250,443), (34245,115), (46094,500), (34475,98), (53609,388), (25409,477), (148,483), (24647,499), (31331,90), (48414,3), (43591,35), (45711,421), (52913,42), (32580,493), (25703,107), (53608,444), (32532,18), (48752,429), (31284,460), (32533,59), (40544,397), (40847,437), (53610,123), (54112,75), (45774,485), (54136,82), (21945,27), (45729,469), (1236,412), (47441,453), (367,405), (54140,144), (54143,193), (54151,237), (7434,232), (54155,213), (7419,208), (972,177), (5911,169), (5889,225), (5501,249), (7390,172), (7430,228), (14054,188), (1008,165), (5668,245), (14045,512)] (by decide +kernel)
private theorem r54157 : OptReplay.Span certDb 54157 54158 :=
  OptReplay.advanceRup certDb 54157 [(243,441), (1671,481), (7500,442), (22942,499), (2617,483), (7518,352), (489,369), (48697,265), (33474,512)] (by decide +kernel)
private theorem r54158 : OptReplay.Span certDb 54158 54159 :=
  OptReplay.advanceRup certDb 54158 [(243,441), (62,465), (1671,481), (22399,402), (21380,418), (54109,475), (54156,491), (7520,360), (54157,312), (4473,257), (54111,512)] (by decide +kernel)
private theorem r54159 : OptReplay.Span certDb 54159 54160 :=
  OptReplay.advanceRup certDb 54159 [(49289,477), (1254,90), (45496,421), (1260,106), (35862,123), (35819,83), (54136,512)] (by decide +kernel)
private theorem r54160 : OptReplay.Span certDb 54160 54161 :=
  OptReplay.advanceRup certDb 54160 [(972,177), (5911,169), (5889,225), (5501,249), (54126,152), (54128,237), (14054,188), (1008,165), (5668,245), (14045,512)] (by decide +kernel)
private theorem r54161 : OptReplay.Span certDb 54161 54162 :=
  OptReplay.advanceRup certDb 54161 [(972,177), (54160,233), (40346,153), (7376,156), (5988,189), (5992,165), (14034,148), (7380,160), (43566,220), (1037,141), (6009,225), (6083,217), (53824,512)] (by decide +kernel)
private theorem r54162 : OptReplay.Span certDb 54162 54163 :=
  OptReplay.advanceRup certDb 54162 [(7419,208), (54161,173), (7390,168), (6147,161), (6148,153), (7380,164), (7376,156), (5968,221), (899,205), (784,253), (48536,236), (35020,512)] (by decide +kernel)
private theorem r54163 : OptReplay.Span certDb 54163 54164 :=
  OptReplay.advanceRup certDb 54163 [(7419,208), (972,177), (54162,229), (7430,224), (6010,153), (6009,161), (7376,156), (7380,164), (48917,205), (38859,253), (43535,149), (14034,188), (1008,173), (933,221), (34053,236), (35020,512)] (by decide +kernel)
private theorem r54164 : OptReplay.Span certDb 54164 54165 :=
  OptReplay.advanceRup certDb 54164 [(7430,224), (47012,149), (850,241), (972,177), (6010,153), (6009,161), (14034,188), (7376,156), (1006,181), (5689,245), (16692,512)] (by decide +kernel)
private theorem r54165 : OptReplay.Span certDb 54165 54166 :=
  OptReplay.advanceRup certDb 54165 [(47012,149), (6117,205), (990,197), (34053,236), (53679,133), (54141,193), (54154,136), (16635,128), (1044,512)] (by decide +kernel)
private theorem r54166 : OptReplay.Span certDb 54166 54167 :=
  OptReplay.advanceRup certDb 54166 [(47592,237), (53694,181), (52069,512)] (by decide +kernel)
private theorem r54167 : OptReplay.Span certDb 54167 54168 :=
  OptReplay.advanceRup certDb 54167 [(54164,209), (7390,168), (7430,224), (47012,149), (7376,156), (54165,189), (14034,176), (48934,129), (48861,137), (54166,133), (911,161), (53417,512)] (by decide +kernel)
private theorem r54168 : OptReplay.Span certDb 54168 54169 :=
  OptReplay.advanceRup certDb 54168 [(7390,168), (7430,224), (47012,149), (54167,152), (49324,132), (53163,244), (5705,157), (33076,512)] (by decide +kernel)
private theorem r54169 : OptReplay.Span certDb 54169 54170 :=
  OptReplay.advanceRup certDb 54169 [(7430,224), (47012,149), (7390,168), (54168,165), (7380,160), (6209,153), (6203,193), (1020,177), (1028,137), (48937,197), (7376,156), (14034,188), (54154,132), (53679,512)] (by decide +kernel)
private theorem r54170 : OptReplay.Span certDb 54170 54171 :=
  OptReplay.advanceRup certDb 54170 [(7380,160), (7387,196), (911,177), (48937,512)] (by decide +kernel)
private theorem r54171 : OptReplay.Span certDb 54171 54172 :=
  OptReplay.advanceRup certDb 54171 [(47012,149), (7430,224), (54169,172), (49548,221), (964,133), (959,205), (40354,156), (6127,189), (54170,164), (54164,209), (6126,197), (7413,236), (54141,193), (16635,128), (48934,177), (1041,153), (14034,512)] (by decide +kernel)
private theorem r54172 : OptReplay.Span certDb 54172 54173 :=
  OptReplay.advanceRup certDb 54172 [(36811,197), (47012,149), (904,133), (5974,173), (49378,185), (7390,168), (49366,193), (54148,161), (54154,136), (7383,216), (1044,129), (53832,224), (16635,208), (8648,512)] (by decide +kernel)
private theorem r54173 : OptReplay.Span certDb 54173 54174 :=
  OptReplay.advanceRup certDb 54173 [(6203,193), (6209,153), (54148,132), (7376,156), (905,512)] (by decide +kernel)
private theorem r54174 : OptReplay.Span certDb 54174 54175 :=
  OptReplay.advanceRup certDb 54174 [(47012,149), (54171,228), (36811,197), (54172,165), (7380,160), (54173,169), (7390,172), (5975,157), (959,205), (7376,152), (1040,137), (6100,217), (14016,512)] (by decide +kernel)
private theorem r54175 : OptReplay.Span certDb 54175 54176 :=
  OptReplay.advanceRup certDb 54175 [(45496,421), (49289,477), (31284,460), (40544,397), (40847,437), (54159,492), (1879,453), (1873,469), (40406,413), (54163,212), (54174,404), (42776,512)] (by decide +kernel)
private theorem r54176 : OptReplay.Span certDb 54176 54177 :=
  OptReplay.advanceRup certDb 54176 [(1242,42), (22634,115), (1257,98), (52812,51), (54175,389), (46127,461), (8892,436), (23642,512)] (by decide +kernel)
private theorem r54177 : OptReplay.Span certDb 54177 54178 :=
  OptReplay.advanceRup certDb 54177 [(5975,157), (964,133), (7376,152), (7346,128), (1041,512)] (by decide +kernel)
private theorem r54178 : OptReplay.Span certDb 54178 54179 :=
  OptReplay.advanceRup certDb 54178 [(1029,129), (6209,153), (7346,132), (7376,156), (905,512)] (by decide +kernel)
private theorem r54179 : OptReplay.Span certDb 54179 54180 :=
  OptReplay.advanceRup certDb 54179 [(54177,173), (7390,168), (54178,161), (7380,164), (904,133), (5969,205), (7346,128), (7415,200), (48520,216), (48511,512)] (by decide +kernel)
private theorem r54180 : OptReplay.Span certDb 54180 54181 :=
  OptReplay.advanceRup certDb 54180 [(7390,168), (973,209), (997,193), (1041,153), (1029,161), (48520,216), (6095,185), (7376,156), (53832,224), (36002,233), (7434,236), (54132,512)] (by decide +kernel)
private theorem r54181 : OptReplay.Span certDb 54181 54182 :=
  OptReplay.advanceRup certDb 54181 [(7390,168), (54180,129), (7346,132), (54144,237), (7434,232), (880,201), (54124,225), (5924,177), (5926,161), (53707,153), (49936,512)] (by decide +kernel)
private theorem r54182 : OptReplay.Span certDb 54182 54183 :=
  OptReplay.advanceRup certDb 54182 [(54179,229), (54181,172), (964,133), (959,205), (7346,128), (7415,200), (997,193), (41523,233), (14067,512)] (by decide +kernel)
private theorem r54183 : OptReplay.Span certDb 54183 54184 :=
  OptReplay.advanceRup certDb 54183 [(7434,236), (14067,204), (869,512)] (by decide +kernel)
private theorem r54184 : OptReplay.Span certDb 54184 54185 :=
  OptReplay.advanceRup certDb 54184 [(997,193), (54183,232), (5927,161), (41523,201), (7380,164), (7415,204), (42167,512)] (by decide +kernel)
private theorem r54185 : OptReplay.Span certDb 54185 54186 :=
  OptReplay.advanceRup certDb 54185 [(47770,237), (7434,232), (883,193), (1027,141), (50237,149), (53195,244), (42167,165), (49575,221), (53189,197), (52018,188), (16715,200), (6172,157), (5908,209), (44824,153), (7376,512)] (by decide +kernel)
private theorem r54186 : OptReplay.Span certDb 54186 54187 :=
  OptReplay.advanceRup certDb 54186 [(54184,129), (7346,132), (47770,237), (53195,244), (7434,232), (54124,225), (53359,181), (842,241), (22861,177), (7382,160), (5926,169), (54185,205), (7415,200), (16707,208), (5908,512)] (by decide +kernel)
private theorem r54187 : OptReplay.Span certDb 54187 54188 :=
  OptReplay.advanceRup certDb 54187 [(22861,177), (880,201), (14060,512)] (by decide +kernel)
private theorem r54188 : OptReplay.Span certDb 54188 54189 :=
  OptReplay.advanceRup certDb 54188 [(54182,213), (54186,173), (7390,168), (54180,129), (7346,132), (54187,233), (7434,236), (53064,248), (47592,157), (5561,153), (7376,512)] (by decide +kernel)
private theorem r54189 : OptReplay.Span certDb 54189 54190 :=
  OptReplay.advanceRup certDb 54189 [(904,133), (900,197), (7346,128), (7354,148), (1041,153), (43535,157), (7376,512)] (by decide +kernel)
private theorem r54190 : OptReplay.Span certDb 54190 54191 :=
  OptReplay.advanceRup certDb 54190 [(1041,153), (5927,233), (7376,156), (7434,236), (5844,512)] (by decide +kernel)
private theorem r54191 : OptReplay.Span certDb 54191 54192 :=
  OptReplay.advanceRup certDb 54191 [(45496,421), (49289,477), (54176,484), (85,493), (43642,437), (1906,405), (1902,453), (1905,413), (18167,468), (45717,389), (31982,461), (54182,213), (54188,228), (54189,165), (7380,160), (54178,169), (7390,172), (54190,129), (7346,132), (53195,244), (5671,512)] (by decide +kernel)
private theorem r54192 : OptReplay.Span certDb 54192 54193 :=
  OptReplay.advanceRup certDb 54192 [(22399,402), (21868,467), (332,443), (28611,444), (49289,477), (1254,90), (16942,509), (17852,469), (1904,485), (45024,106), (1257,98), (26536,512)] (by decide +kernel)
private theorem r54193 : OptReplay.Span certDb 54193 54194 :=
  OptReplay.advanceRup certDb 54193 [(6138,177), (994,185), (40367,232), (6140,169), (7371,152), (54121,173), (7390,512)] (by decide +kernel)
private theorem r54194 : OptReplay.Span certDb 54194 54195 :=
  OptReplay.advanceRup certDb 54194 [(47012,213), (7419,208), (47058,133), (14004,192), (48887,129), (54139,237), (938,217), (54193,161), (7380,164), (43535,157), (7376,152), (6141,137), (53417,172), (14016,204), (42167,512)] (by decide +kernel)
private theorem r54195 : OptReplay.Span certDb 54195 54196 :=
  OptReplay.advanceRup certDb 54195 [(47012,213), (6006,193), (6008,169), (14004,132), (7390,172), (50237,512)] (by decide +kernel)
private theorem r54196 : OptReplay.Span certDb 54196 54197 :=
  OptReplay.advanceRup certDb 54196 [(1242,42), (49289,477), (1254,90), (45496,421), (24048,107), (1260,492), (87,397), (86,405), (19522,413), (1880,437), (142,453), (7369,148), (47012,213), (7419,208), (54194,229), (7430,224), (54195,153), (7376,156), (1038,133), (43535,165), (14004,192), (7380,160), (909,512)] (by decide +kernel)
private theorem r54197 : OptReplay.Span certDb 54197 54198 :=
  OptReplay.advanceRup certDb 54197 [(1242,42), (22634,115), (1257,98), (52812,51), (54196,468), (93,437), (38364,493), (36692,453), (31978,460), (51558,397), (54159,512)] (by decide +kernel)
private theorem r54198 : OptReplay.Span certDb 54198 54199 :=
  OptReplay.advanceRup certDb 54198 [(47012,213), (7346,128), (14004,192), (996,161), (7380,164), (43535,157), (7376,152), (7355,252), (39282,233), (1042,137), (38537,177), (50217,204), (7361,240), (42167,173), (53920,201), (14060,512)] (by decide +kernel)
private theorem r54199 : OptReplay.Span certDb 54199 54200 :=
  OptReplay.advanceRup certDb 54199 [(45496,421), (7532,396), (54198,132), (50237,173), (47069,237), (1038,157), (7390,168), (7434,232), (53763,129), (801,249), (13997,512)] (by decide +kernel)
private theorem r54200 : OptReplay.Span certDb 54200 54201 :=
  OptReplay.advanceRup certDb 54200 [(22399,402), (21868,467), (332,443), (28611,444), (22389,458), (16942,509), (49289,477), (45496,421), (1254,90), (54192,429), (1242,42), (54191,145), (54197,484), (85,493), (43642,437), (1906,405), (1902,453), (1905,413), (7369,148), (18162,468), (47012,213), (45717,389), (31982,461), (7532,396), (54199,228), (47058,133), (7346,128), (14004,192), (996,161), (7380,164), (831,245), (5845,237), (43535,157), (53757,233), (7434,512)] (by decide +kernel)
private theorem r54201 : OptReplay.Span certDb 54201 54202 :=
  OptReplay.advanceRup certDb 54201 [(22399,402), (2622,483), (2809,475), (21868,467), (23825,491), (332,443), (2057,499), (28611,444), (22389,458), (16942,509), (24323,477), (25290,468), (48384,512)] (by decide +kernel)
private theorem r54202 : OptReplay.Span certDb 54202 54203 :=
  OptReplay.advanceRup certDb 54202 [(47012,213), (47058,133), (7346,128), (14004,192), (996,161), (7380,164), (831,245), (5845,237), (43535,157), (53757,233), (7434,512)] (by decide +kernel)
private theorem r54203 : OptReplay.Span certDb 54203 54204 :=
  OptReplay.advanceRup certDb 54203 [(44021,249), (53581,209), (39282,193), (44702,217), (36502,512)] (by decide +kernel)
private theorem r54204 : OptReplay.Span certDb 54204 54205 :=
  OptReplay.advanceRup certDb 54204 [(7369,148), (47012,213), (54202,229), (54198,132), (50237,173), (47069,237), (1038,157), (48832,188), (993,197), (7434,232), (7376,152), (1007,181), (7413,204), (33316,225), (51567,244), (47067,165), (7380,160), (54203,129), (13997,248), (5504,193), (5503,201), (16715,512)] (by decide +kernel)
private theorem r54205 : OptReplay.Span certDb 54205 54206 :=
  OptReplay.advanceRup certDb 54205 [(47058,229), (47069,237), (1038,157), (993,197), (7434,232), (7376,152), (883,193), (54124,225), (5917,201), (16715,512)] (by decide +kernel)
private theorem r54206 : OptReplay.Span certDb 54206 54207 :=
  OptReplay.advanceRup certDb 54206 [(1041,129), (1021,177), (842,241), (5509,249), (5917,201), (7438,244), (13997,228), (7415,204), (5671,173), (5660,213), (14060,512)] (by decide +kernel)
private theorem r54207 : OptReplay.Span certDb 54207 54208 :=
  OptReplay.advanceRup certDb 54207 [(47770,173), (1021,177), (34351,213), (827,245), (14060,200), (7438,240), (5767,512)] (by decide +kernel)
private theorem r54208 : OptReplay.Span certDb 54208 54209 :=
  OptReplay.advanceRup certDb 54208 [(1237,158), (1252,86), (45869,167), (44793,79), (34439,71), (1240,38), (7321,102), (46259,127), (34845,47), (50334,512)] (by decide +kernel)
private theorem r54209 : OptReplay.Span certDb 54209 54210 :=
  OptReplay.advanceRup certDb 54209 [(1237,158), (54208,214), (49928,175), (44934,238), (948,207), (916,223), (52398,143), (52626,167), (41292,512)] (by decide +kernel)
private theorem r54210 : OptReplay.Span certDb 54210 54211 :=
  OptReplay.advanceRup certDb 54210 [(1243,46), (7391,302), (663,335), (719,295), (23502,383), (7324,78), (53846,512)] (by decide +kernel)
private theorem r54211 : OptReplay.Span certDb 54211 54212 :=
  OptReplay.advanceRup certDb 54211 [(54209,30), (44793,79), (46591,70), (7324,334), (27304,512)] (by decide +kernel)
private theorem r54212 : OptReplay.Span certDb 54212 54213 :=
  OptReplay.advanceRup certDb 54212 [(7376,152), (1021,177), (1041,129), (41271,310), (41299,262), (52744,327), (54206,233), (7434,236), (47770,173), (47589,253), (54207,229), (13997,248), (5555,193), (5561,169), (5494,241), (14067,204), (7409,198), (7438,244), (42057,188), (5869,165), (5863,213), (5868,181), (5852,221), (54210,174), (49928,215), (1252,86), (54211,110), (38355,127), (35467,23), (7345,382), (7286,278), (3340,512)] (by decide +kernel)
private theorem r54213 : OptReplay.Span certDb 54213 54214 :=
  OptReplay.advanceRup certDb 54213 [(48907,244), (47592,237), (35019,204), (54210,174), (5685,213), (49928,215), (14060,200), (1252,86), (5917,153), (45662,127), (44117,271), (7345,382), (45664,367), (23625,375), (40540,512)] (by decide +kernel)
private theorem r54214 : OptReplay.Span certDb 54214 54215 :=
  OptReplay.advanceRup certDb 54214 [(54205,149), (54212,156), (905,229), (47592,237), (48907,244), (7434,232), (54124,225), (5705,165), (883,193), (7380,160), (5927,129), (5926,169), (5925,177), (41299,262), (41271,310), (52744,327), (7409,198), (50224,255), (54213,172), (54185,205), (35014,189), (7415,200), (14034,152), (5917,512)] (by decide +kernel)
private theorem r54215 : OptReplay.Span certDb 54215 54216 :=
  OptReplay.advanceRup certDb 54215 [(1041,153), (7376,156), (54184,228), (54190,161), (5992,165), (7380,512)] (by decide +kernel)
private theorem r54216 : OptReplay.Span certDb 54216 54217 :=
  OptReplay.advanceRup certDb 54216 [(43535,149), (831,245), (5989,189), (7438,240), (14034,176), (852,512)] (by decide +kernel)
private theorem r54217 : OptReplay.Span certDb 54217 54218 :=
  OptReplay.advanceRup certDb 54217 [(852,241), (39210,216), (7438,244), (48511,201), (5697,205), (7415,512)] (by decide +kernel)
private theorem r54218 : OptReplay.Span certDb 54218 54219 :=
  OptReplay.advanceRup certDb 54218 [(1041,153), (997,193), (43535,149), (54216,229), (54217,177), (14034,188), (6174,205), (7415,200), (14067,232), (41523,512)] (by decide +kernel)
private theorem r54219 : OptReplay.Span certDb 54219 54220 :=
  OptReplay.advanceRup certDb 54219 [(22399,402), (2057,499), (23825,491), (2622,483), (2809,475), (34466,75), (54200,501), (1263,114), (21868,467), (332,443), (28611,444), (16942,509), (37493,389), (54201,493), (1260,106), (37482,428), (36817,99), (26333,123), (325,421), (321,437), (50020,461), (18404,453), (2574,413), (47027,83), (41898,19), (26177,468), (35847,11), (48855,35), (41778,405), (7542,396), (54204,144), (54214,133), (7346,128), (1041,153), (7376,156), (54215,173), (54218,165), (7380,160), (48790,237), (5927,233), (7434,512)] (by decide +kernel)
private theorem r54220 : OptReplay.Span certDb 54220 54221 :=
  OptReplay.advanceRup certDb 54220 [(38893,448), (690,275), (649,339), (569,355), (31072,370), (3977,363), (44670,291), (50173,347), (5231,315), (40829,282), (5148,331), (37735,379), (54053,395), (54061,506), (22399,402), (21868,467), (21380,418), (42251,267), (54108,472), (242,457), (119,497), (248,409), (1671,481), (62,465), (1707,401), (36798,425), (1649,489), (2842,385), (243,441), (7510,336), (54158,410), (23825,491), (2057,499), (2622,483), (2809,475), (332,443), (34466,75), (7520,360), (28611,444), (7518,352), (7500,312), (4473,257), (19541,305), (54063,321), (54200,501), (1263,114), (54219,485), (1257,98), (36817,107), (1095,51), (1260,492), (23575,461), (25259,469), (54201,388), (49003,413), (1251,82), (42121,512)] (by decide +kernel)
private theorem r54221 : OptReplay.Span certDb 54221 54222 :=
  OptReplay.advanceRup certDb 54221 [(22399,402), (2622,483), (2809,475), (21868,467), (23825,491), (332,443), (2057,499), (28611,444), (25396,429), (1242,42), (142,453), (34466,75), (16942,509), (27317,451), (23650,501), (1263,114), (54201,388), (33491,107), (45711,421), (37493,485), (41698,476), (16482,66), (22347,11), (1257,98), (19898,27), (6618,19), (42153,91), (19706,512)] (by decide +kernel)
private theorem r54222 : OptReplay.Span certDb 54222 54223 :=
  OptReplay.advanceRup certDb 54222 [(36677,321), (494,337), (4073,313), (7510,464), (31800,512)] (by decide +kernel)
private theorem r54223 : OptReplay.Span certDb 54223 54224 :=
  OptReplay.advanceRup certDb 54223 [(36677,321), (37700,265), (54222,369), (40838,312), (42729,465), (36802,337), (7510,512)] (by decide +kernel)
private theorem r54224 : OptReplay.Span certDb 54224 54225 :=
  OptReplay.advanceRup certDb 54224 [(22399,402), (21868,467), (21380,418), (27317,451), (23825,491), (2057,499), (332,443), (54223,361), (7490,312), (7520,488), (23435,320), (621,512)] (by decide +kernel)
private theorem r54225 : OptReplay.Span certDb 54225 54226 :=
  OptReplay.advanceRup certDb 54225 [(7490,312), (7520,488), (23435,320), (621,512)] (by decide +kernel)
private theorem r54226 : OptReplay.Span certDb 54226 54227 :=
  OptReplay.advanceRup certDb 54226 [(58,441), (35658,465), (163,457), (49988,481), (7510,336), (32076,512)] (by decide +kernel)
private theorem r54227 : OptReplay.Span certDb 54227 54228 :=
  OptReplay.advanceRup certDb 54227 [(37700,265), (494,369), (50465,353), (14095,400), (7518,480), (34935,512)] (by decide +kernel)
private theorem r54228 : OptReplay.Span certDb 54228 54229 :=
  OptReplay.advanceRup certDb 54228 [(37700,265), (21380,418), (27317,451), (38893,448), (54223,442), (2617,483), (54226,489), (54227,337), (7510,464), (42729,368), (34987,481), (489,353), (7518,512)] (by decide +kernel)
private theorem r54229 : OptReplay.Span certDb 54229 54230 :=
  OptReplay.advanceRup certDb 54229 [(37700,265), (36677,321), (31800,312), (34987,481), (36802,337), (25637,353), (7518,512)] (by decide +kernel)
private theorem r54230 : OptReplay.Span certDb 54230 54231 :=
  OptReplay.advanceRup certDb 54230 [(21380,418), (27317,451), (38893,448), (54225,360), (36677,321), (37700,265), (54228,498), (25258,443), (25628,483), (54229,465), (7510,336), (36802,313), (14110,472), (54157,512)] (by decide +kernel)
private theorem r54231 : OptReplay.Span certDb 54231 54232 :=
  OptReplay.advanceRup certDb 54231 [(44821,225), (1029,169), (7430,228), (7390,172), (54190,512)] (by decide +kernel)
private theorem r54232 : OptReplay.Span certDb 54232 54233 :=
  OptReplay.advanceRup certDb 54232 [(997,193), (1044,137), (974,209), (54231,161), (54125,229), (7430,224), (36002,233), (7434,236), (47592,133), (54150,512)] (by decide +kernel)
private theorem r54233 : OptReplay.Span certDb 54233 54234 :=
  OptReplay.advanceRup certDb 54233 [(7434,236), (7430,224), (7380,164), (54183,173), (14067,204), (49378,185), (14002,136), (5647,245), (5871,181), (7383,216), (854,241), (42507,177), (16692,512)] (by decide +kernel)
private theorem r54234 : OptReplay.Span certDb 54234 54235 :=
  OptReplay.advanceRup certDb 54234 [(7430,224), (7380,164), (43535,149), (54232,129), (7434,236), (54233,192), (43517,177), (995,185), (6021,153), (5523,249), (48895,137), (7393,168), (53102,141), (53417,172), (6182,201), (17266,221), (869,205), (16663,512)] (by decide +kernel)
private theorem r54235 : OptReplay.Span certDb 54235 54236 :=
  OptReplay.advanceRup certDb 54235 [(7430,224), (7380,164), (43535,149), (54232,129), (54234,232), (887,137), (5897,153), (877,201), (53102,141), (53417,172), (17266,221), (42167,205), (16663,512)] (by decide +kernel)
private theorem r54236 : OptReplay.Span certDb 54236 54237 :=
  OptReplay.advanceRup certDb 54236 [(48907,244), (5705,512)] (by decide +kernel)
private theorem r54237 : OptReplay.Span certDb 54237 54238 :=
  OptReplay.advanceRup certDb 54237 [(50224,255), (917,223), (948,215), (45965,247), (7425,512)] (by decide +kernel)
private theorem r54238 : OptReplay.Span certDb 54238 54239 :=
  OptReplay.advanceRup certDb 54238 [(7380,164), (43535,149), (54236,133), (54235,228), (54125,136), (5992,173), (5968,221), (854,241), (887,233), (1040,153), (7390,168), (49378,185), (7426,216), (49366,193), (46985,201), (48826,249), (35116,177), (41271,310), (49305,206), (54237,199), (7409,326), (681,295), (33942,375), (34707,287), (7296,38), (7381,166), (7439,246), (7377,158), (52983,215), (45817,150), (5634,512)] (by decide +kernel)
private theorem r54239 : OptReplay.Span certDb 54239 54240 :=
  OptReplay.advanceRup certDb 54239 [(899,205), (43535,149), (5992,173), (5968,221), (53595,141), (7390,168), (7426,216), (1028,137), (6209,153), (6090,201), (16663,512)] (by decide +kernel)
private theorem r54240 : OptReplay.Span certDb 54240 54241 :=
  OptReplay.advanceRup certDb 54240 [(7390,168), (48790,237), (5926,233), (7434,512)] (by decide +kernel)
private theorem r54241 : OptReplay.Span certDb 54241 54242 :=
  OptReplay.advanceRup certDb 54241 [(54239,165), (54240,172), (5844,237), (7434,232), (5896,225), (22861,177), (5905,217), (14045,244), (7426,220), (5672,149), (33109,512)] (by decide +kernel)
private theorem r54242 : OptReplay.Span certDb 54242 54243 :=
  OptReplay.advanceRup certDb 54242 [(54232,129), (41299,262), (54238,160), (54241,229), (7430,224), (5896,233), (911,177), (909,193), (7434,236), (41271,310), (54183,173), (14067,204), (49343,149), (48790,164), (48917,212), (44759,79), (7324,334), (3322,383), (5094,295), (7345,126), (7296,38), (46259,512)] (by decide +kernel)
private theorem r54243 : OptReplay.Span certDb 54243 54244 :=
  OptReplay.advanceRup certDb 54243 [(1021,177), (1040,137), (6026,225), (6209,169), (6100,217), (7430,228), (7390,172), (14016,204), (5664,245), (42167,165), (14045,512)] (by decide +kernel)
private theorem r54244 : OptReplay.Span certDb 54244 54245 :=
  OptReplay.advanceRup certDb 54244 [(54242,157), (7376,152), (1040,137), (54243,161), (7380,164), (53707,233), (7434,236), (54130,229), (7430,224), (6021,193), (14067,204), (54183,173), (5869,189), (5871,181), (14002,132), (48832,149), (7374,512)] (by decide +kernel)
private theorem r54245 : OptReplay.Span certDb 54245 54246 :=
  OptReplay.advanceRup certDb 54245 [(47066,129), (54195,209), (908,201), (912,177), (7349,192), (7392,168), (878,233), (7434,236), (828,245), (54117,512)] (by decide +kernel)
private theorem r54246 : OptReplay.Span certDb 54246 54247 :=
  OptReplay.advanceRup certDb 54246 [(7369,148), (47012,213), (7380,164), (43535,157), (7376,152), (54245,225), (7430,228), (831,245), (904,133), (5845,237), (14004,192), (7434,232), (40340,168), (54115,512)] (by decide +kernel)
private theorem r54247 : OptReplay.Span certDb 54247 54248 :=
  OptReplay.advanceRup certDb 54247 [(909,225), (7376,152), (6201,177), (40736,204), (5964,165), (5665,245), (14045,512)] (by decide +kernel)
private theorem r54248 : OptReplay.Span certDb 54248 54249 :=
  OptReplay.advanceRup certDb 54248 [(47012,213), (47058,133), (14004,192), (909,225), (943,217), (7426,220), (54247,156), (43535,165), (49343,237), (5672,245), (7434,232), (14045,176), (5919,512)] (by decide +kernel)
private theorem r54249 : OptReplay.Span certDb 54249 54250 :=
  OptReplay.advanceRup certDb 54249 [(32670,83), (32487,468), (25708,413), (41778,405), (54244,145), (7369,148), (47012,213), (54246,160), (54248,229), (7430,224), (47066,129), (909,193), (7349,208), (14004,132), (54137,512)] (by decide +kernel)
private theorem r54250 : OptReplay.Span certDb 54250 54251 :=
  OptReplay.advanceRup certDb 54250 [(909,161), (878,233), (7380,164), (7434,236), (5859,512)] (by decide +kernel)
private theorem r54251 : OptReplay.Span certDb 54251 54252 :=
  OptReplay.advanceRup certDb 54251 [(7369,148), (47012,213), (7419,208), (54137,133), (14004,192), (48887,129), (938,217), (47385,201), (41299,262), (7426,220), (54250,225), (7430,228), (54139,237), (7434,232), (5712,241), (5909,177), (5499,249), (41271,310), (48527,382), (3340,279), (3322,335), (3227,375), (383,359), (7370,150), (48642,247), (7439,512)] (by decide +kernel)
private theorem r54252 : OptReplay.Span certDb 54252 54253 :=
  OptReplay.advanceRup certDb 54252 [(47012,213), (47058,133), (7419,208), (969,193), (850,241), (972,177), (54147,237), (7382,160), (7434,232), (5908,201), (49936,152), (54243,156), (43535,165), (5672,245), (14045,512)] (by decide +kernel)
private theorem r54253 : OptReplay.Span certDb 54253 54254 :=
  OptReplay.advanceRup certDb 54253 [(7419,208), (7354,196), (54147,237), (850,241), (972,177), (900,165), (7434,232), (7382,160), (14045,244), (5905,217), (33109,221), (7426,512)] (by decide +kernel)
private theorem r54254 : OptReplay.Span certDb 54254 54255 :=
  OptReplay.advanceRup certDb 54254 [(54252,149), (54253,212), (36811,197), (54172,165), (7380,160), (54148,169), (7390,172), (5835,237), (7434,232), (54155,512)] (by decide +kernel)
private theorem r54255 : OptReplay.Span certDb 54255 54256 :=
  OptReplay.advanceRup certDb 54255 [(54153,233), (34351,237), (7434,512)] (by decide +kernel)
private theorem r54256 : OptReplay.Span certDb 54256 54257 :=
  OptReplay.advanceRup certDb 54256 [(904,165), (7380,160), (54255,213), (7419,208), (972,177), (6083,217), (14045,244), (7426,220), (33109,512)] (by decide +kernel)
private theorem r54257 : OptReplay.Span certDb 54257 54258 :=
  OptReplay.advanceRup certDb 54257 [(54254,192), (883,233), (54142,237), (7434,512)] (by decide +kernel)
private theorem r54258 : OptReplay.Span certDb 54258 54259 :=
  OptReplay.advanceRup certDb 54258 [(54252,149), (54256,133), (54257,512)] (by decide +kernel)
private theorem r54259 : OptReplay.Span certDb 54259 54260 :=
  OptReplay.advanceRup certDb 54259 [(883,233), (54142,237), (7434,512)] (by decide +kernel)
private theorem r54260 : OptReplay.Span certDb 54260 54261 :=
  OptReplay.advanceRup certDb 54260 [(54259,193), (54147,212), (867,197), (5835,173), (54172,165), (7390,168), (54154,136), (7380,160), (1028,512)] (by decide +kernel)
private theorem r54261 : OptReplay.Span certDb 54261 54262 :=
  OptReplay.advanceRup certDb 54261 [(7434,232), (54155,213), (5889,209), (7419,512)] (by decide +kernel)
private theorem r54262 : OptReplay.Span certDb 54262 54263 :=
  OptReplay.advanceRup certDb 54262 [(54259,193), (54261,236), (54147,212), (54260,148), (47012,512)] (by decide +kernel)
private theorem r54263 : OptReplay.Span certDb 54263 54264 :=
  OptReplay.advanceRup certDb 54263 [(54262,132), (47058,149), (904,165), (54255,213), (7380,160), (7419,208), (6009,512)] (by decide +kernel)
private theorem r54264 : OptReplay.Span certDb 54264 54265 :=
  OptReplay.advanceRup certDb 54264 [(54258,224), (54263,512)] (by decide +kernel)
private theorem r54265 : OptReplay.Span certDb 54265 54266 :=
  OptReplay.advanceRup certDb 54265 [(7430,224), (969,193), (54146,237), (54261,512)] (by decide +kernel)
private theorem r54266 : OptReplay.Span certDb 54266 54267 :=
  OptReplay.advanceRup certDb 54266 [(7434,232), (54152,512)] (by decide +kernel)
private theorem r54267 : OptReplay.Span certDb 54267 54268 :=
  OptReplay.advanceRup certDb 54267 [(964,173), (54144,169), (7390,512)] (by decide +kernel)
private theorem r54268 : OptReplay.Span certDb 54268 54269 :=
  OptReplay.advanceRup certDb 54268 [(68,409), (48752,429), (40544,397), (45711,421), (54249,27), (1236,412), (22607,469), (367,405), (54251,144), (54264,229), (7430,224), (54265,209), (7419,212), (54266,236), (47012,149), (54267,133), (54259,193), (54150,129), (16635,196), (868,205), (5642,245), (927,221), (14067,232), (44710,248), (799,512)] (by decide +kernel)
private theorem r54269 : OptReplay.Span certDb 54269 54270 :=
  OptReplay.advanceRup certDb 54269 [(16942,509), (22399,402), (22389,458), (46094,500), (31331,90), (36692,469), (47040,413), (16866,512)] (by decide +kernel)
private theorem r54270 : OptReplay.Span certDb 54270 54271 :=
  OptReplay.advanceRup certDb 54270 [(34675,457), (21389,440), (3138,425), (54268,512)] (by decide +kernel)
private theorem r54271 : OptReplay.Span certDb 54271 54272 :=
  OptReplay.advanceRup certDb 54271 [(7430,224), (887,137), (842,241), (5896,161), (5894,177), (41758,172), (7380,164), (5655,245), (40610,181), (16692,512)] (by decide +kernel)
private theorem r54272 : OptReplay.Span certDb 54272 54273 :=
  OptReplay.advanceRup certDb 54272 [(7430,224), (54183,192), (40610,181), (5736,241), (909,161), (6019,177), (16692,512)] (by decide +kernel)
private theorem r54273 : OptReplay.Span certDb 54273 54274 :=
  OptReplay.advanceRup certDb 54273 [(54266,236), (7430,224), (54272,173), (7390,168), (49378,185), (49366,193), (14067,204), (34610,189), (5417,253), (16712,248), (7355,156), (5529,161), (54233,512)] (by decide +kernel)
private theorem r54274 : OptReplay.Span certDb 54274 54275 :=
  OptReplay.advanceRup certDb 54274 [(1735,425), (54266,236), (54145,133), (54271,233), (54273,244), (53617,156), (5644,173), (5647,205), (7390,168), (14067,192), (49366,512)] (by decide +kernel)
private theorem r54275 : OptReplay.Span certDb 54275 54276 :=
  OptReplay.advanceRup certDb 54275 [(7430,224), (54274,213), (7419,208), (969,193), (5889,233), (54146,237), (7434,512)] (by decide +kernel)
private theorem r54276 : OptReplay.Span certDb 54276 54277 :=
  OptReplay.advanceRup certDb 54276 [(7419,208), (969,193), (54252,149), (54253,132), (54256,512)] (by decide +kernel)
private theorem r54277 : OptReplay.Span certDb 54277 54278 :=
  OptReplay.advanceRup certDb 54277 [(7419,208), (969,193), (54276,224), (6009,161), (5889,233), (7380,164), (7434,236), (904,133), (54147,512)] (by decide +kernel)
private theorem r54278 : OptReplay.Span certDb 54278 54279 :=
  OptReplay.advanceRup certDb 54278 [(6147,161), (8648,137), (14002,512)] (by decide +kernel)
private theorem r54279 : OptReplay.Span certDb 54279 54280 :=
  OptReplay.advanceRup certDb 54279 [(54278,209), (14075,248), (5529,161), (41673,137), (14002,512)] (by decide +kernel)
private theorem r54280 : OptReplay.Span certDb 54280 54281 :=
  OptReplay.advanceRup certDb 54280 [(7434,236), (827,245), (5835,173), (5829,221), (7390,168), (7426,216), (49366,193), (54279,225), (7410,200), (53832,160), (6090,512)] (by decide +kernel)
private theorem r54281 : OptReplay.Span certDb 54281 54282 :=
  OptReplay.advanceRup certDb 54281 [(887,137), (1735,425), (7390,168), (41758,160), (5926,512)] (by decide +kernel)
private theorem r54282 : OptReplay.Span certDb 54282 54283 :=
  OptReplay.advanceRup certDb 54282 [(1735,425), (54275,228), (54277,212), (47012,149), (54255,133), (54280,232), (887,137), (54281,172), (5975,157), (5974,165), (959,205), (14016,216), (7380,160), (5905,512)] (by decide +kernel)
private theorem r54283 : OptReplay.Span certDb 54283 54284 :=
  OptReplay.advanceRup certDb 54283 [(5835,237), (5974,165), (5662,245), (49548,221), (7434,232), (53162,249), (7426,216), (14075,208), (5885,225), (6079,177), (14045,512)] (by decide +kernel)
private theorem r54284 : OptReplay.Span certDb 54284 54285 :=
  OptReplay.advanceRup certDb 54284 [(54283,173), (7390,168), (1014,185), (1020,177), (1028,137), (7371,152), (6099,217), (7426,220), (5962,157), (926,205), (14016,512)] (by decide +kernel)
private theorem r54285 : OptReplay.Span certDb 54285 54286 :=
  OptReplay.advanceRup certDb 54285 [(848,241), (947,153), (7382,224), (7371,184), (6020,193), (40731,512)] (by decide +kernel)
private theorem r54286 : OptReplay.Span certDb 54286 54287 :=
  OptReplay.advanceRup certDb 54286 [(1030,129), (54285,176), (971,209), (6091,193), (7349,512)] (by decide +kernel)
private theorem r54287 : OptReplay.Span certDb 54287 54288 :=
  OptReplay.advanceRup certDb 54287 [(1735,425), (54284,161), (7380,164), (5961,221), (5974,173), (7426,216), (7390,168), (54286,137), (904,133), (41758,512)] (by decide +kernel)
private theorem r54288 : OptReplay.Span certDb 54288 54289 :=
  OptReplay.advanceRup certDb 54288 [(7419,208), (45711,421), (900,197), (904,133), (14004,192), (7354,148), (54139,237), (54138,512)] (by decide +kernel)
private theorem r54289 : OptReplay.Span certDb 54289 54290 :=
  OptReplay.advanceRup certDb 54289 [(7419,208), (14004,192), (48887,129), (938,217), (909,225), (5540,249), (6138,177), (7426,220), (14045,244), (7350,152), (5659,157), (5656,205), (40736,512)] (by decide +kernel)
private theorem r54290 : OptReplay.Span certDb 54290 54291 :=
  OptReplay.advanceRup certDb 54290 [(47058,149), (905,157), (7426,220), (33956,205), (33109,245), (14016,136), (51567,180), (53158,249), (1028,169), (53354,512)] (by decide +kernel)
private theorem r54291 : OptReplay.Span certDb 54291 54292 :=
  OptReplay.advanceRup certDb 54291 [(54290,216), (6081,169), (6079,177), (5995,225), (7390,172), (14045,244), (5671,512)] (by decide +kernel)
private theorem r54292 : OptReplay.Span certDb 54292 54293 :=
  OptReplay.advanceRup certDb 54292 [(45711,421), (54282,145), (1735,425), (54287,213), (7419,208), (54288,165), (7380,160), (54289,132), (54291,512)] (by decide +kernel)
private theorem r54293 : OptReplay.Span certDb 54293 54294 :=
  OptReplay.advanceRup certDb 54293 [(909,193), (911,177), (40562,249), (44821,129), (7349,208), (6007,169), (5995,217), (7390,172), (53354,181), (7426,220), (49548,213), (17266,165), (36563,189), (14004,132), (48832,149), (14054,236), (7374,156), (47592,512)] (by decide +kernel)
private theorem r54294 : OptReplay.Span certDb 54294 54295 :=
  OptReplay.advanceRup certDb 54294 [(53163,244), (837,181), (52069,188), (1008,173), (5651,237), (5689,213), (7390,168), (7434,232), (7419,208), (40766,512)] (by decide +kernel)
private theorem r54295 : OptReplay.Span certDb 54295 54296 :=
  OptReplay.advanceRup certDb 54295 [(938,217), (6005,169), (7426,220), (7390,172), (17266,512)] (by decide +kernel)
private theorem r54296 : OptReplay.Span certDb 54296 54297 :=
  OptReplay.advanceRup certDb 54296 [(7380,164), (7430,224), (54183,232), (962,181), (5691,245), (841,241), (5887,177), (16692,512)] (by decide +kernel)
private theorem r54297 : OptReplay.Span certDb 54297 54298 :=
  OptReplay.advanceRup certDb 54297 [(7380,164), (7430,224), (54295,193), (14004,212), (54296,173), (7390,168), (49311,204), (5731,241), (971,177), (51508,245), (958,181), (16692,512)] (by decide +kernel)
private theorem r54298 : OptReplay.Span certDb 54298 54299 :=
  OptReplay.advanceRup certDb 54298 [(1030,129), (6020,193), (7349,512)] (by decide +kernel)
private theorem r54299 : OptReplay.Span certDb 54299 54300 :=
  OptReplay.advanceRup certDb 54299 [(54298,137), (14002,172), (5691,245), (17266,221), (7426,216), (14075,248), (48394,192), (5511,512)] (by decide +kernel)
private theorem r54300 : OptReplay.Span certDb 54300 54301 :=
  OptReplay.advanceRup certDb 54300 [(1735,425), (22389,458), (24647,499), (34245,115), (46550,3), (148,483), (21868,467), (34250,443), (16942,509), (22399,402), (46094,500), (31331,90), (32580,493), (53608,444), (54269,453), (53609,388), (31284,460), (24278,437), (40544,397), (45711,421), (16866,412), (367,405), (54282,145), (54292,229), (7430,224), (54293,161), (7380,164), (54294,133), (54297,209), (7419,212), (54299,169), (7390,172), (5691,245), (42167,205), (17266,221), (7426,216), (14075,248), (799,233), (5511,193), (14067,512)] (by decide +kernel)
private theorem r54301 : OptReplay.Span certDb 54301 54302 :=
  OptReplay.advanceRup certDb 54301 [(7426,216), (7349,128), (54183,232), (914,153), (803,249), (52185,137), (877,201), (16663,512)] (by decide +kernel)
private theorem r54302 : OptReplay.Span certDb 54302 54303 :=
  OptReplay.advanceRup certDb 54302 [(7390,172), (42167,205), (1025,141), (17266,221), (7426,216), (54301,192), (910,129), (5511,249), (23604,137), (7348,512)] (by decide +kernel)
private theorem r54303 : OptReplay.Span certDb 54303 54304 :=
  OptReplay.advanceRup certDb 54303 [(7380,164), (7430,224), (54297,209), (54302,168), (54298,137), (14002,172), (42167,205), (1025,141), (17266,221), (7426,216), (54301,192), (5727,241), (878,233), (7361,512)] (by decide +kernel)
private theorem r54304 : OptReplay.Span certDb 54304 54305 :=
  OptReplay.advanceRup certDb 54304 [(7430,224), (54293,161), (7380,164), (54303,132), (54236,157), (53163,244), (7376,152), (837,181), (52069,188), (5651,237), (933,221), (7434,232), (7426,216), (36568,192), (5903,512)] (by decide +kernel)
private theorem r54305 : OptReplay.Span certDb 54305 54306 :=
  OptReplay.advanceRup certDb 54305 [(904,133), (1735,425), (878,233), (7434,236), (5843,173), (7390,168), (41758,136), (6020,512)] (by decide +kernel)
private theorem r54306 : OptReplay.Span certDb 54306 54307 :=
  OptReplay.advanceRup certDb 54306 [(904,133), (1735,425), (5974,173), (5961,221), (7390,168), (41758,136), (7426,216), (54286,512)] (by decide +kernel)
private theorem r54307 : OptReplay.Span certDb 54307 54308 :=
  OptReplay.advanceRup certDb 54307 [(1735,425), (7380,164), (900,197), (904,133), (54306,213), (14004,192), (7354,148), (54305,225), (5845,237), (43535,157), (7434,232), (7376,152), (53622,137), (5903,217), (14002,172), (14016,204), (42167,512)] (by decide +kernel)
private theorem r54308 : OptReplay.Span certDb 54308 54309 :=
  OptReplay.advanceRup certDb 54308 [(900,197), (5961,213), (7354,512)] (by decide +kernel)
private theorem r54309 : OptReplay.Span certDb 54309 54310 :=
  OptReplay.advanceRup certDb 54309 [(909,225), (943,217), (7426,220), (33109,245), (54308,165), (14045,176), (6201,153), (5919,233), (7376,156), (7434,236), (5832,512)] (by decide +kernel)
private theorem r54310 : OptReplay.Span certDb 54310 54311 :=
  OptReplay.advanceRup certDb 54310 [(7426,220), (33956,205), (49548,173), (5962,157), (7390,168), (14016,136), (1028,512)] (by decide +kernel)
private theorem r54311 : OptReplay.Span certDb 54311 54312 :=
  OptReplay.advanceRup certDb 54311 [(54310,216), (847,241), (946,137), (7361,232), (5885,225), (5497,249), (43987,169), (7390,172), (52644,245), (5975,157), (7376,152), (6097,177), (5974,165), (14045,512)] (by decide +kernel)
private theorem r54312 : OptReplay.Span certDb 54312 54313 :=
  OptReplay.advanceRup certDb 54312 [(54309,193), (14004,512)] (by decide +kernel)
private theorem r54313 : OptReplay.Span certDb 54313 54314 :=
  OptReplay.advanceRup certDb 54313 [(914,225), (1029,169), (41642,232), (53090,201), (5922,185), (36580,241), (7392,176), (37380,512)] (by decide +kernel)
private theorem r54314 : OptReplay.Span certDb 54314 54315 :=
  OptReplay.advanceRup certDb 54314 [(53609,388), (48752,429), (22389,458), (24647,499), (34245,115), (46550,3), (148,483), (21868,467), (34250,443), (16942,509), (22399,402), (46094,500), (31331,90), (32580,493), (53608,444), (54269,453), (31284,460), (24278,437), (32532,18), (32533,59), (45774,485), (53610,123), (40544,397), (38893,448), (52261,473), (54105,497), (34675,457), (45711,421), (43591,35), (31772,475), (54270,400), (1735,425), (346,409), (40381,441), (54300,468), (41778,405), (1941,413), (54244,145), (54304,228), (54307,160), (54248,149), (54311,213), (54312,132), (905,157), (904,165), (7376,152), (54291,209), (54313,129), (7349,192), (943,217), (40736,204), (7426,220), (33956,512)] (by decide +kernel)
private theorem r54315 : OptReplay.Span certDb 54315 54316 :=
  OptReplay.advanceRup certDb 54315 [(169,401), (58,441), (21389,512)] (by decide +kernel)
private theorem r54316 : OptReplay.Span certDb 54316 54317 :=
  OptReplay.advanceRup certDb 54316 [(54315,489), (21868,467), (38893,448), (7510,336), (616,329), (494,369), (23661,257), (54314,480), (60,409), (40551,441), (1694,401), (50204,512)] (by decide +kernel)
private theorem r54317 : OptReplay.Span certDb 54317 54318 :=
  OptReplay.advanceRup certDb 54317 [(27317,451), (690,275), (649,339), (37735,379), (31072,370), (3977,363), (44670,291), (50173,347), (40829,282), (5231,315), (5148,331), (54053,395), (42251,267), (569,355), (38893,448), (54061,506), (16942,509), (21868,467), (22389,458), (22399,402), (54220,344), (54224,411), (54230,490), (34250,443), (34245,115), (46094,500), (34475,98), (53609,388), (31772,475), (148,483), (24647,499), (54223,361), (31331,90), (34959,477), (43591,35), (46550,3), (25703,107), (52913,42), (7490,312), (28622,281), (52878,305), (54055,273), (32580,493), (32532,18), (25216,289), (621,321), (23325,385), (53608,444), (32533,59), (54112,75), (54316,464), (1713,441), (31718,512)] (by decide +kernel)
private theorem r54318 : OptReplay.Span certDb 54318 54319 :=
  OptReplay.advanceRup certDb 54318 [(22399,402), (21380,418), (2809,475), (54224,345), (7516,512)] (by decide +kernel)
private theorem r54319 : OptReplay.Span certDb 54319 54320 :=
  OptReplay.advanceRup certDb 54319 [(494,369), (624,313), (626,265), (4904,273), (7500,442), (45530,512)] (by decide +kernel)
private theorem r54320 : OptReplay.Span certDb 54320 54321 :=
  OptReplay.advanceRup certDb 54320 [(690,275), (649,339), (37735,379), (31072,370), (3977,363), (44670,291), (50173,347), (40829,282), (5231,315), (5148,331), (54053,395), (42251,267), (569,355), (38893,448), (21380,418), (54317,416), (46537,465), (45566,409), (40164,489), (36659,441), (201,481), (3152,401), (244,473), (3087,457), (14116,506), (21868,467), (7510,336), (54318,411), (54109,475), (7516,344), (616,329), (54319,281), (16767,264), (50204,304), (36803,512)] (by decide +kernel)
private theorem r54321 : OptReplay.Span certDb 54321 54322 :=
  OptReplay.advanceRup certDb 54321 [(7516,474), (38362,507), (27415,467), (7508,458), (23233,491), (39800,443), (37179,402), (2016,499), (7520,360), (7500,312), (16835,368), (45373,512)] (by decide +kernel)
private theorem r54322 : OptReplay.Span certDb 54322 54323 :=
  OptReplay.advanceRup certDb 54322 [(27415,467), (7510,336), (30660,273), (7470,402), (32084,321), (38362,507), (332,411), (22942,499), (52752,257), (21389,280), (44772,369), (678,265), (31843,497), (33474,473), (16835,512)] (by decide +kernel)
private theorem r54323 : OptReplay.Span certDb 54323 54324 :=
  OptReplay.advanceRup certDb 54323 [(5671,245), (53195,512)] (by decide +kernel)
private theorem r54324 : OptReplay.Span certDb 54324 54325 :=
  OptReplay.advanceRup certDb 54324 [(1168,79), (1249,206), (40422,167), (38623,39), (1240,512)] (by decide +kernel)
private theorem r54325 : OptReplay.Span certDb 54325 54326 :=
  OptReplay.advanceRup certDb 54325 [(47012,213), (45963,237), (49868,164), (50228,181), (5432,253), (38839,512)] (by decide +kernel)
private theorem r54326 : OptReplay.Span certDb 54326 54327 :=
  OptReplay.advanceRup certDb 54326 [(45915,359), (3254,287), (41282,512)] (by decide +kernel)
private theorem r54327 : OptReplay.Span certDb 54327 54328 :=
  OptReplay.advanceRup certDb 54327 [(41270,328), (50423,313), (44944,321), (616,345), (50425,512)] (by decide +kernel)
private theorem r54328 : OptReplay.Span certDb 54328 54329 :=
  OptReplay.advanceRup certDb 54328 [(3269,359), (3311,287), (41282,512)] (by decide +kernel)
private theorem r54329 : OptReplay.Span certDb 54329 54330 :=
  OptReplay.advanceRup certDb 54329 [(49928,215), (7420,336), (814,239), (5624,207), (7435,360), (54327,512)] (by decide +kernel)
private theorem r54330 : OptReplay.Span certDb 54330 54331 :=
  OptReplay.advanceRup certDb 54330 [(54329,247), (49928,215), (7420,336), (52059,255), (41270,328), (44944,321), (656,297), (50430,264), (540,361), (31098,312), (7435,238), (31926,289), (41099,167), (7381,512)] (by decide +kernel)
private theorem r54331 : OptReplay.Span certDb 54331 54332 :=
  OptReplay.advanceRup certDb 54331 [(49928,215), (970,209), (910,225), (997,145), (41589,184), (6177,177), (41271,310), (6179,153), (52059,255), (46831,249), (7443,382), (54328,343), (7420,336), (43711,295), (54326,367), (939,217), (6178,169), (879,233), (49959,143), (996,161), (38466,319), (720,279), (33723,351), (3336,303), (54329,247), (7425,222), (54330,206), (40422,167), (42061,239), (45690,191), (918,159), (917,199), (7381,288), (7435,360), (41322,321), (14040,312), (23617,280), (50433,512)] (by decide +kernel)
private theorem r54332 : OptReplay.Span certDb 54332 54333 :=
  OptReplay.advanceRup certDb 54332 [(52059,255), (49928,215), (970,209), (996,161), (910,225), (997,145), (46831,249), (41589,184), (879,233), (6179,153), (6178,169), (939,217), (6177,177), (7443,382), (41271,310), (54326,367), (54328,343), (43711,295), (54331,287), (41282,358), (17709,326), (3280,303), (3281,279), (38856,351), (54329,247), (54330,206), (7425,222), (42061,239), (918,159), (7435,360), (7377,280), (50433,512)] (by decide +kernel)
private theorem r54333 : OptReplay.Span certDb 54333 54334 :=
  OptReplay.advanceRup certDb 54333 [(38466,319), (3226,375), (7405,312), (7439,368), (17288,512)] (by decide +kernel)
private theorem r54334 : OptReplay.Span certDb 54334 54335 :=
  OptReplay.advanceRup certDb 54334 [(49928,215), (52059,255), (7425,222), (43711,295), (54328,343), (40422,167), (45690,191), (7381,288), (54333,287), (41282,358), (20122,319), (45006,375), (7405,312), (7439,368), (17288,512)] (by decide +kernel)
private theorem r54335 : OptReplay.Span certDb 54335 54336 :=
  OptReplay.advanceRup certDb 54335 [(44942,327), (23554,512)] (by decide +kernel)
private theorem r54336 : OptReplay.Span certDb 54336 54337 :=
  OptReplay.advanceRup certDb 54336 [(44600,271), (50340,262), (17588,512)] (by decide +kernel)
private theorem r54337 : OptReplay.Span certDb 54337 54338 :=
  OptReplay.advanceRup certDb 54337 [(49928,215), (5633,151), (47501,199), (41285,512)] (by decide +kernel)
private theorem r54338 : OptReplay.Span certDb 54338 54339 :=
  OptReplay.advanceRup certDb 54338 [(997,145), (38842,185), (41589,201), (970,209), (996,161), (910,225), (41270,168), (53557,249), (43670,512)] (by decide +kernel)
private theorem r54339 : OptReplay.Span certDb 54339 54340 :=
  OptReplay.advanceRup certDb 54339 [(38842,185), (7405,312), (49928,215), (970,209), (7420,336), (52059,255), (996,161), (54337,167), (7381,288), (714,305), (31926,329), (40826,345), (54338,206), (17288,369), (33863,223), (858,239), (46163,231), (52038,297), (7427,216), (41268,352), (50882,169), (41930,249), (23594,264), (4447,361), (16710,512)] (by decide +kernel)
private theorem r54340 : OptReplay.Span certDb 54340 54341 :=
  OptReplay.advanceRup certDb 54340 [(52059,255), (910,225), (38537,153), (54326,367), (43711,295), (54335,319), (54336,326), (38708,270), (41759,303), (49878,375), (49928,215), (970,209), (54328,343), (7420,336), (5769,241), (38842,185), (996,161), (54334,207), (7439,368), (41724,329), (497,305), (54338,512)] (by decide +kernel)
private theorem r54341 : OptReplay.Span certDb 54341 54342 :=
  OptReplay.advanceRup certDb 54341 [(41724,369), (7439,246), (996,161), (54337,167), (54339,190), (7381,288), (5594,231), (4701,353), (41268,512)] (by decide +kernel)
private theorem r54342 : OptReplay.Span certDb 54342 54343 :=
  OptReplay.advanceRup certDb 54342 [(5769,241), (38842,185), (38537,153), (656,297), (54341,175), (7391,168), (14065,232), (50882,217), (36875,512)] (by decide +kernel)
private theorem r54343 : OptReplay.Span certDb 54343 54344 :=
  OptReplay.advanceRup certDb 54343 [(970,209), (996,161), (910,225), (811,249), (43670,512)] (by decide +kernel)
private theorem r54344 : OptReplay.Span certDb 54344 54345 :=
  OptReplay.advanceRup certDb 54344 [(54326,367), (43711,295), (54335,319), (54336,326), (38708,270), (743,287), (3281,359), (41282,512)] (by decide +kernel)
private theorem r54345 : OptReplay.Span certDb 54345 54346 :=
  OptReplay.advanceRup certDb 54345 [(34719,369), (44602,313), (7439,246), (7405,190), (5617,512)] (by decide +kernel)
private theorem r54346 : OptReplay.Span certDb 54346 54347 :=
  OptReplay.advanceRup certDb 54346 [(49275,255), (5769,241), (54343,169), (38842,185), (970,209), (996,161), (997,145), (54338,328), (54342,337), (7420,214), (49928,175), (7391,296), (46789,289), (7381,166), (54345,273), (7448,320), (7370,150), (33575,313), (6114,191), (7405,512)] (by decide +kernel)
private theorem r54347 : OptReplay.Span certDb 54347 54348 :=
  OptReplay.advanceRup certDb 54347 [(997,145), (5769,241), (38842,185), (41589,201), (38537,153), (910,225), (49275,255), (54326,367), (54328,343), (43711,295), (54335,319), (54336,326), (38708,270), (43735,351), (41759,303), (49878,375), (54344,279), (54346,304), (44661,329), (7416,334), (664,287), (43938,359), (41282,512)] (by decide +kernel)
private theorem r54348 : OptReplay.Span certDb 54348 54349 :=
  OptReplay.advanceRup certDb 54348 [(40418,175), (43577,247), (36486,239), (7391,296), (7439,368), (7367,142), (4169,289), (35392,167), (7381,512)] (by decide +kernel)
private theorem r54349 : OptReplay.Span certDb 54349 54350 :=
  OptReplay.advanceRup certDb 54349 [(7370,272), (54348,191), (7405,312), (41280,158), (44602,329), (692,321), (544,361), (890,231), (7503,352), (54030,289), (4111,369), (7381,166), (7439,246), (5625,512)] (by decide +kernel)
private theorem r54350 : OptReplay.Span certDb 54350 54351 :=
  OptReplay.advanceRup certDb 54350 [(54347,206), (5769,241), (54343,169), (38842,185), (38537,153), (996,161), (910,225), (997,145), (54326,367), (43711,295), (54335,319), (54344,279), (54336,326), (38708,270), (41759,303), (49878,375), (54349,150), (49959,143), (45814,215), (40422,167), (41292,174), (54340,246), (5624,512)] (by decide +kernel)
private theorem r54351 : OptReplay.Span certDb 54351 54352 :=
  OptReplay.advanceRup certDb 54351 [(7405,312), (48300,305), (543,361), (41281,280), (41268,352), (5281,265), (25293,273), (4109,369), (7461,512)] (by decide +kernel)
private theorem r54352 : OptReplay.Span certDb 54352 54353 :=
  OptReplay.advanceRup certDb 54352 [(52054,166), (819,223), (45001,215), (50224,199), (41285,150), (5338,159), (41495,143), (38458,287), (38702,335), (3307,343), (35379,337), (7420,512)] (by decide +kernel)
private theorem r54353 : OptReplay.Span certDb 54353 54354 :=
  OptReplay.advanceRup certDb 54353 [(45001,215), (50224,199), (41285,150), (41495,143), (52054,166), (5338,159), (760,231), (5330,191), (819,223), (54352,319), (54351,278), (743,287), (41529,335), (48275,343), (35379,337), (7420,512)] (by decide +kernel)
private theorem r54354 : OptReplay.Span certDb 54354 54355 :=
  OptReplay.advanceRup certDb 54354 [(45001,215), (698,319), (48275,343), (7420,336), (659,305), (39917,313), (494,345), (40386,353), (7405,190), (41268,230), (5359,512)] (by decide +kernel)
private theorem r54355 : OptReplay.Span certDb 54355 54356 :=
  OptReplay.advanceRup certDb 54355 [(659,305), (40635,353), (41268,512)] (by decide +kernel)
private theorem r54356 : OptReplay.Span certDb 54356 54357 :=
  OptReplay.advanceRup certDb 54356 [(45001,215), (41495,143), (769,223), (5359,231), (774,159), (40524,280), (23610,320), (54355,337), (7420,342), (628,335), (3269,359), (3311,287), (7431,352), (38614,512)] (by decide +kernel)
private theorem r54357 : OptReplay.Span certDb 54357 54358 :=
  OptReplay.advanceRup certDb 54357 [(45001,215), (41495,143), (48300,305), (4109,353), (39917,337), (52829,265), (7449,280), (41268,230), (7420,342), (624,345), (42847,223), (52394,512)] (by decide +kernel)
private theorem r54358 : OptReplay.Span certDb 54358 54359 :=
  OptReplay.advanceRup certDb 54358 [(45001,215), (41495,143), (52054,166), (38458,287), (38702,335), (3307,343), (7420,336), (659,305), (656,329), (494,345), (40386,353), (48278,265), (52881,231), (41268,512)] (by decide +kernel)
private theorem r54359 : OptReplay.Span certDb 54359 54360 :=
  OptReplay.advanceRup certDb 54359 [(38708,270), (54353,247), (7439,368), (54354,279), (54357,313), (54358,319), (54356,191), (7405,512)] (by decide +kernel)
private theorem r54360 : OptReplay.Span certDb 54360 54361 :=
  OptReplay.advanceRup certDb 54360 [(39917,369), (45895,247), (7439,512)] (by decide +kernel)
private theorem r54361 : OptReplay.Span certDb 54361 54362 :=
  OptReplay.advanceRup certDb 54361 [(52059,175), (52054,166), (45001,215), (54359,327), (23554,319), (17709,359), (7487,350), (384,343), (3294,279), (3286,335), (7420,336), (54360,313), (7405,190), (5330,247), (54356,369), (7439,512)] (by decide +kernel)
private theorem r54362 : OptReplay.Span certDb 54362 54363 :=
  OptReplay.advanceRup certDb 54362 [(45001,215), (41495,143), (769,223), (774,159), (35379,512)] (by decide +kernel)
private theorem r54363 : OptReplay.Span certDb 54363 54364 :=
  OptReplay.advanceRup certDb 54363 [(50224,199), (45001,215), (45006,359), (27624,279), (23625,270), (3226,287), (23567,343), (3214,335), (32478,319), (7420,336), (659,305), (54362,191), (7405,312), (543,361), (39917,369), (5058,273), (52038,289), (7479,352), (7461,264), (52833,281), (45952,238), (41281,158), (35490,512)] (by decide +kernel)
private theorem r54364 : OptReplay.Span certDb 54364 54365 :=
  OptReplay.advanceRup certDb 54364 [(45001,215), (50224,199), (41285,150), (39917,369), (5058,273), (7439,246), (52833,281), (5338,159), (7377,512)] (by decide +kernel)
private theorem r54365 : OptReplay.Span certDb 54365 54366 :=
  OptReplay.advanceRup certDb 54365 [(52054,166), (45001,215), (54363,375), (54361,294), (552,359), (696,319), (3310,343), (3338,287), (7420,336), (54364,313), (7405,190), (5330,247), (5359,231), (774,159), (7439,368), (7431,352), (7377,280), (48278,265), (40618,512)] (by decide +kernel)
private theorem r54366 : OptReplay.Span certDb 54366 54367 :=
  OptReplay.advanceRup certDb 54366 [(52054,166), (5330,247), (5359,231), (774,159), (7439,368), (7431,352), (7377,280), (32183,264), (49376,512)] (by decide +kernel)
private theorem r54367 : OptReplay.Span certDb 54367 54368 :=
  OptReplay.advanceRup certDb 54367 [(5769,241), (54343,169), (997,145), (38842,185), (41589,201), (38537,153), (970,209), (996,161), (910,225), (54347,206), (54350,254), (45001,215), (50224,199), (52059,175), (54365,297), (7391,302), (49040,319), (632,343), (663,335), (3225,375), (3280,359), (3337,279), (3336,287), (7420,336), (54366,191), (7405,312), (45895,247), (7439,368), (24842,321), (41724,329), (49877,281), (45373,361), (7377,158), (14073,238), (5347,512)] (by decide +kernel)
private theorem r54368 : OptReplay.Span certDb 54368 54369 :=
  OptReplay.advanceRup certDb 54368 [(45001,215), (50224,199), (41285,150), (49275,206), (49040,319), (632,343), (3225,375), (3280,359), (3336,287), (7420,336), (31122,369), (54366,191), (7439,246), (7405,312), (5338,159), (444,281), (7377,512)] (by decide +kernel)
private theorem r54369 : OptReplay.Span certDb 54369 54370 :=
  OptReplay.advanceRup certDb 54369 [(45001,215), (49275,206), (52059,175), (54368,303), (7391,296), (443,313), (441,337), (7420,342), (36020,263), (34628,375), (3310,295), (633,279), (3307,319), (50340,270), (7405,190), (54353,247), (54356,369), (7439,512)] (by decide +kernel)
private theorem r54370 : OptReplay.Span certDb 54370 54371 :=
  OptReplay.advanceRup certDb 54370 [(44857,151), (43577,207), (41334,231), (7370,272), (7416,328), (7431,352), (37521,281), (3684,265), (3661,345), (49944,512)] (by decide +kernel)
private theorem r54371 : OptReplay.Span certDb 54371 54372 :=
  OptReplay.advanceRup certDb 54371 [(48823,143), (36020,263), (384,351), (3310,295), (633,279), (628,335), (3269,359), (3307,319), (3311,287), (54370,247), (7439,368), (7425,222), (40029,159), (922,167), (45690,207), (49942,329), (7416,512)] (by decide +kernel)
private theorem r54372 : OptReplay.Span certDb 54372 54373 :=
  OptReplay.advanceRup certDb 54372 [(25732,305), (40663,353), (41268,294), (7431,358), (552,512)] (by decide +kernel)
private theorem r54373 : OptReplay.Span certDb 54373 54374 :=
  OptReplay.advanceRup certDb 54373 [(997,145), (910,225), (996,161), (970,209), (38537,153), (5769,241), (38842,185), (41589,201), (54343,169), (54367,376), (54369,255), (48823,143), (54371,343), (7420,336), (31122,369), (7439,246), (44857,151), (43577,207), (41334,231), (54372,273), (7370,278), (19323,329), (720,287), (3281,359), (54338,304), (41517,512)] (by decide +kernel)
private theorem r54374 : OptReplay.Span certDb 54374 54375 :=
  OptReplay.advanceRup certDb 54374 [(3738,273), (3732,305), (40665,329), (54338,512)] (by decide +kernel)
private theorem r54375 : OptReplay.Span certDb 54375 54376 :=
  OptReplay.advanceRup certDb 54375 [(54343,169), (49928,175), (7391,296), (38842,185), (970,209), (996,161), (910,225), (997,145), (40725,207), (5617,167), (5618,159), (41337,353), (54374,281), (7377,286), (51651,319), (3338,295), (720,279), (7381,288), (41281,304), (725,512)] (by decide +kernel)
private theorem r54376 : OptReplay.Span certDb 54376 54377 :=
  OptReplay.advanceRup certDb 54376 [(5769,241), (54343,169), (49928,175), (7391,296), (441,337), (435,361), (997,145), (38842,185), (41589,201), (38537,153), (996,161), (910,225), (54375,247), (7439,368), (431,345), (430,353), (3633,265), (42725,273), (31114,305), (40665,329), (31397,289), (54338,206), (45813,351), (36486,239), (45690,223), (45814,151), (6101,167), (7427,216), (7370,278), (7381,294), (23759,137), (5294,271), (14015,512)] (by decide +kernel)
private theorem r54377 : OptReplay.Span certDb 54377 54378 :=
  OptReplay.advanceRup certDb 54377 [(430,353), (42725,273), (7431,230), (7370,150), (50006,512)] (by decide +kernel)
private theorem r54378 : OptReplay.Span certDb 54378 54379 :=
  OptReplay.advanceRup certDb 54378 [(54367,376), (5769,241), (54343,169), (997,145), (38842,185), (41589,201), (38537,153), (910,225), (54373,214), (49928,175), (7391,296), (54376,342), (633,279), (628,335), (3269,359), (3311,287), (54377,369), (7439,246), (40725,207), (822,151), (5618,159), (7416,328), (7370,272), (7377,280), (5193,512)] (by decide +kernel)
private theorem r54379 : OptReplay.Span certDb 54379 54380 :=
  OptReplay.advanceRup certDb 54379 [(49928,175), (7391,296), (7399,238), (443,313), (7405,318), (3277,359), (698,279), (38458,287), (23554,326), (54377,369), (7439,246), (40725,207), (818,223), (44228,143), (34017,231), (52184,512)] (by decide +kernel)
private theorem r54380 : OptReplay.Span certDb 54380 54381 :=
  OptReplay.advanceRup certDb 54380 [(443,313), (441,337), (7405,318), (7420,342), (3307,512)] (by decide +kernel)
private theorem r54381 : OptReplay.Span certDb 54381 54382 :=
  OptReplay.advanceRup certDb 54381 [(48823,143), (3277,359), (696,295), (38458,287), (38703,270), (38702,335), (3307,343), (7381,288), (7420,336), (3708,305), (438,345), (27420,321), (44223,265), (27887,353), (43823,222), (52832,328), (7431,230), (33863,207), (19323,272), (46618,159), (3711,281), (7377,512)] (by decide +kernel)
private theorem r54382 : OptReplay.Span certDb 54382 54383 :=
  OptReplay.advanceRup certDb 54382 [(444,281), (434,361), (25226,345), (54337,167), (48823,143), (5769,241), (970,209), (996,161), (997,145), (7420,336), (37913,329), (38941,305), (54338,206), (7462,264), (45880,239), (5624,151), (3728,289), (3730,273), (7381,294), (7370,278), (3253,367), (5294,271), (7435,232), (45918,136), (48556,512)] (by decide +kernel)
private theorem r54383 : OptReplay.Span certDb 54383 54384 :=
  OptReplay.advanceRup certDb 54383 [(5769,241), (54343,169), (970,209), (38842,185), (997,145), (910,225), (38537,153), (41589,201), (996,161), (54369,255), (54379,215), (54380,297), (7391,174), (54337,167), (54381,319), (7405,312), (444,281), (54382,342), (3310,295), (3311,287), (7381,288), (7377,158), (26706,272), (54030,230), (890,207), (46618,512)] (by decide +kernel)
private theorem r54384 : OptReplay.Span certDb 54384 54385 :=
  OptReplay.advanceRup certDb 54384 [(997,145), (910,225), (996,161), (970,209), (38537,153), (5769,241), (38842,185), (41589,201), (54343,169), (54367,376), (54369,255), (54378,191), (54379,215), (54383,247), (7439,368), (45761,313), (31122,337), (7405,318), (7420,342), (3307,512)] (by decide +kernel)
private theorem r54385 : OptReplay.Span certDb 54385 54386 :=
  OptReplay.advanceRup certDb 54385 [(54343,169), (441,297), (7391,174), (438,345), (996,161), (444,281), (37913,329), (38941,305), (7377,158), (54338,206), (7462,264), (6161,167), (3728,289), (7381,512)] (by decide +kernel)
private theorem r54386 : OptReplay.Span certDb 54386 54387 :=
  OptReplay.advanceRup certDb 54386 [(54343,169), (997,145), (38842,185), (41589,201), (970,209), (910,225), (48823,143), (7420,336), (441,297), (7391,174), (54385,313), (35411,353), (7405,190), (7431,230), (54370,247), (40418,207), (1002,167), (862,239), (49488,159), (5951,199), (34064,321), (7377,280), (14073,360), (50424,512)] (by decide +kernel)
private theorem r54387 : OptReplay.Span certDb 54387 54388 :=
  OptReplay.advanceRup certDb 54387 [(54343,169), (7391,296), (970,209), (910,225), (41337,353), (54374,281), (7431,230), (7377,158), (49488,512)] (by decide +kernel)
private theorem r54388 : OptReplay.Span certDb 54388 54389 :=
  OptReplay.advanceRup certDb 54388 [(54367,376), (5769,241), (54343,169), (38842,185), (38537,153), (997,145), (54384,374), (26669,367), (45006,359), (27624,279), (23625,270), (3226,287), (47664,295), (23567,343), (3214,335), (32478,319), (54386,214), (49928,175), (7391,296), (443,313), (7405,190), (54375,247), (54387,206), (33090,159), (45814,151), (7377,280), (7370,272), (3738,512)] (by decide +kernel)
private theorem r54389 : OptReplay.Span certDb 54389 54390 :=
  OptReplay.advanceRup certDb 54389 [(43577,247), (33090,159), (45814,151), (6101,167), (7439,368), (7377,280), (7370,272), (7381,288), (23882,512)] (by decide +kernel)
private theorem r54390 : OptReplay.Span certDb 54390 54391 :=
  OptReplay.advanceRup certDb 54390 [(7416,328), (49928,175), (26664,345), (37521,353), (42727,361), (676,305), (3716,321), (7431,230), (26532,272), (7480,288), (49488,159), (42307,199), (23882,369), (45613,142), (14073,238), (7439,246), (815,512)] (by decide +kernel)
private theorem r54391 : OptReplay.Span certDb 54391 54392 :=
  OptReplay.advanceRup certDb 54391 [(5618,247), (49488,231), (7439,368), (7431,352), (430,512)] (by decide +kernel)
private theorem r54392 : OptReplay.Span certDb 54392 54393 :=
  OptReplay.advanceRup certDb 54392 [(54389,207), (54391,159), (7377,280), (444,313), (54390,512)] (by decide +kernel)
private theorem r54393 : OptReplay.Span certDb 54393 54394 :=
  OptReplay.advanceRup certDb 54393 [(49928,175), (54392,191), (7405,312), (7399,238), (45761,369), (7439,246), (40725,207), (34017,231), (7416,328), (7431,352), (33560,512)] (by decide +kernel)
private theorem r54394 : OptReplay.Span certDb 54394 54395 :=
  OptReplay.advanceRup certDb 54394 [(970,209), (996,161), (910,225), (997,145), (38537,153), (5769,241), (38842,185), (41589,201), (54343,169), (54367,376), (54369,255), (54388,302), (49040,319), (632,343), (663,335), (719,295), (3225,375), (3280,359), (3337,279), (3336,287), (54393,215), (48823,143), (7420,336), (31122,369), (438,345), (7439,246), (54370,191), (7405,312), (444,281), (37913,329), (38941,305), (7462,264), (7416,206), (41476,352), (53532,512)] (by decide +kernel)
private theorem r54395 : OptReplay.Span certDb 54395 54396 :=
  OptReplay.advanceRup certDb 54395 [(7391,302), (41351,263), (32050,512)] (by decide +kernel)
private theorem r54396 : OptReplay.Span certDb 54396 54397 :=
  OptReplay.advanceRup certDb 54396 [(7377,286), (38458,319), (720,279), (41281,512)] (by decide +kernel)
private theorem r54397 : OptReplay.Span certDb 54397 54398 :=
  OptReplay.advanceRup certDb 54397 [(49928,215), (52059,255), (6041,223), (7425,512)] (by decide +kernel)
private theorem r54398 : OptReplay.Span certDb 54398 54399 :=
  OptReplay.advanceRup certDb 54398 [(41916,303), (450,375), (7391,174), (7439,246), (5624,512)] (by decide +kernel)
private theorem r54399 : OptReplay.Span certDb 54399 54400 :=
  OptReplay.advanceRup certDb 54399 [(49928,215), (54337,247), (6048,223), (7425,512)] (by decide +kernel)
private theorem r54400 : OptReplay.Span certDb 54400 54401 :=
  OptReplay.advanceRup certDb 54400 [(49275,255), (41279,158), (50375,215), (51244,198), (6044,512)] (by decide +kernel)
private theorem r54401 : OptReplay.Span certDb 54401 54402 :=
  OptReplay.advanceRup certDb 54401 [(47012,149), (40102,79), (49895,188), (1249,204), (5861,512)] (by decide +kernel)
private theorem r54402 : OptReplay.Span certDb 54402 54403 :=
  OptReplay.advanceRup certDb 54402 [(54401,119), (1264,244), (5644,173), (5641,205), (5643,189), (1243,46), (1249,78), (1246,62), (44795,512)] (by decide +kernel)
private theorem r54403 : OptReplay.Span certDb 54403 54404 :=
  OptReplay.advanceRup certDb 54403 [(832,221), (7397,172), (1246,62), (5662,229), (36936,512)] (by decide +kernel)
private theorem r54404 : OptReplay.Span certDb 54404 54405 :=
  OptReplay.advanceRup certDb 54404 [(835,181), (47012,149), (1234,22), (52157,253), (49928,175), (54403,188), (5688,173), (52008,512)] (by decide +kernel)
private theorem r54405 : OptReplay.Span certDb 54405 54406 :=
  OptReplay.advanceRup certDb 54405 [(47012,149), (49928,175), (916,199), (39248,191), (44242,166), (54400,151), (835,181), (54404,79), (1249,204), (959,173), (5660,229), (5685,157), (957,197), (53687,512)] (by decide +kernel)
private theorem r54406 : OptReplay.Span certDb 54406 54407 :=
  OptReplay.advanceRup certDb 54406 [(818,247), (49928,175), (54400,151), (39248,191), (49275,255), (41279,158), (47012,149), (1234,22), (54402,237), (54405,245), (1264,118), (40102,79), (49951,39), (26753,46), (42064,94), (49843,512)] (by decide +kernel)
private theorem r54407 : OptReplay.Span certDb 54407 54408 :=
  OptReplay.advanceRup certDb 54407 [(4011,355), (477,363), (23618,339), (7339,106), (7328,82), (42190,512)] (by decide +kernel)
private theorem r54408 : OptReplay.Span certDb 54408 54409 :=
  OptReplay.advanceRup certDb 54408 [(7328,82), (52743,315), (42029,59), (7315,512)] (by decide +kernel)
private theorem r54409 : OptReplay.Span certDb 54409 54410 :=
  OptReplay.advanceRup certDb 54409 [(42645,371), (23636,306), (38506,355), (48557,339), (7336,98), (7328,82), (54408,19), (42337,512)] (by decide +kernel)
private theorem r54410 : OptReplay.Span certDb 54410 54411 :=
  OptReplay.advanceRup certDb 54410 [(87,501), (43562,461), (27802,459), (1248,512)] (by decide +kernel)
private theorem r54411 : OptReplay.Span certDb 54411 54412 :=
  OptReplay.advanceRup certDb 54411 [(24647,499), (34497,512)] (by decide +kernel)
private theorem r54412 : OptReplay.Span certDb 54412 54413 :=
  OptReplay.advanceRup certDb 54412 [(49772,468), (35385,429), (53313,512)] (by decide +kernel)
private theorem r54413 : OptReplay.Span certDb 54413 54414 :=
  OptReplay.advanceRup certDb 54413 [(1099,115), (1166,27), (41778,405), (53313,428), (1233,402), (23508,420), (28635,501), (25449,499), (1263,512)] (by decide +kernel)
private theorem r54414 : OptReplay.Span certDb 54414 54415 :=
  OptReplay.advanceRup certDb 54414 [(44255,98), (35819,107), (44216,19), (37780,3), (42151,58), (7052,43), (48762,389), (37905,75), (35791,123), (1099,115), (1165,35), (1166,27), (28439,67), (54411,491), (1260,492), (54412,437), (54413,469), (26201,404), (86,501), (48452,413), (38609,477), (41948,429), (27746,512)] (by decide +kernel)
private theorem r54415 : OptReplay.Span certDb 54415 54416 :=
  OptReplay.advanceRup certDb 54415 [(36757,47), (1243,172), (7309,62), (5696,245), (43580,512)] (by decide +kernel)
private theorem r54416 : OptReplay.Span certDb 54416 54417 :=
  OptReplay.advanceRup certDb 54416 [(1128,103), (44870,63), (36747,512)] (by decide +kernel)
private theorem r54417 : OptReplay.Span certDb 54417 54418 :=
  OptReplay.advanceRup certDb 54417 [(48908,157), (6169,173), (991,189), (37238,512)] (by decide +kernel)
private theorem r54418 : OptReplay.Span certDb 54418 54419 :=
  OptReplay.advanceRup certDb 54418 [(40102,23), (38395,55), (37002,87), (7272,6), (32498,62), (44270,47), (47633,39), (32462,31), (1243,172), (50604,512)] (by decide +kernel)
private theorem r54419 : OptReplay.Span certDb 54419 54420 :=
  OptReplay.advanceRup certDb 54419 [(54418,94), (6473,512)] (by decide +kernel)
private theorem r54420 : OptReplay.Span certDb 54420 54421 :=
  OptReplay.advanceRup certDb 54420 [(54400,151), (40102,23), (1234,148), (37002,87), (39248,191), (49275,255), (41279,158), (44609,221), (48908,157), (54416,71), (54417,197), (29578,110), (54419,512)] (by decide +kernel)
private theorem r54421 : OptReplay.Span certDb 54421 54422 :=
  OptReplay.advanceRup certDb 54421 [(37808,67), (48709,19), (48414,99), (7319,322), (51629,83), (7336,354), (7328,338), (3537,512)] (by decide +kernel)
private theorem r54422 : OptReplay.Span certDb 54422 54423 :=
  OptReplay.advanceRup certDb 54422 [(1080,15), (44255,11), (7336,354), (7278,266), (46309,275), (3537,323), (28699,26), (52852,82), (46254,512)] (by decide +kernel)
private theorem r54423 : OptReplay.Span certDb 54423 54424 :=
  OptReplay.advanceRup certDb 54423 [(1157,67), (46254,27), (7319,322), (28699,267), (43317,512)] (by decide +kernel)
private theorem r54424 : OptReplay.Span certDb 54424 54425 :=
  OptReplay.advanceRup certDb 54424 [(54421,3), (32462,31), (1080,15), (7300,62), (44270,47), (423,299), (25298,347), (7305,42), (35316,35), (54422,98), (54423,83), (49098,11), (7278,266), (43593,18), (49095,291), (28699,26), (7047,67), (1211,59), (32564,512)] (by decide +kernel)
private theorem r54425 : OptReplay.Span certDb 54425 54426 :=
  OptReplay.advanceRup certDb 54425 [(49157,99), (46254,43), (7336,354), (7305,298), (3553,512)] (by decide +kernel)
private theorem r54426 : OptReplay.Span certDb 54426 54427 :=
  OptReplay.advanceRup certDb 54426 [(1157,67), (28708,306), (54425,27), (7291,282), (23703,371), (45426,299), (37864,58), (7305,42), (23629,10), (7052,512)] (by decide +kernel)
private theorem r54427 : OptReplay.Span certDb 54427 54428 :=
  OptReplay.advanceRup certDb 54427 [(32462,31), (1080,15), (7300,62), (44270,47), (54421,3), (54424,339), (7328,82), (38485,115), (35791,123), (1157,67), (7319,322), (54426,267), (7278,10), (26203,107), (44255,98), (1166,27), (46480,19), (7291,282), (32532,43), (45604,291), (13938,512)] (by decide +kernel)
private theorem r54428 : OptReplay.Span certDb 54428 54429 :=
  OptReplay.advanceRup certDb 54428 [(7278,10), (43398,283), (28439,67), (48872,323), (7319,512)] (by decide +kernel)
private theorem r54429 : OptReplay.Span certDb 54429 54430 :=
  OptReplay.advanceRup certDb 54429 [(37002,87), (40102,23), (44628,382), (38708,327), (633,343), (720,287), (1080,15), (1106,103), (32462,31), (54427,91), (7333,346), (25298,339), (7328,82), (38508,3), (54428,266), (32596,283), (7291,26), (38489,306), (53899,123), (49157,99), (38388,355), (39008,512)] (by decide +kernel)
private theorem r54430 : OptReplay.Span certDb 54430 54431 :=
  OptReplay.advanceRup certDb 54430 [(39248,191), (40102,23), (37002,87), (54400,151), (51584,172), (1234,148), (51585,228), (43566,220), (52032,39), (44138,95), (51582,141), (50237,133), (51590,245), (49275,255), (41279,158), (7272,6), (54429,111), (33646,157), (29578,196), (17540,46), (991,189), (6068,181), (5440,253), (23810,31), (53566,512)] (by decide +kernel)
private theorem r54431 : OptReplay.Span certDb 54431 54432 :=
  OptReplay.advanceRup certDb 54431 [(44870,63), (52033,180), (1246,188), (1007,512)] (by decide +kernel)
private theorem r54432 : OptReplay.Span certDb 54432 54433 :=
  OptReplay.advanceRup certDb 54432 [(931,197), (1007,181), (52034,512)] (by decide +kernel)
private theorem r54433 : OptReplay.Span certDb 54433 54434 :=
  OptReplay.advanceRup certDb 54433 [(40102,23), (38395,55), (1106,103), (34020,512)] (by decide +kernel)
private theorem r54434 : OptReplay.Span certDb 54434 54435 :=
  OptReplay.advanceRup certDb 54434 [(818,247), (40102,23), (37002,87), (54400,151), (1234,148), (51584,172), (39248,191), (51590,245), (49275,255), (41279,158), (48535,165), (51585,228), (43566,220), (54432,189), (52032,39), (54431,71), (7272,6), (51582,141), (50237,133), (49928,175), (916,199), (44242,166), (54433,111), (33646,157), (29578,196), (17540,46), (5440,253), (53566,30), (23810,512)] (by decide +kernel)
private theorem r54435 : OptReplay.Span certDb 54435 54436 :=
  OptReplay.advanceRup certDb 54435 [(32170,298), (5038,512)] (by decide +kernel)
private theorem r54436 : OptReplay.Span certDb 54436 54437 :=
  OptReplay.advanceRup certDb 54436 [(41855,99), (44255,512)] (by decide +kernel)
private theorem r54437 : OptReplay.Span certDb 54437 54438 :=
  OptReplay.advanceRup certDb 54437 [(40102,23), (1234,148), (1045,111), (52036,31), (1046,103), (50068,39), (20166,47), (37965,71), (29578,196), (44883,62), (1258,228), (1243,172), (5987,157), (5986,181), (51538,512)] (by decide +kernel)
private theorem r54438 : OptReplay.Span certDb 54438 54439 :=
  OptReplay.advanceRup certDb 54438 [(720,287), (24540,275), (751,283), (51184,299), (7291,26), (7305,42), (53899,123), (49157,99), (1183,3), (46254,91), (39008,354), (7333,346), (38506,307), (39250,512)] (by decide +kernel)
private theorem r54439 : OptReplay.Span certDb 54439 54440 :=
  OptReplay.advanceRup certDb 54439 [(1258,228), (7299,54), (52687,23), (5664,205), (1168,87), (51590,512)] (by decide +kernel)
private theorem r54440 : OptReplay.Span certDb 54440 54441 :=
  OptReplay.advanceRup certDb 54440 [(7319,66), (1157,91), (28439,11), (31686,59), (7278,266), (7315,314), (50380,379), (5271,307), (13992,114), (52911,363), (6585,107), (7339,512)] (by decide +kernel)
private theorem r54441 : OptReplay.Span certDb 54441 54442 :=
  OptReplay.advanceRup certDb 54441 [(28439,11), (31686,59), (7278,266), (7315,314), (42251,371), (52743,512)] (by decide +kernel)
private theorem r54442 : OptReplay.Span certDb 54442 54443 :=
  OptReplay.advanceRup certDb 54442 [(48483,229), (1258,512)] (by decide +kernel)
private theorem r54443 : OptReplay.Span certDb 54443 54444 :=
  OptReplay.advanceRup certDb 54443 [(42005,55), (52461,196), (5692,181), (6165,157), (8886,512)] (by decide +kernel)
private theorem r54444 : OptReplay.Span certDb 54444 54445 :=
  OptReplay.advanceRup certDb 54444 [(7342,370), (22115,11), (23137,298), (7278,266), (5021,512)] (by decide +kernel)
private theorem r54445 : OptReplay.Span certDb 54445 54446 :=
  OptReplay.advanceRup certDb 54445 [(645,331), (48709,19), (51629,83), (483,307), (23137,298), (13977,42), (5021,267), (1221,11), (7278,512)] (by decide +kernel)
private theorem r54446 : OptReplay.Span certDb 54446 54447 :=
  OptReplay.advanceRup certDb 54446 [(1249,204), (54400,151), (39248,191), (49275,255), (41279,158), (35259,229), (29578,196), (5694,149), (1234,22), (35810,39), (42059,63), (42048,512)] (by decide +kernel)
private theorem r54447 : OptReplay.Span certDb 54447 54448 :=
  OptReplay.advanceRup certDb 54447 [(49275,255), (49955,103), (49954,127), (48499,512)] (by decide +kernel)
private theorem r54448 : OptReplay.Span certDb 54448 54449 :=
  OptReplay.advanceRup certDb 54448 [(52968,141), (49163,103), (33606,55), (1258,228), (33008,220), (867,197), (866,205), (5831,165), (5832,157), (52172,189), (827,245), (1246,62), (47077,148), (1264,118), (40770,23), (51541,87), (41100,38), (52032,512)] (by decide +kernel)
private theorem r54449 : OptReplay.Span certDb 54449 54450 :=
  OptReplay.advanceRup certDb 54449 [(1135,7), (52785,15), (25084,63), (40326,23), (48407,149), (1234,512)] (by decide +kernel)
private theorem r54450 : OptReplay.Span certDb 54450 54451 :=
  OptReplay.advanceRup certDb 54450 [(1106,111), (1129,55), (49928,175), (42307,199), (50006,151), (44242,166), (41280,158), (817,247), (5929,223), (49838,221), (1264,244), (1255,94), (43506,205), (44992,157), (44799,512)] (by decide +kernel)
private theorem r54451 : OptReplay.Span certDb 54451 54452 :=
  OptReplay.advanceRup certDb 54451 [(49928,175), (42307,199), (50006,151), (1129,55), (54450,190), (49488,159), (51591,247), (1237,156), (1264,244), (5640,221), (49343,149), (49038,62), (35984,94), (51276,512)] (by decide +kernel)
private theorem r54452 : OptReplay.Span certDb 54452 54453 :=
  OptReplay.advanceRup certDb 54452 [(50006,151), (49488,159), (51591,247), (1237,156), (1264,244), (5640,221), (49343,149), (35984,94), (1234,22), (50119,63), (6988,55), (49038,512)] (by decide +kernel)
private theorem r54453 : OptReplay.Span certDb 54453 54454 :=
  OptReplay.advanceRup certDb 54453 [(49928,175), (50006,151), (42307,199), (54451,103), (54452,191), (44242,166), (817,247), (5929,223), (1264,244), (827,229), (828,149), (777,253), (1234,22), (49111,71), (35813,87), (52687,38), (49464,47), (52983,172), (41596,213), (873,189), (869,205), (40610,181), (5639,221), (45675,512)] (by decide +kernel)
private theorem r54454 : OptReplay.Span certDb 54454 54455 :=
  OptReplay.advanceRup certDb 54454 [(49111,71), (35813,87), (1252,212), (41596,46), (5643,189), (44795,63), (1246,512)] (by decide +kernel)
private theorem r54455 : OptReplay.Span certDb 54455 54456 :=
  OptReplay.advanceRup certDb 54455 [(41979,273), (19323,329), (44876,321), (52809,512)] (by decide +kernel)
private theorem r54456 : OptReplay.Span certDb 54456 54457 :=
  OptReplay.advanceRup certDb 54456 [(5059,273), (26706,512)] (by decide +kernel)
private theorem r54457 : OptReplay.Span certDb 54457 54458 :=
  OptReplay.advanceRup certDb 54457 [(49343,149), (47592,133), (52968,141), (49344,244), (7354,196), (5652,189), (5640,221), (46215,512)] (by decide +kernel)
private theorem r54458 : OptReplay.Span certDb 54458 54459 :=
  OptReplay.advanceRup certDb 54458 [(829,141), (5652,189), (5640,221), (46216,512)] (by decide +kernel)
private theorem r54459 : OptReplay.Span certDb 54459 54460 :=
  OptReplay.advanceRup certDb 54459 [(696,295), (21315,351), (14040,512)] (by decide +kernel)
private theorem r54460 : OptReplay.Span certDb 54460 54461 :=
  OptReplay.advanceRup certDb 54460 [(890,159), (1237,156), (46163,247), (1264,244), (5640,221), (5652,189), (33742,239), (53705,191), (54454,23), (1246,62), (23484,47), (50119,95), (39760,166), (41831,512)] (by decide +kernel)
private theorem r54461 : OptReplay.Span certDb 54461 54462 :=
  OptReplay.advanceRup certDb 54461 [(33742,239), (46163,247), (890,159), (49928,175), (50006,151), (915,223), (5939,167), (46185,95), (40397,86), (46436,512)] (by decide +kernel)
private theorem r54462 : OptReplay.Span certDb 54462 54463 :=
  OptReplay.advanceRup certDb 54462 [(890,159), (46163,247), (888,199), (33742,239), (1237,156), (1261,110), (45839,63), (1106,103), (54461,215), (41285,150), (51893,95), (33614,86), (46436,512)] (by decide +kernel)
private theorem r54463 : OptReplay.Span certDb 54463 54464 :=
  OptReplay.advanceRup certDb 54463 [(1108,71), (1109,47), (45839,63), (7300,38), (46436,87), (44919,23), (37437,512)] (by decide +kernel)
private theorem r54464 : OptReplay.Span certDb 54464 54465 :=
  OptReplay.advanceRup certDb 54464 [(1261,110), (43588,15), (45839,63), (54462,207), (41269,174), (48823,143), (1264,244), (54463,94), (1145,87), (6716,23), (23639,6), (50832,39), (17253,167), (48816,149), (1240,164), (16464,140), (839,512)] (by decide +kernel)
private theorem r54465 : OptReplay.Span certDb 54465 54466 :=
  OptReplay.advanceRup certDb 54465 [(54462,207), (41269,174), (48823,143), (1261,110), (45839,63), (43588,15), (54464,246), (54337,167), (41334,191), (46618,159), (41280,150), (1246,188), (1237,156), (5592,199), (934,221), (1009,149), (46227,141), (35935,94), (7365,244), (1145,87), (5690,213), (1252,512)] (by decide +kernel)
private theorem r54466 : OptReplay.Span certDb 54466 54467 :=
  OptReplay.advanceRup certDb 54466 [(40102,23), (37002,87), (37437,39), (52030,236), (46560,15), (1047,127), (6856,103), (41631,47), (42126,55), (17595,512)] (by decide +kernel)
private theorem r54467 : OptReplay.Span certDb 54467 54468 :=
  OptReplay.advanceRup certDb 54467 [(424,379), (649,323), (652,299), (7345,122), (7319,66), (7305,42), (52202,512)] (by decide +kernel)
private theorem r54468 : OptReplay.Span certDb 54468 54469 :=
  OptReplay.advanceRup certDb 54468 [(1157,91), (31433,123), (28439,11), (42777,19), (7345,378), (42337,99), (24480,355), (7336,512)] (by decide +kernel)
private theorem r54469 : OptReplay.Span certDb 54469 54470 :=
  OptReplay.advanceRup certDb 54469 [(49862,35), (1072,43), (41887,19), (35792,3), (7296,290), (7268,10), (7286,274), (43204,512)] (by decide +kernel)
private theorem r54470 : OptReplay.Span certDb 54470 54471 :=
  OptReplay.advanceRup certDb 54470 [(5021,323), (5038,275), (7319,66), (7286,18), (43463,512)] (by decide +kernel)
private theorem r54471 : OptReplay.Span certDb 54471 54472 :=
  OptReplay.advanceRup certDb 54471 [(43463,19), (53897,27), (7286,274), (7291,282), (5036,512)] (by decide +kernel)
private theorem r54472 : OptReplay.Span certDb 54472 54473 :=
  OptReplay.advanceRup certDb 54472 [(1101,115), (42777,90), (49100,42), (43126,35), (46254,27), (7296,290), (7291,282), (568,355), (5237,307), (13967,512)] (by decide +kernel)
private theorem r54473 : OptReplay.Span certDb 54473 54474 :=
  OptReplay.advanceRup certDb 54473 [(7291,282), (43066,346), (4872,512)] (by decide +kernel)
private theorem r54474 : OptReplay.Span certDb 54474 54475 :=
  OptReplay.advanceRup certDb 54474 [(1046,127), (1129,55), (37002,87), (40102,23), (44883,62), (44870,71), (7272,6), (7319,66), (1157,91), (28439,11), (31686,59), (53869,75), (42777,19), (42337,99), (7286,274), (34365,362), (46272,330), (35802,307), (4384,339), (25700,283), (13959,512)] (by decide +kernel)
private theorem r54475 : OptReplay.Span certDb 54475 54476 :=
  OptReplay.advanceRup certDb 54475 [(24629,275), (7345,378), (43089,362), (41369,512)] (by decide +kernel)
private theorem r54476 : OptReplay.Span certDb 54476 54477 :=
  OptReplay.advanceRup certDb 54476 [(45557,327), (3836,319), (52046,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 51597 54477 :=
  (OptReplay.join certDb 51597 53037 54477 (OptReplay.join certDb 51597 52317 53037 (OptReplay.join certDb 51597 51957 52317 (OptReplay.join certDb 51597 51777 51957 (OptReplay.join certDb 51597 51687 51777 (OptReplay.join certDb 51597 51642 51687 (OptReplay.join certDb 51597 51619 51642 (OptReplay.join certDb 51597 51608 51619 (OptReplay.join certDb 51597 51602 51608 (OptReplay.join certDb 51597 51599 51602 (OptReplay.join certDb 51597 51598 51599 r51597 r51598) (OptReplay.join certDb 51599 51600 51602 r51599 (OptReplay.join certDb 51600 51601 51602 r51600 r51601))) (OptReplay.join certDb 51602 51605 51608 (OptReplay.join certDb 51602 51603 51605 r51602 (OptReplay.join certDb 51603 51604 51605 r51603 r51604)) (OptReplay.join certDb 51605 51606 51608 r51605 (OptReplay.join certDb 51606 51607 51608 r51606 r51607)))) (OptReplay.join certDb 51608 51613 51619 (OptReplay.join certDb 51608 51610 51613 (OptReplay.join certDb 51608 51609 51610 r51608 r51609) (OptReplay.join certDb 51610 51611 51613 r51610 (OptReplay.join certDb 51611 51612 51613 r51611 r51612))) (OptReplay.join certDb 51613 51616 51619 (OptReplay.join certDb 51613 51614 51616 r51613 (OptReplay.join certDb 51614 51615 51616 r51614 r51615)) (OptReplay.join certDb 51616 51617 51619 r51616 (OptReplay.join certDb 51617 51618 51619 r51617 r51618))))) (OptReplay.join certDb 51619 51630 51642 (OptReplay.join certDb 51619 51624 51630 (OptReplay.join certDb 51619 51621 51624 (OptReplay.join certDb 51619 51620 51621 r51619 r51620) (OptReplay.join certDb 51621 51622 51624 r51621 (OptReplay.join certDb 51622 51623 51624 r51622 r51623))) (OptReplay.join certDb 51624 51627 51630 (OptReplay.join certDb 51624 51625 51627 r51624 (OptReplay.join certDb 51625 51626 51627 r51625 r51626)) (OptReplay.join certDb 51627 51628 51630 r51627 (OptReplay.join certDb 51628 51629 51630 r51628 r51629)))) (OptReplay.join certDb 51630 51636 51642 (OptReplay.join certDb 51630 51633 51636 (OptReplay.join certDb 51630 51631 51633 r51630 (OptReplay.join certDb 51631 51632 51633 r51631 r51632)) (OptReplay.join certDb 51633 51634 51636 r51633 (OptReplay.join certDb 51634 51635 51636 r51634 r51635))) (OptReplay.join certDb 51636 51639 51642 (OptReplay.join certDb 51636 51637 51639 r51636 (OptReplay.join certDb 51637 51638 51639 r51637 r51638)) (OptReplay.join certDb 51639 51640 51642 r51639 (OptReplay.join certDb 51640 51641 51642 r51640 r51641)))))) (OptReplay.join certDb 51642 51664 51687 (OptReplay.join certDb 51642 51653 51664 (OptReplay.join certDb 51642 51647 51653 (OptReplay.join certDb 51642 51644 51647 (OptReplay.join certDb 51642 51643 51644 r51642 r51643) (OptReplay.join certDb 51644 51645 51647 r51644 (OptReplay.join certDb 51645 51646 51647 r51645 r51646))) (OptReplay.join certDb 51647 51650 51653 (OptReplay.join certDb 51647 51648 51650 r51647 (OptReplay.join certDb 51648 51649 51650 r51648 r51649)) (OptReplay.join certDb 51650 51651 51653 r51650 (OptReplay.join certDb 51651 51652 51653 r51651 r51652)))) (OptReplay.join certDb 51653 51658 51664 (OptReplay.join certDb 51653 51655 51658 (OptReplay.join certDb 51653 51654 51655 r51653 r51654) (OptReplay.join certDb 51655 51656 51658 r51655 (OptReplay.join certDb 51656 51657 51658 r51656 r51657))) (OptReplay.join certDb 51658 51661 51664 (OptReplay.join certDb 51658 51659 51661 r51658 (OptReplay.join certDb 51659 51660 51661 r51659 r51660)) (OptReplay.join certDb 51661 51662 51664 r51661 (OptReplay.join certDb 51662 51663 51664 r51662 r51663))))) (OptReplay.join certDb 51664 51675 51687 (OptReplay.join certDb 51664 51669 51675 (OptReplay.join certDb 51664 51666 51669 (OptReplay.join certDb 51664 51665 51666 r51664 r51665) (OptReplay.join certDb 51666 51667 51669 r51666 (OptReplay.join certDb 51667 51668 51669 r51667 r51668))) (OptReplay.join certDb 51669 51672 51675 (OptReplay.join certDb 51669 51670 51672 r51669 (OptReplay.join certDb 51670 51671 51672 r51670 r51671)) (OptReplay.join certDb 51672 51673 51675 r51672 (OptReplay.join certDb 51673 51674 51675 r51673 r51674)))) (OptReplay.join certDb 51675 51681 51687 (OptReplay.join certDb 51675 51678 51681 (OptReplay.join certDb 51675 51676 51678 r51675 (OptReplay.join certDb 51676 51677 51678 r51676 r51677)) (OptReplay.join certDb 51678 51679 51681 r51678 (OptReplay.join certDb 51679 51680 51681 r51679 r51680))) (OptReplay.join certDb 51681 51684 51687 (OptReplay.join certDb 51681 51682 51684 r51681 (OptReplay.join certDb 51682 51683 51684 r51682 r51683)) (OptReplay.join certDb 51684 51685 51687 r51684 (OptReplay.join certDb 51685 51686 51687 r51685 r51686))))))) (OptReplay.join certDb 51687 51732 51777 (OptReplay.join certDb 51687 51709 51732 (OptReplay.join certDb 51687 51698 51709 (OptReplay.join certDb 51687 51692 51698 (OptReplay.join certDb 51687 51689 51692 (OptReplay.join certDb 51687 51688 51689 r51687 r51688) (OptReplay.join certDb 51689 51690 51692 r51689 (OptReplay.join certDb 51690 51691 51692 r51690 r51691))) (OptReplay.join certDb 51692 51695 51698 (OptReplay.join certDb 51692 51693 51695 r51692 (OptReplay.join certDb 51693 51694 51695 r51693 r51694)) (OptReplay.join certDb 51695 51696 51698 r51695 (OptReplay.join certDb 51696 51697 51698 r51696 r51697)))) (OptReplay.join certDb 51698 51703 51709 (OptReplay.join certDb 51698 51700 51703 (OptReplay.join certDb 51698 51699 51700 r51698 r51699) (OptReplay.join certDb 51700 51701 51703 r51700 (OptReplay.join certDb 51701 51702 51703 r51701 r51702))) (OptReplay.join certDb 51703 51706 51709 (OptReplay.join certDb 51703 51704 51706 r51703 (OptReplay.join certDb 51704 51705 51706 r51704 r51705)) (OptReplay.join certDb 51706 51707 51709 r51706 (OptReplay.join certDb 51707 51708 51709 r51707 r51708))))) (OptReplay.join certDb 51709 51720 51732 (OptReplay.join certDb 51709 51714 51720 (OptReplay.join certDb 51709 51711 51714 (OptReplay.join certDb 51709 51710 51711 r51709 r51710) (OptReplay.join certDb 51711 51712 51714 r51711 (OptReplay.join certDb 51712 51713 51714 r51712 r51713))) (OptReplay.join certDb 51714 51717 51720 (OptReplay.join certDb 51714 51715 51717 r51714 (OptReplay.join certDb 51715 51716 51717 r51715 r51716)) (OptReplay.join certDb 51717 51718 51720 r51717 (OptReplay.join certDb 51718 51719 51720 r51718 r51719)))) (OptReplay.join certDb 51720 51726 51732 (OptReplay.join certDb 51720 51723 51726 (OptReplay.join certDb 51720 51721 51723 r51720 (OptReplay.join certDb 51721 51722 51723 r51721 r51722)) (OptReplay.join certDb 51723 51724 51726 r51723 (OptReplay.join certDb 51724 51725 51726 r51724 r51725))) (OptReplay.join certDb 51726 51729 51732 (OptReplay.join certDb 51726 51727 51729 r51726 (OptReplay.join certDb 51727 51728 51729 r51727 r51728)) (OptReplay.join certDb 51729 51730 51732 r51729 (OptReplay.join certDb 51730 51731 51732 r51730 r51731)))))) (OptReplay.join certDb 51732 51754 51777 (OptReplay.join certDb 51732 51743 51754 (OptReplay.join certDb 51732 51737 51743 (OptReplay.join certDb 51732 51734 51737 (OptReplay.join certDb 51732 51733 51734 r51732 r51733) (OptReplay.join certDb 51734 51735 51737 r51734 (OptReplay.join certDb 51735 51736 51737 r51735 r51736))) (OptReplay.join certDb 51737 51740 51743 (OptReplay.join certDb 51737 51738 51740 r51737 (OptReplay.join certDb 51738 51739 51740 r51738 r51739)) (OptReplay.join certDb 51740 51741 51743 r51740 (OptReplay.join certDb 51741 51742 51743 r51741 r51742)))) (OptReplay.join certDb 51743 51748 51754 (OptReplay.join certDb 51743 51745 51748 (OptReplay.join certDb 51743 51744 51745 r51743 r51744) (OptReplay.join certDb 51745 51746 51748 r51745 (OptReplay.join certDb 51746 51747 51748 r51746 r51747))) (OptReplay.join certDb 51748 51751 51754 (OptReplay.join certDb 51748 51749 51751 r51748 (OptReplay.join certDb 51749 51750 51751 r51749 r51750)) (OptReplay.join certDb 51751 51752 51754 r51751 (OptReplay.join certDb 51752 51753 51754 r51752 r51753))))) (OptReplay.join certDb 51754 51765 51777 (OptReplay.join certDb 51754 51759 51765 (OptReplay.join certDb 51754 51756 51759 (OptReplay.join certDb 51754 51755 51756 r51754 r51755) (OptReplay.join certDb 51756 51757 51759 r51756 (OptReplay.join certDb 51757 51758 51759 r51757 r51758))) (OptReplay.join certDb 51759 51762 51765 (OptReplay.join certDb 51759 51760 51762 r51759 (OptReplay.join certDb 51760 51761 51762 r51760 r51761)) (OptReplay.join certDb 51762 51763 51765 r51762 (OptReplay.join certDb 51763 51764 51765 r51763 r51764)))) (OptReplay.join certDb 51765 51771 51777 (OptReplay.join certDb 51765 51768 51771 (OptReplay.join certDb 51765 51766 51768 r51765 (OptReplay.join certDb 51766 51767 51768 r51766 r51767)) (OptReplay.join certDb 51768 51769 51771 r51768 (OptReplay.join certDb 51769 51770 51771 r51769 r51770))) (OptReplay.join certDb 51771 51774 51777 (OptReplay.join certDb 51771 51772 51774 r51771 (OptReplay.join certDb 51772 51773 51774 r51772 r51773)) (OptReplay.join certDb 51774 51775 51777 r51774 (OptReplay.join certDb 51775 51776 51777 r51775 r51776)))))))) (OptReplay.join certDb 51777 51867 51957 (OptReplay.join certDb 51777 51822 51867 (OptReplay.join certDb 51777 51799 51822 (OptReplay.join certDb 51777 51788 51799 (OptReplay.join certDb 51777 51782 51788 (OptReplay.join certDb 51777 51779 51782 (OptReplay.join certDb 51777 51778 51779 r51777 r51778) (OptReplay.join certDb 51779 51780 51782 r51779 (OptReplay.join certDb 51780 51781 51782 r51780 r51781))) (OptReplay.join certDb 51782 51785 51788 (OptReplay.join certDb 51782 51783 51785 r51782 (OptReplay.join certDb 51783 51784 51785 r51783 r51784)) (OptReplay.join certDb 51785 51786 51788 r51785 (OptReplay.join certDb 51786 51787 51788 r51786 r51787)))) (OptReplay.join certDb 51788 51793 51799 (OptReplay.join certDb 51788 51790 51793 (OptReplay.join certDb 51788 51789 51790 r51788 r51789) (OptReplay.join certDb 51790 51791 51793 r51790 (OptReplay.join certDb 51791 51792 51793 r51791 r51792))) (OptReplay.join certDb 51793 51796 51799 (OptReplay.join certDb 51793 51794 51796 r51793 (OptReplay.join certDb 51794 51795 51796 r51794 r51795)) (OptReplay.join certDb 51796 51797 51799 r51796 (OptReplay.join certDb 51797 51798 51799 r51797 r51798))))) (OptReplay.join certDb 51799 51810 51822 (OptReplay.join certDb 51799 51804 51810 (OptReplay.join certDb 51799 51801 51804 (OptReplay.join certDb 51799 51800 51801 r51799 r51800) (OptReplay.join certDb 51801 51802 51804 r51801 (OptReplay.join certDb 51802 51803 51804 r51802 r51803))) (OptReplay.join certDb 51804 51807 51810 (OptReplay.join certDb 51804 51805 51807 r51804 (OptReplay.join certDb 51805 51806 51807 r51805 r51806)) (OptReplay.join certDb 51807 51808 51810 r51807 (OptReplay.join certDb 51808 51809 51810 r51808 r51809)))) (OptReplay.join certDb 51810 51816 51822 (OptReplay.join certDb 51810 51813 51816 (OptReplay.join certDb 51810 51811 51813 r51810 (OptReplay.join certDb 51811 51812 51813 r51811 r51812)) (OptReplay.join certDb 51813 51814 51816 r51813 (OptReplay.join certDb 51814 51815 51816 r51814 r51815))) (OptReplay.join certDb 51816 51819 51822 (OptReplay.join certDb 51816 51817 51819 r51816 (OptReplay.join certDb 51817 51818 51819 r51817 r51818)) (OptReplay.join certDb 51819 51820 51822 r51819 (OptReplay.join certDb 51820 51821 51822 r51820 r51821)))))) (OptReplay.join certDb 51822 51844 51867 (OptReplay.join certDb 51822 51833 51844 (OptReplay.join certDb 51822 51827 51833 (OptReplay.join certDb 51822 51824 51827 (OptReplay.join certDb 51822 51823 51824 r51822 r51823) (OptReplay.join certDb 51824 51825 51827 r51824 (OptReplay.join certDb 51825 51826 51827 r51825 r51826))) (OptReplay.join certDb 51827 51830 51833 (OptReplay.join certDb 51827 51828 51830 r51827 (OptReplay.join certDb 51828 51829 51830 r51828 r51829)) (OptReplay.join certDb 51830 51831 51833 r51830 (OptReplay.join certDb 51831 51832 51833 r51831 r51832)))) (OptReplay.join certDb 51833 51838 51844 (OptReplay.join certDb 51833 51835 51838 (OptReplay.join certDb 51833 51834 51835 r51833 r51834) (OptReplay.join certDb 51835 51836 51838 r51835 (OptReplay.join certDb 51836 51837 51838 r51836 r51837))) (OptReplay.join certDb 51838 51841 51844 (OptReplay.join certDb 51838 51839 51841 r51838 (OptReplay.join certDb 51839 51840 51841 r51839 r51840)) (OptReplay.join certDb 51841 51842 51844 r51841 (OptReplay.join certDb 51842 51843 51844 r51842 r51843))))) (OptReplay.join certDb 51844 51855 51867 (OptReplay.join certDb 51844 51849 51855 (OptReplay.join certDb 51844 51846 51849 (OptReplay.join certDb 51844 51845 51846 r51844 r51845) (OptReplay.join certDb 51846 51847 51849 r51846 (OptReplay.join certDb 51847 51848 51849 r51847 r51848))) (OptReplay.join certDb 51849 51852 51855 (OptReplay.join certDb 51849 51850 51852 r51849 (OptReplay.join certDb 51850 51851 51852 r51850 r51851)) (OptReplay.join certDb 51852 51853 51855 r51852 (OptReplay.join certDb 51853 51854 51855 r51853 r51854)))) (OptReplay.join certDb 51855 51861 51867 (OptReplay.join certDb 51855 51858 51861 (OptReplay.join certDb 51855 51856 51858 r51855 (OptReplay.join certDb 51856 51857 51858 r51856 r51857)) (OptReplay.join certDb 51858 51859 51861 r51858 (OptReplay.join certDb 51859 51860 51861 r51859 r51860))) (OptReplay.join certDb 51861 51864 51867 (OptReplay.join certDb 51861 51862 51864 r51861 (OptReplay.join certDb 51862 51863 51864 r51862 r51863)) (OptReplay.join certDb 51864 51865 51867 r51864 (OptReplay.join certDb 51865 51866 51867 r51865 r51866))))))) (OptReplay.join certDb 51867 51912 51957 (OptReplay.join certDb 51867 51889 51912 (OptReplay.join certDb 51867 51878 51889 (OptReplay.join certDb 51867 51872 51878 (OptReplay.join certDb 51867 51869 51872 (OptReplay.join certDb 51867 51868 51869 r51867 r51868) (OptReplay.join certDb 51869 51870 51872 r51869 (OptReplay.join certDb 51870 51871 51872 r51870 r51871))) (OptReplay.join certDb 51872 51875 51878 (OptReplay.join certDb 51872 51873 51875 r51872 (OptReplay.join certDb 51873 51874 51875 r51873 r51874)) (OptReplay.join certDb 51875 51876 51878 r51875 (OptReplay.join certDb 51876 51877 51878 r51876 r51877)))) (OptReplay.join certDb 51878 51883 51889 (OptReplay.join certDb 51878 51880 51883 (OptReplay.join certDb 51878 51879 51880 r51878 r51879) (OptReplay.join certDb 51880 51881 51883 r51880 (OptReplay.join certDb 51881 51882 51883 r51881 r51882))) (OptReplay.join certDb 51883 51886 51889 (OptReplay.join certDb 51883 51884 51886 r51883 (OptReplay.join certDb 51884 51885 51886 r51884 r51885)) (OptReplay.join certDb 51886 51887 51889 r51886 (OptReplay.join certDb 51887 51888 51889 r51887 r51888))))) (OptReplay.join certDb 51889 51900 51912 (OptReplay.join certDb 51889 51894 51900 (OptReplay.join certDb 51889 51891 51894 (OptReplay.join certDb 51889 51890 51891 r51889 r51890) (OptReplay.join certDb 51891 51892 51894 r51891 (OptReplay.join certDb 51892 51893 51894 r51892 r51893))) (OptReplay.join certDb 51894 51897 51900 (OptReplay.join certDb 51894 51895 51897 r51894 (OptReplay.join certDb 51895 51896 51897 r51895 r51896)) (OptReplay.join certDb 51897 51898 51900 r51897 (OptReplay.join certDb 51898 51899 51900 r51898 r51899)))) (OptReplay.join certDb 51900 51906 51912 (OptReplay.join certDb 51900 51903 51906 (OptReplay.join certDb 51900 51901 51903 r51900 (OptReplay.join certDb 51901 51902 51903 r51901 r51902)) (OptReplay.join certDb 51903 51904 51906 r51903 (OptReplay.join certDb 51904 51905 51906 r51904 r51905))) (OptReplay.join certDb 51906 51909 51912 (OptReplay.join certDb 51906 51907 51909 r51906 (OptReplay.join certDb 51907 51908 51909 r51907 r51908)) (OptReplay.join certDb 51909 51910 51912 r51909 (OptReplay.join certDb 51910 51911 51912 r51910 r51911)))))) (OptReplay.join certDb 51912 51934 51957 (OptReplay.join certDb 51912 51923 51934 (OptReplay.join certDb 51912 51917 51923 (OptReplay.join certDb 51912 51914 51917 (OptReplay.join certDb 51912 51913 51914 r51912 r51913) (OptReplay.join certDb 51914 51915 51917 r51914 (OptReplay.join certDb 51915 51916 51917 r51915 r51916))) (OptReplay.join certDb 51917 51920 51923 (OptReplay.join certDb 51917 51918 51920 r51917 (OptReplay.join certDb 51918 51919 51920 r51918 r51919)) (OptReplay.join certDb 51920 51921 51923 r51920 (OptReplay.join certDb 51921 51922 51923 r51921 r51922)))) (OptReplay.join certDb 51923 51928 51934 (OptReplay.join certDb 51923 51925 51928 (OptReplay.join certDb 51923 51924 51925 r51923 r51924) (OptReplay.join certDb 51925 51926 51928 r51925 (OptReplay.join certDb 51926 51927 51928 r51926 r51927))) (OptReplay.join certDb 51928 51931 51934 (OptReplay.join certDb 51928 51929 51931 r51928 (OptReplay.join certDb 51929 51930 51931 r51929 r51930)) (OptReplay.join certDb 51931 51932 51934 r51931 (OptReplay.join certDb 51932 51933 51934 r51932 r51933))))) (OptReplay.join certDb 51934 51945 51957 (OptReplay.join certDb 51934 51939 51945 (OptReplay.join certDb 51934 51936 51939 (OptReplay.join certDb 51934 51935 51936 r51934 r51935) (OptReplay.join certDb 51936 51937 51939 r51936 (OptReplay.join certDb 51937 51938 51939 r51937 r51938))) (OptReplay.join certDb 51939 51942 51945 (OptReplay.join certDb 51939 51940 51942 r51939 (OptReplay.join certDb 51940 51941 51942 r51940 r51941)) (OptReplay.join certDb 51942 51943 51945 r51942 (OptReplay.join certDb 51943 51944 51945 r51943 r51944)))) (OptReplay.join certDb 51945 51951 51957 (OptReplay.join certDb 51945 51948 51951 (OptReplay.join certDb 51945 51946 51948 r51945 (OptReplay.join certDb 51946 51947 51948 r51946 r51947)) (OptReplay.join certDb 51948 51949 51951 r51948 (OptReplay.join certDb 51949 51950 51951 r51949 r51950))) (OptReplay.join certDb 51951 51954 51957 (OptReplay.join certDb 51951 51952 51954 r51951 (OptReplay.join certDb 51952 51953 51954 r51952 r51953)) (OptReplay.join certDb 51954 51955 51957 r51954 (OptReplay.join certDb 51955 51956 51957 r51955 r51956))))))))) (OptReplay.join certDb 51957 52137 52317 (OptReplay.join certDb 51957 52047 52137 (OptReplay.join certDb 51957 52002 52047 (OptReplay.join certDb 51957 51979 52002 (OptReplay.join certDb 51957 51968 51979 (OptReplay.join certDb 51957 51962 51968 (OptReplay.join certDb 51957 51959 51962 (OptReplay.join certDb 51957 51958 51959 r51957 r51958) (OptReplay.join certDb 51959 51960 51962 r51959 (OptReplay.join certDb 51960 51961 51962 r51960 r51961))) (OptReplay.join certDb 51962 51965 51968 (OptReplay.join certDb 51962 51963 51965 r51962 (OptReplay.join certDb 51963 51964 51965 r51963 r51964)) (OptReplay.join certDb 51965 51966 51968 r51965 (OptReplay.join certDb 51966 51967 51968 r51966 r51967)))) (OptReplay.join certDb 51968 51973 51979 (OptReplay.join certDb 51968 51970 51973 (OptReplay.join certDb 51968 51969 51970 r51968 r51969) (OptReplay.join certDb 51970 51971 51973 r51970 (OptReplay.join certDb 51971 51972 51973 r51971 r51972))) (OptReplay.join certDb 51973 51976 51979 (OptReplay.join certDb 51973 51974 51976 r51973 (OptReplay.join certDb 51974 51975 51976 r51974 r51975)) (OptReplay.join certDb 51976 51977 51979 r51976 (OptReplay.join certDb 51977 51978 51979 r51977 r51978))))) (OptReplay.join certDb 51979 51990 52002 (OptReplay.join certDb 51979 51984 51990 (OptReplay.join certDb 51979 51981 51984 (OptReplay.join certDb 51979 51980 51981 r51979 r51980) (OptReplay.join certDb 51981 51982 51984 r51981 (OptReplay.join certDb 51982 51983 51984 r51982 r51983))) (OptReplay.join certDb 51984 51987 51990 (OptReplay.join certDb 51984 51985 51987 r51984 (OptReplay.join certDb 51985 51986 51987 r51985 r51986)) (OptReplay.join certDb 51987 51988 51990 r51987 (OptReplay.join certDb 51988 51989 51990 r51988 r51989)))) (OptReplay.join certDb 51990 51996 52002 (OptReplay.join certDb 51990 51993 51996 (OptReplay.join certDb 51990 51991 51993 r51990 (OptReplay.join certDb 51991 51992 51993 r51991 r51992)) (OptReplay.join certDb 51993 51994 51996 r51993 (OptReplay.join certDb 51994 51995 51996 r51994 r51995))) (OptReplay.join certDb 51996 51999 52002 (OptReplay.join certDb 51996 51997 51999 r51996 (OptReplay.join certDb 51997 51998 51999 r51997 r51998)) (OptReplay.join certDb 51999 52000 52002 r51999 (OptReplay.join certDb 52000 52001 52002 r52000 r52001)))))) (OptReplay.join certDb 52002 52024 52047 (OptReplay.join certDb 52002 52013 52024 (OptReplay.join certDb 52002 52007 52013 (OptReplay.join certDb 52002 52004 52007 (OptReplay.join certDb 52002 52003 52004 r52002 r52003) (OptReplay.join certDb 52004 52005 52007 r52004 (OptReplay.join certDb 52005 52006 52007 r52005 r52006))) (OptReplay.join certDb 52007 52010 52013 (OptReplay.join certDb 52007 52008 52010 r52007 (OptReplay.join certDb 52008 52009 52010 r52008 r52009)) (OptReplay.join certDb 52010 52011 52013 r52010 (OptReplay.join certDb 52011 52012 52013 r52011 r52012)))) (OptReplay.join certDb 52013 52018 52024 (OptReplay.join certDb 52013 52015 52018 (OptReplay.join certDb 52013 52014 52015 r52013 r52014) (OptReplay.join certDb 52015 52016 52018 r52015 (OptReplay.join certDb 52016 52017 52018 r52016 r52017))) (OptReplay.join certDb 52018 52021 52024 (OptReplay.join certDb 52018 52019 52021 r52018 (OptReplay.join certDb 52019 52020 52021 r52019 r52020)) (OptReplay.join certDb 52021 52022 52024 r52021 (OptReplay.join certDb 52022 52023 52024 r52022 r52023))))) (OptReplay.join certDb 52024 52035 52047 (OptReplay.join certDb 52024 52029 52035 (OptReplay.join certDb 52024 52026 52029 (OptReplay.join certDb 52024 52025 52026 r52024 r52025) (OptReplay.join certDb 52026 52027 52029 r52026 (OptReplay.join certDb 52027 52028 52029 r52027 r52028))) (OptReplay.join certDb 52029 52032 52035 (OptReplay.join certDb 52029 52030 52032 r52029 (OptReplay.join certDb 52030 52031 52032 r52030 r52031)) (OptReplay.join certDb 52032 52033 52035 r52032 (OptReplay.join certDb 52033 52034 52035 r52033 r52034)))) (OptReplay.join certDb 52035 52041 52047 (OptReplay.join certDb 52035 52038 52041 (OptReplay.join certDb 52035 52036 52038 r52035 (OptReplay.join certDb 52036 52037 52038 r52036 r52037)) (OptReplay.join certDb 52038 52039 52041 r52038 (OptReplay.join certDb 52039 52040 52041 r52039 r52040))) (OptReplay.join certDb 52041 52044 52047 (OptReplay.join certDb 52041 52042 52044 r52041 (OptReplay.join certDb 52042 52043 52044 r52042 r52043)) (OptReplay.join certDb 52044 52045 52047 r52044 (OptReplay.join certDb 52045 52046 52047 r52045 r52046))))))) (OptReplay.join certDb 52047 52092 52137 (OptReplay.join certDb 52047 52069 52092 (OptReplay.join certDb 52047 52058 52069 (OptReplay.join certDb 52047 52052 52058 (OptReplay.join certDb 52047 52049 52052 (OptReplay.join certDb 52047 52048 52049 r52047 r52048) (OptReplay.join certDb 52049 52050 52052 r52049 (OptReplay.join certDb 52050 52051 52052 r52050 r52051))) (OptReplay.join certDb 52052 52055 52058 (OptReplay.join certDb 52052 52053 52055 r52052 (OptReplay.join certDb 52053 52054 52055 r52053 r52054)) (OptReplay.join certDb 52055 52056 52058 r52055 (OptReplay.join certDb 52056 52057 52058 r52056 r52057)))) (OptReplay.join certDb 52058 52063 52069 (OptReplay.join certDb 52058 52060 52063 (OptReplay.join certDb 52058 52059 52060 r52058 r52059) (OptReplay.join certDb 52060 52061 52063 r52060 (OptReplay.join certDb 52061 52062 52063 r52061 r52062))) (OptReplay.join certDb 52063 52066 52069 (OptReplay.join certDb 52063 52064 52066 r52063 (OptReplay.join certDb 52064 52065 52066 r52064 r52065)) (OptReplay.join certDb 52066 52067 52069 r52066 (OptReplay.join certDb 52067 52068 52069 r52067 r52068))))) (OptReplay.join certDb 52069 52080 52092 (OptReplay.join certDb 52069 52074 52080 (OptReplay.join certDb 52069 52071 52074 (OptReplay.join certDb 52069 52070 52071 r52069 r52070) (OptReplay.join certDb 52071 52072 52074 r52071 (OptReplay.join certDb 52072 52073 52074 r52072 r52073))) (OptReplay.join certDb 52074 52077 52080 (OptReplay.join certDb 52074 52075 52077 r52074 (OptReplay.join certDb 52075 52076 52077 r52075 r52076)) (OptReplay.join certDb 52077 52078 52080 r52077 (OptReplay.join certDb 52078 52079 52080 r52078 r52079)))) (OptReplay.join certDb 52080 52086 52092 (OptReplay.join certDb 52080 52083 52086 (OptReplay.join certDb 52080 52081 52083 r52080 (OptReplay.join certDb 52081 52082 52083 r52081 r52082)) (OptReplay.join certDb 52083 52084 52086 r52083 (OptReplay.join certDb 52084 52085 52086 r52084 r52085))) (OptReplay.join certDb 52086 52089 52092 (OptReplay.join certDb 52086 52087 52089 r52086 (OptReplay.join certDb 52087 52088 52089 r52087 r52088)) (OptReplay.join certDb 52089 52090 52092 r52089 (OptReplay.join certDb 52090 52091 52092 r52090 r52091)))))) (OptReplay.join certDb 52092 52114 52137 (OptReplay.join certDb 52092 52103 52114 (OptReplay.join certDb 52092 52097 52103 (OptReplay.join certDb 52092 52094 52097 (OptReplay.join certDb 52092 52093 52094 r52092 r52093) (OptReplay.join certDb 52094 52095 52097 r52094 (OptReplay.join certDb 52095 52096 52097 r52095 r52096))) (OptReplay.join certDb 52097 52100 52103 (OptReplay.join certDb 52097 52098 52100 r52097 (OptReplay.join certDb 52098 52099 52100 r52098 r52099)) (OptReplay.join certDb 52100 52101 52103 r52100 (OptReplay.join certDb 52101 52102 52103 r52101 r52102)))) (OptReplay.join certDb 52103 52108 52114 (OptReplay.join certDb 52103 52105 52108 (OptReplay.join certDb 52103 52104 52105 r52103 r52104) (OptReplay.join certDb 52105 52106 52108 r52105 (OptReplay.join certDb 52106 52107 52108 r52106 r52107))) (OptReplay.join certDb 52108 52111 52114 (OptReplay.join certDb 52108 52109 52111 r52108 (OptReplay.join certDb 52109 52110 52111 r52109 r52110)) (OptReplay.join certDb 52111 52112 52114 r52111 (OptReplay.join certDb 52112 52113 52114 r52112 r52113))))) (OptReplay.join certDb 52114 52125 52137 (OptReplay.join certDb 52114 52119 52125 (OptReplay.join certDb 52114 52116 52119 (OptReplay.join certDb 52114 52115 52116 r52114 r52115) (OptReplay.join certDb 52116 52117 52119 r52116 (OptReplay.join certDb 52117 52118 52119 r52117 r52118))) (OptReplay.join certDb 52119 52122 52125 (OptReplay.join certDb 52119 52120 52122 r52119 (OptReplay.join certDb 52120 52121 52122 r52120 r52121)) (OptReplay.join certDb 52122 52123 52125 r52122 (OptReplay.join certDb 52123 52124 52125 r52123 r52124)))) (OptReplay.join certDb 52125 52131 52137 (OptReplay.join certDb 52125 52128 52131 (OptReplay.join certDb 52125 52126 52128 r52125 (OptReplay.join certDb 52126 52127 52128 r52126 r52127)) (OptReplay.join certDb 52128 52129 52131 r52128 (OptReplay.join certDb 52129 52130 52131 r52129 r52130))) (OptReplay.join certDb 52131 52134 52137 (OptReplay.join certDb 52131 52132 52134 r52131 (OptReplay.join certDb 52132 52133 52134 r52132 r52133)) (OptReplay.join certDb 52134 52135 52137 r52134 (OptReplay.join certDb 52135 52136 52137 r52135 r52136)))))))) (OptReplay.join certDb 52137 52227 52317 (OptReplay.join certDb 52137 52182 52227 (OptReplay.join certDb 52137 52159 52182 (OptReplay.join certDb 52137 52148 52159 (OptReplay.join certDb 52137 52142 52148 (OptReplay.join certDb 52137 52139 52142 (OptReplay.join certDb 52137 52138 52139 r52137 r52138) (OptReplay.join certDb 52139 52140 52142 r52139 (OptReplay.join certDb 52140 52141 52142 r52140 r52141))) (OptReplay.join certDb 52142 52145 52148 (OptReplay.join certDb 52142 52143 52145 r52142 (OptReplay.join certDb 52143 52144 52145 r52143 r52144)) (OptReplay.join certDb 52145 52146 52148 r52145 (OptReplay.join certDb 52146 52147 52148 r52146 r52147)))) (OptReplay.join certDb 52148 52153 52159 (OptReplay.join certDb 52148 52150 52153 (OptReplay.join certDb 52148 52149 52150 r52148 r52149) (OptReplay.join certDb 52150 52151 52153 r52150 (OptReplay.join certDb 52151 52152 52153 r52151 r52152))) (OptReplay.join certDb 52153 52156 52159 (OptReplay.join certDb 52153 52154 52156 r52153 (OptReplay.join certDb 52154 52155 52156 r52154 r52155)) (OptReplay.join certDb 52156 52157 52159 r52156 (OptReplay.join certDb 52157 52158 52159 r52157 r52158))))) (OptReplay.join certDb 52159 52170 52182 (OptReplay.join certDb 52159 52164 52170 (OptReplay.join certDb 52159 52161 52164 (OptReplay.join certDb 52159 52160 52161 r52159 r52160) (OptReplay.join certDb 52161 52162 52164 r52161 (OptReplay.join certDb 52162 52163 52164 r52162 r52163))) (OptReplay.join certDb 52164 52167 52170 (OptReplay.join certDb 52164 52165 52167 r52164 (OptReplay.join certDb 52165 52166 52167 r52165 r52166)) (OptReplay.join certDb 52167 52168 52170 r52167 (OptReplay.join certDb 52168 52169 52170 r52168 r52169)))) (OptReplay.join certDb 52170 52176 52182 (OptReplay.join certDb 52170 52173 52176 (OptReplay.join certDb 52170 52171 52173 r52170 (OptReplay.join certDb 52171 52172 52173 r52171 r52172)) (OptReplay.join certDb 52173 52174 52176 r52173 (OptReplay.join certDb 52174 52175 52176 r52174 r52175))) (OptReplay.join certDb 52176 52179 52182 (OptReplay.join certDb 52176 52177 52179 r52176 (OptReplay.join certDb 52177 52178 52179 r52177 r52178)) (OptReplay.join certDb 52179 52180 52182 r52179 (OptReplay.join certDb 52180 52181 52182 r52180 r52181)))))) (OptReplay.join certDb 52182 52204 52227 (OptReplay.join certDb 52182 52193 52204 (OptReplay.join certDb 52182 52187 52193 (OptReplay.join certDb 52182 52184 52187 (OptReplay.join certDb 52182 52183 52184 r52182 r52183) (OptReplay.join certDb 52184 52185 52187 r52184 (OptReplay.join certDb 52185 52186 52187 r52185 r52186))) (OptReplay.join certDb 52187 52190 52193 (OptReplay.join certDb 52187 52188 52190 r52187 (OptReplay.join certDb 52188 52189 52190 r52188 r52189)) (OptReplay.join certDb 52190 52191 52193 r52190 (OptReplay.join certDb 52191 52192 52193 r52191 r52192)))) (OptReplay.join certDb 52193 52198 52204 (OptReplay.join certDb 52193 52195 52198 (OptReplay.join certDb 52193 52194 52195 r52193 r52194) (OptReplay.join certDb 52195 52196 52198 r52195 (OptReplay.join certDb 52196 52197 52198 r52196 r52197))) (OptReplay.join certDb 52198 52201 52204 (OptReplay.join certDb 52198 52199 52201 r52198 (OptReplay.join certDb 52199 52200 52201 r52199 r52200)) (OptReplay.join certDb 52201 52202 52204 r52201 (OptReplay.join certDb 52202 52203 52204 r52202 r52203))))) (OptReplay.join certDb 52204 52215 52227 (OptReplay.join certDb 52204 52209 52215 (OptReplay.join certDb 52204 52206 52209 (OptReplay.join certDb 52204 52205 52206 r52204 r52205) (OptReplay.join certDb 52206 52207 52209 r52206 (OptReplay.join certDb 52207 52208 52209 r52207 r52208))) (OptReplay.join certDb 52209 52212 52215 (OptReplay.join certDb 52209 52210 52212 r52209 (OptReplay.join certDb 52210 52211 52212 r52210 r52211)) (OptReplay.join certDb 52212 52213 52215 r52212 (OptReplay.join certDb 52213 52214 52215 r52213 r52214)))) (OptReplay.join certDb 52215 52221 52227 (OptReplay.join certDb 52215 52218 52221 (OptReplay.join certDb 52215 52216 52218 r52215 (OptReplay.join certDb 52216 52217 52218 r52216 r52217)) (OptReplay.join certDb 52218 52219 52221 r52218 (OptReplay.join certDb 52219 52220 52221 r52219 r52220))) (OptReplay.join certDb 52221 52224 52227 (OptReplay.join certDb 52221 52222 52224 r52221 (OptReplay.join certDb 52222 52223 52224 r52222 r52223)) (OptReplay.join certDb 52224 52225 52227 r52224 (OptReplay.join certDb 52225 52226 52227 r52225 r52226))))))) (OptReplay.join certDb 52227 52272 52317 (OptReplay.join certDb 52227 52249 52272 (OptReplay.join certDb 52227 52238 52249 (OptReplay.join certDb 52227 52232 52238 (OptReplay.join certDb 52227 52229 52232 (OptReplay.join certDb 52227 52228 52229 r52227 r52228) (OptReplay.join certDb 52229 52230 52232 r52229 (OptReplay.join certDb 52230 52231 52232 r52230 r52231))) (OptReplay.join certDb 52232 52235 52238 (OptReplay.join certDb 52232 52233 52235 r52232 (OptReplay.join certDb 52233 52234 52235 r52233 r52234)) (OptReplay.join certDb 52235 52236 52238 r52235 (OptReplay.join certDb 52236 52237 52238 r52236 r52237)))) (OptReplay.join certDb 52238 52243 52249 (OptReplay.join certDb 52238 52240 52243 (OptReplay.join certDb 52238 52239 52240 r52238 r52239) (OptReplay.join certDb 52240 52241 52243 r52240 (OptReplay.join certDb 52241 52242 52243 r52241 r52242))) (OptReplay.join certDb 52243 52246 52249 (OptReplay.join certDb 52243 52244 52246 r52243 (OptReplay.join certDb 52244 52245 52246 r52244 r52245)) (OptReplay.join certDb 52246 52247 52249 r52246 (OptReplay.join certDb 52247 52248 52249 r52247 r52248))))) (OptReplay.join certDb 52249 52260 52272 (OptReplay.join certDb 52249 52254 52260 (OptReplay.join certDb 52249 52251 52254 (OptReplay.join certDb 52249 52250 52251 r52249 r52250) (OptReplay.join certDb 52251 52252 52254 r52251 (OptReplay.join certDb 52252 52253 52254 r52252 r52253))) (OptReplay.join certDb 52254 52257 52260 (OptReplay.join certDb 52254 52255 52257 r52254 (OptReplay.join certDb 52255 52256 52257 r52255 r52256)) (OptReplay.join certDb 52257 52258 52260 r52257 (OptReplay.join certDb 52258 52259 52260 r52258 r52259)))) (OptReplay.join certDb 52260 52266 52272 (OptReplay.join certDb 52260 52263 52266 (OptReplay.join certDb 52260 52261 52263 r52260 (OptReplay.join certDb 52261 52262 52263 r52261 r52262)) (OptReplay.join certDb 52263 52264 52266 r52263 (OptReplay.join certDb 52264 52265 52266 r52264 r52265))) (OptReplay.join certDb 52266 52269 52272 (OptReplay.join certDb 52266 52267 52269 r52266 (OptReplay.join certDb 52267 52268 52269 r52267 r52268)) (OptReplay.join certDb 52269 52270 52272 r52269 (OptReplay.join certDb 52270 52271 52272 r52270 r52271)))))) (OptReplay.join certDb 52272 52294 52317 (OptReplay.join certDb 52272 52283 52294 (OptReplay.join certDb 52272 52277 52283 (OptReplay.join certDb 52272 52274 52277 (OptReplay.join certDb 52272 52273 52274 r52272 r52273) (OptReplay.join certDb 52274 52275 52277 r52274 (OptReplay.join certDb 52275 52276 52277 r52275 r52276))) (OptReplay.join certDb 52277 52280 52283 (OptReplay.join certDb 52277 52278 52280 r52277 (OptReplay.join certDb 52278 52279 52280 r52278 r52279)) (OptReplay.join certDb 52280 52281 52283 r52280 (OptReplay.join certDb 52281 52282 52283 r52281 r52282)))) (OptReplay.join certDb 52283 52288 52294 (OptReplay.join certDb 52283 52285 52288 (OptReplay.join certDb 52283 52284 52285 r52283 r52284) (OptReplay.join certDb 52285 52286 52288 r52285 (OptReplay.join certDb 52286 52287 52288 r52286 r52287))) (OptReplay.join certDb 52288 52291 52294 (OptReplay.join certDb 52288 52289 52291 r52288 (OptReplay.join certDb 52289 52290 52291 r52289 r52290)) (OptReplay.join certDb 52291 52292 52294 r52291 (OptReplay.join certDb 52292 52293 52294 r52292 r52293))))) (OptReplay.join certDb 52294 52305 52317 (OptReplay.join certDb 52294 52299 52305 (OptReplay.join certDb 52294 52296 52299 (OptReplay.join certDb 52294 52295 52296 r52294 r52295) (OptReplay.join certDb 52296 52297 52299 r52296 (OptReplay.join certDb 52297 52298 52299 r52297 r52298))) (OptReplay.join certDb 52299 52302 52305 (OptReplay.join certDb 52299 52300 52302 r52299 (OptReplay.join certDb 52300 52301 52302 r52300 r52301)) (OptReplay.join certDb 52302 52303 52305 r52302 (OptReplay.join certDb 52303 52304 52305 r52303 r52304)))) (OptReplay.join certDb 52305 52311 52317 (OptReplay.join certDb 52305 52308 52311 (OptReplay.join certDb 52305 52306 52308 r52305 (OptReplay.join certDb 52306 52307 52308 r52306 r52307)) (OptReplay.join certDb 52308 52309 52311 r52308 (OptReplay.join certDb 52309 52310 52311 r52309 r52310))) (OptReplay.join certDb 52311 52314 52317 (OptReplay.join certDb 52311 52312 52314 r52311 (OptReplay.join certDb 52312 52313 52314 r52312 r52313)) (OptReplay.join certDb 52314 52315 52317 r52314 (OptReplay.join certDb 52315 52316 52317 r52315 r52316)))))))))) (OptReplay.join certDb 52317 52677 53037 (OptReplay.join certDb 52317 52497 52677 (OptReplay.join certDb 52317 52407 52497 (OptReplay.join certDb 52317 52362 52407 (OptReplay.join certDb 52317 52339 52362 (OptReplay.join certDb 52317 52328 52339 (OptReplay.join certDb 52317 52322 52328 (OptReplay.join certDb 52317 52319 52322 (OptReplay.join certDb 52317 52318 52319 r52317 r52318) (OptReplay.join certDb 52319 52320 52322 r52319 (OptReplay.join certDb 52320 52321 52322 r52320 r52321))) (OptReplay.join certDb 52322 52325 52328 (OptReplay.join certDb 52322 52323 52325 r52322 (OptReplay.join certDb 52323 52324 52325 r52323 r52324)) (OptReplay.join certDb 52325 52326 52328 r52325 (OptReplay.join certDb 52326 52327 52328 r52326 r52327)))) (OptReplay.join certDb 52328 52333 52339 (OptReplay.join certDb 52328 52330 52333 (OptReplay.join certDb 52328 52329 52330 r52328 r52329) (OptReplay.join certDb 52330 52331 52333 r52330 (OptReplay.join certDb 52331 52332 52333 r52331 r52332))) (OptReplay.join certDb 52333 52336 52339 (OptReplay.join certDb 52333 52334 52336 r52333 (OptReplay.join certDb 52334 52335 52336 r52334 r52335)) (OptReplay.join certDb 52336 52337 52339 r52336 (OptReplay.join certDb 52337 52338 52339 r52337 r52338))))) (OptReplay.join certDb 52339 52350 52362 (OptReplay.join certDb 52339 52344 52350 (OptReplay.join certDb 52339 52341 52344 (OptReplay.join certDb 52339 52340 52341 r52339 r52340) (OptReplay.join certDb 52341 52342 52344 r52341 (OptReplay.join certDb 52342 52343 52344 r52342 r52343))) (OptReplay.join certDb 52344 52347 52350 (OptReplay.join certDb 52344 52345 52347 r52344 (OptReplay.join certDb 52345 52346 52347 r52345 r52346)) (OptReplay.join certDb 52347 52348 52350 r52347 (OptReplay.join certDb 52348 52349 52350 r52348 r52349)))) (OptReplay.join certDb 52350 52356 52362 (OptReplay.join certDb 52350 52353 52356 (OptReplay.join certDb 52350 52351 52353 r52350 (OptReplay.join certDb 52351 52352 52353 r52351 r52352)) (OptReplay.join certDb 52353 52354 52356 r52353 (OptReplay.join certDb 52354 52355 52356 r52354 r52355))) (OptReplay.join certDb 52356 52359 52362 (OptReplay.join certDb 52356 52357 52359 r52356 (OptReplay.join certDb 52357 52358 52359 r52357 r52358)) (OptReplay.join certDb 52359 52360 52362 r52359 (OptReplay.join certDb 52360 52361 52362 r52360 r52361)))))) (OptReplay.join certDb 52362 52384 52407 (OptReplay.join certDb 52362 52373 52384 (OptReplay.join certDb 52362 52367 52373 (OptReplay.join certDb 52362 52364 52367 (OptReplay.join certDb 52362 52363 52364 r52362 r52363) (OptReplay.join certDb 52364 52365 52367 r52364 (OptReplay.join certDb 52365 52366 52367 r52365 r52366))) (OptReplay.join certDb 52367 52370 52373 (OptReplay.join certDb 52367 52368 52370 r52367 (OptReplay.join certDb 52368 52369 52370 r52368 r52369)) (OptReplay.join certDb 52370 52371 52373 r52370 (OptReplay.join certDb 52371 52372 52373 r52371 r52372)))) (OptReplay.join certDb 52373 52378 52384 (OptReplay.join certDb 52373 52375 52378 (OptReplay.join certDb 52373 52374 52375 r52373 r52374) (OptReplay.join certDb 52375 52376 52378 r52375 (OptReplay.join certDb 52376 52377 52378 r52376 r52377))) (OptReplay.join certDb 52378 52381 52384 (OptReplay.join certDb 52378 52379 52381 r52378 (OptReplay.join certDb 52379 52380 52381 r52379 r52380)) (OptReplay.join certDb 52381 52382 52384 r52381 (OptReplay.join certDb 52382 52383 52384 r52382 r52383))))) (OptReplay.join certDb 52384 52395 52407 (OptReplay.join certDb 52384 52389 52395 (OptReplay.join certDb 52384 52386 52389 (OptReplay.join certDb 52384 52385 52386 r52384 r52385) (OptReplay.join certDb 52386 52387 52389 r52386 (OptReplay.join certDb 52387 52388 52389 r52387 r52388))) (OptReplay.join certDb 52389 52392 52395 (OptReplay.join certDb 52389 52390 52392 r52389 (OptReplay.join certDb 52390 52391 52392 r52390 r52391)) (OptReplay.join certDb 52392 52393 52395 r52392 (OptReplay.join certDb 52393 52394 52395 r52393 r52394)))) (OptReplay.join certDb 52395 52401 52407 (OptReplay.join certDb 52395 52398 52401 (OptReplay.join certDb 52395 52396 52398 r52395 (OptReplay.join certDb 52396 52397 52398 r52396 r52397)) (OptReplay.join certDb 52398 52399 52401 r52398 (OptReplay.join certDb 52399 52400 52401 r52399 r52400))) (OptReplay.join certDb 52401 52404 52407 (OptReplay.join certDb 52401 52402 52404 r52401 (OptReplay.join certDb 52402 52403 52404 r52402 r52403)) (OptReplay.join certDb 52404 52405 52407 r52404 (OptReplay.join certDb 52405 52406 52407 r52405 r52406))))))) (OptReplay.join certDb 52407 52452 52497 (OptReplay.join certDb 52407 52429 52452 (OptReplay.join certDb 52407 52418 52429 (OptReplay.join certDb 52407 52412 52418 (OptReplay.join certDb 52407 52409 52412 (OptReplay.join certDb 52407 52408 52409 r52407 r52408) (OptReplay.join certDb 52409 52410 52412 r52409 (OptReplay.join certDb 52410 52411 52412 r52410 r52411))) (OptReplay.join certDb 52412 52415 52418 (OptReplay.join certDb 52412 52413 52415 r52412 (OptReplay.join certDb 52413 52414 52415 r52413 r52414)) (OptReplay.join certDb 52415 52416 52418 r52415 (OptReplay.join certDb 52416 52417 52418 r52416 r52417)))) (OptReplay.join certDb 52418 52423 52429 (OptReplay.join certDb 52418 52420 52423 (OptReplay.join certDb 52418 52419 52420 r52418 r52419) (OptReplay.join certDb 52420 52421 52423 r52420 (OptReplay.join certDb 52421 52422 52423 r52421 r52422))) (OptReplay.join certDb 52423 52426 52429 (OptReplay.join certDb 52423 52424 52426 r52423 (OptReplay.join certDb 52424 52425 52426 r52424 r52425)) (OptReplay.join certDb 52426 52427 52429 r52426 (OptReplay.join certDb 52427 52428 52429 r52427 r52428))))) (OptReplay.join certDb 52429 52440 52452 (OptReplay.join certDb 52429 52434 52440 (OptReplay.join certDb 52429 52431 52434 (OptReplay.join certDb 52429 52430 52431 r52429 r52430) (OptReplay.join certDb 52431 52432 52434 r52431 (OptReplay.join certDb 52432 52433 52434 r52432 r52433))) (OptReplay.join certDb 52434 52437 52440 (OptReplay.join certDb 52434 52435 52437 r52434 (OptReplay.join certDb 52435 52436 52437 r52435 r52436)) (OptReplay.join certDb 52437 52438 52440 r52437 (OptReplay.join certDb 52438 52439 52440 r52438 r52439)))) (OptReplay.join certDb 52440 52446 52452 (OptReplay.join certDb 52440 52443 52446 (OptReplay.join certDb 52440 52441 52443 r52440 (OptReplay.join certDb 52441 52442 52443 r52441 r52442)) (OptReplay.join certDb 52443 52444 52446 r52443 (OptReplay.join certDb 52444 52445 52446 r52444 r52445))) (OptReplay.join certDb 52446 52449 52452 (OptReplay.join certDb 52446 52447 52449 r52446 (OptReplay.join certDb 52447 52448 52449 r52447 r52448)) (OptReplay.join certDb 52449 52450 52452 r52449 (OptReplay.join certDb 52450 52451 52452 r52450 r52451)))))) (OptReplay.join certDb 52452 52474 52497 (OptReplay.join certDb 52452 52463 52474 (OptReplay.join certDb 52452 52457 52463 (OptReplay.join certDb 52452 52454 52457 (OptReplay.join certDb 52452 52453 52454 r52452 r52453) (OptReplay.join certDb 52454 52455 52457 r52454 (OptReplay.join certDb 52455 52456 52457 r52455 r52456))) (OptReplay.join certDb 52457 52460 52463 (OptReplay.join certDb 52457 52458 52460 r52457 (OptReplay.join certDb 52458 52459 52460 r52458 r52459)) (OptReplay.join certDb 52460 52461 52463 r52460 (OptReplay.join certDb 52461 52462 52463 r52461 r52462)))) (OptReplay.join certDb 52463 52468 52474 (OptReplay.join certDb 52463 52465 52468 (OptReplay.join certDb 52463 52464 52465 r52463 r52464) (OptReplay.join certDb 52465 52466 52468 r52465 (OptReplay.join certDb 52466 52467 52468 r52466 r52467))) (OptReplay.join certDb 52468 52471 52474 (OptReplay.join certDb 52468 52469 52471 r52468 (OptReplay.join certDb 52469 52470 52471 r52469 r52470)) (OptReplay.join certDb 52471 52472 52474 r52471 (OptReplay.join certDb 52472 52473 52474 r52472 r52473))))) (OptReplay.join certDb 52474 52485 52497 (OptReplay.join certDb 52474 52479 52485 (OptReplay.join certDb 52474 52476 52479 (OptReplay.join certDb 52474 52475 52476 r52474 r52475) (OptReplay.join certDb 52476 52477 52479 r52476 (OptReplay.join certDb 52477 52478 52479 r52477 r52478))) (OptReplay.join certDb 52479 52482 52485 (OptReplay.join certDb 52479 52480 52482 r52479 (OptReplay.join certDb 52480 52481 52482 r52480 r52481)) (OptReplay.join certDb 52482 52483 52485 r52482 (OptReplay.join certDb 52483 52484 52485 r52483 r52484)))) (OptReplay.join certDb 52485 52491 52497 (OptReplay.join certDb 52485 52488 52491 (OptReplay.join certDb 52485 52486 52488 r52485 (OptReplay.join certDb 52486 52487 52488 r52486 r52487)) (OptReplay.join certDb 52488 52489 52491 r52488 (OptReplay.join certDb 52489 52490 52491 r52489 r52490))) (OptReplay.join certDb 52491 52494 52497 (OptReplay.join certDb 52491 52492 52494 r52491 (OptReplay.join certDb 52492 52493 52494 r52492 r52493)) (OptReplay.join certDb 52494 52495 52497 r52494 (OptReplay.join certDb 52495 52496 52497 r52495 r52496)))))))) (OptReplay.join certDb 52497 52587 52677 (OptReplay.join certDb 52497 52542 52587 (OptReplay.join certDb 52497 52519 52542 (OptReplay.join certDb 52497 52508 52519 (OptReplay.join certDb 52497 52502 52508 (OptReplay.join certDb 52497 52499 52502 (OptReplay.join certDb 52497 52498 52499 r52497 r52498) (OptReplay.join certDb 52499 52500 52502 r52499 (OptReplay.join certDb 52500 52501 52502 r52500 r52501))) (OptReplay.join certDb 52502 52505 52508 (OptReplay.join certDb 52502 52503 52505 r52502 (OptReplay.join certDb 52503 52504 52505 r52503 r52504)) (OptReplay.join certDb 52505 52506 52508 r52505 (OptReplay.join certDb 52506 52507 52508 r52506 r52507)))) (OptReplay.join certDb 52508 52513 52519 (OptReplay.join certDb 52508 52510 52513 (OptReplay.join certDb 52508 52509 52510 r52508 r52509) (OptReplay.join certDb 52510 52511 52513 r52510 (OptReplay.join certDb 52511 52512 52513 r52511 r52512))) (OptReplay.join certDb 52513 52516 52519 (OptReplay.join certDb 52513 52514 52516 r52513 (OptReplay.join certDb 52514 52515 52516 r52514 r52515)) (OptReplay.join certDb 52516 52517 52519 r52516 (OptReplay.join certDb 52517 52518 52519 r52517 r52518))))) (OptReplay.join certDb 52519 52530 52542 (OptReplay.join certDb 52519 52524 52530 (OptReplay.join certDb 52519 52521 52524 (OptReplay.join certDb 52519 52520 52521 r52519 r52520) (OptReplay.join certDb 52521 52522 52524 r52521 (OptReplay.join certDb 52522 52523 52524 r52522 r52523))) (OptReplay.join certDb 52524 52527 52530 (OptReplay.join certDb 52524 52525 52527 r52524 (OptReplay.join certDb 52525 52526 52527 r52525 r52526)) (OptReplay.join certDb 52527 52528 52530 r52527 (OptReplay.join certDb 52528 52529 52530 r52528 r52529)))) (OptReplay.join certDb 52530 52536 52542 (OptReplay.join certDb 52530 52533 52536 (OptReplay.join certDb 52530 52531 52533 r52530 (OptReplay.join certDb 52531 52532 52533 r52531 r52532)) (OptReplay.join certDb 52533 52534 52536 r52533 (OptReplay.join certDb 52534 52535 52536 r52534 r52535))) (OptReplay.join certDb 52536 52539 52542 (OptReplay.join certDb 52536 52537 52539 r52536 (OptReplay.join certDb 52537 52538 52539 r52537 r52538)) (OptReplay.join certDb 52539 52540 52542 r52539 (OptReplay.join certDb 52540 52541 52542 r52540 r52541)))))) (OptReplay.join certDb 52542 52564 52587 (OptReplay.join certDb 52542 52553 52564 (OptReplay.join certDb 52542 52547 52553 (OptReplay.join certDb 52542 52544 52547 (OptReplay.join certDb 52542 52543 52544 r52542 r52543) (OptReplay.join certDb 52544 52545 52547 r52544 (OptReplay.join certDb 52545 52546 52547 r52545 r52546))) (OptReplay.join certDb 52547 52550 52553 (OptReplay.join certDb 52547 52548 52550 r52547 (OptReplay.join certDb 52548 52549 52550 r52548 r52549)) (OptReplay.join certDb 52550 52551 52553 r52550 (OptReplay.join certDb 52551 52552 52553 r52551 r52552)))) (OptReplay.join certDb 52553 52558 52564 (OptReplay.join certDb 52553 52555 52558 (OptReplay.join certDb 52553 52554 52555 r52553 r52554) (OptReplay.join certDb 52555 52556 52558 r52555 (OptReplay.join certDb 52556 52557 52558 r52556 r52557))) (OptReplay.join certDb 52558 52561 52564 (OptReplay.join certDb 52558 52559 52561 r52558 (OptReplay.join certDb 52559 52560 52561 r52559 r52560)) (OptReplay.join certDb 52561 52562 52564 r52561 (OptReplay.join certDb 52562 52563 52564 r52562 r52563))))) (OptReplay.join certDb 52564 52575 52587 (OptReplay.join certDb 52564 52569 52575 (OptReplay.join certDb 52564 52566 52569 (OptReplay.join certDb 52564 52565 52566 r52564 r52565) (OptReplay.join certDb 52566 52567 52569 r52566 (OptReplay.join certDb 52567 52568 52569 r52567 r52568))) (OptReplay.join certDb 52569 52572 52575 (OptReplay.join certDb 52569 52570 52572 r52569 (OptReplay.join certDb 52570 52571 52572 r52570 r52571)) (OptReplay.join certDb 52572 52573 52575 r52572 (OptReplay.join certDb 52573 52574 52575 r52573 r52574)))) (OptReplay.join certDb 52575 52581 52587 (OptReplay.join certDb 52575 52578 52581 (OptReplay.join certDb 52575 52576 52578 r52575 (OptReplay.join certDb 52576 52577 52578 r52576 r52577)) (OptReplay.join certDb 52578 52579 52581 r52578 (OptReplay.join certDb 52579 52580 52581 r52579 r52580))) (OptReplay.join certDb 52581 52584 52587 (OptReplay.join certDb 52581 52582 52584 r52581 (OptReplay.join certDb 52582 52583 52584 r52582 r52583)) (OptReplay.join certDb 52584 52585 52587 r52584 (OptReplay.join certDb 52585 52586 52587 r52585 r52586))))))) (OptReplay.join certDb 52587 52632 52677 (OptReplay.join certDb 52587 52609 52632 (OptReplay.join certDb 52587 52598 52609 (OptReplay.join certDb 52587 52592 52598 (OptReplay.join certDb 52587 52589 52592 (OptReplay.join certDb 52587 52588 52589 r52587 r52588) (OptReplay.join certDb 52589 52590 52592 r52589 (OptReplay.join certDb 52590 52591 52592 r52590 r52591))) (OptReplay.join certDb 52592 52595 52598 (OptReplay.join certDb 52592 52593 52595 r52592 (OptReplay.join certDb 52593 52594 52595 r52593 r52594)) (OptReplay.join certDb 52595 52596 52598 r52595 (OptReplay.join certDb 52596 52597 52598 r52596 r52597)))) (OptReplay.join certDb 52598 52603 52609 (OptReplay.join certDb 52598 52600 52603 (OptReplay.join certDb 52598 52599 52600 r52598 r52599) (OptReplay.join certDb 52600 52601 52603 r52600 (OptReplay.join certDb 52601 52602 52603 r52601 r52602))) (OptReplay.join certDb 52603 52606 52609 (OptReplay.join certDb 52603 52604 52606 r52603 (OptReplay.join certDb 52604 52605 52606 r52604 r52605)) (OptReplay.join certDb 52606 52607 52609 r52606 (OptReplay.join certDb 52607 52608 52609 r52607 r52608))))) (OptReplay.join certDb 52609 52620 52632 (OptReplay.join certDb 52609 52614 52620 (OptReplay.join certDb 52609 52611 52614 (OptReplay.join certDb 52609 52610 52611 r52609 r52610) (OptReplay.join certDb 52611 52612 52614 r52611 (OptReplay.join certDb 52612 52613 52614 r52612 r52613))) (OptReplay.join certDb 52614 52617 52620 (OptReplay.join certDb 52614 52615 52617 r52614 (OptReplay.join certDb 52615 52616 52617 r52615 r52616)) (OptReplay.join certDb 52617 52618 52620 r52617 (OptReplay.join certDb 52618 52619 52620 r52618 r52619)))) (OptReplay.join certDb 52620 52626 52632 (OptReplay.join certDb 52620 52623 52626 (OptReplay.join certDb 52620 52621 52623 r52620 (OptReplay.join certDb 52621 52622 52623 r52621 r52622)) (OptReplay.join certDb 52623 52624 52626 r52623 (OptReplay.join certDb 52624 52625 52626 r52624 r52625))) (OptReplay.join certDb 52626 52629 52632 (OptReplay.join certDb 52626 52627 52629 r52626 (OptReplay.join certDb 52627 52628 52629 r52627 r52628)) (OptReplay.join certDb 52629 52630 52632 r52629 (OptReplay.join certDb 52630 52631 52632 r52630 r52631)))))) (OptReplay.join certDb 52632 52654 52677 (OptReplay.join certDb 52632 52643 52654 (OptReplay.join certDb 52632 52637 52643 (OptReplay.join certDb 52632 52634 52637 (OptReplay.join certDb 52632 52633 52634 r52632 r52633) (OptReplay.join certDb 52634 52635 52637 r52634 (OptReplay.join certDb 52635 52636 52637 r52635 r52636))) (OptReplay.join certDb 52637 52640 52643 (OptReplay.join certDb 52637 52638 52640 r52637 (OptReplay.join certDb 52638 52639 52640 r52638 r52639)) (OptReplay.join certDb 52640 52641 52643 r52640 (OptReplay.join certDb 52641 52642 52643 r52641 r52642)))) (OptReplay.join certDb 52643 52648 52654 (OptReplay.join certDb 52643 52645 52648 (OptReplay.join certDb 52643 52644 52645 r52643 r52644) (OptReplay.join certDb 52645 52646 52648 r52645 (OptReplay.join certDb 52646 52647 52648 r52646 r52647))) (OptReplay.join certDb 52648 52651 52654 (OptReplay.join certDb 52648 52649 52651 r52648 (OptReplay.join certDb 52649 52650 52651 r52649 r52650)) (OptReplay.join certDb 52651 52652 52654 r52651 (OptReplay.join certDb 52652 52653 52654 r52652 r52653))))) (OptReplay.join certDb 52654 52665 52677 (OptReplay.join certDb 52654 52659 52665 (OptReplay.join certDb 52654 52656 52659 (OptReplay.join certDb 52654 52655 52656 r52654 r52655) (OptReplay.join certDb 52656 52657 52659 r52656 (OptReplay.join certDb 52657 52658 52659 r52657 r52658))) (OptReplay.join certDb 52659 52662 52665 (OptReplay.join certDb 52659 52660 52662 r52659 (OptReplay.join certDb 52660 52661 52662 r52660 r52661)) (OptReplay.join certDb 52662 52663 52665 r52662 (OptReplay.join certDb 52663 52664 52665 r52663 r52664)))) (OptReplay.join certDb 52665 52671 52677 (OptReplay.join certDb 52665 52668 52671 (OptReplay.join certDb 52665 52666 52668 r52665 (OptReplay.join certDb 52666 52667 52668 r52666 r52667)) (OptReplay.join certDb 52668 52669 52671 r52668 (OptReplay.join certDb 52669 52670 52671 r52669 r52670))) (OptReplay.join certDb 52671 52674 52677 (OptReplay.join certDb 52671 52672 52674 r52671 (OptReplay.join certDb 52672 52673 52674 r52672 r52673)) (OptReplay.join certDb 52674 52675 52677 r52674 (OptReplay.join certDb 52675 52676 52677 r52675 r52676))))))))) (OptReplay.join certDb 52677 52857 53037 (OptReplay.join certDb 52677 52767 52857 (OptReplay.join certDb 52677 52722 52767 (OptReplay.join certDb 52677 52699 52722 (OptReplay.join certDb 52677 52688 52699 (OptReplay.join certDb 52677 52682 52688 (OptReplay.join certDb 52677 52679 52682 (OptReplay.join certDb 52677 52678 52679 r52677 r52678) (OptReplay.join certDb 52679 52680 52682 r52679 (OptReplay.join certDb 52680 52681 52682 r52680 r52681))) (OptReplay.join certDb 52682 52685 52688 (OptReplay.join certDb 52682 52683 52685 r52682 (OptReplay.join certDb 52683 52684 52685 r52683 r52684)) (OptReplay.join certDb 52685 52686 52688 r52685 (OptReplay.join certDb 52686 52687 52688 r52686 r52687)))) (OptReplay.join certDb 52688 52693 52699 (OptReplay.join certDb 52688 52690 52693 (OptReplay.join certDb 52688 52689 52690 r52688 r52689) (OptReplay.join certDb 52690 52691 52693 r52690 (OptReplay.join certDb 52691 52692 52693 r52691 r52692))) (OptReplay.join certDb 52693 52696 52699 (OptReplay.join certDb 52693 52694 52696 r52693 (OptReplay.join certDb 52694 52695 52696 r52694 r52695)) (OptReplay.join certDb 52696 52697 52699 r52696 (OptReplay.join certDb 52697 52698 52699 r52697 r52698))))) (OptReplay.join certDb 52699 52710 52722 (OptReplay.join certDb 52699 52704 52710 (OptReplay.join certDb 52699 52701 52704 (OptReplay.join certDb 52699 52700 52701 r52699 r52700) (OptReplay.join certDb 52701 52702 52704 r52701 (OptReplay.join certDb 52702 52703 52704 r52702 r52703))) (OptReplay.join certDb 52704 52707 52710 (OptReplay.join certDb 52704 52705 52707 r52704 (OptReplay.join certDb 52705 52706 52707 r52705 r52706)) (OptReplay.join certDb 52707 52708 52710 r52707 (OptReplay.join certDb 52708 52709 52710 r52708 r52709)))) (OptReplay.join certDb 52710 52716 52722 (OptReplay.join certDb 52710 52713 52716 (OptReplay.join certDb 52710 52711 52713 r52710 (OptReplay.join certDb 52711 52712 52713 r52711 r52712)) (OptReplay.join certDb 52713 52714 52716 r52713 (OptReplay.join certDb 52714 52715 52716 r52714 r52715))) (OptReplay.join certDb 52716 52719 52722 (OptReplay.join certDb 52716 52717 52719 r52716 (OptReplay.join certDb 52717 52718 52719 r52717 r52718)) (OptReplay.join certDb 52719 52720 52722 r52719 (OptReplay.join certDb 52720 52721 52722 r52720 r52721)))))) (OptReplay.join certDb 52722 52744 52767 (OptReplay.join certDb 52722 52733 52744 (OptReplay.join certDb 52722 52727 52733 (OptReplay.join certDb 52722 52724 52727 (OptReplay.join certDb 52722 52723 52724 r52722 r52723) (OptReplay.join certDb 52724 52725 52727 r52724 (OptReplay.join certDb 52725 52726 52727 r52725 r52726))) (OptReplay.join certDb 52727 52730 52733 (OptReplay.join certDb 52727 52728 52730 r52727 (OptReplay.join certDb 52728 52729 52730 r52728 r52729)) (OptReplay.join certDb 52730 52731 52733 r52730 (OptReplay.join certDb 52731 52732 52733 r52731 r52732)))) (OptReplay.join certDb 52733 52738 52744 (OptReplay.join certDb 52733 52735 52738 (OptReplay.join certDb 52733 52734 52735 r52733 r52734) (OptReplay.join certDb 52735 52736 52738 r52735 (OptReplay.join certDb 52736 52737 52738 r52736 r52737))) (OptReplay.join certDb 52738 52741 52744 (OptReplay.join certDb 52738 52739 52741 r52738 (OptReplay.join certDb 52739 52740 52741 r52739 r52740)) (OptReplay.join certDb 52741 52742 52744 r52741 (OptReplay.join certDb 52742 52743 52744 r52742 r52743))))) (OptReplay.join certDb 52744 52755 52767 (OptReplay.join certDb 52744 52749 52755 (OptReplay.join certDb 52744 52746 52749 (OptReplay.join certDb 52744 52745 52746 r52744 r52745) (OptReplay.join certDb 52746 52747 52749 r52746 (OptReplay.join certDb 52747 52748 52749 r52747 r52748))) (OptReplay.join certDb 52749 52752 52755 (OptReplay.join certDb 52749 52750 52752 r52749 (OptReplay.join certDb 52750 52751 52752 r52750 r52751)) (OptReplay.join certDb 52752 52753 52755 r52752 (OptReplay.join certDb 52753 52754 52755 r52753 r52754)))) (OptReplay.join certDb 52755 52761 52767 (OptReplay.join certDb 52755 52758 52761 (OptReplay.join certDb 52755 52756 52758 r52755 (OptReplay.join certDb 52756 52757 52758 r52756 r52757)) (OptReplay.join certDb 52758 52759 52761 r52758 (OptReplay.join certDb 52759 52760 52761 r52759 r52760))) (OptReplay.join certDb 52761 52764 52767 (OptReplay.join certDb 52761 52762 52764 r52761 (OptReplay.join certDb 52762 52763 52764 r52762 r52763)) (OptReplay.join certDb 52764 52765 52767 r52764 (OptReplay.join certDb 52765 52766 52767 r52765 r52766))))))) (OptReplay.join certDb 52767 52812 52857 (OptReplay.join certDb 52767 52789 52812 (OptReplay.join certDb 52767 52778 52789 (OptReplay.join certDb 52767 52772 52778 (OptReplay.join certDb 52767 52769 52772 (OptReplay.join certDb 52767 52768 52769 r52767 r52768) (OptReplay.join certDb 52769 52770 52772 r52769 (OptReplay.join certDb 52770 52771 52772 r52770 r52771))) (OptReplay.join certDb 52772 52775 52778 (OptReplay.join certDb 52772 52773 52775 r52772 (OptReplay.join certDb 52773 52774 52775 r52773 r52774)) (OptReplay.join certDb 52775 52776 52778 r52775 (OptReplay.join certDb 52776 52777 52778 r52776 r52777)))) (OptReplay.join certDb 52778 52783 52789 (OptReplay.join certDb 52778 52780 52783 (OptReplay.join certDb 52778 52779 52780 r52778 r52779) (OptReplay.join certDb 52780 52781 52783 r52780 (OptReplay.join certDb 52781 52782 52783 r52781 r52782))) (OptReplay.join certDb 52783 52786 52789 (OptReplay.join certDb 52783 52784 52786 r52783 (OptReplay.join certDb 52784 52785 52786 r52784 r52785)) (OptReplay.join certDb 52786 52787 52789 r52786 (OptReplay.join certDb 52787 52788 52789 r52787 r52788))))) (OptReplay.join certDb 52789 52800 52812 (OptReplay.join certDb 52789 52794 52800 (OptReplay.join certDb 52789 52791 52794 (OptReplay.join certDb 52789 52790 52791 r52789 r52790) (OptReplay.join certDb 52791 52792 52794 r52791 (OptReplay.join certDb 52792 52793 52794 r52792 r52793))) (OptReplay.join certDb 52794 52797 52800 (OptReplay.join certDb 52794 52795 52797 r52794 (OptReplay.join certDb 52795 52796 52797 r52795 r52796)) (OptReplay.join certDb 52797 52798 52800 r52797 (OptReplay.join certDb 52798 52799 52800 r52798 r52799)))) (OptReplay.join certDb 52800 52806 52812 (OptReplay.join certDb 52800 52803 52806 (OptReplay.join certDb 52800 52801 52803 r52800 (OptReplay.join certDb 52801 52802 52803 r52801 r52802)) (OptReplay.join certDb 52803 52804 52806 r52803 (OptReplay.join certDb 52804 52805 52806 r52804 r52805))) (OptReplay.join certDb 52806 52809 52812 (OptReplay.join certDb 52806 52807 52809 r52806 (OptReplay.join certDb 52807 52808 52809 r52807 r52808)) (OptReplay.join certDb 52809 52810 52812 r52809 (OptReplay.join certDb 52810 52811 52812 r52810 r52811)))))) (OptReplay.join certDb 52812 52834 52857 (OptReplay.join certDb 52812 52823 52834 (OptReplay.join certDb 52812 52817 52823 (OptReplay.join certDb 52812 52814 52817 (OptReplay.join certDb 52812 52813 52814 r52812 r52813) (OptReplay.join certDb 52814 52815 52817 r52814 (OptReplay.join certDb 52815 52816 52817 r52815 r52816))) (OptReplay.join certDb 52817 52820 52823 (OptReplay.join certDb 52817 52818 52820 r52817 (OptReplay.join certDb 52818 52819 52820 r52818 r52819)) (OptReplay.join certDb 52820 52821 52823 r52820 (OptReplay.join certDb 52821 52822 52823 r52821 r52822)))) (OptReplay.join certDb 52823 52828 52834 (OptReplay.join certDb 52823 52825 52828 (OptReplay.join certDb 52823 52824 52825 r52823 r52824) (OptReplay.join certDb 52825 52826 52828 r52825 (OptReplay.join certDb 52826 52827 52828 r52826 r52827))) (OptReplay.join certDb 52828 52831 52834 (OptReplay.join certDb 52828 52829 52831 r52828 (OptReplay.join certDb 52829 52830 52831 r52829 r52830)) (OptReplay.join certDb 52831 52832 52834 r52831 (OptReplay.join certDb 52832 52833 52834 r52832 r52833))))) (OptReplay.join certDb 52834 52845 52857 (OptReplay.join certDb 52834 52839 52845 (OptReplay.join certDb 52834 52836 52839 (OptReplay.join certDb 52834 52835 52836 r52834 r52835) (OptReplay.join certDb 52836 52837 52839 r52836 (OptReplay.join certDb 52837 52838 52839 r52837 r52838))) (OptReplay.join certDb 52839 52842 52845 (OptReplay.join certDb 52839 52840 52842 r52839 (OptReplay.join certDb 52840 52841 52842 r52840 r52841)) (OptReplay.join certDb 52842 52843 52845 r52842 (OptReplay.join certDb 52843 52844 52845 r52843 r52844)))) (OptReplay.join certDb 52845 52851 52857 (OptReplay.join certDb 52845 52848 52851 (OptReplay.join certDb 52845 52846 52848 r52845 (OptReplay.join certDb 52846 52847 52848 r52846 r52847)) (OptReplay.join certDb 52848 52849 52851 r52848 (OptReplay.join certDb 52849 52850 52851 r52849 r52850))) (OptReplay.join certDb 52851 52854 52857 (OptReplay.join certDb 52851 52852 52854 r52851 (OptReplay.join certDb 52852 52853 52854 r52852 r52853)) (OptReplay.join certDb 52854 52855 52857 r52854 (OptReplay.join certDb 52855 52856 52857 r52855 r52856)))))))) (OptReplay.join certDb 52857 52947 53037 (OptReplay.join certDb 52857 52902 52947 (OptReplay.join certDb 52857 52879 52902 (OptReplay.join certDb 52857 52868 52879 (OptReplay.join certDb 52857 52862 52868 (OptReplay.join certDb 52857 52859 52862 (OptReplay.join certDb 52857 52858 52859 r52857 r52858) (OptReplay.join certDb 52859 52860 52862 r52859 (OptReplay.join certDb 52860 52861 52862 r52860 r52861))) (OptReplay.join certDb 52862 52865 52868 (OptReplay.join certDb 52862 52863 52865 r52862 (OptReplay.join certDb 52863 52864 52865 r52863 r52864)) (OptReplay.join certDb 52865 52866 52868 r52865 (OptReplay.join certDb 52866 52867 52868 r52866 r52867)))) (OptReplay.join certDb 52868 52873 52879 (OptReplay.join certDb 52868 52870 52873 (OptReplay.join certDb 52868 52869 52870 r52868 r52869) (OptReplay.join certDb 52870 52871 52873 r52870 (OptReplay.join certDb 52871 52872 52873 r52871 r52872))) (OptReplay.join certDb 52873 52876 52879 (OptReplay.join certDb 52873 52874 52876 r52873 (OptReplay.join certDb 52874 52875 52876 r52874 r52875)) (OptReplay.join certDb 52876 52877 52879 r52876 (OptReplay.join certDb 52877 52878 52879 r52877 r52878))))) (OptReplay.join certDb 52879 52890 52902 (OptReplay.join certDb 52879 52884 52890 (OptReplay.join certDb 52879 52881 52884 (OptReplay.join certDb 52879 52880 52881 r52879 r52880) (OptReplay.join certDb 52881 52882 52884 r52881 (OptReplay.join certDb 52882 52883 52884 r52882 r52883))) (OptReplay.join certDb 52884 52887 52890 (OptReplay.join certDb 52884 52885 52887 r52884 (OptReplay.join certDb 52885 52886 52887 r52885 r52886)) (OptReplay.join certDb 52887 52888 52890 r52887 (OptReplay.join certDb 52888 52889 52890 r52888 r52889)))) (OptReplay.join certDb 52890 52896 52902 (OptReplay.join certDb 52890 52893 52896 (OptReplay.join certDb 52890 52891 52893 r52890 (OptReplay.join certDb 52891 52892 52893 r52891 r52892)) (OptReplay.join certDb 52893 52894 52896 r52893 (OptReplay.join certDb 52894 52895 52896 r52894 r52895))) (OptReplay.join certDb 52896 52899 52902 (OptReplay.join certDb 52896 52897 52899 r52896 (OptReplay.join certDb 52897 52898 52899 r52897 r52898)) (OptReplay.join certDb 52899 52900 52902 r52899 (OptReplay.join certDb 52900 52901 52902 r52900 r52901)))))) (OptReplay.join certDb 52902 52924 52947 (OptReplay.join certDb 52902 52913 52924 (OptReplay.join certDb 52902 52907 52913 (OptReplay.join certDb 52902 52904 52907 (OptReplay.join certDb 52902 52903 52904 r52902 r52903) (OptReplay.join certDb 52904 52905 52907 r52904 (OptReplay.join certDb 52905 52906 52907 r52905 r52906))) (OptReplay.join certDb 52907 52910 52913 (OptReplay.join certDb 52907 52908 52910 r52907 (OptReplay.join certDb 52908 52909 52910 r52908 r52909)) (OptReplay.join certDb 52910 52911 52913 r52910 (OptReplay.join certDb 52911 52912 52913 r52911 r52912)))) (OptReplay.join certDb 52913 52918 52924 (OptReplay.join certDb 52913 52915 52918 (OptReplay.join certDb 52913 52914 52915 r52913 r52914) (OptReplay.join certDb 52915 52916 52918 r52915 (OptReplay.join certDb 52916 52917 52918 r52916 r52917))) (OptReplay.join certDb 52918 52921 52924 (OptReplay.join certDb 52918 52919 52921 r52918 (OptReplay.join certDb 52919 52920 52921 r52919 r52920)) (OptReplay.join certDb 52921 52922 52924 r52921 (OptReplay.join certDb 52922 52923 52924 r52922 r52923))))) (OptReplay.join certDb 52924 52935 52947 (OptReplay.join certDb 52924 52929 52935 (OptReplay.join certDb 52924 52926 52929 (OptReplay.join certDb 52924 52925 52926 r52924 r52925) (OptReplay.join certDb 52926 52927 52929 r52926 (OptReplay.join certDb 52927 52928 52929 r52927 r52928))) (OptReplay.join certDb 52929 52932 52935 (OptReplay.join certDb 52929 52930 52932 r52929 (OptReplay.join certDb 52930 52931 52932 r52930 r52931)) (OptReplay.join certDb 52932 52933 52935 r52932 (OptReplay.join certDb 52933 52934 52935 r52933 r52934)))) (OptReplay.join certDb 52935 52941 52947 (OptReplay.join certDb 52935 52938 52941 (OptReplay.join certDb 52935 52936 52938 r52935 (OptReplay.join certDb 52936 52937 52938 r52936 r52937)) (OptReplay.join certDb 52938 52939 52941 r52938 (OptReplay.join certDb 52939 52940 52941 r52939 r52940))) (OptReplay.join certDb 52941 52944 52947 (OptReplay.join certDb 52941 52942 52944 r52941 (OptReplay.join certDb 52942 52943 52944 r52942 r52943)) (OptReplay.join certDb 52944 52945 52947 r52944 (OptReplay.join certDb 52945 52946 52947 r52945 r52946))))))) (OptReplay.join certDb 52947 52992 53037 (OptReplay.join certDb 52947 52969 52992 (OptReplay.join certDb 52947 52958 52969 (OptReplay.join certDb 52947 52952 52958 (OptReplay.join certDb 52947 52949 52952 (OptReplay.join certDb 52947 52948 52949 r52947 r52948) (OptReplay.join certDb 52949 52950 52952 r52949 (OptReplay.join certDb 52950 52951 52952 r52950 r52951))) (OptReplay.join certDb 52952 52955 52958 (OptReplay.join certDb 52952 52953 52955 r52952 (OptReplay.join certDb 52953 52954 52955 r52953 r52954)) (OptReplay.join certDb 52955 52956 52958 r52955 (OptReplay.join certDb 52956 52957 52958 r52956 r52957)))) (OptReplay.join certDb 52958 52963 52969 (OptReplay.join certDb 52958 52960 52963 (OptReplay.join certDb 52958 52959 52960 r52958 r52959) (OptReplay.join certDb 52960 52961 52963 r52960 (OptReplay.join certDb 52961 52962 52963 r52961 r52962))) (OptReplay.join certDb 52963 52966 52969 (OptReplay.join certDb 52963 52964 52966 r52963 (OptReplay.join certDb 52964 52965 52966 r52964 r52965)) (OptReplay.join certDb 52966 52967 52969 r52966 (OptReplay.join certDb 52967 52968 52969 r52967 r52968))))) (OptReplay.join certDb 52969 52980 52992 (OptReplay.join certDb 52969 52974 52980 (OptReplay.join certDb 52969 52971 52974 (OptReplay.join certDb 52969 52970 52971 r52969 r52970) (OptReplay.join certDb 52971 52972 52974 r52971 (OptReplay.join certDb 52972 52973 52974 r52972 r52973))) (OptReplay.join certDb 52974 52977 52980 (OptReplay.join certDb 52974 52975 52977 r52974 (OptReplay.join certDb 52975 52976 52977 r52975 r52976)) (OptReplay.join certDb 52977 52978 52980 r52977 (OptReplay.join certDb 52978 52979 52980 r52978 r52979)))) (OptReplay.join certDb 52980 52986 52992 (OptReplay.join certDb 52980 52983 52986 (OptReplay.join certDb 52980 52981 52983 r52980 (OptReplay.join certDb 52981 52982 52983 r52981 r52982)) (OptReplay.join certDb 52983 52984 52986 r52983 (OptReplay.join certDb 52984 52985 52986 r52984 r52985))) (OptReplay.join certDb 52986 52989 52992 (OptReplay.join certDb 52986 52987 52989 r52986 (OptReplay.join certDb 52987 52988 52989 r52987 r52988)) (OptReplay.join certDb 52989 52990 52992 r52989 (OptReplay.join certDb 52990 52991 52992 r52990 r52991)))))) (OptReplay.join certDb 52992 53014 53037 (OptReplay.join certDb 52992 53003 53014 (OptReplay.join certDb 52992 52997 53003 (OptReplay.join certDb 52992 52994 52997 (OptReplay.join certDb 52992 52993 52994 r52992 r52993) (OptReplay.join certDb 52994 52995 52997 r52994 (OptReplay.join certDb 52995 52996 52997 r52995 r52996))) (OptReplay.join certDb 52997 53000 53003 (OptReplay.join certDb 52997 52998 53000 r52997 (OptReplay.join certDb 52998 52999 53000 r52998 r52999)) (OptReplay.join certDb 53000 53001 53003 r53000 (OptReplay.join certDb 53001 53002 53003 r53001 r53002)))) (OptReplay.join certDb 53003 53008 53014 (OptReplay.join certDb 53003 53005 53008 (OptReplay.join certDb 53003 53004 53005 r53003 r53004) (OptReplay.join certDb 53005 53006 53008 r53005 (OptReplay.join certDb 53006 53007 53008 r53006 r53007))) (OptReplay.join certDb 53008 53011 53014 (OptReplay.join certDb 53008 53009 53011 r53008 (OptReplay.join certDb 53009 53010 53011 r53009 r53010)) (OptReplay.join certDb 53011 53012 53014 r53011 (OptReplay.join certDb 53012 53013 53014 r53012 r53013))))) (OptReplay.join certDb 53014 53025 53037 (OptReplay.join certDb 53014 53019 53025 (OptReplay.join certDb 53014 53016 53019 (OptReplay.join certDb 53014 53015 53016 r53014 r53015) (OptReplay.join certDb 53016 53017 53019 r53016 (OptReplay.join certDb 53017 53018 53019 r53017 r53018))) (OptReplay.join certDb 53019 53022 53025 (OptReplay.join certDb 53019 53020 53022 r53019 (OptReplay.join certDb 53020 53021 53022 r53020 r53021)) (OptReplay.join certDb 53022 53023 53025 r53022 (OptReplay.join certDb 53023 53024 53025 r53023 r53024)))) (OptReplay.join certDb 53025 53031 53037 (OptReplay.join certDb 53025 53028 53031 (OptReplay.join certDb 53025 53026 53028 r53025 (OptReplay.join certDb 53026 53027 53028 r53026 r53027)) (OptReplay.join certDb 53028 53029 53031 r53028 (OptReplay.join certDb 53029 53030 53031 r53029 r53030))) (OptReplay.join certDb 53031 53034 53037 (OptReplay.join certDb 53031 53032 53034 r53031 (OptReplay.join certDb 53032 53033 53034 r53032 r53033)) (OptReplay.join certDb 53034 53035 53037 r53034 (OptReplay.join certDb 53035 53036 53037 r53035 r53036))))))))))) (OptReplay.join certDb 53037 53757 54477 (OptReplay.join certDb 53037 53397 53757 (OptReplay.join certDb 53037 53217 53397 (OptReplay.join certDb 53037 53127 53217 (OptReplay.join certDb 53037 53082 53127 (OptReplay.join certDb 53037 53059 53082 (OptReplay.join certDb 53037 53048 53059 (OptReplay.join certDb 53037 53042 53048 (OptReplay.join certDb 53037 53039 53042 (OptReplay.join certDb 53037 53038 53039 r53037 r53038) (OptReplay.join certDb 53039 53040 53042 r53039 (OptReplay.join certDb 53040 53041 53042 r53040 r53041))) (OptReplay.join certDb 53042 53045 53048 (OptReplay.join certDb 53042 53043 53045 r53042 (OptReplay.join certDb 53043 53044 53045 r53043 r53044)) (OptReplay.join certDb 53045 53046 53048 r53045 (OptReplay.join certDb 53046 53047 53048 r53046 r53047)))) (OptReplay.join certDb 53048 53053 53059 (OptReplay.join certDb 53048 53050 53053 (OptReplay.join certDb 53048 53049 53050 r53048 r53049) (OptReplay.join certDb 53050 53051 53053 r53050 (OptReplay.join certDb 53051 53052 53053 r53051 r53052))) (OptReplay.join certDb 53053 53056 53059 (OptReplay.join certDb 53053 53054 53056 r53053 (OptReplay.join certDb 53054 53055 53056 r53054 r53055)) (OptReplay.join certDb 53056 53057 53059 r53056 (OptReplay.join certDb 53057 53058 53059 r53057 r53058))))) (OptReplay.join certDb 53059 53070 53082 (OptReplay.join certDb 53059 53064 53070 (OptReplay.join certDb 53059 53061 53064 (OptReplay.join certDb 53059 53060 53061 r53059 r53060) (OptReplay.join certDb 53061 53062 53064 r53061 (OptReplay.join certDb 53062 53063 53064 r53062 r53063))) (OptReplay.join certDb 53064 53067 53070 (OptReplay.join certDb 53064 53065 53067 r53064 (OptReplay.join certDb 53065 53066 53067 r53065 r53066)) (OptReplay.join certDb 53067 53068 53070 r53067 (OptReplay.join certDb 53068 53069 53070 r53068 r53069)))) (OptReplay.join certDb 53070 53076 53082 (OptReplay.join certDb 53070 53073 53076 (OptReplay.join certDb 53070 53071 53073 r53070 (OptReplay.join certDb 53071 53072 53073 r53071 r53072)) (OptReplay.join certDb 53073 53074 53076 r53073 (OptReplay.join certDb 53074 53075 53076 r53074 r53075))) (OptReplay.join certDb 53076 53079 53082 (OptReplay.join certDb 53076 53077 53079 r53076 (OptReplay.join certDb 53077 53078 53079 r53077 r53078)) (OptReplay.join certDb 53079 53080 53082 r53079 (OptReplay.join certDb 53080 53081 53082 r53080 r53081)))))) (OptReplay.join certDb 53082 53104 53127 (OptReplay.join certDb 53082 53093 53104 (OptReplay.join certDb 53082 53087 53093 (OptReplay.join certDb 53082 53084 53087 (OptReplay.join certDb 53082 53083 53084 r53082 r53083) (OptReplay.join certDb 53084 53085 53087 r53084 (OptReplay.join certDb 53085 53086 53087 r53085 r53086))) (OptReplay.join certDb 53087 53090 53093 (OptReplay.join certDb 53087 53088 53090 r53087 (OptReplay.join certDb 53088 53089 53090 r53088 r53089)) (OptReplay.join certDb 53090 53091 53093 r53090 (OptReplay.join certDb 53091 53092 53093 r53091 r53092)))) (OptReplay.join certDb 53093 53098 53104 (OptReplay.join certDb 53093 53095 53098 (OptReplay.join certDb 53093 53094 53095 r53093 r53094) (OptReplay.join certDb 53095 53096 53098 r53095 (OptReplay.join certDb 53096 53097 53098 r53096 r53097))) (OptReplay.join certDb 53098 53101 53104 (OptReplay.join certDb 53098 53099 53101 r53098 (OptReplay.join certDb 53099 53100 53101 r53099 r53100)) (OptReplay.join certDb 53101 53102 53104 r53101 (OptReplay.join certDb 53102 53103 53104 r53102 r53103))))) (OptReplay.join certDb 53104 53115 53127 (OptReplay.join certDb 53104 53109 53115 (OptReplay.join certDb 53104 53106 53109 (OptReplay.join certDb 53104 53105 53106 r53104 r53105) (OptReplay.join certDb 53106 53107 53109 r53106 (OptReplay.join certDb 53107 53108 53109 r53107 r53108))) (OptReplay.join certDb 53109 53112 53115 (OptReplay.join certDb 53109 53110 53112 r53109 (OptReplay.join certDb 53110 53111 53112 r53110 r53111)) (OptReplay.join certDb 53112 53113 53115 r53112 (OptReplay.join certDb 53113 53114 53115 r53113 r53114)))) (OptReplay.join certDb 53115 53121 53127 (OptReplay.join certDb 53115 53118 53121 (OptReplay.join certDb 53115 53116 53118 r53115 (OptReplay.join certDb 53116 53117 53118 r53116 r53117)) (OptReplay.join certDb 53118 53119 53121 r53118 (OptReplay.join certDb 53119 53120 53121 r53119 r53120))) (OptReplay.join certDb 53121 53124 53127 (OptReplay.join certDb 53121 53122 53124 r53121 (OptReplay.join certDb 53122 53123 53124 r53122 r53123)) (OptReplay.join certDb 53124 53125 53127 r53124 (OptReplay.join certDb 53125 53126 53127 r53125 r53126))))))) (OptReplay.join certDb 53127 53172 53217 (OptReplay.join certDb 53127 53149 53172 (OptReplay.join certDb 53127 53138 53149 (OptReplay.join certDb 53127 53132 53138 (OptReplay.join certDb 53127 53129 53132 (OptReplay.join certDb 53127 53128 53129 r53127 r53128) (OptReplay.join certDb 53129 53130 53132 r53129 (OptReplay.join certDb 53130 53131 53132 r53130 r53131))) (OptReplay.join certDb 53132 53135 53138 (OptReplay.join certDb 53132 53133 53135 r53132 (OptReplay.join certDb 53133 53134 53135 r53133 r53134)) (OptReplay.join certDb 53135 53136 53138 r53135 (OptReplay.join certDb 53136 53137 53138 r53136 r53137)))) (OptReplay.join certDb 53138 53143 53149 (OptReplay.join certDb 53138 53140 53143 (OptReplay.join certDb 53138 53139 53140 r53138 r53139) (OptReplay.join certDb 53140 53141 53143 r53140 (OptReplay.join certDb 53141 53142 53143 r53141 r53142))) (OptReplay.join certDb 53143 53146 53149 (OptReplay.join certDb 53143 53144 53146 r53143 (OptReplay.join certDb 53144 53145 53146 r53144 r53145)) (OptReplay.join certDb 53146 53147 53149 r53146 (OptReplay.join certDb 53147 53148 53149 r53147 r53148))))) (OptReplay.join certDb 53149 53160 53172 (OptReplay.join certDb 53149 53154 53160 (OptReplay.join certDb 53149 53151 53154 (OptReplay.join certDb 53149 53150 53151 r53149 r53150) (OptReplay.join certDb 53151 53152 53154 r53151 (OptReplay.join certDb 53152 53153 53154 r53152 r53153))) (OptReplay.join certDb 53154 53157 53160 (OptReplay.join certDb 53154 53155 53157 r53154 (OptReplay.join certDb 53155 53156 53157 r53155 r53156)) (OptReplay.join certDb 53157 53158 53160 r53157 (OptReplay.join certDb 53158 53159 53160 r53158 r53159)))) (OptReplay.join certDb 53160 53166 53172 (OptReplay.join certDb 53160 53163 53166 (OptReplay.join certDb 53160 53161 53163 r53160 (OptReplay.join certDb 53161 53162 53163 r53161 r53162)) (OptReplay.join certDb 53163 53164 53166 r53163 (OptReplay.join certDb 53164 53165 53166 r53164 r53165))) (OptReplay.join certDb 53166 53169 53172 (OptReplay.join certDb 53166 53167 53169 r53166 (OptReplay.join certDb 53167 53168 53169 r53167 r53168)) (OptReplay.join certDb 53169 53170 53172 r53169 (OptReplay.join certDb 53170 53171 53172 r53170 r53171)))))) (OptReplay.join certDb 53172 53194 53217 (OptReplay.join certDb 53172 53183 53194 (OptReplay.join certDb 53172 53177 53183 (OptReplay.join certDb 53172 53174 53177 (OptReplay.join certDb 53172 53173 53174 r53172 r53173) (OptReplay.join certDb 53174 53175 53177 r53174 (OptReplay.join certDb 53175 53176 53177 r53175 r53176))) (OptReplay.join certDb 53177 53180 53183 (OptReplay.join certDb 53177 53178 53180 r53177 (OptReplay.join certDb 53178 53179 53180 r53178 r53179)) (OptReplay.join certDb 53180 53181 53183 r53180 (OptReplay.join certDb 53181 53182 53183 r53181 r53182)))) (OptReplay.join certDb 53183 53188 53194 (OptReplay.join certDb 53183 53185 53188 (OptReplay.join certDb 53183 53184 53185 r53183 r53184) (OptReplay.join certDb 53185 53186 53188 r53185 (OptReplay.join certDb 53186 53187 53188 r53186 r53187))) (OptReplay.join certDb 53188 53191 53194 (OptReplay.join certDb 53188 53189 53191 r53188 (OptReplay.join certDb 53189 53190 53191 r53189 r53190)) (OptReplay.join certDb 53191 53192 53194 r53191 (OptReplay.join certDb 53192 53193 53194 r53192 r53193))))) (OptReplay.join certDb 53194 53205 53217 (OptReplay.join certDb 53194 53199 53205 (OptReplay.join certDb 53194 53196 53199 (OptReplay.join certDb 53194 53195 53196 r53194 r53195) (OptReplay.join certDb 53196 53197 53199 r53196 (OptReplay.join certDb 53197 53198 53199 r53197 r53198))) (OptReplay.join certDb 53199 53202 53205 (OptReplay.join certDb 53199 53200 53202 r53199 (OptReplay.join certDb 53200 53201 53202 r53200 r53201)) (OptReplay.join certDb 53202 53203 53205 r53202 (OptReplay.join certDb 53203 53204 53205 r53203 r53204)))) (OptReplay.join certDb 53205 53211 53217 (OptReplay.join certDb 53205 53208 53211 (OptReplay.join certDb 53205 53206 53208 r53205 (OptReplay.join certDb 53206 53207 53208 r53206 r53207)) (OptReplay.join certDb 53208 53209 53211 r53208 (OptReplay.join certDb 53209 53210 53211 r53209 r53210))) (OptReplay.join certDb 53211 53214 53217 (OptReplay.join certDb 53211 53212 53214 r53211 (OptReplay.join certDb 53212 53213 53214 r53212 r53213)) (OptReplay.join certDb 53214 53215 53217 r53214 (OptReplay.join certDb 53215 53216 53217 r53215 r53216)))))))) (OptReplay.join certDb 53217 53307 53397 (OptReplay.join certDb 53217 53262 53307 (OptReplay.join certDb 53217 53239 53262 (OptReplay.join certDb 53217 53228 53239 (OptReplay.join certDb 53217 53222 53228 (OptReplay.join certDb 53217 53219 53222 (OptReplay.join certDb 53217 53218 53219 r53217 r53218) (OptReplay.join certDb 53219 53220 53222 r53219 (OptReplay.join certDb 53220 53221 53222 r53220 r53221))) (OptReplay.join certDb 53222 53225 53228 (OptReplay.join certDb 53222 53223 53225 r53222 (OptReplay.join certDb 53223 53224 53225 r53223 r53224)) (OptReplay.join certDb 53225 53226 53228 r53225 (OptReplay.join certDb 53226 53227 53228 r53226 r53227)))) (OptReplay.join certDb 53228 53233 53239 (OptReplay.join certDb 53228 53230 53233 (OptReplay.join certDb 53228 53229 53230 r53228 r53229) (OptReplay.join certDb 53230 53231 53233 r53230 (OptReplay.join certDb 53231 53232 53233 r53231 r53232))) (OptReplay.join certDb 53233 53236 53239 (OptReplay.join certDb 53233 53234 53236 r53233 (OptReplay.join certDb 53234 53235 53236 r53234 r53235)) (OptReplay.join certDb 53236 53237 53239 r53236 (OptReplay.join certDb 53237 53238 53239 r53237 r53238))))) (OptReplay.join certDb 53239 53250 53262 (OptReplay.join certDb 53239 53244 53250 (OptReplay.join certDb 53239 53241 53244 (OptReplay.join certDb 53239 53240 53241 r53239 r53240) (OptReplay.join certDb 53241 53242 53244 r53241 (OptReplay.join certDb 53242 53243 53244 r53242 r53243))) (OptReplay.join certDb 53244 53247 53250 (OptReplay.join certDb 53244 53245 53247 r53244 (OptReplay.join certDb 53245 53246 53247 r53245 r53246)) (OptReplay.join certDb 53247 53248 53250 r53247 (OptReplay.join certDb 53248 53249 53250 r53248 r53249)))) (OptReplay.join certDb 53250 53256 53262 (OptReplay.join certDb 53250 53253 53256 (OptReplay.join certDb 53250 53251 53253 r53250 (OptReplay.join certDb 53251 53252 53253 r53251 r53252)) (OptReplay.join certDb 53253 53254 53256 r53253 (OptReplay.join certDb 53254 53255 53256 r53254 r53255))) (OptReplay.join certDb 53256 53259 53262 (OptReplay.join certDb 53256 53257 53259 r53256 (OptReplay.join certDb 53257 53258 53259 r53257 r53258)) (OptReplay.join certDb 53259 53260 53262 r53259 (OptReplay.join certDb 53260 53261 53262 r53260 r53261)))))) (OptReplay.join certDb 53262 53284 53307 (OptReplay.join certDb 53262 53273 53284 (OptReplay.join certDb 53262 53267 53273 (OptReplay.join certDb 53262 53264 53267 (OptReplay.join certDb 53262 53263 53264 r53262 r53263) (OptReplay.join certDb 53264 53265 53267 r53264 (OptReplay.join certDb 53265 53266 53267 r53265 r53266))) (OptReplay.join certDb 53267 53270 53273 (OptReplay.join certDb 53267 53268 53270 r53267 (OptReplay.join certDb 53268 53269 53270 r53268 r53269)) (OptReplay.join certDb 53270 53271 53273 r53270 (OptReplay.join certDb 53271 53272 53273 r53271 r53272)))) (OptReplay.join certDb 53273 53278 53284 (OptReplay.join certDb 53273 53275 53278 (OptReplay.join certDb 53273 53274 53275 r53273 r53274) (OptReplay.join certDb 53275 53276 53278 r53275 (OptReplay.join certDb 53276 53277 53278 r53276 r53277))) (OptReplay.join certDb 53278 53281 53284 (OptReplay.join certDb 53278 53279 53281 r53278 (OptReplay.join certDb 53279 53280 53281 r53279 r53280)) (OptReplay.join certDb 53281 53282 53284 r53281 (OptReplay.join certDb 53282 53283 53284 r53282 r53283))))) (OptReplay.join certDb 53284 53295 53307 (OptReplay.join certDb 53284 53289 53295 (OptReplay.join certDb 53284 53286 53289 (OptReplay.join certDb 53284 53285 53286 r53284 r53285) (OptReplay.join certDb 53286 53287 53289 r53286 (OptReplay.join certDb 53287 53288 53289 r53287 r53288))) (OptReplay.join certDb 53289 53292 53295 (OptReplay.join certDb 53289 53290 53292 r53289 (OptReplay.join certDb 53290 53291 53292 r53290 r53291)) (OptReplay.join certDb 53292 53293 53295 r53292 (OptReplay.join certDb 53293 53294 53295 r53293 r53294)))) (OptReplay.join certDb 53295 53301 53307 (OptReplay.join certDb 53295 53298 53301 (OptReplay.join certDb 53295 53296 53298 r53295 (OptReplay.join certDb 53296 53297 53298 r53296 r53297)) (OptReplay.join certDb 53298 53299 53301 r53298 (OptReplay.join certDb 53299 53300 53301 r53299 r53300))) (OptReplay.join certDb 53301 53304 53307 (OptReplay.join certDb 53301 53302 53304 r53301 (OptReplay.join certDb 53302 53303 53304 r53302 r53303)) (OptReplay.join certDb 53304 53305 53307 r53304 (OptReplay.join certDb 53305 53306 53307 r53305 r53306))))))) (OptReplay.join certDb 53307 53352 53397 (OptReplay.join certDb 53307 53329 53352 (OptReplay.join certDb 53307 53318 53329 (OptReplay.join certDb 53307 53312 53318 (OptReplay.join certDb 53307 53309 53312 (OptReplay.join certDb 53307 53308 53309 r53307 r53308) (OptReplay.join certDb 53309 53310 53312 r53309 (OptReplay.join certDb 53310 53311 53312 r53310 r53311))) (OptReplay.join certDb 53312 53315 53318 (OptReplay.join certDb 53312 53313 53315 r53312 (OptReplay.join certDb 53313 53314 53315 r53313 r53314)) (OptReplay.join certDb 53315 53316 53318 r53315 (OptReplay.join certDb 53316 53317 53318 r53316 r53317)))) (OptReplay.join certDb 53318 53323 53329 (OptReplay.join certDb 53318 53320 53323 (OptReplay.join certDb 53318 53319 53320 r53318 r53319) (OptReplay.join certDb 53320 53321 53323 r53320 (OptReplay.join certDb 53321 53322 53323 r53321 r53322))) (OptReplay.join certDb 53323 53326 53329 (OptReplay.join certDb 53323 53324 53326 r53323 (OptReplay.join certDb 53324 53325 53326 r53324 r53325)) (OptReplay.join certDb 53326 53327 53329 r53326 (OptReplay.join certDb 53327 53328 53329 r53327 r53328))))) (OptReplay.join certDb 53329 53340 53352 (OptReplay.join certDb 53329 53334 53340 (OptReplay.join certDb 53329 53331 53334 (OptReplay.join certDb 53329 53330 53331 r53329 r53330) (OptReplay.join certDb 53331 53332 53334 r53331 (OptReplay.join certDb 53332 53333 53334 r53332 r53333))) (OptReplay.join certDb 53334 53337 53340 (OptReplay.join certDb 53334 53335 53337 r53334 (OptReplay.join certDb 53335 53336 53337 r53335 r53336)) (OptReplay.join certDb 53337 53338 53340 r53337 (OptReplay.join certDb 53338 53339 53340 r53338 r53339)))) (OptReplay.join certDb 53340 53346 53352 (OptReplay.join certDb 53340 53343 53346 (OptReplay.join certDb 53340 53341 53343 r53340 (OptReplay.join certDb 53341 53342 53343 r53341 r53342)) (OptReplay.join certDb 53343 53344 53346 r53343 (OptReplay.join certDb 53344 53345 53346 r53344 r53345))) (OptReplay.join certDb 53346 53349 53352 (OptReplay.join certDb 53346 53347 53349 r53346 (OptReplay.join certDb 53347 53348 53349 r53347 r53348)) (OptReplay.join certDb 53349 53350 53352 r53349 (OptReplay.join certDb 53350 53351 53352 r53350 r53351)))))) (OptReplay.join certDb 53352 53374 53397 (OptReplay.join certDb 53352 53363 53374 (OptReplay.join certDb 53352 53357 53363 (OptReplay.join certDb 53352 53354 53357 (OptReplay.join certDb 53352 53353 53354 r53352 r53353) (OptReplay.join certDb 53354 53355 53357 r53354 (OptReplay.join certDb 53355 53356 53357 r53355 r53356))) (OptReplay.join certDb 53357 53360 53363 (OptReplay.join certDb 53357 53358 53360 r53357 (OptReplay.join certDb 53358 53359 53360 r53358 r53359)) (OptReplay.join certDb 53360 53361 53363 r53360 (OptReplay.join certDb 53361 53362 53363 r53361 r53362)))) (OptReplay.join certDb 53363 53368 53374 (OptReplay.join certDb 53363 53365 53368 (OptReplay.join certDb 53363 53364 53365 r53363 r53364) (OptReplay.join certDb 53365 53366 53368 r53365 (OptReplay.join certDb 53366 53367 53368 r53366 r53367))) (OptReplay.join certDb 53368 53371 53374 (OptReplay.join certDb 53368 53369 53371 r53368 (OptReplay.join certDb 53369 53370 53371 r53369 r53370)) (OptReplay.join certDb 53371 53372 53374 r53371 (OptReplay.join certDb 53372 53373 53374 r53372 r53373))))) (OptReplay.join certDb 53374 53385 53397 (OptReplay.join certDb 53374 53379 53385 (OptReplay.join certDb 53374 53376 53379 (OptReplay.join certDb 53374 53375 53376 r53374 r53375) (OptReplay.join certDb 53376 53377 53379 r53376 (OptReplay.join certDb 53377 53378 53379 r53377 r53378))) (OptReplay.join certDb 53379 53382 53385 (OptReplay.join certDb 53379 53380 53382 r53379 (OptReplay.join certDb 53380 53381 53382 r53380 r53381)) (OptReplay.join certDb 53382 53383 53385 r53382 (OptReplay.join certDb 53383 53384 53385 r53383 r53384)))) (OptReplay.join certDb 53385 53391 53397 (OptReplay.join certDb 53385 53388 53391 (OptReplay.join certDb 53385 53386 53388 r53385 (OptReplay.join certDb 53386 53387 53388 r53386 r53387)) (OptReplay.join certDb 53388 53389 53391 r53388 (OptReplay.join certDb 53389 53390 53391 r53389 r53390))) (OptReplay.join certDb 53391 53394 53397 (OptReplay.join certDb 53391 53392 53394 r53391 (OptReplay.join certDb 53392 53393 53394 r53392 r53393)) (OptReplay.join certDb 53394 53395 53397 r53394 (OptReplay.join certDb 53395 53396 53397 r53395 r53396))))))))) (OptReplay.join certDb 53397 53577 53757 (OptReplay.join certDb 53397 53487 53577 (OptReplay.join certDb 53397 53442 53487 (OptReplay.join certDb 53397 53419 53442 (OptReplay.join certDb 53397 53408 53419 (OptReplay.join certDb 53397 53402 53408 (OptReplay.join certDb 53397 53399 53402 (OptReplay.join certDb 53397 53398 53399 r53397 r53398) (OptReplay.join certDb 53399 53400 53402 r53399 (OptReplay.join certDb 53400 53401 53402 r53400 r53401))) (OptReplay.join certDb 53402 53405 53408 (OptReplay.join certDb 53402 53403 53405 r53402 (OptReplay.join certDb 53403 53404 53405 r53403 r53404)) (OptReplay.join certDb 53405 53406 53408 r53405 (OptReplay.join certDb 53406 53407 53408 r53406 r53407)))) (OptReplay.join certDb 53408 53413 53419 (OptReplay.join certDb 53408 53410 53413 (OptReplay.join certDb 53408 53409 53410 r53408 r53409) (OptReplay.join certDb 53410 53411 53413 r53410 (OptReplay.join certDb 53411 53412 53413 r53411 r53412))) (OptReplay.join certDb 53413 53416 53419 (OptReplay.join certDb 53413 53414 53416 r53413 (OptReplay.join certDb 53414 53415 53416 r53414 r53415)) (OptReplay.join certDb 53416 53417 53419 r53416 (OptReplay.join certDb 53417 53418 53419 r53417 r53418))))) (OptReplay.join certDb 53419 53430 53442 (OptReplay.join certDb 53419 53424 53430 (OptReplay.join certDb 53419 53421 53424 (OptReplay.join certDb 53419 53420 53421 r53419 r53420) (OptReplay.join certDb 53421 53422 53424 r53421 (OptReplay.join certDb 53422 53423 53424 r53422 r53423))) (OptReplay.join certDb 53424 53427 53430 (OptReplay.join certDb 53424 53425 53427 r53424 (OptReplay.join certDb 53425 53426 53427 r53425 r53426)) (OptReplay.join certDb 53427 53428 53430 r53427 (OptReplay.join certDb 53428 53429 53430 r53428 r53429)))) (OptReplay.join certDb 53430 53436 53442 (OptReplay.join certDb 53430 53433 53436 (OptReplay.join certDb 53430 53431 53433 r53430 (OptReplay.join certDb 53431 53432 53433 r53431 r53432)) (OptReplay.join certDb 53433 53434 53436 r53433 (OptReplay.join certDb 53434 53435 53436 r53434 r53435))) (OptReplay.join certDb 53436 53439 53442 (OptReplay.join certDb 53436 53437 53439 r53436 (OptReplay.join certDb 53437 53438 53439 r53437 r53438)) (OptReplay.join certDb 53439 53440 53442 r53439 (OptReplay.join certDb 53440 53441 53442 r53440 r53441)))))) (OptReplay.join certDb 53442 53464 53487 (OptReplay.join certDb 53442 53453 53464 (OptReplay.join certDb 53442 53447 53453 (OptReplay.join certDb 53442 53444 53447 (OptReplay.join certDb 53442 53443 53444 r53442 r53443) (OptReplay.join certDb 53444 53445 53447 r53444 (OptReplay.join certDb 53445 53446 53447 r53445 r53446))) (OptReplay.join certDb 53447 53450 53453 (OptReplay.join certDb 53447 53448 53450 r53447 (OptReplay.join certDb 53448 53449 53450 r53448 r53449)) (OptReplay.join certDb 53450 53451 53453 r53450 (OptReplay.join certDb 53451 53452 53453 r53451 r53452)))) (OptReplay.join certDb 53453 53458 53464 (OptReplay.join certDb 53453 53455 53458 (OptReplay.join certDb 53453 53454 53455 r53453 r53454) (OptReplay.join certDb 53455 53456 53458 r53455 (OptReplay.join certDb 53456 53457 53458 r53456 r53457))) (OptReplay.join certDb 53458 53461 53464 (OptReplay.join certDb 53458 53459 53461 r53458 (OptReplay.join certDb 53459 53460 53461 r53459 r53460)) (OptReplay.join certDb 53461 53462 53464 r53461 (OptReplay.join certDb 53462 53463 53464 r53462 r53463))))) (OptReplay.join certDb 53464 53475 53487 (OptReplay.join certDb 53464 53469 53475 (OptReplay.join certDb 53464 53466 53469 (OptReplay.join certDb 53464 53465 53466 r53464 r53465) (OptReplay.join certDb 53466 53467 53469 r53466 (OptReplay.join certDb 53467 53468 53469 r53467 r53468))) (OptReplay.join certDb 53469 53472 53475 (OptReplay.join certDb 53469 53470 53472 r53469 (OptReplay.join certDb 53470 53471 53472 r53470 r53471)) (OptReplay.join certDb 53472 53473 53475 r53472 (OptReplay.join certDb 53473 53474 53475 r53473 r53474)))) (OptReplay.join certDb 53475 53481 53487 (OptReplay.join certDb 53475 53478 53481 (OptReplay.join certDb 53475 53476 53478 r53475 (OptReplay.join certDb 53476 53477 53478 r53476 r53477)) (OptReplay.join certDb 53478 53479 53481 r53478 (OptReplay.join certDb 53479 53480 53481 r53479 r53480))) (OptReplay.join certDb 53481 53484 53487 (OptReplay.join certDb 53481 53482 53484 r53481 (OptReplay.join certDb 53482 53483 53484 r53482 r53483)) (OptReplay.join certDb 53484 53485 53487 r53484 (OptReplay.join certDb 53485 53486 53487 r53485 r53486))))))) (OptReplay.join certDb 53487 53532 53577 (OptReplay.join certDb 53487 53509 53532 (OptReplay.join certDb 53487 53498 53509 (OptReplay.join certDb 53487 53492 53498 (OptReplay.join certDb 53487 53489 53492 (OptReplay.join certDb 53487 53488 53489 r53487 r53488) (OptReplay.join certDb 53489 53490 53492 r53489 (OptReplay.join certDb 53490 53491 53492 r53490 r53491))) (OptReplay.join certDb 53492 53495 53498 (OptReplay.join certDb 53492 53493 53495 r53492 (OptReplay.join certDb 53493 53494 53495 r53493 r53494)) (OptReplay.join certDb 53495 53496 53498 r53495 (OptReplay.join certDb 53496 53497 53498 r53496 r53497)))) (OptReplay.join certDb 53498 53503 53509 (OptReplay.join certDb 53498 53500 53503 (OptReplay.join certDb 53498 53499 53500 r53498 r53499) (OptReplay.join certDb 53500 53501 53503 r53500 (OptReplay.join certDb 53501 53502 53503 r53501 r53502))) (OptReplay.join certDb 53503 53506 53509 (OptReplay.join certDb 53503 53504 53506 r53503 (OptReplay.join certDb 53504 53505 53506 r53504 r53505)) (OptReplay.join certDb 53506 53507 53509 r53506 (OptReplay.join certDb 53507 53508 53509 r53507 r53508))))) (OptReplay.join certDb 53509 53520 53532 (OptReplay.join certDb 53509 53514 53520 (OptReplay.join certDb 53509 53511 53514 (OptReplay.join certDb 53509 53510 53511 r53509 r53510) (OptReplay.join certDb 53511 53512 53514 r53511 (OptReplay.join certDb 53512 53513 53514 r53512 r53513))) (OptReplay.join certDb 53514 53517 53520 (OptReplay.join certDb 53514 53515 53517 r53514 (OptReplay.join certDb 53515 53516 53517 r53515 r53516)) (OptReplay.join certDb 53517 53518 53520 r53517 (OptReplay.join certDb 53518 53519 53520 r53518 r53519)))) (OptReplay.join certDb 53520 53526 53532 (OptReplay.join certDb 53520 53523 53526 (OptReplay.join certDb 53520 53521 53523 r53520 (OptReplay.join certDb 53521 53522 53523 r53521 r53522)) (OptReplay.join certDb 53523 53524 53526 r53523 (OptReplay.join certDb 53524 53525 53526 r53524 r53525))) (OptReplay.join certDb 53526 53529 53532 (OptReplay.join certDb 53526 53527 53529 r53526 (OptReplay.join certDb 53527 53528 53529 r53527 r53528)) (OptReplay.join certDb 53529 53530 53532 r53529 (OptReplay.join certDb 53530 53531 53532 r53530 r53531)))))) (OptReplay.join certDb 53532 53554 53577 (OptReplay.join certDb 53532 53543 53554 (OptReplay.join certDb 53532 53537 53543 (OptReplay.join certDb 53532 53534 53537 (OptReplay.join certDb 53532 53533 53534 r53532 r53533) (OptReplay.join certDb 53534 53535 53537 r53534 (OptReplay.join certDb 53535 53536 53537 r53535 r53536))) (OptReplay.join certDb 53537 53540 53543 (OptReplay.join certDb 53537 53538 53540 r53537 (OptReplay.join certDb 53538 53539 53540 r53538 r53539)) (OptReplay.join certDb 53540 53541 53543 r53540 (OptReplay.join certDb 53541 53542 53543 r53541 r53542)))) (OptReplay.join certDb 53543 53548 53554 (OptReplay.join certDb 53543 53545 53548 (OptReplay.join certDb 53543 53544 53545 r53543 r53544) (OptReplay.join certDb 53545 53546 53548 r53545 (OptReplay.join certDb 53546 53547 53548 r53546 r53547))) (OptReplay.join certDb 53548 53551 53554 (OptReplay.join certDb 53548 53549 53551 r53548 (OptReplay.join certDb 53549 53550 53551 r53549 r53550)) (OptReplay.join certDb 53551 53552 53554 r53551 (OptReplay.join certDb 53552 53553 53554 r53552 r53553))))) (OptReplay.join certDb 53554 53565 53577 (OptReplay.join certDb 53554 53559 53565 (OptReplay.join certDb 53554 53556 53559 (OptReplay.join certDb 53554 53555 53556 r53554 r53555) (OptReplay.join certDb 53556 53557 53559 r53556 (OptReplay.join certDb 53557 53558 53559 r53557 r53558))) (OptReplay.join certDb 53559 53562 53565 (OptReplay.join certDb 53559 53560 53562 r53559 (OptReplay.join certDb 53560 53561 53562 r53560 r53561)) (OptReplay.join certDb 53562 53563 53565 r53562 (OptReplay.join certDb 53563 53564 53565 r53563 r53564)))) (OptReplay.join certDb 53565 53571 53577 (OptReplay.join certDb 53565 53568 53571 (OptReplay.join certDb 53565 53566 53568 r53565 (OptReplay.join certDb 53566 53567 53568 r53566 r53567)) (OptReplay.join certDb 53568 53569 53571 r53568 (OptReplay.join certDb 53569 53570 53571 r53569 r53570))) (OptReplay.join certDb 53571 53574 53577 (OptReplay.join certDb 53571 53572 53574 r53571 (OptReplay.join certDb 53572 53573 53574 r53572 r53573)) (OptReplay.join certDb 53574 53575 53577 r53574 (OptReplay.join certDb 53575 53576 53577 r53575 r53576)))))))) (OptReplay.join certDb 53577 53667 53757 (OptReplay.join certDb 53577 53622 53667 (OptReplay.join certDb 53577 53599 53622 (OptReplay.join certDb 53577 53588 53599 (OptReplay.join certDb 53577 53582 53588 (OptReplay.join certDb 53577 53579 53582 (OptReplay.join certDb 53577 53578 53579 r53577 r53578) (OptReplay.join certDb 53579 53580 53582 r53579 (OptReplay.join certDb 53580 53581 53582 r53580 r53581))) (OptReplay.join certDb 53582 53585 53588 (OptReplay.join certDb 53582 53583 53585 r53582 (OptReplay.join certDb 53583 53584 53585 r53583 r53584)) (OptReplay.join certDb 53585 53586 53588 r53585 (OptReplay.join certDb 53586 53587 53588 r53586 r53587)))) (OptReplay.join certDb 53588 53593 53599 (OptReplay.join certDb 53588 53590 53593 (OptReplay.join certDb 53588 53589 53590 r53588 r53589) (OptReplay.join certDb 53590 53591 53593 r53590 (OptReplay.join certDb 53591 53592 53593 r53591 r53592))) (OptReplay.join certDb 53593 53596 53599 (OptReplay.join certDb 53593 53594 53596 r53593 (OptReplay.join certDb 53594 53595 53596 r53594 r53595)) (OptReplay.join certDb 53596 53597 53599 r53596 (OptReplay.join certDb 53597 53598 53599 r53597 r53598))))) (OptReplay.join certDb 53599 53610 53622 (OptReplay.join certDb 53599 53604 53610 (OptReplay.join certDb 53599 53601 53604 (OptReplay.join certDb 53599 53600 53601 r53599 r53600) (OptReplay.join certDb 53601 53602 53604 r53601 (OptReplay.join certDb 53602 53603 53604 r53602 r53603))) (OptReplay.join certDb 53604 53607 53610 (OptReplay.join certDb 53604 53605 53607 r53604 (OptReplay.join certDb 53605 53606 53607 r53605 r53606)) (OptReplay.join certDb 53607 53608 53610 r53607 (OptReplay.join certDb 53608 53609 53610 r53608 r53609)))) (OptReplay.join certDb 53610 53616 53622 (OptReplay.join certDb 53610 53613 53616 (OptReplay.join certDb 53610 53611 53613 r53610 (OptReplay.join certDb 53611 53612 53613 r53611 r53612)) (OptReplay.join certDb 53613 53614 53616 r53613 (OptReplay.join certDb 53614 53615 53616 r53614 r53615))) (OptReplay.join certDb 53616 53619 53622 (OptReplay.join certDb 53616 53617 53619 r53616 (OptReplay.join certDb 53617 53618 53619 r53617 r53618)) (OptReplay.join certDb 53619 53620 53622 r53619 (OptReplay.join certDb 53620 53621 53622 r53620 r53621)))))) (OptReplay.join certDb 53622 53644 53667 (OptReplay.join certDb 53622 53633 53644 (OptReplay.join certDb 53622 53627 53633 (OptReplay.join certDb 53622 53624 53627 (OptReplay.join certDb 53622 53623 53624 r53622 r53623) (OptReplay.join certDb 53624 53625 53627 r53624 (OptReplay.join certDb 53625 53626 53627 r53625 r53626))) (OptReplay.join certDb 53627 53630 53633 (OptReplay.join certDb 53627 53628 53630 r53627 (OptReplay.join certDb 53628 53629 53630 r53628 r53629)) (OptReplay.join certDb 53630 53631 53633 r53630 (OptReplay.join certDb 53631 53632 53633 r53631 r53632)))) (OptReplay.join certDb 53633 53638 53644 (OptReplay.join certDb 53633 53635 53638 (OptReplay.join certDb 53633 53634 53635 r53633 r53634) (OptReplay.join certDb 53635 53636 53638 r53635 (OptReplay.join certDb 53636 53637 53638 r53636 r53637))) (OptReplay.join certDb 53638 53641 53644 (OptReplay.join certDb 53638 53639 53641 r53638 (OptReplay.join certDb 53639 53640 53641 r53639 r53640)) (OptReplay.join certDb 53641 53642 53644 r53641 (OptReplay.join certDb 53642 53643 53644 r53642 r53643))))) (OptReplay.join certDb 53644 53655 53667 (OptReplay.join certDb 53644 53649 53655 (OptReplay.join certDb 53644 53646 53649 (OptReplay.join certDb 53644 53645 53646 r53644 r53645) (OptReplay.join certDb 53646 53647 53649 r53646 (OptReplay.join certDb 53647 53648 53649 r53647 r53648))) (OptReplay.join certDb 53649 53652 53655 (OptReplay.join certDb 53649 53650 53652 r53649 (OptReplay.join certDb 53650 53651 53652 r53650 r53651)) (OptReplay.join certDb 53652 53653 53655 r53652 (OptReplay.join certDb 53653 53654 53655 r53653 r53654)))) (OptReplay.join certDb 53655 53661 53667 (OptReplay.join certDb 53655 53658 53661 (OptReplay.join certDb 53655 53656 53658 r53655 (OptReplay.join certDb 53656 53657 53658 r53656 r53657)) (OptReplay.join certDb 53658 53659 53661 r53658 (OptReplay.join certDb 53659 53660 53661 r53659 r53660))) (OptReplay.join certDb 53661 53664 53667 (OptReplay.join certDb 53661 53662 53664 r53661 (OptReplay.join certDb 53662 53663 53664 r53662 r53663)) (OptReplay.join certDb 53664 53665 53667 r53664 (OptReplay.join certDb 53665 53666 53667 r53665 r53666))))))) (OptReplay.join certDb 53667 53712 53757 (OptReplay.join certDb 53667 53689 53712 (OptReplay.join certDb 53667 53678 53689 (OptReplay.join certDb 53667 53672 53678 (OptReplay.join certDb 53667 53669 53672 (OptReplay.join certDb 53667 53668 53669 r53667 r53668) (OptReplay.join certDb 53669 53670 53672 r53669 (OptReplay.join certDb 53670 53671 53672 r53670 r53671))) (OptReplay.join certDb 53672 53675 53678 (OptReplay.join certDb 53672 53673 53675 r53672 (OptReplay.join certDb 53673 53674 53675 r53673 r53674)) (OptReplay.join certDb 53675 53676 53678 r53675 (OptReplay.join certDb 53676 53677 53678 r53676 r53677)))) (OptReplay.join certDb 53678 53683 53689 (OptReplay.join certDb 53678 53680 53683 (OptReplay.join certDb 53678 53679 53680 r53678 r53679) (OptReplay.join certDb 53680 53681 53683 r53680 (OptReplay.join certDb 53681 53682 53683 r53681 r53682))) (OptReplay.join certDb 53683 53686 53689 (OptReplay.join certDb 53683 53684 53686 r53683 (OptReplay.join certDb 53684 53685 53686 r53684 r53685)) (OptReplay.join certDb 53686 53687 53689 r53686 (OptReplay.join certDb 53687 53688 53689 r53687 r53688))))) (OptReplay.join certDb 53689 53700 53712 (OptReplay.join certDb 53689 53694 53700 (OptReplay.join certDb 53689 53691 53694 (OptReplay.join certDb 53689 53690 53691 r53689 r53690) (OptReplay.join certDb 53691 53692 53694 r53691 (OptReplay.join certDb 53692 53693 53694 r53692 r53693))) (OptReplay.join certDb 53694 53697 53700 (OptReplay.join certDb 53694 53695 53697 r53694 (OptReplay.join certDb 53695 53696 53697 r53695 r53696)) (OptReplay.join certDb 53697 53698 53700 r53697 (OptReplay.join certDb 53698 53699 53700 r53698 r53699)))) (OptReplay.join certDb 53700 53706 53712 (OptReplay.join certDb 53700 53703 53706 (OptReplay.join certDb 53700 53701 53703 r53700 (OptReplay.join certDb 53701 53702 53703 r53701 r53702)) (OptReplay.join certDb 53703 53704 53706 r53703 (OptReplay.join certDb 53704 53705 53706 r53704 r53705))) (OptReplay.join certDb 53706 53709 53712 (OptReplay.join certDb 53706 53707 53709 r53706 (OptReplay.join certDb 53707 53708 53709 r53707 r53708)) (OptReplay.join certDb 53709 53710 53712 r53709 (OptReplay.join certDb 53710 53711 53712 r53710 r53711)))))) (OptReplay.join certDb 53712 53734 53757 (OptReplay.join certDb 53712 53723 53734 (OptReplay.join certDb 53712 53717 53723 (OptReplay.join certDb 53712 53714 53717 (OptReplay.join certDb 53712 53713 53714 r53712 r53713) (OptReplay.join certDb 53714 53715 53717 r53714 (OptReplay.join certDb 53715 53716 53717 r53715 r53716))) (OptReplay.join certDb 53717 53720 53723 (OptReplay.join certDb 53717 53718 53720 r53717 (OptReplay.join certDb 53718 53719 53720 r53718 r53719)) (OptReplay.join certDb 53720 53721 53723 r53720 (OptReplay.join certDb 53721 53722 53723 r53721 r53722)))) (OptReplay.join certDb 53723 53728 53734 (OptReplay.join certDb 53723 53725 53728 (OptReplay.join certDb 53723 53724 53725 r53723 r53724) (OptReplay.join certDb 53725 53726 53728 r53725 (OptReplay.join certDb 53726 53727 53728 r53726 r53727))) (OptReplay.join certDb 53728 53731 53734 (OptReplay.join certDb 53728 53729 53731 r53728 (OptReplay.join certDb 53729 53730 53731 r53729 r53730)) (OptReplay.join certDb 53731 53732 53734 r53731 (OptReplay.join certDb 53732 53733 53734 r53732 r53733))))) (OptReplay.join certDb 53734 53745 53757 (OptReplay.join certDb 53734 53739 53745 (OptReplay.join certDb 53734 53736 53739 (OptReplay.join certDb 53734 53735 53736 r53734 r53735) (OptReplay.join certDb 53736 53737 53739 r53736 (OptReplay.join certDb 53737 53738 53739 r53737 r53738))) (OptReplay.join certDb 53739 53742 53745 (OptReplay.join certDb 53739 53740 53742 r53739 (OptReplay.join certDb 53740 53741 53742 r53740 r53741)) (OptReplay.join certDb 53742 53743 53745 r53742 (OptReplay.join certDb 53743 53744 53745 r53743 r53744)))) (OptReplay.join certDb 53745 53751 53757 (OptReplay.join certDb 53745 53748 53751 (OptReplay.join certDb 53745 53746 53748 r53745 (OptReplay.join certDb 53746 53747 53748 r53746 r53747)) (OptReplay.join certDb 53748 53749 53751 r53748 (OptReplay.join certDb 53749 53750 53751 r53749 r53750))) (OptReplay.join certDb 53751 53754 53757 (OptReplay.join certDb 53751 53752 53754 r53751 (OptReplay.join certDb 53752 53753 53754 r53752 r53753)) (OptReplay.join certDb 53754 53755 53757 r53754 (OptReplay.join certDb 53755 53756 53757 r53755 r53756)))))))))) (OptReplay.join certDb 53757 54117 54477 (OptReplay.join certDb 53757 53937 54117 (OptReplay.join certDb 53757 53847 53937 (OptReplay.join certDb 53757 53802 53847 (OptReplay.join certDb 53757 53779 53802 (OptReplay.join certDb 53757 53768 53779 (OptReplay.join certDb 53757 53762 53768 (OptReplay.join certDb 53757 53759 53762 (OptReplay.join certDb 53757 53758 53759 r53757 r53758) (OptReplay.join certDb 53759 53760 53762 r53759 (OptReplay.join certDb 53760 53761 53762 r53760 r53761))) (OptReplay.join certDb 53762 53765 53768 (OptReplay.join certDb 53762 53763 53765 r53762 (OptReplay.join certDb 53763 53764 53765 r53763 r53764)) (OptReplay.join certDb 53765 53766 53768 r53765 (OptReplay.join certDb 53766 53767 53768 r53766 r53767)))) (OptReplay.join certDb 53768 53773 53779 (OptReplay.join certDb 53768 53770 53773 (OptReplay.join certDb 53768 53769 53770 r53768 r53769) (OptReplay.join certDb 53770 53771 53773 r53770 (OptReplay.join certDb 53771 53772 53773 r53771 r53772))) (OptReplay.join certDb 53773 53776 53779 (OptReplay.join certDb 53773 53774 53776 r53773 (OptReplay.join certDb 53774 53775 53776 r53774 r53775)) (OptReplay.join certDb 53776 53777 53779 r53776 (OptReplay.join certDb 53777 53778 53779 r53777 r53778))))) (OptReplay.join certDb 53779 53790 53802 (OptReplay.join certDb 53779 53784 53790 (OptReplay.join certDb 53779 53781 53784 (OptReplay.join certDb 53779 53780 53781 r53779 r53780) (OptReplay.join certDb 53781 53782 53784 r53781 (OptReplay.join certDb 53782 53783 53784 r53782 r53783))) (OptReplay.join certDb 53784 53787 53790 (OptReplay.join certDb 53784 53785 53787 r53784 (OptReplay.join certDb 53785 53786 53787 r53785 r53786)) (OptReplay.join certDb 53787 53788 53790 r53787 (OptReplay.join certDb 53788 53789 53790 r53788 r53789)))) (OptReplay.join certDb 53790 53796 53802 (OptReplay.join certDb 53790 53793 53796 (OptReplay.join certDb 53790 53791 53793 r53790 (OptReplay.join certDb 53791 53792 53793 r53791 r53792)) (OptReplay.join certDb 53793 53794 53796 r53793 (OptReplay.join certDb 53794 53795 53796 r53794 r53795))) (OptReplay.join certDb 53796 53799 53802 (OptReplay.join certDb 53796 53797 53799 r53796 (OptReplay.join certDb 53797 53798 53799 r53797 r53798)) (OptReplay.join certDb 53799 53800 53802 r53799 (OptReplay.join certDb 53800 53801 53802 r53800 r53801)))))) (OptReplay.join certDb 53802 53824 53847 (OptReplay.join certDb 53802 53813 53824 (OptReplay.join certDb 53802 53807 53813 (OptReplay.join certDb 53802 53804 53807 (OptReplay.join certDb 53802 53803 53804 r53802 r53803) (OptReplay.join certDb 53804 53805 53807 r53804 (OptReplay.join certDb 53805 53806 53807 r53805 r53806))) (OptReplay.join certDb 53807 53810 53813 (OptReplay.join certDb 53807 53808 53810 r53807 (OptReplay.join certDb 53808 53809 53810 r53808 r53809)) (OptReplay.join certDb 53810 53811 53813 r53810 (OptReplay.join certDb 53811 53812 53813 r53811 r53812)))) (OptReplay.join certDb 53813 53818 53824 (OptReplay.join certDb 53813 53815 53818 (OptReplay.join certDb 53813 53814 53815 r53813 r53814) (OptReplay.join certDb 53815 53816 53818 r53815 (OptReplay.join certDb 53816 53817 53818 r53816 r53817))) (OptReplay.join certDb 53818 53821 53824 (OptReplay.join certDb 53818 53819 53821 r53818 (OptReplay.join certDb 53819 53820 53821 r53819 r53820)) (OptReplay.join certDb 53821 53822 53824 r53821 (OptReplay.join certDb 53822 53823 53824 r53822 r53823))))) (OptReplay.join certDb 53824 53835 53847 (OptReplay.join certDb 53824 53829 53835 (OptReplay.join certDb 53824 53826 53829 (OptReplay.join certDb 53824 53825 53826 r53824 r53825) (OptReplay.join certDb 53826 53827 53829 r53826 (OptReplay.join certDb 53827 53828 53829 r53827 r53828))) (OptReplay.join certDb 53829 53832 53835 (OptReplay.join certDb 53829 53830 53832 r53829 (OptReplay.join certDb 53830 53831 53832 r53830 r53831)) (OptReplay.join certDb 53832 53833 53835 r53832 (OptReplay.join certDb 53833 53834 53835 r53833 r53834)))) (OptReplay.join certDb 53835 53841 53847 (OptReplay.join certDb 53835 53838 53841 (OptReplay.join certDb 53835 53836 53838 r53835 (OptReplay.join certDb 53836 53837 53838 r53836 r53837)) (OptReplay.join certDb 53838 53839 53841 r53838 (OptReplay.join certDb 53839 53840 53841 r53839 r53840))) (OptReplay.join certDb 53841 53844 53847 (OptReplay.join certDb 53841 53842 53844 r53841 (OptReplay.join certDb 53842 53843 53844 r53842 r53843)) (OptReplay.join certDb 53844 53845 53847 r53844 (OptReplay.join certDb 53845 53846 53847 r53845 r53846))))))) (OptReplay.join certDb 53847 53892 53937 (OptReplay.join certDb 53847 53869 53892 (OptReplay.join certDb 53847 53858 53869 (OptReplay.join certDb 53847 53852 53858 (OptReplay.join certDb 53847 53849 53852 (OptReplay.join certDb 53847 53848 53849 r53847 r53848) (OptReplay.join certDb 53849 53850 53852 r53849 (OptReplay.join certDb 53850 53851 53852 r53850 r53851))) (OptReplay.join certDb 53852 53855 53858 (OptReplay.join certDb 53852 53853 53855 r53852 (OptReplay.join certDb 53853 53854 53855 r53853 r53854)) (OptReplay.join certDb 53855 53856 53858 r53855 (OptReplay.join certDb 53856 53857 53858 r53856 r53857)))) (OptReplay.join certDb 53858 53863 53869 (OptReplay.join certDb 53858 53860 53863 (OptReplay.join certDb 53858 53859 53860 r53858 r53859) (OptReplay.join certDb 53860 53861 53863 r53860 (OptReplay.join certDb 53861 53862 53863 r53861 r53862))) (OptReplay.join certDb 53863 53866 53869 (OptReplay.join certDb 53863 53864 53866 r53863 (OptReplay.join certDb 53864 53865 53866 r53864 r53865)) (OptReplay.join certDb 53866 53867 53869 r53866 (OptReplay.join certDb 53867 53868 53869 r53867 r53868))))) (OptReplay.join certDb 53869 53880 53892 (OptReplay.join certDb 53869 53874 53880 (OptReplay.join certDb 53869 53871 53874 (OptReplay.join certDb 53869 53870 53871 r53869 r53870) (OptReplay.join certDb 53871 53872 53874 r53871 (OptReplay.join certDb 53872 53873 53874 r53872 r53873))) (OptReplay.join certDb 53874 53877 53880 (OptReplay.join certDb 53874 53875 53877 r53874 (OptReplay.join certDb 53875 53876 53877 r53875 r53876)) (OptReplay.join certDb 53877 53878 53880 r53877 (OptReplay.join certDb 53878 53879 53880 r53878 r53879)))) (OptReplay.join certDb 53880 53886 53892 (OptReplay.join certDb 53880 53883 53886 (OptReplay.join certDb 53880 53881 53883 r53880 (OptReplay.join certDb 53881 53882 53883 r53881 r53882)) (OptReplay.join certDb 53883 53884 53886 r53883 (OptReplay.join certDb 53884 53885 53886 r53884 r53885))) (OptReplay.join certDb 53886 53889 53892 (OptReplay.join certDb 53886 53887 53889 r53886 (OptReplay.join certDb 53887 53888 53889 r53887 r53888)) (OptReplay.join certDb 53889 53890 53892 r53889 (OptReplay.join certDb 53890 53891 53892 r53890 r53891)))))) (OptReplay.join certDb 53892 53914 53937 (OptReplay.join certDb 53892 53903 53914 (OptReplay.join certDb 53892 53897 53903 (OptReplay.join certDb 53892 53894 53897 (OptReplay.join certDb 53892 53893 53894 r53892 r53893) (OptReplay.join certDb 53894 53895 53897 r53894 (OptReplay.join certDb 53895 53896 53897 r53895 r53896))) (OptReplay.join certDb 53897 53900 53903 (OptReplay.join certDb 53897 53898 53900 r53897 (OptReplay.join certDb 53898 53899 53900 r53898 r53899)) (OptReplay.join certDb 53900 53901 53903 r53900 (OptReplay.join certDb 53901 53902 53903 r53901 r53902)))) (OptReplay.join certDb 53903 53908 53914 (OptReplay.join certDb 53903 53905 53908 (OptReplay.join certDb 53903 53904 53905 r53903 r53904) (OptReplay.join certDb 53905 53906 53908 r53905 (OptReplay.join certDb 53906 53907 53908 r53906 r53907))) (OptReplay.join certDb 53908 53911 53914 (OptReplay.join certDb 53908 53909 53911 r53908 (OptReplay.join certDb 53909 53910 53911 r53909 r53910)) (OptReplay.join certDb 53911 53912 53914 r53911 (OptReplay.join certDb 53912 53913 53914 r53912 r53913))))) (OptReplay.join certDb 53914 53925 53937 (OptReplay.join certDb 53914 53919 53925 (OptReplay.join certDb 53914 53916 53919 (OptReplay.join certDb 53914 53915 53916 r53914 r53915) (OptReplay.join certDb 53916 53917 53919 r53916 (OptReplay.join certDb 53917 53918 53919 r53917 r53918))) (OptReplay.join certDb 53919 53922 53925 (OptReplay.join certDb 53919 53920 53922 r53919 (OptReplay.join certDb 53920 53921 53922 r53920 r53921)) (OptReplay.join certDb 53922 53923 53925 r53922 (OptReplay.join certDb 53923 53924 53925 r53923 r53924)))) (OptReplay.join certDb 53925 53931 53937 (OptReplay.join certDb 53925 53928 53931 (OptReplay.join certDb 53925 53926 53928 r53925 (OptReplay.join certDb 53926 53927 53928 r53926 r53927)) (OptReplay.join certDb 53928 53929 53931 r53928 (OptReplay.join certDb 53929 53930 53931 r53929 r53930))) (OptReplay.join certDb 53931 53934 53937 (OptReplay.join certDb 53931 53932 53934 r53931 (OptReplay.join certDb 53932 53933 53934 r53932 r53933)) (OptReplay.join certDb 53934 53935 53937 r53934 (OptReplay.join certDb 53935 53936 53937 r53935 r53936)))))))) (OptReplay.join certDb 53937 54027 54117 (OptReplay.join certDb 53937 53982 54027 (OptReplay.join certDb 53937 53959 53982 (OptReplay.join certDb 53937 53948 53959 (OptReplay.join certDb 53937 53942 53948 (OptReplay.join certDb 53937 53939 53942 (OptReplay.join certDb 53937 53938 53939 r53937 r53938) (OptReplay.join certDb 53939 53940 53942 r53939 (OptReplay.join certDb 53940 53941 53942 r53940 r53941))) (OptReplay.join certDb 53942 53945 53948 (OptReplay.join certDb 53942 53943 53945 r53942 (OptReplay.join certDb 53943 53944 53945 r53943 r53944)) (OptReplay.join certDb 53945 53946 53948 r53945 (OptReplay.join certDb 53946 53947 53948 r53946 r53947)))) (OptReplay.join certDb 53948 53953 53959 (OptReplay.join certDb 53948 53950 53953 (OptReplay.join certDb 53948 53949 53950 r53948 r53949) (OptReplay.join certDb 53950 53951 53953 r53950 (OptReplay.join certDb 53951 53952 53953 r53951 r53952))) (OptReplay.join certDb 53953 53956 53959 (OptReplay.join certDb 53953 53954 53956 r53953 (OptReplay.join certDb 53954 53955 53956 r53954 r53955)) (OptReplay.join certDb 53956 53957 53959 r53956 (OptReplay.join certDb 53957 53958 53959 r53957 r53958))))) (OptReplay.join certDb 53959 53970 53982 (OptReplay.join certDb 53959 53964 53970 (OptReplay.join certDb 53959 53961 53964 (OptReplay.join certDb 53959 53960 53961 r53959 r53960) (OptReplay.join certDb 53961 53962 53964 r53961 (OptReplay.join certDb 53962 53963 53964 r53962 r53963))) (OptReplay.join certDb 53964 53967 53970 (OptReplay.join certDb 53964 53965 53967 r53964 (OptReplay.join certDb 53965 53966 53967 r53965 r53966)) (OptReplay.join certDb 53967 53968 53970 r53967 (OptReplay.join certDb 53968 53969 53970 r53968 r53969)))) (OptReplay.join certDb 53970 53976 53982 (OptReplay.join certDb 53970 53973 53976 (OptReplay.join certDb 53970 53971 53973 r53970 (OptReplay.join certDb 53971 53972 53973 r53971 r53972)) (OptReplay.join certDb 53973 53974 53976 r53973 (OptReplay.join certDb 53974 53975 53976 r53974 r53975))) (OptReplay.join certDb 53976 53979 53982 (OptReplay.join certDb 53976 53977 53979 r53976 (OptReplay.join certDb 53977 53978 53979 r53977 r53978)) (OptReplay.join certDb 53979 53980 53982 r53979 (OptReplay.join certDb 53980 53981 53982 r53980 r53981)))))) (OptReplay.join certDb 53982 54004 54027 (OptReplay.join certDb 53982 53993 54004 (OptReplay.join certDb 53982 53987 53993 (OptReplay.join certDb 53982 53984 53987 (OptReplay.join certDb 53982 53983 53984 r53982 r53983) (OptReplay.join certDb 53984 53985 53987 r53984 (OptReplay.join certDb 53985 53986 53987 r53985 r53986))) (OptReplay.join certDb 53987 53990 53993 (OptReplay.join certDb 53987 53988 53990 r53987 (OptReplay.join certDb 53988 53989 53990 r53988 r53989)) (OptReplay.join certDb 53990 53991 53993 r53990 (OptReplay.join certDb 53991 53992 53993 r53991 r53992)))) (OptReplay.join certDb 53993 53998 54004 (OptReplay.join certDb 53993 53995 53998 (OptReplay.join certDb 53993 53994 53995 r53993 r53994) (OptReplay.join certDb 53995 53996 53998 r53995 (OptReplay.join certDb 53996 53997 53998 r53996 r53997))) (OptReplay.join certDb 53998 54001 54004 (OptReplay.join certDb 53998 53999 54001 r53998 (OptReplay.join certDb 53999 54000 54001 r53999 r54000)) (OptReplay.join certDb 54001 54002 54004 r54001 (OptReplay.join certDb 54002 54003 54004 r54002 r54003))))) (OptReplay.join certDb 54004 54015 54027 (OptReplay.join certDb 54004 54009 54015 (OptReplay.join certDb 54004 54006 54009 (OptReplay.join certDb 54004 54005 54006 r54004 r54005) (OptReplay.join certDb 54006 54007 54009 r54006 (OptReplay.join certDb 54007 54008 54009 r54007 r54008))) (OptReplay.join certDb 54009 54012 54015 (OptReplay.join certDb 54009 54010 54012 r54009 (OptReplay.join certDb 54010 54011 54012 r54010 r54011)) (OptReplay.join certDb 54012 54013 54015 r54012 (OptReplay.join certDb 54013 54014 54015 r54013 r54014)))) (OptReplay.join certDb 54015 54021 54027 (OptReplay.join certDb 54015 54018 54021 (OptReplay.join certDb 54015 54016 54018 r54015 (OptReplay.join certDb 54016 54017 54018 r54016 r54017)) (OptReplay.join certDb 54018 54019 54021 r54018 (OptReplay.join certDb 54019 54020 54021 r54019 r54020))) (OptReplay.join certDb 54021 54024 54027 (OptReplay.join certDb 54021 54022 54024 r54021 (OptReplay.join certDb 54022 54023 54024 r54022 r54023)) (OptReplay.join certDb 54024 54025 54027 r54024 (OptReplay.join certDb 54025 54026 54027 r54025 r54026))))))) (OptReplay.join certDb 54027 54072 54117 (OptReplay.join certDb 54027 54049 54072 (OptReplay.join certDb 54027 54038 54049 (OptReplay.join certDb 54027 54032 54038 (OptReplay.join certDb 54027 54029 54032 (OptReplay.join certDb 54027 54028 54029 r54027 r54028) (OptReplay.join certDb 54029 54030 54032 r54029 (OptReplay.join certDb 54030 54031 54032 r54030 r54031))) (OptReplay.join certDb 54032 54035 54038 (OptReplay.join certDb 54032 54033 54035 r54032 (OptReplay.join certDb 54033 54034 54035 r54033 r54034)) (OptReplay.join certDb 54035 54036 54038 r54035 (OptReplay.join certDb 54036 54037 54038 r54036 r54037)))) (OptReplay.join certDb 54038 54043 54049 (OptReplay.join certDb 54038 54040 54043 (OptReplay.join certDb 54038 54039 54040 r54038 r54039) (OptReplay.join certDb 54040 54041 54043 r54040 (OptReplay.join certDb 54041 54042 54043 r54041 r54042))) (OptReplay.join certDb 54043 54046 54049 (OptReplay.join certDb 54043 54044 54046 r54043 (OptReplay.join certDb 54044 54045 54046 r54044 r54045)) (OptReplay.join certDb 54046 54047 54049 r54046 (OptReplay.join certDb 54047 54048 54049 r54047 r54048))))) (OptReplay.join certDb 54049 54060 54072 (OptReplay.join certDb 54049 54054 54060 (OptReplay.join certDb 54049 54051 54054 (OptReplay.join certDb 54049 54050 54051 r54049 r54050) (OptReplay.join certDb 54051 54052 54054 r54051 (OptReplay.join certDb 54052 54053 54054 r54052 r54053))) (OptReplay.join certDb 54054 54057 54060 (OptReplay.join certDb 54054 54055 54057 r54054 (OptReplay.join certDb 54055 54056 54057 r54055 r54056)) (OptReplay.join certDb 54057 54058 54060 r54057 (OptReplay.join certDb 54058 54059 54060 r54058 r54059)))) (OptReplay.join certDb 54060 54066 54072 (OptReplay.join certDb 54060 54063 54066 (OptReplay.join certDb 54060 54061 54063 r54060 (OptReplay.join certDb 54061 54062 54063 r54061 r54062)) (OptReplay.join certDb 54063 54064 54066 r54063 (OptReplay.join certDb 54064 54065 54066 r54064 r54065))) (OptReplay.join certDb 54066 54069 54072 (OptReplay.join certDb 54066 54067 54069 r54066 (OptReplay.join certDb 54067 54068 54069 r54067 r54068)) (OptReplay.join certDb 54069 54070 54072 r54069 (OptReplay.join certDb 54070 54071 54072 r54070 r54071)))))) (OptReplay.join certDb 54072 54094 54117 (OptReplay.join certDb 54072 54083 54094 (OptReplay.join certDb 54072 54077 54083 (OptReplay.join certDb 54072 54074 54077 (OptReplay.join certDb 54072 54073 54074 r54072 r54073) (OptReplay.join certDb 54074 54075 54077 r54074 (OptReplay.join certDb 54075 54076 54077 r54075 r54076))) (OptReplay.join certDb 54077 54080 54083 (OptReplay.join certDb 54077 54078 54080 r54077 (OptReplay.join certDb 54078 54079 54080 r54078 r54079)) (OptReplay.join certDb 54080 54081 54083 r54080 (OptReplay.join certDb 54081 54082 54083 r54081 r54082)))) (OptReplay.join certDb 54083 54088 54094 (OptReplay.join certDb 54083 54085 54088 (OptReplay.join certDb 54083 54084 54085 r54083 r54084) (OptReplay.join certDb 54085 54086 54088 r54085 (OptReplay.join certDb 54086 54087 54088 r54086 r54087))) (OptReplay.join certDb 54088 54091 54094 (OptReplay.join certDb 54088 54089 54091 r54088 (OptReplay.join certDb 54089 54090 54091 r54089 r54090)) (OptReplay.join certDb 54091 54092 54094 r54091 (OptReplay.join certDb 54092 54093 54094 r54092 r54093))))) (OptReplay.join certDb 54094 54105 54117 (OptReplay.join certDb 54094 54099 54105 (OptReplay.join certDb 54094 54096 54099 (OptReplay.join certDb 54094 54095 54096 r54094 r54095) (OptReplay.join certDb 54096 54097 54099 r54096 (OptReplay.join certDb 54097 54098 54099 r54097 r54098))) (OptReplay.join certDb 54099 54102 54105 (OptReplay.join certDb 54099 54100 54102 r54099 (OptReplay.join certDb 54100 54101 54102 r54100 r54101)) (OptReplay.join certDb 54102 54103 54105 r54102 (OptReplay.join certDb 54103 54104 54105 r54103 r54104)))) (OptReplay.join certDb 54105 54111 54117 (OptReplay.join certDb 54105 54108 54111 (OptReplay.join certDb 54105 54106 54108 r54105 (OptReplay.join certDb 54106 54107 54108 r54106 r54107)) (OptReplay.join certDb 54108 54109 54111 r54108 (OptReplay.join certDb 54109 54110 54111 r54109 r54110))) (OptReplay.join certDb 54111 54114 54117 (OptReplay.join certDb 54111 54112 54114 r54111 (OptReplay.join certDb 54112 54113 54114 r54112 r54113)) (OptReplay.join certDb 54114 54115 54117 r54114 (OptReplay.join certDb 54115 54116 54117 r54115 r54116))))))))) (OptReplay.join certDb 54117 54297 54477 (OptReplay.join certDb 54117 54207 54297 (OptReplay.join certDb 54117 54162 54207 (OptReplay.join certDb 54117 54139 54162 (OptReplay.join certDb 54117 54128 54139 (OptReplay.join certDb 54117 54122 54128 (OptReplay.join certDb 54117 54119 54122 (OptReplay.join certDb 54117 54118 54119 r54117 r54118) (OptReplay.join certDb 54119 54120 54122 r54119 (OptReplay.join certDb 54120 54121 54122 r54120 r54121))) (OptReplay.join certDb 54122 54125 54128 (OptReplay.join certDb 54122 54123 54125 r54122 (OptReplay.join certDb 54123 54124 54125 r54123 r54124)) (OptReplay.join certDb 54125 54126 54128 r54125 (OptReplay.join certDb 54126 54127 54128 r54126 r54127)))) (OptReplay.join certDb 54128 54133 54139 (OptReplay.join certDb 54128 54130 54133 (OptReplay.join certDb 54128 54129 54130 r54128 r54129) (OptReplay.join certDb 54130 54131 54133 r54130 (OptReplay.join certDb 54131 54132 54133 r54131 r54132))) (OptReplay.join certDb 54133 54136 54139 (OptReplay.join certDb 54133 54134 54136 r54133 (OptReplay.join certDb 54134 54135 54136 r54134 r54135)) (OptReplay.join certDb 54136 54137 54139 r54136 (OptReplay.join certDb 54137 54138 54139 r54137 r54138))))) (OptReplay.join certDb 54139 54150 54162 (OptReplay.join certDb 54139 54144 54150 (OptReplay.join certDb 54139 54141 54144 (OptReplay.join certDb 54139 54140 54141 r54139 r54140) (OptReplay.join certDb 54141 54142 54144 r54141 (OptReplay.join certDb 54142 54143 54144 r54142 r54143))) (OptReplay.join certDb 54144 54147 54150 (OptReplay.join certDb 54144 54145 54147 r54144 (OptReplay.join certDb 54145 54146 54147 r54145 r54146)) (OptReplay.join certDb 54147 54148 54150 r54147 (OptReplay.join certDb 54148 54149 54150 r54148 r54149)))) (OptReplay.join certDb 54150 54156 54162 (OptReplay.join certDb 54150 54153 54156 (OptReplay.join certDb 54150 54151 54153 r54150 (OptReplay.join certDb 54151 54152 54153 r54151 r54152)) (OptReplay.join certDb 54153 54154 54156 r54153 (OptReplay.join certDb 54154 54155 54156 r54154 r54155))) (OptReplay.join certDb 54156 54159 54162 (OptReplay.join certDb 54156 54157 54159 r54156 (OptReplay.join certDb 54157 54158 54159 r54157 r54158)) (OptReplay.join certDb 54159 54160 54162 r54159 (OptReplay.join certDb 54160 54161 54162 r54160 r54161)))))) (OptReplay.join certDb 54162 54184 54207 (OptReplay.join certDb 54162 54173 54184 (OptReplay.join certDb 54162 54167 54173 (OptReplay.join certDb 54162 54164 54167 (OptReplay.join certDb 54162 54163 54164 r54162 r54163) (OptReplay.join certDb 54164 54165 54167 r54164 (OptReplay.join certDb 54165 54166 54167 r54165 r54166))) (OptReplay.join certDb 54167 54170 54173 (OptReplay.join certDb 54167 54168 54170 r54167 (OptReplay.join certDb 54168 54169 54170 r54168 r54169)) (OptReplay.join certDb 54170 54171 54173 r54170 (OptReplay.join certDb 54171 54172 54173 r54171 r54172)))) (OptReplay.join certDb 54173 54178 54184 (OptReplay.join certDb 54173 54175 54178 (OptReplay.join certDb 54173 54174 54175 r54173 r54174) (OptReplay.join certDb 54175 54176 54178 r54175 (OptReplay.join certDb 54176 54177 54178 r54176 r54177))) (OptReplay.join certDb 54178 54181 54184 (OptReplay.join certDb 54178 54179 54181 r54178 (OptReplay.join certDb 54179 54180 54181 r54179 r54180)) (OptReplay.join certDb 54181 54182 54184 r54181 (OptReplay.join certDb 54182 54183 54184 r54182 r54183))))) (OptReplay.join certDb 54184 54195 54207 (OptReplay.join certDb 54184 54189 54195 (OptReplay.join certDb 54184 54186 54189 (OptReplay.join certDb 54184 54185 54186 r54184 r54185) (OptReplay.join certDb 54186 54187 54189 r54186 (OptReplay.join certDb 54187 54188 54189 r54187 r54188))) (OptReplay.join certDb 54189 54192 54195 (OptReplay.join certDb 54189 54190 54192 r54189 (OptReplay.join certDb 54190 54191 54192 r54190 r54191)) (OptReplay.join certDb 54192 54193 54195 r54192 (OptReplay.join certDb 54193 54194 54195 r54193 r54194)))) (OptReplay.join certDb 54195 54201 54207 (OptReplay.join certDb 54195 54198 54201 (OptReplay.join certDb 54195 54196 54198 r54195 (OptReplay.join certDb 54196 54197 54198 r54196 r54197)) (OptReplay.join certDb 54198 54199 54201 r54198 (OptReplay.join certDb 54199 54200 54201 r54199 r54200))) (OptReplay.join certDb 54201 54204 54207 (OptReplay.join certDb 54201 54202 54204 r54201 (OptReplay.join certDb 54202 54203 54204 r54202 r54203)) (OptReplay.join certDb 54204 54205 54207 r54204 (OptReplay.join certDb 54205 54206 54207 r54205 r54206))))))) (OptReplay.join certDb 54207 54252 54297 (OptReplay.join certDb 54207 54229 54252 (OptReplay.join certDb 54207 54218 54229 (OptReplay.join certDb 54207 54212 54218 (OptReplay.join certDb 54207 54209 54212 (OptReplay.join certDb 54207 54208 54209 r54207 r54208) (OptReplay.join certDb 54209 54210 54212 r54209 (OptReplay.join certDb 54210 54211 54212 r54210 r54211))) (OptReplay.join certDb 54212 54215 54218 (OptReplay.join certDb 54212 54213 54215 r54212 (OptReplay.join certDb 54213 54214 54215 r54213 r54214)) (OptReplay.join certDb 54215 54216 54218 r54215 (OptReplay.join certDb 54216 54217 54218 r54216 r54217)))) (OptReplay.join certDb 54218 54223 54229 (OptReplay.join certDb 54218 54220 54223 (OptReplay.join certDb 54218 54219 54220 r54218 r54219) (OptReplay.join certDb 54220 54221 54223 r54220 (OptReplay.join certDb 54221 54222 54223 r54221 r54222))) (OptReplay.join certDb 54223 54226 54229 (OptReplay.join certDb 54223 54224 54226 r54223 (OptReplay.join certDb 54224 54225 54226 r54224 r54225)) (OptReplay.join certDb 54226 54227 54229 r54226 (OptReplay.join certDb 54227 54228 54229 r54227 r54228))))) (OptReplay.join certDb 54229 54240 54252 (OptReplay.join certDb 54229 54234 54240 (OptReplay.join certDb 54229 54231 54234 (OptReplay.join certDb 54229 54230 54231 r54229 r54230) (OptReplay.join certDb 54231 54232 54234 r54231 (OptReplay.join certDb 54232 54233 54234 r54232 r54233))) (OptReplay.join certDb 54234 54237 54240 (OptReplay.join certDb 54234 54235 54237 r54234 (OptReplay.join certDb 54235 54236 54237 r54235 r54236)) (OptReplay.join certDb 54237 54238 54240 r54237 (OptReplay.join certDb 54238 54239 54240 r54238 r54239)))) (OptReplay.join certDb 54240 54246 54252 (OptReplay.join certDb 54240 54243 54246 (OptReplay.join certDb 54240 54241 54243 r54240 (OptReplay.join certDb 54241 54242 54243 r54241 r54242)) (OptReplay.join certDb 54243 54244 54246 r54243 (OptReplay.join certDb 54244 54245 54246 r54244 r54245))) (OptReplay.join certDb 54246 54249 54252 (OptReplay.join certDb 54246 54247 54249 r54246 (OptReplay.join certDb 54247 54248 54249 r54247 r54248)) (OptReplay.join certDb 54249 54250 54252 r54249 (OptReplay.join certDb 54250 54251 54252 r54250 r54251)))))) (OptReplay.join certDb 54252 54274 54297 (OptReplay.join certDb 54252 54263 54274 (OptReplay.join certDb 54252 54257 54263 (OptReplay.join certDb 54252 54254 54257 (OptReplay.join certDb 54252 54253 54254 r54252 r54253) (OptReplay.join certDb 54254 54255 54257 r54254 (OptReplay.join certDb 54255 54256 54257 r54255 r54256))) (OptReplay.join certDb 54257 54260 54263 (OptReplay.join certDb 54257 54258 54260 r54257 (OptReplay.join certDb 54258 54259 54260 r54258 r54259)) (OptReplay.join certDb 54260 54261 54263 r54260 (OptReplay.join certDb 54261 54262 54263 r54261 r54262)))) (OptReplay.join certDb 54263 54268 54274 (OptReplay.join certDb 54263 54265 54268 (OptReplay.join certDb 54263 54264 54265 r54263 r54264) (OptReplay.join certDb 54265 54266 54268 r54265 (OptReplay.join certDb 54266 54267 54268 r54266 r54267))) (OptReplay.join certDb 54268 54271 54274 (OptReplay.join certDb 54268 54269 54271 r54268 (OptReplay.join certDb 54269 54270 54271 r54269 r54270)) (OptReplay.join certDb 54271 54272 54274 r54271 (OptReplay.join certDb 54272 54273 54274 r54272 r54273))))) (OptReplay.join certDb 54274 54285 54297 (OptReplay.join certDb 54274 54279 54285 (OptReplay.join certDb 54274 54276 54279 (OptReplay.join certDb 54274 54275 54276 r54274 r54275) (OptReplay.join certDb 54276 54277 54279 r54276 (OptReplay.join certDb 54277 54278 54279 r54277 r54278))) (OptReplay.join certDb 54279 54282 54285 (OptReplay.join certDb 54279 54280 54282 r54279 (OptReplay.join certDb 54280 54281 54282 r54280 r54281)) (OptReplay.join certDb 54282 54283 54285 r54282 (OptReplay.join certDb 54283 54284 54285 r54283 r54284)))) (OptReplay.join certDb 54285 54291 54297 (OptReplay.join certDb 54285 54288 54291 (OptReplay.join certDb 54285 54286 54288 r54285 (OptReplay.join certDb 54286 54287 54288 r54286 r54287)) (OptReplay.join certDb 54288 54289 54291 r54288 (OptReplay.join certDb 54289 54290 54291 r54289 r54290))) (OptReplay.join certDb 54291 54294 54297 (OptReplay.join certDb 54291 54292 54294 r54291 (OptReplay.join certDb 54292 54293 54294 r54292 r54293)) (OptReplay.join certDb 54294 54295 54297 r54294 (OptReplay.join certDb 54295 54296 54297 r54295 r54296)))))))) (OptReplay.join certDb 54297 54387 54477 (OptReplay.join certDb 54297 54342 54387 (OptReplay.join certDb 54297 54319 54342 (OptReplay.join certDb 54297 54308 54319 (OptReplay.join certDb 54297 54302 54308 (OptReplay.join certDb 54297 54299 54302 (OptReplay.join certDb 54297 54298 54299 r54297 r54298) (OptReplay.join certDb 54299 54300 54302 r54299 (OptReplay.join certDb 54300 54301 54302 r54300 r54301))) (OptReplay.join certDb 54302 54305 54308 (OptReplay.join certDb 54302 54303 54305 r54302 (OptReplay.join certDb 54303 54304 54305 r54303 r54304)) (OptReplay.join certDb 54305 54306 54308 r54305 (OptReplay.join certDb 54306 54307 54308 r54306 r54307)))) (OptReplay.join certDb 54308 54313 54319 (OptReplay.join certDb 54308 54310 54313 (OptReplay.join certDb 54308 54309 54310 r54308 r54309) (OptReplay.join certDb 54310 54311 54313 r54310 (OptReplay.join certDb 54311 54312 54313 r54311 r54312))) (OptReplay.join certDb 54313 54316 54319 (OptReplay.join certDb 54313 54314 54316 r54313 (OptReplay.join certDb 54314 54315 54316 r54314 r54315)) (OptReplay.join certDb 54316 54317 54319 r54316 (OptReplay.join certDb 54317 54318 54319 r54317 r54318))))) (OptReplay.join certDb 54319 54330 54342 (OptReplay.join certDb 54319 54324 54330 (OptReplay.join certDb 54319 54321 54324 (OptReplay.join certDb 54319 54320 54321 r54319 r54320) (OptReplay.join certDb 54321 54322 54324 r54321 (OptReplay.join certDb 54322 54323 54324 r54322 r54323))) (OptReplay.join certDb 54324 54327 54330 (OptReplay.join certDb 54324 54325 54327 r54324 (OptReplay.join certDb 54325 54326 54327 r54325 r54326)) (OptReplay.join certDb 54327 54328 54330 r54327 (OptReplay.join certDb 54328 54329 54330 r54328 r54329)))) (OptReplay.join certDb 54330 54336 54342 (OptReplay.join certDb 54330 54333 54336 (OptReplay.join certDb 54330 54331 54333 r54330 (OptReplay.join certDb 54331 54332 54333 r54331 r54332)) (OptReplay.join certDb 54333 54334 54336 r54333 (OptReplay.join certDb 54334 54335 54336 r54334 r54335))) (OptReplay.join certDb 54336 54339 54342 (OptReplay.join certDb 54336 54337 54339 r54336 (OptReplay.join certDb 54337 54338 54339 r54337 r54338)) (OptReplay.join certDb 54339 54340 54342 r54339 (OptReplay.join certDb 54340 54341 54342 r54340 r54341)))))) (OptReplay.join certDb 54342 54364 54387 (OptReplay.join certDb 54342 54353 54364 (OptReplay.join certDb 54342 54347 54353 (OptReplay.join certDb 54342 54344 54347 (OptReplay.join certDb 54342 54343 54344 r54342 r54343) (OptReplay.join certDb 54344 54345 54347 r54344 (OptReplay.join certDb 54345 54346 54347 r54345 r54346))) (OptReplay.join certDb 54347 54350 54353 (OptReplay.join certDb 54347 54348 54350 r54347 (OptReplay.join certDb 54348 54349 54350 r54348 r54349)) (OptReplay.join certDb 54350 54351 54353 r54350 (OptReplay.join certDb 54351 54352 54353 r54351 r54352)))) (OptReplay.join certDb 54353 54358 54364 (OptReplay.join certDb 54353 54355 54358 (OptReplay.join certDb 54353 54354 54355 r54353 r54354) (OptReplay.join certDb 54355 54356 54358 r54355 (OptReplay.join certDb 54356 54357 54358 r54356 r54357))) (OptReplay.join certDb 54358 54361 54364 (OptReplay.join certDb 54358 54359 54361 r54358 (OptReplay.join certDb 54359 54360 54361 r54359 r54360)) (OptReplay.join certDb 54361 54362 54364 r54361 (OptReplay.join certDb 54362 54363 54364 r54362 r54363))))) (OptReplay.join certDb 54364 54375 54387 (OptReplay.join certDb 54364 54369 54375 (OptReplay.join certDb 54364 54366 54369 (OptReplay.join certDb 54364 54365 54366 r54364 r54365) (OptReplay.join certDb 54366 54367 54369 r54366 (OptReplay.join certDb 54367 54368 54369 r54367 r54368))) (OptReplay.join certDb 54369 54372 54375 (OptReplay.join certDb 54369 54370 54372 r54369 (OptReplay.join certDb 54370 54371 54372 r54370 r54371)) (OptReplay.join certDb 54372 54373 54375 r54372 (OptReplay.join certDb 54373 54374 54375 r54373 r54374)))) (OptReplay.join certDb 54375 54381 54387 (OptReplay.join certDb 54375 54378 54381 (OptReplay.join certDb 54375 54376 54378 r54375 (OptReplay.join certDb 54376 54377 54378 r54376 r54377)) (OptReplay.join certDb 54378 54379 54381 r54378 (OptReplay.join certDb 54379 54380 54381 r54379 r54380))) (OptReplay.join certDb 54381 54384 54387 (OptReplay.join certDb 54381 54382 54384 r54381 (OptReplay.join certDb 54382 54383 54384 r54382 r54383)) (OptReplay.join certDb 54384 54385 54387 r54384 (OptReplay.join certDb 54385 54386 54387 r54385 r54386))))))) (OptReplay.join certDb 54387 54432 54477 (OptReplay.join certDb 54387 54409 54432 (OptReplay.join certDb 54387 54398 54409 (OptReplay.join certDb 54387 54392 54398 (OptReplay.join certDb 54387 54389 54392 (OptReplay.join certDb 54387 54388 54389 r54387 r54388) (OptReplay.join certDb 54389 54390 54392 r54389 (OptReplay.join certDb 54390 54391 54392 r54390 r54391))) (OptReplay.join certDb 54392 54395 54398 (OptReplay.join certDb 54392 54393 54395 r54392 (OptReplay.join certDb 54393 54394 54395 r54393 r54394)) (OptReplay.join certDb 54395 54396 54398 r54395 (OptReplay.join certDb 54396 54397 54398 r54396 r54397)))) (OptReplay.join certDb 54398 54403 54409 (OptReplay.join certDb 54398 54400 54403 (OptReplay.join certDb 54398 54399 54400 r54398 r54399) (OptReplay.join certDb 54400 54401 54403 r54400 (OptReplay.join certDb 54401 54402 54403 r54401 r54402))) (OptReplay.join certDb 54403 54406 54409 (OptReplay.join certDb 54403 54404 54406 r54403 (OptReplay.join certDb 54404 54405 54406 r54404 r54405)) (OptReplay.join certDb 54406 54407 54409 r54406 (OptReplay.join certDb 54407 54408 54409 r54407 r54408))))) (OptReplay.join certDb 54409 54420 54432 (OptReplay.join certDb 54409 54414 54420 (OptReplay.join certDb 54409 54411 54414 (OptReplay.join certDb 54409 54410 54411 r54409 r54410) (OptReplay.join certDb 54411 54412 54414 r54411 (OptReplay.join certDb 54412 54413 54414 r54412 r54413))) (OptReplay.join certDb 54414 54417 54420 (OptReplay.join certDb 54414 54415 54417 r54414 (OptReplay.join certDb 54415 54416 54417 r54415 r54416)) (OptReplay.join certDb 54417 54418 54420 r54417 (OptReplay.join certDb 54418 54419 54420 r54418 r54419)))) (OptReplay.join certDb 54420 54426 54432 (OptReplay.join certDb 54420 54423 54426 (OptReplay.join certDb 54420 54421 54423 r54420 (OptReplay.join certDb 54421 54422 54423 r54421 r54422)) (OptReplay.join certDb 54423 54424 54426 r54423 (OptReplay.join certDb 54424 54425 54426 r54424 r54425))) (OptReplay.join certDb 54426 54429 54432 (OptReplay.join certDb 54426 54427 54429 r54426 (OptReplay.join certDb 54427 54428 54429 r54427 r54428)) (OptReplay.join certDb 54429 54430 54432 r54429 (OptReplay.join certDb 54430 54431 54432 r54430 r54431)))))) (OptReplay.join certDb 54432 54454 54477 (OptReplay.join certDb 54432 54443 54454 (OptReplay.join certDb 54432 54437 54443 (OptReplay.join certDb 54432 54434 54437 (OptReplay.join certDb 54432 54433 54434 r54432 r54433) (OptReplay.join certDb 54434 54435 54437 r54434 (OptReplay.join certDb 54435 54436 54437 r54435 r54436))) (OptReplay.join certDb 54437 54440 54443 (OptReplay.join certDb 54437 54438 54440 r54437 (OptReplay.join certDb 54438 54439 54440 r54438 r54439)) (OptReplay.join certDb 54440 54441 54443 r54440 (OptReplay.join certDb 54441 54442 54443 r54441 r54442)))) (OptReplay.join certDb 54443 54448 54454 (OptReplay.join certDb 54443 54445 54448 (OptReplay.join certDb 54443 54444 54445 r54443 r54444) (OptReplay.join certDb 54445 54446 54448 r54445 (OptReplay.join certDb 54446 54447 54448 r54446 r54447))) (OptReplay.join certDb 54448 54451 54454 (OptReplay.join certDb 54448 54449 54451 r54448 (OptReplay.join certDb 54449 54450 54451 r54449 r54450)) (OptReplay.join certDb 54451 54452 54454 r54451 (OptReplay.join certDb 54452 54453 54454 r54452 r54453))))) (OptReplay.join certDb 54454 54465 54477 (OptReplay.join certDb 54454 54459 54465 (OptReplay.join certDb 54454 54456 54459 (OptReplay.join certDb 54454 54455 54456 r54454 r54455) (OptReplay.join certDb 54456 54457 54459 r54456 (OptReplay.join certDb 54457 54458 54459 r54457 r54458))) (OptReplay.join certDb 54459 54462 54465 (OptReplay.join certDb 54459 54460 54462 r54459 (OptReplay.join certDb 54460 54461 54462 r54460 r54461)) (OptReplay.join certDb 54462 54463 54465 r54462 (OptReplay.join certDb 54463 54464 54465 r54463 r54464)))) (OptReplay.join certDb 54465 54471 54477 (OptReplay.join certDb 54465 54468 54471 (OptReplay.join certDb 54465 54466 54468 r54465 (OptReplay.join certDb 54466 54467 54468 r54466 r54467)) (OptReplay.join certDb 54468 54469 54471 r54468 (OptReplay.join certDb 54469 54470 54471 r54469 r54470))) (OptReplay.join certDb 54471 54474 54477 (OptReplay.join certDb 54471 54472 54474 r54471 (OptReplay.join certDb 54472 54473 54474 r54472 r54473)) (OptReplay.join certDb 54474 54475 54477 r54474 (OptReplay.join certDb 54475 54476 54477 r54475 r54476))))))))))))

example : OptReplay.Span certDb 51597 54477 := @solution

#print axioms solution
