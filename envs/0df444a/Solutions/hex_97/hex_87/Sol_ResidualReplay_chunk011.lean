-- Prove2me | solution 1 for ResidualReplay.chunk011
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:29:15.911307+00:00
-- url     : https://prove2.me/submissions/6671d78c-8576-40ba-b0af-a5305e0dda63

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r54477 : OptReplay.Span certDb 54477 54478 :=
  OptReplay.advanceRup certDb 54477 [(53900,127), (7273,512)] (by decide +kernel)
private theorem r54478 : OptReplay.Span certDb 54478 54479 :=
  OptReplay.advanceRup certDb 54478 [(53970,18), (690,259), (1101,115), (51103,371), (7342,512)] (by decide +kernel)
private theorem r54479 : OptReplay.Span certDb 54479 54480 :=
  OptReplay.advanceRup certDb 54479 [(1101,115), (42190,107), (41803,75), (7342,370), (7324,330), (3481,512)] (by decide +kernel)
private theorem r54480 : OptReplay.Span certDb 54480 54481 :=
  OptReplay.advanceRup certDb 54480 [(54478,275), (52759,258), (44533,363), (3489,371), (32916,331), (7342,114), (7324,74), (26022,512)] (by decide +kernel)
private theorem r54481 : OptReplay.Span certDb 54481 54482 :=
  OptReplay.advanceRup certDb 54481 [(7328,82), (54479,19), (54480,66), (31686,59), (53869,75), (7324,330), (527,363), (37925,299), (3481,371), (3586,315), (7342,114), (48749,283), (31839,259), (6648,35), (13959,306), (7296,290), (29858,266), (23815,275), (32338,512)] (by decide +kernel)
private theorem r54482 : OptReplay.Span certDb 54482 54483 :=
  OptReplay.advanceRup certDb 54482 [(43317,266), (50261,291), (414,371), (28708,306), (7296,34), (7342,114), (19366,512)] (by decide +kernel)
private theorem r54483 : OptReplay.Span certDb 54483 54484 :=
  OptReplay.advanceRup certDb 54483 [(7328,82), (31433,123), (53869,75), (1157,91), (28439,11), (31686,59), (7345,378), (7324,330), (42777,19), (42337,99), (13987,362), (43511,371), (20058,283), (44553,307), (13959,512)] (by decide +kernel)
private theorem r54484 : OptReplay.Span certDb 54484 54485 :=
  OptReplay.advanceRup certDb 54484 [(3573,331), (3582,291), (3584,283), (7324,74), (7296,34), (7291,26), (7174,512)] (by decide +kernel)
private theorem r54485 : OptReplay.Span certDb 54485 54486 :=
  OptReplay.advanceRup certDb 54485 [(53867,75), (31433,67), (49862,35), (41887,19), (7324,330), (7296,290), (53970,275), (25203,512)] (by decide +kernel)
private theorem r54486 : OptReplay.Span certDb 54486 54487 :=
  OptReplay.advanceRup certDb 54486 [(7328,82), (527,363), (3586,315), (31839,259), (7315,58), (13979,42), (52118,11), (23629,512)] (by decide +kernel)
private theorem r54487 : OptReplay.Span certDb 54487 54488 :=
  OptReplay.advanceRup certDb 54487 [(54479,19), (26022,115), (7286,274), (7342,370), (690,259), (51103,512)] (by decide +kernel)
private theorem r54488 : OptReplay.Span certDb 54488 54489 :=
  OptReplay.advanceRup certDb 54488 [(3481,371), (3586,315), (7342,114), (48749,283), (52242,27), (7291,512)] (by decide +kernel)
private theorem r54489 : OptReplay.Span certDb 54489 54490 :=
  OptReplay.advanceRup certDb 54489 [(37808,3), (54469,83), (43463,19), (52202,43), (53897,27), (7286,274), (52203,35), (7305,298), (7291,282), (7296,290), (37880,512)] (by decide +kernel)
private theorem r54490 : OptReplay.Span certDb 54490 54491 :=
  OptReplay.advanceRup certDb 54490 [(1090,39), (50480,23), (29161,86), (52719,245), (37000,156), (37002,79), (43539,512)] (by decide +kernel)
private theorem r54491 : OptReplay.Span certDb 54491 54492 :=
  OptReplay.advanceRup certDb 54491 [(46560,95), (45746,71), (48763,78), (24178,55), (31849,127), (38397,47), (21704,512)] (by decide +kernel)
private theorem r54492 : OptReplay.Span certDb 54492 54493 :=
  OptReplay.advanceRup certDb 54492 [(27317,426), (27415,467), (34957,419), (1067,123), (52766,43), (49126,512)] (by decide +kernel)
private theorem r54493 : OptReplay.Span certDb 54493 54494 :=
  OptReplay.advanceRup certDb 54493 [(7267,262), (50255,47), (4231,335), (4965,311), (13981,512)] (by decide +kernel)
private theorem r54494 : OptReplay.Span certDb 54494 54495 :=
  OptReplay.advanceRup certDb 54494 [(46560,95), (7328,342), (54493,6), (45746,71), (48763,78), (24178,55), (7319,326), (7312,310), (4217,512)] (by decide +kernel)
private theorem r54495 : OptReplay.Span certDb 54495 54496 :=
  OptReplay.advanceRup certDb 54495 [(37002,79), (34619,95), (7282,512)] (by decide +kernel)
private theorem r54496 : OptReplay.Span certDb 54496 54497 :=
  OptReplay.advanceRup certDb 54496 [(49005,35), (49153,67), (1101,115), (1178,75), (1181,51), (23629,59), (42190,107), (50339,512)] (by decide +kernel)
private theorem r54497 : OptReplay.Span certDb 54497 54498 :=
  OptReplay.advanceRup certDb 54497 [(38459,311), (43595,263), (7312,54), (43594,7), (7267,512)] (by decide +kernel)
private theorem r54498 : OptReplay.Span certDb 54498 54499 :=
  OptReplay.advanceRup certDb 54498 [(54497,382), (38976,367), (392,263), (39095,343), (7339,110), (7267,6), (7328,86), (6477,95), (50344,512)] (by decide +kernel)
private theorem r54499 : OptReplay.Span certDb 54499 54500 :=
  OptReplay.advanceRup certDb 54499 [(45066,63), (53801,512)] (by decide +kernel)
private theorem r54500 : OptReplay.Span certDb 54500 54501 :=
  OptReplay.advanceRup certDb 54500 [(1095,115), (52812,512)] (by decide +kernel)
private theorem r54501 : OptReplay.Span certDb 54501 54502 :=
  OptReplay.advanceRup certDb 54501 [(392,383), (43595,512)] (by decide +kernel)
private theorem r54502 : OptReplay.Span certDb 54502 54503 :=
  OptReplay.advanceRup certDb 54502 [(974,209), (44187,177), (41270,168), (7416,200), (46807,217), (48520,512)] (by decide +kernel)
private theorem r54503 : OptReplay.Span certDb 54503 54504 :=
  OptReplay.advanceRup certDb 54503 [(41802,63), (37514,79), (47641,39), (49955,103), (7299,54), (49954,127), (45746,71), (52138,198), (52137,151), (50224,255), (917,223), (948,215), (53541,247), (7425,512)] (by decide +kernel)
private theorem r54504 : OptReplay.Span certDb 54504 54505 :=
  OptReplay.advanceRup certDb 54504 [(1249,204), (49275,255), (1234,148), (52139,198), (47012,213), (33141,221), (40803,158), (47516,229), (1258,230), (891,167), (47110,512)] (by decide +kernel)
private theorem r54505 : OptReplay.Span certDb 54505 54506 :=
  OptReplay.advanceRup certDb 54505 [(49005,35), (49098,11), (27344,498), (27317,426), (28486,483), (34957,419), (27415,467), (1239,420), (1251,468), (52764,98), (52048,453), (32611,90), (52766,442), (21917,444), (40812,512)] (by decide +kernel)
private theorem r54506 : OptReplay.Span certDb 54506 54507 :=
  OptReplay.advanceRup certDb 54506 [(48865,500), (49158,418), (93,437), (27224,477), (21,509), (25326,492), (49577,389), (25321,460), (26531,512)] (by decide +kernel)
private theorem r54507 : OptReplay.Span certDb 54507 54508 :=
  OptReplay.advanceRup certDb 54507 [(38364,501), (23575,461), (1263,498), (1248,458), (34965,512)] (by decide +kernel)
private theorem r54508 : OptReplay.Span certDb 54508 54509 :=
  OptReplay.advanceRup certDb 54508 [(1263,498), (25305,512)] (by decide +kernel)
private theorem r54509 : OptReplay.Span certDb 54509 54510 :=
  OptReplay.advanceRup certDb 54509 [(1260,490), (102,483), (24647,459), (8900,512)] (by decide +kernel)
private theorem r54510 : OptReplay.Span certDb 54510 54511 :=
  OptReplay.advanceRup certDb 54510 [(47641,39), (49955,103), (7299,54), (49954,127), (36206,94), (45746,71), (7315,318), (5074,335), (32387,263), (13940,382), (23767,343), (7328,86), (37514,79), (26561,47), (1175,23), (54503,207), (49275,255), (1249,204), (54504,150), (49959,143), (50442,215), (52840,247), (41269,174), (1264,244), (7425,222), (48607,213), (31955,237), (54400,230), (34409,239), (52140,156), (43539,149), (982,141), (16464,512)] (by decide +kernel)
private theorem r54511 : OptReplay.Span certDb 54511 54512 :=
  OptReplay.advanceRup certDb 54511 [(49986,110), (49956,23), (36206,94), (50310,175), (41269,512)] (by decide +kernel)
private theorem r54512 : OptReplay.Span certDb 54512 54513 :=
  OptReplay.advanceRup certDb 54512 [(1041,153), (1044,137), (7376,408), (7359,392), (371,512)] (by decide +kernel)
private theorem r54513 : OptReplay.Span certDb 54513 54514 :=
  OptReplay.advanceRup certDb 54513 [(46540,466), (45527,512)] (by decide +kernel)
private theorem r54514 : OptReplay.Span certDb 54514 54515 :=
  OptReplay.advanceRup certDb 54514 [(47641,39), (49955,103), (7299,54), (49954,127), (17282,15), (36206,94), (45746,71), (37514,79), (26561,47), (41802,63), (1175,23), (54503,207), (49275,255), (1249,204), (54504,150), (52840,247), (48744,239), (17512,167), (50442,215), (41267,230), (1240,164), (7425,222), (42466,213), (52140,512)] (by decide +kernel)
private theorem r54515 : OptReplay.Span certDb 54515 54516 :=
  OptReplay.advanceRup certDb 54515 [(5626,207), (52841,512)] (by decide +kernel)
private theorem r54516 : OptReplay.Span certDb 54516 54517 :=
  OptReplay.advanceRup certDb 54516 [(811,169), (41913,233), (41914,185), (7391,296), (7435,360), (7405,312), (543,512)] (by decide +kernel)
private theorem r54517 : OptReplay.Span certDb 54517 54518 :=
  OptReplay.advanceRup certDb 54517 [(443,377), (543,361), (7449,352), (7435,232), (4109,369), (842,241), (7439,512)] (by decide +kernel)
private theorem r54518 : OptReplay.Span certDb 54518 54519 :=
  OptReplay.advanceRup certDb 54518 [(7405,184), (21599,217), (885,233), (7427,344), (50422,320), (7435,360), (36677,512)] (by decide +kernel)
private theorem r54519 : OptReplay.Span certDb 54519 54520 :=
  OptReplay.advanceRup certDb 54519 [(26875,303), (54516,249), (50410,161), (54518,312), (54517,297), (7391,168), (48520,216), (53832,224), (21816,241), (8617,233), (7439,368), (7435,360), (40830,264), (491,512)] (by decide +kernel)
private theorem r54520 : OptReplay.Span certDb 54520 54521 :=
  OptReplay.advanceRup certDb 54520 [(34968,319), (26876,512)] (by decide +kernel)
private theorem r54521 : OptReplay.Span certDb 54521 54522 :=
  OptReplay.advanceRup certDb 54521 [(631,263), (41299,128), (49959,143), (41292,166), (26875,303), (4954,295), (32406,367), (54520,375), (584,351), (854,137), (21816,217), (54519,280), (54516,249), (48520,169), (7427,344), (626,265), (50410,161), (7391,296), (40385,337), (19162,289), (41298,512)] (by decide +kernel)
private theorem r54522 : OptReplay.Span certDb 54522 54523 :=
  OptReplay.advanceRup certDb 54522 [(49959,143), (7427,344), (624,313), (626,265), (7405,184), (14026,232), (841,225), (5922,161), (7431,352), (50422,320), (19876,512)] (by decide +kernel)
private theorem r54523 : OptReplay.Span certDb 54523 54524 :=
  OptReplay.advanceRup certDb 54523 [(7391,296), (626,265), (40385,337), (41298,288), (19162,512)] (by decide +kernel)
private theorem r54524 : OptReplay.Span certDb 54524 54525 :=
  OptReplay.advanceRup certDb 54524 [(41299,128), (21815,193), (54005,169), (7391,296), (847,161), (848,137), (14028,200), (41298,288), (5706,233), (5726,225), (7435,360), (7431,352), (37730,512)] (by decide +kernel)
private theorem r54525 : OptReplay.Span certDb 54525 54526 :=
  OptReplay.advanceRup certDb 54525 [(41299,128), (21815,193), (54005,169), (48402,153), (848,137), (847,161), (7391,296), (54523,345), (54524,264), (545,361), (5281,313), (7435,232), (7405,184), (5708,512)] (by decide +kernel)
private theorem r54526 : OptReplay.Span certDb 54526 54527 :=
  OptReplay.advanceRup certDb 54526 [(41299,128), (49959,143), (41292,166), (54525,217), (7427,344), (54522,368), (4128,273), (52061,361), (38819,353), (7435,232), (7431,224), (841,512)] (by decide +kernel)
private theorem r54527 : OptReplay.Span certDb 54527 54528 :=
  OptReplay.advanceRup certDb 54527 [(622,321), (25216,313), (50422,512)] (by decide +kernel)
private theorem r54528 : OptReplay.Span certDb 54528 54529 :=
  OptReplay.advanceRup certDb 54528 [(7427,344), (52866,272), (4926,313), (53927,512)] (by decide +kernel)
private theorem r54529 : OptReplay.Span certDb 54529 54530 :=
  OptReplay.advanceRup certDb 54529 [(584,351), (7427,344), (631,263), (41299,128), (49959,143), (41292,166), (26875,303), (40454,287), (28567,279), (7475,310), (39427,359), (4954,295), (841,225), (34376,161), (41532,153), (35207,177), (843,137), (7431,352), (7362,200), (880,169), (7391,296), (54528,265), (41298,288), (4430,361), (54527,512)] (by decide +kernel)
private theorem r54530 : OptReplay.Span certDb 54530 54531 :=
  OptReplay.advanceRup certDb 54530 [(631,263), (584,351), (46590,335), (28567,279), (40454,287), (4954,295), (32406,367), (7475,310), (39427,359), (26875,303), (54521,145), (54526,281), (49959,143), (7427,344), (54529,233), (7435,360), (44152,377), (37700,265), (7449,352), (14026,368), (489,512)] (by decide +kernel)
private theorem r54531 : OptReplay.Span certDb 54531 54532 :=
  OptReplay.advanceRup certDb 54531 [(7435,360), (37700,265), (14026,368), (29502,305), (494,337), (31118,512)] (by decide +kernel)
private theorem r54532 : OptReplay.Span certDb 54532 54533 :=
  OptReplay.advanceRup certDb 54532 [(29502,305), (494,337), (31118,512)] (by decide +kernel)
private theorem r54533 : OptReplay.Span certDb 54533 54534 :=
  OptReplay.advanceRup certDb 54533 [(631,263), (28567,279), (24430,295), (37824,270), (4524,311), (4525,303), (44410,383), (7391,296), (14055,312), (4924,265), (36802,512)] (by decide +kernel)
private theorem r54534 : OptReplay.Span certDb 54534 54535 :=
  OptReplay.advanceRup certDb 54534 [(631,263), (616,329), (28574,321), (7503,352), (494,369), (36802,313), (7461,272), (7360,270), (45831,296), (5067,289), (4954,295), (23657,319), (41298,302), (26875,512)] (by decide +kernel)
private theorem r54535 : OptReplay.Span certDb 54535 54536 :=
  OptReplay.advanceRup certDb 54535 [(631,263), (41299,128), (46590,335), (584,351), (21815,193), (54005,169), (797,249), (848,137), (847,161), (54533,359), (54534,264), (4906,273), (52866,297), (7391,302), (4218,367), (38480,383), (31251,295), (41551,319), (41297,270), (40424,512)] (by decide +kernel)
private theorem r54536 : OptReplay.Span certDb 54536 54537 :=
  OptReplay.advanceRup certDb 54536 [(631,263), (41299,128), (32406,367), (7435,232), (34376,161), (35207,177), (843,137), (41297,270), (41271,310), (54530,318), (45557,382), (3307,512)] (by decide +kernel)
private theorem r54537 : OptReplay.Span certDb 54537 54538 :=
  OptReplay.advanceRup certDb 54537 [(631,263), (41299,128), (46590,335), (584,351), (54536,294), (24430,359), (34229,286), (32561,311), (41271,176), (53199,169), (36878,233), (7391,302), (7435,366), (4218,512)] (by decide +kernel)
private theorem r54538 : OptReplay.Span certDb 54538 54539 :=
  OptReplay.advanceRup certDb 54538 [(46590,335), (584,351), (631,263), (24430,359), (34229,286), (4954,271), (32561,311), (38801,512)] (by decide +kernel)
private theorem r54539 : OptReplay.Span certDb 54539 54540 :=
  OptReplay.advanceRup certDb 54539 [(45814,215), (49959,143), (23661,257), (631,263), (41299,128), (584,351), (36761,305), (28574,321), (918,223), (6162,175), (890,231), (5820,239), (5626,247), (6156,199), (40029,191), (41292,166), (54535,217), (54537,296), (24306,272), (5058,313), (4906,265), (54538,295), (32406,367), (50422,160), (7435,232), (34376,512)] (by decide +kernel)
private theorem r54540 : OptReplay.Span certDb 54540 54541 :=
  OptReplay.advanceRup certDb 54540 [(44821,225), (1033,137), (34376,233), (41642,153), (7360,270), (7377,286), (40454,512)] (by decide +kernel)
private theorem r54541 : OptReplay.Span certDb 54541 54542 :=
  OptReplay.advanceRup certDb 54541 [(14040,198), (50422,214), (951,512)] (by decide +kernel)
private theorem r54542 : OptReplay.Span certDb 54542 54543 :=
  OptReplay.advanceRup certDb 54542 [(41532,153), (843,137), (7377,286), (7360,270), (40454,512)] (by decide +kernel)
private theorem r54543 : OptReplay.Span certDb 54543 54544 :=
  OptReplay.advanceRup certDb 54543 [(631,263), (28567,279), (584,351), (32406,367), (7435,238), (861,199), (863,191), (35864,144), (14040,216), (21816,512)] (by decide +kernel)
private theorem r54544 : OptReplay.Span certDb 54544 54545 :=
  OptReplay.advanceRup certDb 54544 [(49959,143), (23661,257), (631,263), (41299,128), (46590,335), (584,351), (36761,305), (494,369), (28574,321), (36802,313), (7461,272), (4904,281), (54540,161), (54542,233), (54543,294), (24430,359), (34229,286), (4954,271), (32561,311), (7360,136), (41271,176), (53912,512)] (by decide +kernel)
private theorem r54545 : OptReplay.Span certDb 54545 54546 :=
  OptReplay.advanceRup certDb 54545 [(46590,335), (584,351), (24430,359), (34229,286), (40661,383), (32561,311), (41271,176), (5769,193), (39041,249), (53199,169), (7443,254), (52059,175), (7391,302), (4218,367), (31251,512)] (by decide +kernel)
private theorem r54546 : OptReplay.Span certDb 54546 54547 :=
  OptReplay.advanceRup certDb 54546 [(631,263), (41299,128), (40454,271), (38460,311), (41271,176), (851,161), (5769,193), (39029,137), (7381,166), (41297,174), (5826,512)] (by decide +kernel)
private theorem r54547 : OptReplay.Span certDb 54547 54548 :=
  OptReplay.advanceRup certDb 54547 [(53199,169), (39049,512)] (by decide +kernel)
private theorem r54548 : OptReplay.Span certDb 54548 54549 :=
  OptReplay.advanceRup certDb 54548 [(631,263), (32406,367), (41299,128), (28567,279), (46590,335), (584,351), (7435,238), (54546,287), (7469,270), (7377,152), (1041,145), (914,225), (1042,137), (48526,217), (41642,161), (7381,166), (5826,175), (54547,177), (41271,310), (632,303), (4524,359), (7391,168), (23657,319), (46974,201), (41281,184), (43728,512)] (by decide +kernel)
private theorem r54549 : OptReplay.Span certDb 54549 54550 :=
  OptReplay.advanceRup certDb 54549 [(23661,257), (631,263), (41299,128), (36761,305), (438,377), (54544,264), (626,281), (4906,273), (625,289), (52866,297), (54545,295), (54548,232), (34376,161), (41532,153), (843,137), (795,249), (7377,286), (40454,271), (37334,383), (41297,174), (7443,254), (52059,512)] (by decide +kernel)
private theorem r54550 : OptReplay.Span certDb 54550 54551 :=
  OptReplay.advanceRup certDb 54550 [(631,263), (37334,383), (7443,248), (23607,193), (39041,177), (41271,310), (38460,294), (4217,367), (39249,512)] (by decide +kernel)
private theorem r54551 : OptReplay.Span certDb 54551 54552 :=
  OptReplay.advanceRup certDb 54551 [(45557,311), (7443,248), (41271,176), (23607,193), (39041,512)] (by decide +kernel)
private theorem r54552 : OptReplay.Span certDb 54552 54553 :=
  OptReplay.advanceRup certDb 54552 [(46974,153), (5737,225), (41282,512)] (by decide +kernel)
private theorem r54553 : OptReplay.Span certDb 54553 54554 :=
  OptReplay.advanceRup certDb 54553 [(631,263), (4954,295), (32406,367), (28567,279), (584,351), (7435,238), (35864,264), (861,199), (863,191), (5827,175), (5807,223), (54528,297), (7391,512)] (by decide +kernel)
private theorem r54554 : OptReplay.Span certDb 54554 54555 :=
  OptReplay.advanceRup certDb 54554 [(631,263), (41299,128), (52253,161), (52834,177), (47437,217), (584,351), (46590,335), (7469,270), (44622,145), (54552,169), (54553,232), (33729,209), (50427,512)] (by decide +kernel)
private theorem r54555 : OptReplay.Span certDb 54555 54556 :=
  OptReplay.advanceRup certDb 54555 [(23661,257), (631,263), (41299,128), (46590,335), (584,351), (36761,305), (494,369), (438,377), (616,329), (54549,158), (54539,207), (49275,255), (7416,200), (54550,287), (7469,270), (54551,382), (44410,310), (41668,359), (38480,303), (47437,217), (52253,161), (54554,185), (7383,192), (997,145), (41589,512)] (by decide +kernel)
private theorem r54556 : OptReplay.Span certDb 54556 54557 :=
  OptReplay.advanceRup certDb 54556 [(7383,192), (997,145), (41589,512)] (by decide +kernel)
private theorem r54557 : OptReplay.Span certDb 54557 54558 :=
  OptReplay.advanceRup certDb 54557 [(910,225), (53920,153), (54328,512)] (by decide +kernel)
private theorem r54558 : OptReplay.Span certDb 54558 54559 :=
  OptReplay.advanceRup certDb 54558 [(7435,238), (46590,335), (23661,257), (28574,321), (616,329), (54399,175), (54534,142), (48533,214), (859,207), (6111,199), (34884,231), (16718,512)] (by decide +kernel)
private theorem r54559 : OptReplay.Span certDb 54559 54560 :=
  OptReplay.advanceRup certDb 54559 [(41668,359), (54555,151), (23661,257), (631,263), (41299,128), (438,377), (54328,152), (41532,233), (7435,238), (54558,159), (41280,190), (33274,512)] (by decide +kernel)
private theorem r54560 : OptReplay.Span certDb 54560 54561 :=
  OptReplay.advanceRup certDb 54560 [(584,351), (46590,335), (7469,270), (44410,310), (41668,359), (23767,319), (631,263), (4954,295), (32406,367), (54555,151), (23661,257), (41299,128), (28567,279), (36761,305), (438,377), (52834,177), (54556,184), (44622,145), (54036,272), (44626,137), (54552,169), (4904,281), (4906,265), (25243,289), (36802,313), (7381,166), (54557,193), (54559,224), (914,153), (7377,158), (41287,190), (54399,175), (54534,142), (48533,214), (50238,512)] (by decide +kernel)
private theorem r54561 : OptReplay.Span certDb 54561 54562 :=
  OptReplay.advanceRup certDb 54561 [(54555,151), (23661,257), (631,263), (41299,128), (28567,279), (46590,335), (494,369), (438,377), (616,329), (7416,206), (47054,225), (54328,152), (1041,145), (41532,233), (7370,272), (7435,238), (4906,265), (859,143), (45880,247), (14026,512)] (by decide +kernel)
private theorem r54562 : OptReplay.Span certDb 54562 54563 :=
  OptReplay.advanceRup certDb 54562 [(584,351), (46590,335), (7469,270), (44410,310), (41668,359), (631,263), (4954,295), (32406,367), (23661,257), (41299,128), (438,377), (47439,249), (54561,200), (47437,217), (54560,160), (52253,512)] (by decide +kernel)
private theorem r54563 : OptReplay.Span certDb 54563 54564 :=
  OptReplay.advanceRup certDb 54563 [(49275,206), (52059,175), (40800,158), (5347,239), (36587,512)] (by decide +kernel)
private theorem r54564 : OptReplay.Span certDb 54564 54565 :=
  OptReplay.advanceRup certDb 54564 [(54555,151), (54563,255), (23661,257), (631,263), (41299,128), (46590,335), (584,351), (36761,305), (438,377), (7469,270), (54551,382), (54562,512)] (by decide +kernel)
private theorem r54565 : OptReplay.Span certDb 54565 54566 :=
  OptReplay.advanceRup certDb 54565 [(23661,257), (631,263), (41299,128), (36761,305), (438,377), (54555,151), (54563,255), (54564,286), (54550,512)] (by decide +kernel)
private theorem r54566 : OptReplay.Span certDb 54566 54567 :=
  OptReplay.advanceRup certDb 54566 [(41895,233), (46813,177), (7435,366), (41271,310), (38454,512)] (by decide +kernel)
private theorem r54567 : OptReplay.Span certDb 54567 54568 :=
  OptReplay.advanceRup certDb 54567 [(808,209), (803,225), (811,169), (23661,257), (36761,305), (28574,321), (616,329), (54566,201), (7392,176), (44779,145), (44778,185), (7370,272), (4906,265), (14073,198), (36802,313), (40803,158), (7405,190), (7416,206), (6150,512)] (by decide +kernel)
private theorem r54568 : OptReplay.Span certDb 54568 54569 :=
  OptReplay.advanceRup certDb 54568 [(808,209), (811,169), (616,329), (7416,206), (7392,176), (33742,231), (859,143), (45880,247), (44779,145), (41279,158), (33090,191), (7370,272), (52786,264), (4906,512)] (by decide +kernel)
private theorem r54569 : OptReplay.Span certDb 54569 54570 :=
  OptReplay.advanceRup certDb 54569 [(631,263), (38460,294), (4217,367), (39249,512)] (by decide +kernel)
private theorem r54570 : OptReplay.Span certDb 54570 54571 :=
  OptReplay.advanceRup certDb 54570 [(616,329), (7416,206), (54568,150), (857,199), (858,175), (33742,231), (45814,215), (51243,166), (48533,512)] (by decide +kernel)
private theorem r54571 : OptReplay.Span certDb 54571 54572 :=
  OptReplay.advanceRup certDb 54571 [(23661,257), (631,263), (41299,128), (28567,279), (46590,335), (36761,305), (28574,321), (438,377), (616,329), (40454,271), (37334,383), (4949,319), (24292,359), (7443,248), (803,225), (54569,311), (41271,176), (46813,201), (7416,206), (50222,223), (54570,239), (54567,150), (48642,247), (45814,215), (7425,512)] (by decide +kernel)
private theorem r54572 : OptReplay.Span certDb 54572 54573 :=
  OptReplay.advanceRup certDb 54572 [(616,329), (812,153), (44779,145), (46813,201), (7416,206), (46799,161), (43519,158), (45880,239), (5626,151), (35738,167), (7370,272), (7381,288), (4904,281), (25243,512)] (by decide +kernel)
private theorem r54573 : OptReplay.Span certDb 54573 54574 :=
  OptReplay.advanceRup certDb 54573 [(494,369), (54565,241), (584,351), (46590,335), (54571,287), (7469,270), (54520,375), (7439,246), (631,263), (4954,295), (32406,367), (23661,257), (41299,128), (28567,279), (438,377), (616,329), (54572,249), (7443,382), (23767,319), (44410,310), (41668,359), (38480,303), (52834,201), (7416,206), (43577,191), (43519,158), (45880,239), (978,143), (5626,151), (35738,167), (7435,232), (54035,217), (36878,512)] (by decide +kernel)
private theorem r54574 : OptReplay.Span certDb 54574 54575 :=
  OptReplay.advanceRup certDb 54574 [(7435,232), (43577,191), (43519,158), (978,143), (5626,151), (35738,167), (54035,217), (41910,160), (1029,169), (5922,185), (50410,145), (16710,296), (7405,312), (7370,272), (5058,512)] (by decide +kernel)
private theorem r54575 : OptReplay.Span certDb 54575 54576 :=
  OptReplay.advanceRup certDb 54575 [(47439,249), (52253,161), (49276,225), (7382,512)] (by decide +kernel)
private theorem r54576 : OptReplay.Span certDb 54576 54577 :=
  OptReplay.advanceRup certDb 54576 [(54565,241), (23661,257), (631,263), (41299,128), (28567,279), (46590,335), (584,351), (36761,305), (494,369), (438,377), (616,329), (54571,287), (7469,270), (4954,295), (54520,375), (32406,367), (7439,246), (54573,177), (41271,310), (632,303), (4524,359), (23657,319), (47439,249), (54575,201), (7416,206), (45880,239), (54574,512)] (by decide +kernel)
private theorem r54577 : OptReplay.Span certDb 54577 54578 :=
  OptReplay.advanceRup certDb 54577 [(7377,280), (35379,297), (28622,512)] (by decide +kernel)
private theorem r54578 : OptReplay.Span certDb 54578 54579 :=
  OptReplay.advanceRup certDb 54578 [(54576,254), (54563,150), (45001,215), (41495,143), (52059,175), (52054,166), (49275,206), (54565,241), (23661,257), (631,263), (41299,128), (46590,335), (584,351), (494,369), (28574,321), (616,329), (7469,270), (54520,375), (7439,246), (5326,159), (759,239), (761,223), (5330,191), (54577,152), (914,225), (48642,358), (54533,168), (973,209), (44220,512)] (by decide +kernel)
private theorem r54579 : OptReplay.Span certDb 54579 54580 :=
  OptReplay.advanceRup certDb 54579 [(54563,150), (45001,215), (41495,143), (52054,166), (49275,206), (23661,257), (36761,305), (28574,321), (616,329), (5326,159), (5330,191), (48642,224), (52786,264), (52967,232), (5894,145), (51352,185), (626,281), (41281,512)] (by decide +kernel)
private theorem r54580 : OptReplay.Span certDb 54580 54581 :=
  OptReplay.advanceRup certDb 54580 [(42502,137), (50719,296), (7360,264), (42882,312), (4924,512)] (by decide +kernel)
private theorem r54581 : OptReplay.Span certDb 54581 54582 :=
  OptReplay.advanceRup certDb 54581 [(50410,145), (1011,185), (41281,512)] (by decide +kernel)
private theorem r54582 : OptReplay.Span certDb 54582 54583 :=
  OptReplay.advanceRup certDb 54582 [(54576,254), (54563,150), (45001,215), (41495,143), (52059,175), (50224,199), (54565,241), (23661,257), (631,263), (41299,128), (28567,279), (46590,335), (36761,305), (616,329), (28574,321), (7503,352), (494,369), (54578,286), (40454,271), (37334,383), (4949,319), (54569,311), (24292,359), (41271,176), (54579,247), (7439,374), (32565,302), (4218,367), (31251,295), (54580,225), (14073,238), (5351,159), (764,191), (52786,264), (626,281), (4906,273), (52866,297), (54581,161), (41297,136), (1044,145), (38612,185), (41281,512)] (by decide +kernel)
private theorem r54583 : OptReplay.Span certDb 54583 54584 :=
  OptReplay.advanceRup certDb 54583 [(54582,248), (23661,257), (631,263), (41299,128), (808,209), (811,169), (7392,176), (44778,185), (44779,145), (803,225), (54576,254), (54563,150), (50224,199), (28567,279), (46590,335), (36761,305), (28574,321), (40454,271), (4949,319), (24292,359), (14073,238), (5351,159), (764,191), (41281,280), (7405,312), (624,512)] (by decide +kernel)
private theorem r54584 : OptReplay.Span certDb 54584 54585 :=
  OptReplay.advanceRup certDb 54584 [(54576,254), (45001,215), (41495,143), (49275,206), (54565,241), (23661,257), (631,263), (41299,128), (46590,335), (584,351), (494,369), (54582,248), (812,153), (54583,287), (7469,270), (54520,375), (7439,246), (5326,159), (761,223), (54577,512)] (by decide +kernel)
private theorem r54585 : OptReplay.Span certDb 54585 54586 :=
  OptReplay.advanceRup certDb 54585 [(54584,200), (54576,254), (45001,215), (41495,143), (52059,175), (52054,166), (49275,206), (54565,241), (23661,257), (631,263), (41299,128), (46590,335), (584,351), (494,369), (7469,270), (4954,295), (54520,375), (32406,367), (7439,246), (5326,159), (759,239), (5330,191), (7435,232), (41895,249), (53090,161), (881,137), (880,169), (47232,153), (54533,359), (7377,280), (54534,264), (626,512)] (by decide +kernel)
private theorem r54586 : OptReplay.Span certDb 54586 54587 :=
  OptReplay.advanceRup certDb 54586 [(23661,257), (36761,305), (631,263), (46590,335), (41299,128), (54576,254), (45001,215), (52059,175), (41495,143), (54584,200), (54585,286), (40454,271), (54569,311), (41271,176), (48787,161), (23959,137), (983,169), (7360,264), (4906,273), (52866,297), (7391,302), (41297,294), (4218,367), (31251,512)] (by decide +kernel)
private theorem r54587 : OptReplay.Span certDb 54587 54588 :=
  OptReplay.advanceRup certDb 54587 [(36761,305), (997,145), (996,161), (34420,137), (46831,249), (41589,184), (7360,264), (40626,177), (6178,169), (4906,273), (41271,310), (52866,297), (3311,383), (38460,294), (4965,263), (39249,366), (54395,512)] (by decide +kernel)
private theorem r54588 : OptReplay.Span certDb 54588 54589 :=
  OptReplay.advanceRup certDb 54588 [(45001,215), (41495,143), (52059,175), (49275,206), (36761,305), (494,369), (54587,129), (41299,262), (24342,303), (4961,319), (25388,279), (3820,375), (4756,351), (33943,311), (41271,176), (5760,241), (983,169), (6181,145), (6177,185), (7439,246), (7391,296), (5326,159), (40385,281), (41281,512)] (by decide +kernel)
private theorem r54589 : OptReplay.Span certDb 54589 54590 :=
  OptReplay.advanceRup certDb 54589 [(54563,150), (52054,166), (49275,206), (7405,190), (32796,158), (6160,512)] (by decide +kernel)
private theorem r54590 : OptReplay.Span certDb 54590 54591 :=
  OptReplay.advanceRup certDb 54590 [(5524,225), (5483,241), (48642,247), (7439,512)] (by decide +kernel)
private theorem r54591 : OptReplay.Span certDb 54591 54592 :=
  OptReplay.advanceRup certDb 54591 [(28574,321), (54586,327), (50224,199), (7409,192), (54563,150), (45001,215), (41495,143), (52054,166), (49275,206), (23661,257), (36761,305), (494,369), (616,329), (40385,281), (24306,272), (5058,313), (4906,265), (7360,136), (50131,248), (54590,185), (7405,190), (54589,144), (6160,159), (863,239), (52880,512)] (by decide +kernel)
private theorem r54592 : OptReplay.Span certDb 54592 54593 :=
  OptReplay.advanceRup certDb 54592 [(23661,257), (28574,321), (54586,327), (50224,199), (7409,192), (54588,201), (54563,150), (52059,175), (49275,206), (36761,305), (24342,303), (4961,319), (25388,279), (3820,375), (555,359), (4756,351), (33943,311), (41271,176), (54591,297), (28622,281), (7391,168), (6200,145), (1010,185), (6018,225), (41281,158), (14073,238), (5820,512)] (by decide +kernel)
private theorem r54593 : OptReplay.Span certDb 54593 54594 :=
  OptReplay.advanceRup certDb 54593 [(28574,321), (54586,327), (50224,199), (7409,192), (910,225), (997,145), (54563,150), (52059,175), (49275,206), (23661,257), (36761,305), (494,369), (41281,158), (54589,312), (5820,239), (5626,247), (36802,264), (14073,358), (4924,297), (18403,375), (37824,294), (552,311), (4528,303), (7391,168), (7439,240), (41271,176), (53199,512)] (by decide +kernel)
private theorem r54594 : OptReplay.Span certDb 54594 54595 :=
  OptReplay.advanceRup certDb 54594 [(910,225), (38458,311), (35080,359), (3815,375), (41271,176), (48642,247), (7439,240), (5769,512)] (by decide +kernel)
private theorem r54595 : OptReplay.Span certDb 54595 54596 :=
  OptReplay.advanceRup certDb 54595 [(50224,199), (7409,192), (910,225), (54563,150), (4531,359), (720,311), (23540,375), (48642,247), (41271,176), (7439,240), (5769,512)] (by decide +kernel)
private theorem r54596 : OptReplay.Span certDb 54596 54597 :=
  OptReplay.advanceRup certDb 54596 [(616,329), (28574,321), (7503,352), (438,377), (626,265), (40618,297), (28622,512)] (by decide +kernel)
private theorem r54597 : OptReplay.Span certDb 54597 54598 :=
  OptReplay.advanceRup certDb 54597 [(6200,145), (6018,225), (41281,158), (14073,238), (5820,512)] (by decide +kernel)
private theorem r54598 : OptReplay.Span certDb 54598 54599 :=
  OptReplay.advanceRup certDb 54598 [(28574,321), (23661,257), (36761,305), (54596,281), (49275,206), (50224,199), (54563,150), (54597,177), (45001,215), (41495,143), (52059,175), (14073,238), (50222,223), (39429,240), (5351,159), (54577,152), (41281,144), (6204,161), (854,137), (41297,512)] (by decide +kernel)
private theorem r54599 : OptReplay.Span certDb 54599 54600 :=
  OptReplay.advanceRup certDb 54599 [(52059,175), (23661,257), (7391,168), (54598,224), (909,161), (6020,137), (41297,512)] (by decide +kernel)
private theorem r54600 : OptReplay.Span certDb 54600 54601 :=
  OptReplay.advanceRup certDb 54600 [(28574,321), (54586,327), (50224,199), (7409,192), (45001,215), (41495,143), (54596,281), (23661,257), (36761,305), (54593,129), (41299,262), (24342,303), (32340,375), (54592,287), (34709,366), (32314,295), (4182,359), (54599,296), (24306,272), (54591,177), (4906,265), (5058,313), (7360,136), (54589,144), (48895,512)] (by decide +kernel)
private theorem r54601 : OptReplay.Span certDb 54601 54602 :=
  OptReplay.advanceRup certDb 54601 [(628,311), (583,351), (44865,303), (41271,176), (7475,286), (7487,294), (19516,375), (5102,263), (41299,128), (997,145), (5769,241), (41281,158), (7439,246), (5626,512)] (by decide +kernel)
private theorem r54602 : OptReplay.Span certDb 54602 54603 :=
  OptReplay.advanceRup certDb 54602 [(49275,206), (5760,241), (984,153), (7439,246), (7377,158), (5326,512)] (by decide +kernel)
private theorem r54603 : OptReplay.Span certDb 54603 54604 :=
  OptReplay.advanceRup certDb 54603 [(494,369), (23661,257), (36761,305), (54596,281), (54586,327), (49275,206), (54563,150), (28574,321), (50224,199), (7409,192), (54601,335), (45001,215), (41495,143), (52059,175), (54600,200), (54588,287), (7469,350), (7475,310), (4747,295), (26605,303), (52770,375), (54602,177), (17539,137), (7360,264), (4906,273), (52866,297), (7391,168), (41297,160), (40368,240), (5764,512)] (by decide +kernel)
private theorem r54604 : OptReplay.Span certDb 54604 54605 :=
  OptReplay.advanceRup certDb 54604 [(7475,310), (4222,367), (40762,263), (44600,383), (36789,512)] (by decide +kernel)
private theorem r54605 : OptReplay.Span certDb 54605 54606 :=
  OptReplay.advanceRup certDb 54605 [(939,217), (52761,512)] (by decide +kernel)
private theorem r54606 : OptReplay.Span certDb 54606 54607 :=
  OptReplay.advanceRup certDb 54606 [(28574,321), (54586,327), (50224,199), (7409,192), (54563,150), (49275,206), (54596,281), (23661,257), (36761,305), (494,369), (616,329), (54601,335), (54603,270), (26876,375), (26875,303), (54604,286), (25330,311), (54501,263), (39095,383), (41271,176), (41299,128), (36740,359), (54605,201), (910,225), (5769,241), (48642,247), (7439,512)] (by decide +kernel)
private theorem r54607 : OptReplay.Span certDb 54607 54608 :=
  OptReplay.advanceRup certDb 54607 [(23657,358), (28574,321), (54586,327), (50224,199), (7409,192), (54343,169), (996,161), (52059,175), (52054,166), (494,369), (33500,303), (593,351), (39095,383), (3815,375), (4553,295), (7391,296), (7439,246), (24306,272), (759,239), (5330,191), (5058,313), (14055,248), (14040,216), (41930,512)] (by decide +kernel)
private theorem r54608 : OptReplay.Span certDb 54608 54609 :=
  OptReplay.advanceRup certDb 54608 [(23661,257), (41299,128), (28574,321), (54586,327), (50224,199), (7409,192), (5769,241), (54343,169), (38537,153), (996,161), (997,145), (54563,150), (45001,215), (41495,143), (52059,175), (49275,206), (54596,281), (25243,289), (494,369), (54607,287), (7377,158), (5820,239), (5626,247), (7439,374), (32522,367), (18446,303), (43590,295), (54531,232), (7391,296), (48556,137), (24306,272), (41298,264), (4906,512)] (by decide +kernel)
private theorem r54609 : OptReplay.Span certDb 54609 54610 :=
  OptReplay.advanceRup certDb 54609 [(18446,303), (3814,295), (7457,512)] (by decide +kernel)
private theorem r54610 : OptReplay.Span certDb 54610 54611 :=
  OptReplay.advanceRup certDb 54610 [(54606,318), (28574,321), (54586,327), (50224,199), (7409,192), (54563,150), (23661,257), (36761,305), (494,369), (616,329), (41299,128), (54605,201), (54608,271), (54609,375), (7468,366), (39037,335), (4199,351), (54594,287), (7469,512)] (by decide +kernel)
private theorem r54611 : OptReplay.Span certDb 54611 54612 :=
  OptReplay.advanceRup certDb 54611 [(54596,281), (5769,241), (38537,153), (54343,169), (7377,158), (7391,296), (5820,239), (24306,272), (7435,232), (4906,265), (48556,137), (7360,512)] (by decide +kernel)
private theorem r54612 : OptReplay.Span certDb 54612 54613 :=
  OptReplay.advanceRup certDb 54612 [(47776,217), (5504,161), (5505,153), (54541,190), (7377,158), (6160,512)] (by decide +kernel)
private theorem r54613 : OptReplay.Span certDb 54613 54614 :=
  OptReplay.advanceRup certDb 54613 [(54563,150), (45001,215), (41495,143), (52054,166), (49275,206), (54596,281), (494,369), (28574,321), (24306,272), (4906,265), (5058,313), (7360,136), (50131,248), (54612,233), (7435,238), (5351,159), (35864,144), (7377,152), (1040,512)] (by decide +kernel)
private theorem r54614 : OptReplay.Span certDb 54614 54615 :=
  OptReplay.advanceRup certDb 54614 [(54563,150), (45001,215), (41495,143), (52059,175), (49275,206), (54596,281), (23661,257), (54611,129), (54613,297), (7391,168), (5918,233), (1020,161), (6018,225), (971,209), (6091,217), (7435,238), (5351,159), (7377,152), (41297,136), (45603,240), (40226,512)] (by decide +kernel)
private theorem r54615 : OptReplay.Span certDb 54615 54616 :=
  OptReplay.advanceRup certDb 54615 [(61,481), (52012,416), (40443,388), (7430,484), (362,393), (52071,429), (45717,469), (43612,397), (7359,512)] (by decide +kernel)
private theorem r54616 : OptReplay.Span certDb 54616 54617 :=
  OptReplay.advanceRup certDb 54616 [(7319,322), (53950,18), (53949,371), (7342,114), (31072,306), (50041,75), (37926,299), (7324,330), (37922,512)] (by decide +kernel)
private theorem r54617 : OptReplay.Span certDb 54617 54618 :=
  OptReplay.advanceRup certDb 54617 [(53949,371), (7342,114), (53951,18), (50041,75), (1123,107), (7324,330), (42073,512)] (by decide +kernel)
private theorem r54618 : OptReplay.Span certDb 54618 54619 :=
  OptReplay.advanceRup certDb 54618 [(37808,3), (46560,15), (53951,18), (52250,123), (6618,99), (7345,378), (7270,26), (52240,512)] (by decide +kernel)
private theorem r54619 : OptReplay.Span certDb 54619 54620 :=
  OptReplay.advanceRup certDb 54619 [(43463,123), (48330,51), (53958,267), (7345,378), (7312,306), (45554,512)] (by decide +kernel)
private theorem r54620 : OptReplay.Span certDb 54620 54621 :=
  OptReplay.advanceRup certDb 54620 [(43511,363), (3501,291), (7339,106), (7296,34), (48855,512)] (by decide +kernel)
private theorem r54621 : OptReplay.Span certDb 54621 54622 :=
  OptReplay.advanceRup certDb 54621 [(37808,3), (7300,94), (54618,370), (54619,19), (54620,379), (7345,122), (43423,91), (26333,107), (52203,35), (13969,314), (7339,362), (7296,290), (45633,283), (31825,512)] (by decide +kernel)
private theorem r54622 : OptReplay.Span certDb 54622 54623 :=
  OptReplay.advanceRup certDb 54622 [(37808,3), (43463,19), (43423,91), (52203,35), (44181,378), (7296,290), (3501,512)] (by decide +kernel)
private theorem r54623 : OptReplay.Span certDb 54623 54624 :=
  OptReplay.advanceRup certDb 54623 [(7300,94), (3776,375), (36020,383), (24342,303), (54616,66), (54617,323), (54621,115), (7342,370), (54622,123), (50455,35), (7345,378), (7296,290), (3501,512)] (by decide +kernel)
private theorem r54624 : OptReplay.Span certDb 54624 54625 :=
  OptReplay.advanceRup certDb 54624 [(50455,35), (7329,90), (7345,378), (44496,107), (43511,363), (7339,512)] (by decide +kernel)
private theorem r54625 : OptReplay.Span certDb 54625 54626 :=
  OptReplay.advanceRup certDb 54625 [(37808,3), (3776,375), (36020,383), (7342,370), (54624,122), (43463,19), (52202,43), (43423,91), (52203,35), (45596,50), (44181,378), (35076,107), (43511,363), (7339,512)] (by decide +kernel)
private theorem r54626 : OptReplay.Span certDb 54626 54627 :=
  OptReplay.advanceRup certDb 54626 [(37808,3), (43463,19), (26333,107), (52203,35), (7339,362), (7296,290), (476,275), (38290,512)] (by decide +kernel)
private theorem r54627 : OptReplay.Span certDb 54627 54628 :=
  OptReplay.advanceRup certDb 54627 [(37808,3), (54626,123), (7345,378), (43511,363), (7339,106), (48855,35), (1118,99), (35073,51), (7296,290), (7312,306), (31812,512)] (by decide +kernel)
private theorem r54628 : OptReplay.Span certDb 54628 54629 :=
  OptReplay.advanceRup certDb 54628 [(37808,3), (1118,99), (35073,51), (21514,91), (45049,75), (7312,306), (7324,330), (708,315), (31687,274), (13969,322), (5238,512)] (by decide +kernel)
private theorem r54629 : OptReplay.Span certDb 54629 54630 :=
  OptReplay.advanceRup certDb 54629 [(7296,290), (54628,107), (7339,362), (416,315), (38040,307), (52905,90), (7312,50), (45702,512)] (by decide +kernel)
private theorem r54630 : OptReplay.Span certDb 54630 54631 :=
  OptReplay.advanceRup certDb 54630 [(54627,371), (37808,3), (7300,94), (46560,15), (7345,378), (54629,34), (41463,19), (48810,75), (48855,107), (13954,266), (7324,330), (7339,362), (45008,322), (49381,346), (4377,512)] (by decide +kernel)
private theorem r54631 : OptReplay.Span certDb 54631 54632 :=
  OptReplay.advanceRup certDb 54631 [(7300,94), (46560,15), (36020,383), (37808,3), (54625,114), (54627,371), (54630,122), (43463,19), (53897,27), (26333,107), (52203,35), (13954,266), (52553,75), (7339,362), (7296,290), (30087,306), (614,347), (7324,330), (24265,512)] (by decide +kernel)
private theorem r54632 : OptReplay.Span certDb 54632 54633 :=
  OptReplay.advanceRup certDb 54632 [(50041,75), (31447,35), (23356,59), (48330,51), (7324,330), (7298,90), (42073,106), (21514,512)] (by decide +kernel)
private theorem r54633 : OptReplay.Span certDb 54633 54634 :=
  OptReplay.advanceRup certDb 54633 [(7296,290), (49101,42), (3487,379), (20473,363), (52781,98), (7345,122), (7339,106), (35862,512)] (by decide +kernel)
private theorem r54634 : OptReplay.Span certDb 54634 54635 :=
  OptReplay.advanceRup certDb 54634 [(3776,375), (36020,383), (54623,259), (21378,384), (54631,67), (7319,322), (13944,18), (54632,115), (7342,370), (54633,34), (23190,509), (52760,504), (54615,512)] (by decide +kernel)
private theorem r54635 : OptReplay.Span certDb 54635 54636 :=
  OptReplay.advanceRup certDb 54635 [(483,307), (414,379), (7312,50), (7345,122), (53997,458), (35076,107), (43000,91), (39795,27), (49159,99), (50513,3), (1189,43), (50569,19), (50767,512)] (by decide +kernel)
private theorem r54636 : OptReplay.Span certDb 54636 54637 :=
  OptReplay.advanceRup certDb 54636 [(7319,322), (649,259), (645,331), (7324,74), (54635,371), (7342,114), (50041,19), (7269,2), (52244,123), (7345,378), (50261,291), (52245,106), (7296,34), (39267,512)] (by decide +kernel)
private theorem r54637 : OptReplay.Span certDb 54637 54638 :=
  OptReplay.advanceRup certDb 54637 [(37808,3), (645,331), (7324,74), (45049,107), (23550,51), (49198,512)] (by decide +kernel)
private theorem r54638 : OptReplay.Span certDb 54638 54639 :=
  OptReplay.advanceRup certDb 54638 [(37808,3), (1158,91), (23550,51), (48810,35), (13969,314), (7312,306), (7296,290), (708,512)] (by decide +kernel)
private theorem r54639 : OptReplay.Span certDb 54639 54640 :=
  OptReplay.advanceRup certDb 54639 [(646,307), (7339,362), (3967,371), (38407,267), (13954,512)] (by decide +kernel)
private theorem r54640 : OptReplay.Span certDb 54640 54641 :=
  OptReplay.advanceRup certDb 54640 [(37808,3), (7300,94), (46560,15), (54638,75), (7324,330), (646,307), (7312,50), (54639,106), (6828,35), (45702,91), (38958,512)] (by decide +kernel)
private theorem r54641 : OptReplay.Span certDb 54641 54642 :=
  OptReplay.advanceRup certDb 54641 [(35810,39), (54637,323), (54640,18), (43463,123), (48330,51), (7345,378), (7312,306), (24023,512)] (by decide +kernel)
private theorem r54642 : OptReplay.Span certDb 54642 54643 :=
  OptReplay.advanceRup certDb 54642 [(46591,87), (35810,39), (7300,94), (46560,15), (3776,375), (36020,383), (36761,305), (438,377), (54634,338), (54636,66), (37808,3), (54641,115), (7342,370), (483,307), (414,379), (54624,122), (480,347), (21379,432), (7312,50), (42714,504), (43463,19), (52203,35), (35076,107), (24093,275), (7339,362), (53940,400), (48593,259), (1748,385), (21378,512)] (by decide +kernel)
private theorem r54643 : OptReplay.Span certDb 54643 54644 :=
  OptReplay.advanceRup certDb 54643 [(42993,123), (1100,115), (1177,75), (51163,67), (7345,378), (7342,370), (7324,330), (7319,322), (3481,512)] (by decide +kernel)
private theorem r54644 : OptReplay.Span certDb 54644 54645 :=
  OptReplay.advanceRup certDb 54644 [(483,371), (646,331), (7342,114), (7324,74), (26022,512)] (by decide +kernel)
private theorem r54645 : OptReplay.Span certDb 54645 54646 :=
  OptReplay.advanceRup certDb 54645 [(1063,123), (26022,75), (7345,378), (7324,330), (42451,371), (37338,259), (44553,363), (13944,66), (7339,106), (6585,512)] (by decide +kernel)
private theorem r54646 : OptReplay.Span certDb 54646 54647 :=
  OptReplay.advanceRup certDb 54646 [(45001,215), (1246,188), (53956,79), (35810,39), (52295,253), (49955,7), (3776,375), (4746,351), (4221,367), (36020,383), (4960,295), (4961,287), (24342,303), (52059,175), (49275,206), (46591,87), (44785,212), (1133,55), (1052,127), (40536,221), (35269,157), (50877,149), (835,181), (8894,204), (8877,132), (5660,229), (8568,141), (54642,82), (54643,51), (7312,306), (54644,339), (42990,19), (54645,115), (7342,370), (31812,291), (7296,34), (49862,123), (7345,378), (49133,11), (43511,363), (35372,259), (3490,315), (7279,106), (13979,42), (13944,66), (6830,512)] (by decide +kernel)
private theorem r54647 : OptReplay.Span certDb 54647 54648 :=
  OptReplay.advanceRup certDb 54647 [(31812,291), (7296,34), (49862,123), (7345,378), (43511,363), (45554,266), (35372,259), (3490,315), (7339,106), (13979,42), (32584,331), (1120,75), (7324,512)] (by decide +kernel)
private theorem r54648 : OptReplay.Span certDb 54648 54649 :=
  OptReplay.advanceRup certDb 54648 [(54643,51), (7312,306), (54647,371), (7342,114), (1063,123), (38485,91), (26022,75), (7345,378), (7324,330), (41782,315), (44553,363), (7339,106), (13979,42), (6586,59), (37899,512)] (by decide +kernel)
private theorem r54649 : OptReplay.Span certDb 54649 54650 :=
  OptReplay.advanceRup certDb 54649 [(48855,35), (21514,91), (36817,99), (7296,290), (41898,19), (34917,339), (54628,67), (38427,283), (7269,2), (7298,58), (7291,26), (6840,512)] (by decide +kernel)
private theorem r54650 : OptReplay.Span certDb 54650 54651 :=
  OptReplay.advanceRup certDb 54650 [(7345,378), (54649,107), (7339,362), (41781,339), (38040,291), (44553,331), (20058,283), (7296,34), (7324,74), (7291,26), (6666,512)] (by decide +kernel)
private theorem r54651 : OptReplay.Span certDb 54651 54652 :=
  OptReplay.advanceRup certDb 54651 [(7300,94), (46560,15), (53944,259), (54650,122), (1061,99), (52242,27), (26333,107), (41795,35), (52249,19), (7291,282), (7296,290), (13954,266), (5308,512)] (by decide +kernel)
private theorem r54652 : OptReplay.Span certDb 54652 54653 :=
  OptReplay.advanceRup certDb 54652 [(31812,291), (7296,34), (31447,19), (48855,107), (7339,362), (53945,259), (42336,282), (44589,512)] (by decide +kernel)
private theorem r54653 : OptReplay.Span certDb 54653 54654 :=
  OptReplay.advanceRup certDb 54653 [(7339,362), (13954,266), (38040,379), (4420,275), (20277,283), (24265,331), (48399,339), (32078,512)] (by decide +kernel)
private theorem r54654 : OptReplay.Span certDb 54654 54655 :=
  OptReplay.advanceRup certDb 54654 [(7300,94), (46560,15), (54652,371), (53944,259), (54651,50), (48330,19), (1102,35), (1095,99), (7296,290), (48192,347), (54653,106), (26333,123), (43515,67), (35078,59), (7345,378), (32039,27), (3608,283), (7291,512)] (by decide +kernel)
private theorem r54655 : OptReplay.Span certDb 54655 54656 :=
  OptReplay.advanceRup certDb 54655 [(54654,115), (7342,370), (31812,291), (7296,34), (50455,122), (50454,3), (52203,18), (43463,67), (23190,509), (7319,322), (52760,504), (53949,259), (21378,384), (52012,416), (66,465), (61,481), (33529,449), (37474,489), (27460,400), (7419,468), (7430,484), (7434,492), (35702,473), (41778,405), (28557,477), (7426,512)] (by decide +kernel)
private theorem r54656 : OptReplay.Span certDb 54656 54657 :=
  OptReplay.advanceRup certDb 54656 [(50455,122), (50454,3), (1214,43), (1141,99), (47164,74), (35076,107), (39795,27), (52203,18), (7168,67), (7339,362), (50569,459), (7319,322), (31785,379), (527,331), (25081,512)] (by decide +kernel)
private theorem r54657 : OptReplay.Span certDb 54657 54658 :=
  OptReplay.advanceRup certDb 54657 [(7342,370), (49101,42), (7217,67), (7319,322), (54636,339), (54633,512)] (by decide +kernel)
private theorem r54658 : OptReplay.Span certDb 54658 54659 :=
  OptReplay.advanceRup certDb 54658 [(7319,322), (7269,2), (3487,379), (52235,123), (7345,512)] (by decide +kernel)
private theorem r54659 : OptReplay.Span certDb 54659 54660 :=
  OptReplay.advanceRup certDb 54659 [(7342,370), (7312,50), (36761,305), (21379,432), (7300,94), (46560,15), (438,377), (616,329), (21378,384), (54656,35), (7296,290), (33400,315), (54657,19), (54658,66), (54624,122), (43423,91), (53897,27), (35076,107), (13969,322), (7291,282), (7339,362), (23801,339), (52905,512)] (by decide +kernel)
private theorem r54660 : OptReplay.Span certDb 54660 54661 :=
  OptReplay.advanceRup certDb 54660 [(7312,50), (7342,370), (54659,258), (53949,323), (7319,66), (37808,3), (54624,122), (43423,91), (53897,27), (35076,107), (43463,19), (52203,35), (13969,314), (7291,282), (7339,362), (44588,512)] (by decide +kernel)
private theorem r54661 : OptReplay.Span certDb 54661 54662 :=
  OptReplay.advanceRup certDb 54661 [(1102,35), (48330,19), (37808,3), (45702,91), (23550,75), (38958,107), (7324,330), (7339,362), (54639,339), (25700,283), (4399,259), (30087,267), (42336,371), (13954,512)] (by decide +kernel)
private theorem r54662 : OptReplay.Span certDb 54662 54663 :=
  OptReplay.advanceRup certDb 54662 [(1264,244), (45001,215), (1246,188), (53956,79), (49275,206), (53939,22), (35810,39), (7300,94), (46560,15), (3776,375), (4746,351), (4221,367), (36020,383), (4960,295), (4961,287), (24342,303), (52059,175), (438,377), (54646,31), (1237,156), (43539,149), (35269,86), (35877,55), (934,221), (5690,213), (5652,237), (5669,229), (1053,127), (54648,83), (54655,307), (7312,50), (54660,114), (48330,19), (1102,35), (7296,290), (54661,67), (7319,322), (54636,339), (7269,2), (20473,363), (53988,123), (7339,106), (7345,378), (35078,59), (45604,283), (32039,27), (7291,512)] (by decide +kernel)
private theorem r54663 : OptReplay.Span certDb 54663 54664 :=
  OptReplay.advanceRup certDb 54663 [(28574,321), (54586,327), (50224,199), (7409,192), (23661,257), (36761,305), (41271,176), (24342,303), (4961,287), (4960,295), (4221,367), (4746,351), (54614,270), (23657,358), (3776,375), (44712,335), (54563,150), (52059,175), (49275,206), (45001,215), (54596,281), (25243,289), (494,369), (438,377), (616,329), (7490,312), (7391,168), (54055,273), (6200,145), (5918,233), (1020,161), (6018,225), (971,209), (6091,217), (7435,238), (50219,223), (5351,159), (759,247), (764,191), (33742,231), (35876,111), (53936,119), (7377,152), (7439,240), (1264,244), (53937,102), (5557,249), (40226,137), (53938,71), (53928,63), (1246,188), (53956,79), (53939,22), (35810,39), (54662,164), (38642,31), (5701,157), (1237,512)] (by decide +kernel)
private theorem r54664 : OptReplay.Span certDb 54664 54665 :=
  OptReplay.advanceRup certDb 54664 [(54563,150), (5351,159), (7377,152), (5920,233), (1021,145), (35864,512)] (by decide +kernel)
private theorem r54665 : OptReplay.Span certDb 54665 54666 :=
  OptReplay.advanceRup certDb 54665 [(4746,351), (4221,367), (4960,295), (4961,287), (23661,257), (36761,305), (41271,176), (28574,321), (54586,327), (50224,199), (7409,192), (54563,150), (52054,166), (49275,206), (54596,281), (494,369), (54663,296), (24306,272), (4906,265), (5058,313), (54664,239), (7435,232), (5718,241), (5909,209), (52049,217), (54612,249), (7421,512)] (by decide +kernel)
private theorem r54666 : OptReplay.Span certDb 54666 54667 :=
  OptReplay.advanceRup certDb 54666 [(54606,318), (28574,321), (54586,327), (50224,199), (7409,192), (49275,206), (54596,281), (23661,257), (36761,305), (494,369), (41271,176), (54610,262), (24342,303), (4961,287), (4960,295), (4221,367), (4746,351), (54614,270), (23657,358), (3776,375), (54665,128), (5769,241), (38537,153), (7439,246), (7377,158), (5326,512)] (by decide +kernel)
private theorem r54667 : OptReplay.Span certDb 54667 54668 :=
  OptReplay.advanceRup certDb 54667 [(53988,123), (7345,378), (45604,283), (7291,26), (32039,58), (1208,512)] (by decide +kernel)
private theorem r54668 : OptReplay.Span certDb 54668 54669 :=
  OptReplay.advanceRup certDb 54668 [(7291,26), (52884,363), (32039,58), (47559,74), (7339,106), (6820,512)] (by decide +kernel)
private theorem r54669 : OptReplay.Span certDb 54669 54670 :=
  OptReplay.advanceRup certDb 54669 [(7319,322), (7269,2), (54668,282), (45604,379), (5242,275), (7345,122), (26333,107), (7339,362), (53943,512)] (by decide +kernel)
private theorem r54670 : OptReplay.Span certDb 54670 54671 :=
  OptReplay.advanceRup certDb 54670 [(23561,338), (34781,379), (47018,275), (32720,362), (7345,122), (53943,106), (26333,512)] (by decide +kernel)
private theorem r54671 : OptReplay.Span certDb 54671 54672 :=
  OptReplay.advanceRup certDb 54671 [(7469,270), (54669,66), (37808,3), (7267,258), (25125,267), (54670,283), (7291,26), (53897,123), (7345,378), (3501,371), (35878,307), (48378,274), (52238,51), (46509,106), (37735,323), (3604,315), (21514,91), (13969,512)] (by decide +kernel)
private theorem r54672 : OptReplay.Span certDb 54672 54673 :=
  OptReplay.advanceRup certDb 54672 [(7300,94), (46560,15), (7507,358), (7296,290), (54671,18), (48709,3), (50041,75), (49101,42), (7267,258), (7324,330), (32756,107), (40742,512)] (by decide +kernel)
private theorem r54673 : OptReplay.Span certDb 54673 54674 :=
  OptReplay.advanceRup certDb 54673 [(7300,94), (46560,15), (7469,270), (54672,34), (31447,19), (48855,107), (7339,362), (41795,123), (7345,378), (43511,371), (46509,266), (52245,339), (3530,259), (30087,306), (38409,283), (7267,2), (7291,26), (38690,74), (7194,512)] (by decide +kernel)
private theorem r54674 : OptReplay.Span certDb 54674 54675 :=
  OptReplay.advanceRup certDb 54674 [(50455,122), (50454,3), (47162,43), (7267,258), (52203,18), (50768,323), (43463,67), (7319,512)] (by decide +kernel)
private theorem r54675 : OptReplay.Span certDb 54675 54676 :=
  OptReplay.advanceRup certDb 54675 [(48709,3), (49101,42), (46099,11), (7267,258), (52781,98), (3501,379), (44670,323), (32611,90), (7345,122), (7319,66), (6390,512)] (by decide +kernel)
private theorem r54676 : OptReplay.Span certDb 54676 54677 :=
  OptReplay.advanceRup certDb 54676 [(7300,94), (46560,15), (54673,115), (7342,370), (54674,35), (7296,290), (54675,19), (54658,66), (37808,3), (54624,122), (47093,50), (7267,258), (52202,43), (35076,107), (52234,11), (47679,512)] (by decide +kernel)
private theorem r54677 : OptReplay.Span certDb 54677 54678 :=
  OptReplay.advanceRup certDb 54677 [(7342,370), (54643,51), (7296,290), (7297,98), (54675,19), (48412,3), (42337,10), (7267,258), (46240,43), (28439,67), (50768,323), (7319,512)] (by decide +kernel)
private theorem r54678 : OptReplay.Span certDb 54678 54679 :=
  OptReplay.advanceRup certDb 54678 [(7342,370), (54677,34), (43126,19), (48808,3), (49862,123), (7267,258), (7345,378), (34781,283), (53965,42), (3489,323), (7291,26), (34942,11), (42335,67), (7319,512)] (by decide +kernel)
private theorem r54679 : OptReplay.Span certDb 54679 54680 :=
  OptReplay.advanceRup certDb 54679 [(7300,94), (46560,15), (52059,175), (45001,215), (1237,156), (35269,86), (1053,127), (54676,82), (54678,114), (1063,123), (41926,3), (38485,91), (26022,75), (7345,378), (7267,258), (7324,330), (34781,283), (3558,347), (3594,267), (7291,26), (16572,10), (37706,512)] (by decide +kernel)
private theorem r54680 : OptReplay.Span certDb 54680 54681 :=
  OptReplay.advanceRup certDb 54680 [(1063,123), (1101,19), (38485,91), (26022,75), (7345,378), (7324,330), (42451,371), (427,299), (35807,274), (36522,315), (690,323), (3529,363), (31823,42), (7319,66), (13969,34), (46240,11), (42335,512)] (by decide +kernel)
private theorem r54681 : OptReplay.Span certDb 54681 54682 :=
  OptReplay.advanceRup certDb 54681 [(427,299), (35807,274), (36522,315), (690,323), (3529,363), (31823,42), (13969,34), (7339,106), (6600,512)] (by decide +kernel)
private theorem r54682 : OptReplay.Span certDb 54682 54683 :=
  OptReplay.advanceRup certDb 54682 [(424,339), (427,299), (7324,74), (7491,306), (50041,19), (48810,35), (35878,291), (7296,512)] (by decide +kernel)
private theorem r54683 : OptReplay.Span certDb 54683 54684 :=
  OptReplay.advanceRup certDb 54683 [(7300,94), (7345,378), (54620,371), (54682,330), (35807,274), (54681,90), (690,323), (3529,363), (25633,35), (7319,66), (7339,106), (44496,512)] (by decide +kernel)
private theorem r54684 : OptReplay.Span certDb 54684 54685 :=
  OptReplay.advanceRup certDb 54684 [(7300,94), (46560,15), (7267,258), (54680,83), (54683,122), (52242,27), (27817,91), (52250,370), (52553,75), (7280,10), (52234,512)] (by decide +kernel)
private theorem r54685 : OptReplay.Span certDb 54685 54686 :=
  OptReplay.advanceRup certDb 54685 [(26333,107), (52250,370), (7339,362), (3977,512)] (by decide +kernel)
private theorem r54686 : OptReplay.Span certDb 54686 54687 :=
  OptReplay.advanceRup certDb 54686 [(7319,322), (53970,275), (54685,123), (7345,378), (44533,363), (48378,291), (7339,106), (7296,34), (48855,512)] (by decide +kernel)
private theorem r54687 : OptReplay.Span certDb 54687 54688 :=
  OptReplay.advanceRup certDb 54687 [(46591,87), (7300,94), (46560,15), (54684,2), (37808,67), (48709,19), (41926,83), (7319,322), (53970,275), (54686,259), (52247,122), (26333,107), (6359,35), (7339,362), (7296,290), (53943,512)] (by decide +kernel)
private theorem r54688 : OptReplay.Span certDb 54688 54689 :=
  OptReplay.advanceRup certDb 54688 [(7267,2), (37808,67), (48709,19), (52235,123), (13944,338), (7345,378), (414,512)] (by decide +kernel)
private theorem r54689 : OptReplay.Span certDb 54689 54690 :=
  OptReplay.advanceRup certDb 54689 [(3489,323), (3501,291), (43511,363), (7319,66), (35766,267), (7296,34), (7339,106), (37808,3), (47690,42), (6830,512)] (by decide +kernel)
private theorem r54690 : OptReplay.Span certDb 54690 54691 :=
  OptReplay.advanceRup certDb 54690 [(52235,3), (31433,83), (52202,43), (54674,35), (7268,512)] (by decide +kernel)
private theorem r54691 : OptReplay.Span certDb 54691 54692 :=
  OptReplay.advanceRup certDb 54691 [(28574,321), (54586,327), (50224,199), (7409,192), (54563,150), (52059,175), (49275,206), (45001,215), (54596,281), (23661,257), (494,369), (616,329), (54606,318), (54666,310), (38458,287), (632,303), (628,335), (52770,375), (4220,367), (696,295), (4956,263), (4743,351), (23554,383), (7469,270), (41299,128), (54610,177), (997,145), (910,225), (53923,233), (41589,201), (7435,238), (48723,223), (5351,159), (759,247), (764,191), (33742,231), (35876,111), (53936,119), (53937,102), (1264,244), (53938,71), (53928,63), (49955,7), (1246,188), (53956,79), (53939,22), (35810,39), (7300,94), (46560,15), (7271,46), (54679,30), (46591,87), (1052,127), (54687,115), (7342,370), (54688,258), (54689,379), (7345,122), (52235,3), (52234,11), (54690,67), (7319,322), (53946,19), (54485,83), (7269,512)] (by decide +kernel)
private theorem r54692 : OptReplay.Span certDb 54692 54693 :=
  OptReplay.advanceRup certDb 54692 [(28574,321), (54586,327), (50224,199), (7409,192), (49275,206), (54596,281), (23661,257), (36761,305), (494,369), (616,329), (54691,278), (635,263), (633,311), (24881,375), (41299,128), (41271,176), (5769,241), (38537,153), (54605,201), (7439,246), (5326,159), (7377,286), (4943,335), (54595,512)] (by decide +kernel)
private theorem r54693 : OptReplay.Span certDb 54693 54694 :=
  OptReplay.advanceRup certDb 54693 [(54692,184), (28574,321), (54586,327), (50224,199), (7409,192), (23661,257), (36761,305), (41271,176), (40626,248), (44778,129), (41299,262), (24342,303), (635,279), (36020,383), (54665,319), (7497,366), (7475,286), (34710,271), (4216,335), (54592,512)] (by decide +kernel)
private theorem r54694 : OptReplay.Span certDb 54694 54695 :=
  OptReplay.advanceRup certDb 54694 [(6177,201), (40626,248), (54590,512)] (by decide +kernel)
private theorem r54695 : OptReplay.Span certDb 54695 54696 :=
  OptReplay.advanceRup certDb 54695 [(49380,136), (53884,512)] (by decide +kernel)
private theorem r54696 : OptReplay.Span certDb 54696 54697 :=
  OptReplay.advanceRup certDb 54696 [(49275,206), (21807,241), (21745,153), (7439,246), (7377,158), (5326,512)] (by decide +kernel)
private theorem r54697 : OptReplay.Span certDb 54697 54698 :=
  OptReplay.advanceRup certDb 54697 [(52770,375), (994,161), (45001,215), (41495,143), (52059,175), (494,369), (40762,271), (4965,287), (4963,295), (54696,137), (7360,264), (41297,296), (42882,312), (4924,512)] (by decide +kernel)
private theorem r54698 : OptReplay.Span certDb 54698 54699 :=
  OptReplay.advanceRup certDb 54698 [(54586,327), (54596,281), (25243,289), (616,329), (28574,321), (7503,352), (23661,257), (45001,215), (50224,199), (52059,175), (41495,143), (7409,192), (54692,184), (942,217), (994,161), (882,233), (54693,310), (632,303), (628,335), (54697,263), (41299,128), (910,225), (38842,240), (21598,137), (43728,200), (39420,169), (7391,296), (24306,272), (4906,265), (7360,270), (41298,294), (25330,287), (32388,512)] (by decide +kernel)
private theorem r54699 : OptReplay.Span certDb 54699 54700 :=
  OptReplay.advanceRup certDb 54699 [(7443,382), (40626,177), (384,351), (41271,310), (628,335), (38477,270), (44600,512)] (by decide +kernel)
private theorem r54700 : OptReplay.Span certDb 54700 54701 :=
  OptReplay.advanceRup certDb 54700 [(4965,287), (4527,359), (41096,512)] (by decide +kernel)
private theorem r54701 : OptReplay.Span certDb 54701 54702 :=
  OptReplay.advanceRup certDb 54701 [(54700,311), (635,279), (882,233), (7475,318), (41096,358), (4221,367), (3776,375), (4523,335), (7435,238), (7439,246), (7416,206), (45880,512)] (by decide +kernel)
private theorem r54702 : OptReplay.Span certDb 54702 54703 :=
  OptReplay.advanceRup certDb 54702 [(994,161), (54699,248), (49380,136), (5548,201), (5483,241), (5521,225), (54695,176), (21598,129), (41299,262), (54700,311), (54701,286), (3820,375), (4944,335), (555,359), (7439,246), (7416,206), (43519,158), (46163,231), (5625,167), (41278,512)] (by decide +kernel)
private theorem r54703 : OptReplay.Span certDb 54703 54704 :=
  OptReplay.advanceRup certDb 54703 [(1013,145), (39807,209), (44778,129), (7349,512)] (by decide +kernel)
private theorem r54704 : OptReplay.Span certDb 54704 54705 :=
  OptReplay.advanceRup certDb 54704 [(41271,176), (1011,161), (7421,216), (7439,246), (6085,201), (48642,151), (47501,167), (7416,206), (40803,158), (41278,230), (890,512)] (by decide +kernel)
private theorem r54705 : OptReplay.Span certDb 54705 54706 :=
  OptReplay.advanceRup certDb 54705 [(40388,143), (888,231), (40420,167), (7360,264), (41292,174), (41279,158), (4906,273), (6162,151), (7370,512)] (by decide +kernel)
private theorem r54706 : OptReplay.Span certDb 54706 54707 :=
  OptReplay.advanceRup certDb 54706 [(1106,79), (44587,55), (37795,31), (49472,127), (46560,15), (48310,22), (45861,87), (23547,63), (47556,512)] (by decide +kernel)
private theorem r54707 : OptReplay.Span certDb 54707 54708 :=
  OptReplay.advanceRup certDb 54707 [(37795,31), (1106,79), (1249,204), (54706,95), (7282,14), (33056,62), (47291,512)] (by decide +kernel)
private theorem r54708 : OptReplay.Span certDb 54708 54709 :=
  OptReplay.advanceRup certDb 54708 [(899,157), (5969,213), (54514,87), (1252,512)] (by decide +kernel)
private theorem r54709 : OptReplay.Span certDb 54709 54710 :=
  OptReplay.advanceRup certDb 54709 [(54707,103), (1258,228), (7299,54), (39402,6), (36206,94), (50309,31), (54708,205), (1249,78), (52687,23), (37514,87), (54515,512)] (by decide +kernel)
private theorem r54710 : OptReplay.Span certDb 54710 54711 :=
  OptReplay.advanceRup certDb 54710 [(54709,118), (47013,63), (40106,23), (33494,31), (32738,87), (7300,94), (7288,54), (52841,512)] (by decide +kernel)
private theorem r54711 : OptReplay.Span certDb 54711 54712 :=
  OptReplay.advanceRup certDb 54711 [(41267,246), (48310,103), (34619,87), (1047,127), (24854,6), (1258,228), (6531,47), (17530,512)] (by decide +kernel)
private theorem r54712 : OptReplay.Span certDb 54712 54713 :=
  OptReplay.advanceRup certDb 54712 [(1261,236), (1240,164), (41267,246), (38649,31), (40106,23), (54711,95), (1255,220), (48819,7), (31952,78), (7272,86), (37002,512)] (by decide +kernel)
private theorem r54713 : OptReplay.Span certDb 54713 54714 :=
  OptReplay.advanceRup certDb 54713 [(36206,7), (1255,220), (7300,62), (33777,205), (32408,86), (1249,78), (38607,512)] (by decide +kernel)
private theorem r54714 : OptReplay.Span certDb 54714 54715 :=
  OptReplay.advanceRup certDb 54714 [(861,239), (1261,236), (988,191), (24109,127), (35814,245), (28826,63), (1246,188), (29482,221), (782,253), (16486,512)] (by decide +kernel)
private theorem r54715 : OptReplay.Span certDb 54715 54716 :=
  OptReplay.advanceRup certDb 54715 [(41267,246), (49021,215), (41269,174), (861,239), (6044,223), (1240,164), (54710,111), (1261,236), (54712,119), (54713,94), (46560,15), (7281,22), (36034,87), (988,191), (46155,212), (54714,79), (1249,204), (17281,245), (35259,229), (5871,181), (53467,54), (53466,512)] (by decide +kernel)
private theorem r54716 : OptReplay.Span certDb 54716 54717 :=
  OptReplay.advanceRup certDb 54716 [(41267,246), (49021,215), (41269,174), (861,239), (6044,223), (1240,164), (54710,111), (54712,119), (1261,236), (54713,94), (46560,15), (7281,22), (54715,103), (7321,78), (52687,512)] (by decide +kernel)
private theorem r54717 : OptReplay.Span certDb 54717 54718 :=
  OptReplay.advanceRup certDb 54717 [(33450,62), (44248,512)] (by decide +kernel)
private theorem r54718 : OptReplay.Span certDb 54718 54719 :=
  OptReplay.advanceRup certDb 54718 [(1240,164), (6044,223), (861,239), (41267,246), (49021,215), (41269,174), (54710,111), (54712,119), (54716,30), (46591,87), (1252,212), (54717,79), (1249,204), (42894,63), (42466,512)] (by decide +kernel)
private theorem r54719 : OptReplay.Span certDb 54719 54720 :=
  OptReplay.advanceRup certDb 54719 [(5861,189), (33777,94), (1246,62), (26696,512)] (by decide +kernel)
private theorem r54720 : OptReplay.Span certDb 54720 54721 :=
  OptReplay.advanceRup certDb 54720 [(44870,63), (1147,95), (41560,512)] (by decide +kernel)
private theorem r54721 : OptReplay.Span certDb 54721 54722 :=
  OptReplay.advanceRup certDb 54721 [(50386,253), (5646,245), (5853,221), (54719,213), (7424,512)] (by decide +kernel)
private theorem r54722 : OptReplay.Span certDb 54722 54723 :=
  OptReplay.advanceRup certDb 54722 [(6044,223), (988,191), (861,239), (41267,246), (1240,164), (54718,70), (45746,7), (54720,79), (1249,204), (54721,237), (1261,110), (46559,95), (49472,127), (48859,30), (46553,55), (28772,63), (1107,103), (44284,23), (25625,87), (37373,512)] (by decide +kernel)
private theorem r54723 : OptReplay.Span certDb 54723 54724 :=
  OptReplay.advanceRup certDb 54723 [(42189,79), (1193,63), (1151,95), (1131,103), (1249,204), (1246,188), (1255,220), (1258,228), (5963,512)] (by decide +kernel)
private theorem r54724 : OptReplay.Span certDb 54724 54725 :=
  OptReplay.advanceRup certDb 54724 [(48807,7), (7272,86), (41267,246), (1246,188), (39655,30), (37949,103), (1258,228), (33412,94), (5978,173), (5436,253), (47637,119), (38291,47), (8889,512)] (by decide +kernel)
private theorem r54725 : OptReplay.Span certDb 54725 54726 :=
  OptReplay.advanceRup certDb 54725 [(42678,90), (7286,274), (690,323), (486,307), (7319,66), (7312,50), (45702,512)] (by decide +kernel)
private theorem r54726 : OptReplay.Span certDb 54726 54727 :=
  OptReplay.advanceRup certDb 54726 [(46480,11), (7278,266), (44653,50), (42251,323), (45702,67), (7319,512)] (by decide +kernel)
private theorem r54727 : OptReplay.Span certDb 54727 54728 :=
  OptReplay.advanceRup certDb 54727 [(33595,294), (39095,271), (382,359), (3313,279), (384,351), (54725,18), (54726,91), (42777,83), (7333,346), (42645,267), (50518,355), (7278,10), (7336,98), (41855,512)] (by decide +kernel)
private theorem r54728 : OptReplay.Span certDb 54728 54729 :=
  OptReplay.advanceRup certDb 54728 [(50041,75), (1105,11), (48330,51), (7324,330), (7278,266), (7312,306), (5161,512)] (by decide +kernel)
private theorem r54729 : OptReplay.Span certDb 54729 54730 :=
  OptReplay.advanceRup certDb 54729 [(39095,271), (3302,335), (3313,279), (34628,375), (384,351), (54727,371), (7342,114), (54728,19), (7286,274), (690,323), (24540,267), (7319,66), (7278,10), (37808,3), (6662,75), (53974,331), (7324,512)] (by decide +kernel)
private theorem r54730 : OptReplay.Span certDb 54730 54731 :=
  OptReplay.advanceRup certDb 54730 [(23548,306), (4874,347), (49438,355), (7333,90), (7336,98), (48414,512)] (by decide +kernel)
private theorem r54731 : OptReplay.Span certDb 54731 54732 :=
  OptReplay.advanceRup certDb 54731 [(54723,71), (48807,7), (39095,271), (382,359), (3313,279), (36020,263), (384,351), (1249,204), (46259,127), (35810,23), (7272,86), (54724,62), (37117,95), (1201,55), (1255,220), (37417,181), (39297,237), (1261,110), (37699,103), (6480,119), (47249,15), (54729,259), (7267,2), (37808,67), (48709,19), (7319,322), (7286,274), (54730,267), (7278,10), (35768,512)] (by decide +kernel)
private theorem r54732 : OptReplay.Span certDb 54732 54733 :=
  OptReplay.advanceRup certDb 54732 [(861,239), (44986,31), (6878,103), (1152,95), (45839,111), (34844,87), (1258,228), (1261,236), (19227,512)] (by decide +kernel)
private theorem r54733 : OptReplay.Span certDb 54733 54734 :=
  OptReplay.advanceRup certDb 54733 [(41374,103), (46560,15), (7267,2), (37808,67), (48709,19), (51629,83), (7319,322), (13944,338), (53970,275), (54444,114), (44207,299), (23137,371), (7305,42), (49098,11), (41371,99), (6601,107), (7278,266), (41373,379), (16569,362), (19551,512)] (by decide +kernel)
private theorem r54734 : OptReplay.Span certDb 54734 54735 :=
  OptReplay.advanceRup certDb 54734 [(7278,266), (24540,275), (569,355), (42251,371), (4411,363), (7336,98), (7342,114), (16569,106), (36817,512)] (by decide +kernel)
private theorem r54735 : OptReplay.Span certDb 54735 54736 :=
  OptReplay.advanceRup certDb 54735 [(39095,271), (7278,266), (24540,275), (51184,299), (33595,294), (3302,335), (3313,279), (34628,375), (43593,91), (38400,114), (38061,51), (20412,107), (50037,75), (7312,306), (44653,371), (16569,362), (13981,338), (48399,512)] (by decide +kernel)
private theorem r54736 : OptReplay.Span certDb 54736 54737 :=
  OptReplay.advanceRup certDb 54736 [(39095,271), (382,359), (3302,335), (3313,279), (34628,375), (7278,266), (54734,323), (7319,66), (37808,3), (54735,99), (7336,354), (38506,307), (4011,371), (29403,363), (7312,50), (7342,114), (13987,74), (23550,512)] (by decide +kernel)
private theorem r54737 : OptReplay.Span certDb 54737 54738 :=
  OptReplay.advanceRup certDb 54737 [(7305,42), (49098,82), (44209,67), (1191,75), (1181,51), (7319,322), (13981,338), (649,512)] (by decide +kernel)
private theorem r54738 : OptReplay.Span certDb 54738 54739 :=
  OptReplay.advanceRup certDb 54738 [(51184,267), (7319,322), (569,355), (35768,3), (49142,107), (40829,282), (37926,307), (7336,98), (7269,82), (40774,27), (5164,331), (21379,432), (7312,50), (1141,35), (38064,75), (46566,508), (43107,91), (1100,115), (1181,43), (34536,445), (28415,429), (1242,426), (7390,424), (27415,467), (295,457), (35842,459), (7508,512)] (by decide +kernel)
private theorem r54739 : OptReplay.Span certDb 54739 54740 :=
  OptReplay.advanceRup certDb 54739 [(382,359), (3302,335), (38466,319), (384,351), (38480,303), (34628,375), (36020,263), (54736,10), (54737,298), (54738,66), (28439,83), (41855,99), (7336,354), (569,323), (41978,371), (45061,315), (4361,363), (7342,114), (7315,58), (13987,74), (50036,512)] (by decide +kernel)
private theorem r54740 : OptReplay.Span certDb 54740 54741 :=
  OptReplay.advanceRup certDb 54740 [(1105,115), (48719,99), (54737,298), (7342,370), (7336,354), (41978,512)] (by decide +kernel)
private theorem r54741 : OptReplay.Span certDb 54741 54742 :=
  OptReplay.advanceRup certDb 54741 [(7336,354), (52781,114), (38506,307), (48330,51), (7312,512)] (by decide +kernel)
private theorem r54742 : OptReplay.Span certDb 54742 54743 :=
  OptReplay.advanceRup certDb 54742 [(988,191), (1246,188), (49464,47), (861,239), (48807,7), (33595,294), (39095,271), (382,359), (3302,335), (3313,279), (384,351), (38480,303), (34628,375), (36020,263), (1261,236), (7309,126), (873,173), (48800,87), (50068,22), (29482,221), (40106,119), (1255,94), (46560,15), (41374,103), (42406,55), (54733,258), (54739,18), (54740,11), (7278,266), (51184,299), (7305,42), (54741,98), (32611,90), (54726,371), (7342,114), (1095,51), (50041,75), (7312,306), (13981,338), (26803,346), (53624,362), (48399,512)] (by decide +kernel)
private theorem r54743 : OptReplay.Span certDb 54743 54744 :=
  OptReplay.advanceRup certDb 54743 [(33595,294), (39095,271), (382,359), (3302,335), (384,351), (38480,303), (34628,375), (54740,11), (7278,266), (51184,299), (7305,42), (54741,98), (32611,90), (54726,371), (7342,114), (1095,51), (50041,75), (7312,306), (13981,338), (26803,346), (53624,362), (48399,512)] (by decide +kernel)
private theorem r54744 : OptReplay.Span certDb 54744 54745 :=
  OptReplay.advanceRup certDb 54744 [(42337,83), (43593,91), (27854,59), (7333,346), (7315,314), (13959,306), (4876,512)] (by decide +kernel)
private theorem r54745 : OptReplay.Span certDb 54745 54746 :=
  OptReplay.advanceRup certDb 54745 [(7278,266), (51184,299), (25125,291), (751,283), (24540,275), (7305,42), (54744,99), (7336,354), (569,323), (24480,379), (29172,338), (38506,307), (7319,66), (48246,347), (7312,50), (7333,90), (45702,512)] (by decide +kernel)
private theorem r54746 : OptReplay.Span certDb 54746 54747 :=
  OptReplay.advanceRup certDb 54746 [(39095,271), (382,359), (3302,335), (38466,319), (3313,279), (384,351), (38480,303), (34628,375), (36020,263), (54743,19), (54745,10), (54737,298), (54738,66), (37808,3), (28439,83), (44209,43), (54436,91), (41855,99), (7333,346), (7336,354), (50518,371), (37929,315), (7342,114), (7315,58), (34501,512)] (by decide +kernel)
private theorem r54747 : OptReplay.Span certDb 54747 54748 :=
  OptReplay.advanceRup certDb 54747 [(52883,119), (43588,15), (37699,103), (48807,7), (23639,95), (49464,47), (39095,271), (382,359), (3313,279), (384,351), (38480,303), (34628,375), (36020,263), (1252,212), (37437,22), (34823,31), (49548,173), (23555,55), (54746,259), (7267,2), (37808,67), (48709,19), (51629,83), (7319,322), (13944,338), (606,347), (54444,114), (44207,299), (7333,90), (7305,42), (52191,512)] (by decide +kernel)
private theorem r54748 : OptReplay.Span certDb 54748 54749 :=
  OptReplay.advanceRup certDb 54748 [(37808,67), (48709,19), (7319,322), (7286,274), (54730,267), (7278,10), (35768,512)] (by decide +kernel)
private theorem r54749 : OptReplay.Span certDb 54749 54750 :=
  OptReplay.advanceRup certDb 54749 [(690,323), (24540,267), (7319,66), (7278,10), (44209,43), (6669,59), (53974,331), (7305,298), (7315,314), (21313,512)] (by decide +kernel)
private theorem r54750 : OptReplay.Span certDb 54750 54751 :=
  OptReplay.advanceRup certDb 54750 [(3313,279), (39095,271), (54705,207), (382,359), (38466,319), (384,351), (38480,303), (34628,375), (36020,263), (616,329), (41267,246), (49021,215), (48823,143), (7360,264), (4906,273), (7370,150), (861,239), (988,191), (6044,223), (54722,38), (48807,7), (54723,71), (54731,78), (49464,47), (54732,63), (54742,110), (23639,95), (37699,103), (43588,15), (52883,119), (1255,220), (54747,86), (35467,23), (35793,127), (1168,55), (54748,3), (7267,258), (54727,371), (7342,114), (54749,275), (7286,18), (50041,75), (1105,11), (23356,59), (48330,51), (7278,266), (7315,314), (7312,306), (5271,512)] (by decide +kernel)
private theorem r54751 : OptReplay.Span certDb 54751 54752 :=
  OptReplay.advanceRup certDb 54751 [(54399,175), (45869,214), (987,191), (6111,143), (7391,296), (52786,264), (42882,312), (4924,512)] (by decide +kernel)
private theorem r54752 : OptReplay.Span certDb 54752 54753 :=
  OptReplay.advanceRup certDb 54752 [(23661,257), (36761,305), (41271,176), (438,377), (54698,255), (616,329), (494,369), (54596,281), (25243,289), (54586,327), (54702,193), (54703,249), (7443,382), (36020,263), (41299,128), (51352,225), (38612,137), (6142,209), (384,351), (38480,303), (34628,375), (1010,169), (1013,145), (28574,321), (7409,198), (7503,352), (3313,279), (38466,319), (3302,335), (382,359), (39095,271), (54704,240), (5746,217), (54705,207), (14017,158), (54751,167), (54750,230), (5953,151), (47110,512)] (by decide +kernel)
private theorem r54753 : OptReplay.Span certDb 54753 54754 :=
  OptReplay.advanceRup certDb 54753 [(28574,321), (54586,327), (616,329), (438,377), (494,369), (23661,257), (36761,305), (54596,281), (25243,289), (54698,255), (54702,193), (7409,198), (7503,352), (41271,176), (1011,161), (1012,153), (1010,169), (54703,249), (7443,382), (384,351), (36020,263), (38480,303), (41299,128), (38612,137), (51352,225), (54752,287), (7377,158), (41282,358), (3270,295), (7381,166), (54399,175), (45869,214), (6111,143), (7391,296), (41298,264), (42882,312), (4924,512)] (by decide +kernel)
private theorem r54754 : OptReplay.Span certDb 54754 54755 :=
  OptReplay.advanceRup certDb 54754 [(628,335), (384,351), (38477,270), (44600,512)] (by decide +kernel)
private theorem r54755 : OptReplay.Span certDb 54755 54756 :=
  OptReplay.advanceRup certDb 54755 [(54596,281), (810,153), (7377,158), (800,233), (25243,289), (23661,257), (494,369), (41299,128), (38837,367), (41914,145), (7435,238), (41917,161), (861,151), (7381,166), (7370,272), (47501,247), (45869,214), (6111,143), (4906,265), (14026,512)] (by decide +kernel)
private theorem r54756 : OptReplay.Span certDb 54756 54757 :=
  OptReplay.advanceRup certDb 54756 [(438,377), (54698,255), (54586,327), (54753,310), (54754,383), (7443,248), (810,153), (628,335), (633,279), (28574,321), (616,329), (494,369), (23661,257), (36761,305), (54596,281), (25243,289), (54702,193), (7409,198), (32330,295), (54755,262), (4527,359), (41282,224), (5519,201), (5525,161), (7416,206), (7381,166), (40420,512)] (by decide +kernel)
private theorem r54757 : OptReplay.Span certDb 54757 54758 :=
  OptReplay.advanceRup certDb 54757 [(54399,175), (45869,214), (6111,143), (7391,296), (7360,264), (42882,312), (4924,512)] (by decide +kernel)
private theorem r54758 : OptReplay.Span certDb 54758 54759 :=
  OptReplay.advanceRup certDb 54758 [(44934,238), (35735,512)] (by decide +kernel)
private theorem r54759 : OptReplay.Span certDb 54759 54760 :=
  OptReplay.advanceRup certDb 54759 [(53958,371), (52743,315), (7342,114), (7315,58), (50041,75), (23356,512)] (by decide +kernel)
private theorem r54760 : OptReplay.Span certDb 54760 54761 :=
  OptReplay.advanceRup certDb 54760 [(37699,103), (861,239), (48807,7), (49464,47), (54732,63), (23639,95), (52883,119), (54467,339), (54759,267), (7278,10), (46480,91), (1105,115), (48719,99), (7333,346), (7342,370), (7336,354), (50518,512)] (by decide +kernel)
private theorem r54761 : OptReplay.Span certDb 54761 54762 :=
  OptReplay.advanceRup certDb 54761 [(46480,91), (1105,115), (48719,99), (7333,346), (7342,370), (7336,354), (50518,512)] (by decide +kernel)
private theorem r54762 : OptReplay.Span certDb 54762 54763 :=
  OptReplay.advanceRup certDb 54762 [(38355,127), (35467,23), (37699,103), (988,191), (861,239), (54760,79), (1249,204), (54724,62), (48540,47), (1152,95), (6480,119), (54467,339), (54761,11), (7278,266), (51184,299), (53958,371), (751,283), (24540,275), (52743,315), (7342,114), (46246,322), (7472,306), (50041,75), (37922,331), (7324,512)] (by decide +kernel)
private theorem r54763 : OptReplay.Span certDb 54763 54764 :=
  OptReplay.advanceRup certDb 54763 [(46560,95), (33951,55), (1080,119), (45066,63), (38944,79), (38968,47), (1255,220), (34236,149), (33380,512)] (by decide +kernel)
private theorem r54764 : OptReplay.Span certDb 54764 54765 :=
  OptReplay.advanceRup certDb 54764 [(6662,75), (6669,59), (7324,78), (7315,62), (54732,512)] (by decide +kernel)
private theorem r54765 : OptReplay.Span certDb 54765 54766 :=
  OptReplay.advanceRup certDb 54765 [(38355,127), (35467,23), (37699,103), (48807,7), (47013,63), (47637,95), (44845,79), (1088,55), (6481,47), (34398,512)] (by decide +kernel)
private theorem r54766 : OptReplay.Span certDb 54766 54767 :=
  OptReplay.advanceRup certDb 54766 [(38355,127), (35467,23), (37699,103), (861,239), (48807,7), (54762,19), (7286,274), (42678,90), (690,323), (53984,10), (44651,123), (26203,107), (7319,66), (49141,512)] (by decide +kernel)
private theorem r54767 : OptReplay.Span certDb 54767 54768 :=
  OptReplay.advanceRup certDb 54767 [(38355,127), (37699,103), (861,239), (48807,7), (7342,370), (54766,259), (7267,2), (48709,19), (53985,51), (22115,11), (50454,35), (38400,99), (7297,512)] (by decide +kernel)
private theorem r54768 : OptReplay.Span certDb 54768 54769 :=
  OptReplay.advanceRup certDb 54768 [(37808,67), (48709,19), (7319,322), (7286,274), (53991,512)] (by decide +kernel)
private theorem r54769 : OptReplay.Span certDb 54769 54770 :=
  OptReplay.advanceRup certDb 54769 [(38355,127), (35467,23), (37699,103), (861,239), (48807,7), (988,191), (54724,205), (1249,78), (49464,47), (23639,95), (54767,114), (54768,3), (7267,258), (54762,19), (7286,274), (690,323), (24540,267), (7319,66), (7278,10), (54468,83), (44209,43), (6669,59), (54436,91), (7305,298), (7315,314), (7333,346), (5307,307), (37876,512)] (by decide +kernel)
private theorem r54770 : OptReplay.Span certDb 54770 54771 :=
  OptReplay.advanceRup certDb 54770 [(37699,103), (988,191), (54723,71), (861,239), (48807,7), (35467,23), (38355,127), (47678,30), (54763,15), (54765,119), (54769,62), (44986,79), (48540,47), (1152,95), (54767,114), (54768,3), (7267,258), (54762,19), (7286,274), (690,323), (24540,267), (7319,66), (7278,10), (44209,43), (6662,75), (7305,298), (7324,330), (5165,512)] (by decide +kernel)
private theorem r54771 : OptReplay.Span certDb 54771 54772 :=
  OptReplay.advanceRup certDb 54771 [(690,323), (24540,267), (7319,66), (7278,10), (28439,83), (44209,43), (54436,91), (7305,298), (7333,346), (5165,331), (37929,315), (4026,371), (54764,115), (7342,512)] (by decide +kernel)
private theorem r54772 : OptReplay.Span certDb 54772 54773 :=
  OptReplay.advanceRup certDb 54772 [(28439,83), (44209,43), (41855,99), (7305,298), (7336,354), (41978,512)] (by decide +kernel)
private theorem r54773 : OptReplay.Span certDb 54773 54774 :=
  OptReplay.advanceRup certDb 54773 [(7342,370), (54772,11), (7278,266), (38400,99), (4011,355), (7336,512)] (by decide +kernel)
private theorem r54774 : OptReplay.Span certDb 54774 54775 :=
  OptReplay.advanceRup certDb 54774 [(7278,266), (51184,299), (25125,291), (751,283), (50380,379), (7305,42), (54744,99), (52202,123), (7336,354), (7270,26), (29172,338), (38506,307), (48246,347), (13959,58), (7333,90), (27307,512)] (by decide +kernel)
private theorem r54775 : OptReplay.Span certDb 54775 54776 :=
  OptReplay.advanceRup certDb 54775 [(7319,66), (54773,114), (54774,10), (1099,91), (44209,43), (6669,59), (7333,346), (7305,298), (7315,314), (37929,512)] (by decide +kernel)
private theorem r54776 : OptReplay.Span certDb 54776 54777 :=
  OptReplay.advanceRup certDb 54776 [(569,355), (7336,98), (54773,114), (37129,91), (1061,123), (7333,346), (42116,512)] (by decide +kernel)
private theorem r54777 : OptReplay.Span certDb 54777 54778 :=
  OptReplay.advanceRup certDb 54777 [(7269,82), (50488,371), (42116,122), (7342,114), (1063,512)] (by decide +kernel)
private theorem r54778 : OptReplay.Span certDb 54778 54779 :=
  OptReplay.advanceRup certDb 54778 [(54775,322), (569,355), (7336,98), (54776,67), (7269,82), (42337,10), (48711,58), (54777,347), (7333,90), (44651,123), (1099,115), (26203,107), (37210,75), (7052,43), (54414,459), (13940,282), (48762,389), (7305,298), (1248,460), (29041,307), (5164,331), (34781,379), (21379,432), (7508,456), (25081,385), (295,425), (34694,489), (45865,396), (7390,428), (7434,492), (50030,512)] (by decide +kernel)
private theorem r54779 : OptReplay.Span certDb 54779 54780 :=
  OptReplay.advanceRup certDb 54779 [(54778,2), (37808,67), (7319,322), (569,355), (7336,98), (38629,43), (23487,11), (7305,298), (7278,266), (51184,512)] (by decide +kernel)
private theorem r54780 : OptReplay.Span certDb 54780 54781 :=
  OptReplay.advanceRup certDb 54780 [(751,283), (569,355), (42251,371), (7336,98), (13940,122), (7342,114), (1061,512)] (by decide +kernel)
private theorem r54781 : OptReplay.Span certDb 54781 54782 :=
  OptReplay.advanceRup certDb 54781 [(54779,18), (48709,3), (54761,11), (7278,266), (751,283), (54780,323), (7319,66), (43463,123), (52198,59), (13940,354), (7315,314), (4011,371), (4637,347), (7342,114), (7333,90), (6618,99), (23565,512)] (by decide +kernel)
private theorem r54782 : OptReplay.Span certDb 54782 54783 :=
  OptReplay.advanceRup certDb 54782 [(861,239), (48807,7), (7272,22), (42192,126), (49255,47), (54771,275), (54781,512)] (by decide +kernel)
private theorem r54783 : OptReplay.Span certDb 54783 54784 :=
  OptReplay.advanceRup certDb 54783 [(988,191), (54723,71), (861,239), (48807,7), (37699,103), (54770,87), (1252,212), (7272,22), (49255,47), (34823,31), (47012,149), (40106,119), (35810,78), (23555,55), (1114,63), (6716,95), (27738,15), (44919,245), (40053,237), (1255,220), (49036,140), (49548,173), (53760,133), (54782,259), (7267,2), (37808,67), (48709,19), (51629,83), (7319,322), (13944,338), (606,347), (54444,114), (44207,299), (7333,90), (7305,42), (52191,512)] (by decide +kernel)
private theorem r54784 : OptReplay.Span certDb 54784 54785 :=
  OptReplay.advanceRup certDb 54784 [(42666,43), (1063,123), (7305,298), (13979,314), (5231,512)] (by decide +kernel)
private theorem r54785 : OptReplay.Span certDb 54785 54786 :=
  OptReplay.advanceRup certDb 54785 [(41855,82), (49157,27), (48746,58), (54596,281), (23661,257), (36761,305), (28574,321), (438,377), (13979,122), (44651,91), (26562,35), (35071,107), (6405,51), (6399,75), (31506,477), (1254,474), (7426,472), (37703,451), (37704,411), (22097,491), (52261,449), (54225,393), (1260,492), (7520,488), (7408,452), (49428,417), (51915,428), (2314,421), (7380,512)] (by decide +kernel)
private theorem r54786 : OptReplay.Span certDb 54786 54787 :=
  OptReplay.advanceRup certDb 54786 [(28439,67), (47142,35), (1126,107), (1181,51), (7052,91), (42091,491), (1260,492), (46268,468), (7520,488), (41778,405), (47445,453), (7369,400), (7408,448), (40561,512)] (by decide +kernel)
private theorem r54787 : OptReplay.Span certDb 54787 54788 :=
  OptReplay.advanceRup certDb 54787 [(569,355), (7336,98), (649,339), (690,275), (23661,257), (36761,305), (54734,10), (23487,3), (41855,82), (48746,58), (54780,267), (28439,67), (49157,27), (54777,347), (48847,363), (23914,370), (38774,307), (21379,432), (54784,115), (54786,43), (7305,298), (40829,282), (5231,315), (5164,331), (54785,512)] (by decide +kernel)
private theorem r54788 : OptReplay.Span certDb 54788 54789 :=
  OptReplay.advanceRup certDb 54788 [(569,355), (7336,98), (54787,18), (48709,3), (48719,11), (54780,267), (7278,512)] (by decide +kernel)
private theorem r54789 : OptReplay.Span certDb 54789 54790 :=
  OptReplay.advanceRup certDb 54789 [(1139,35), (1118,107), (37808,3), (7278,266), (7268,42), (751,283), (24540,275), (50380,379), (52202,123), (13940,354), (29172,338), (4011,371), (48258,363), (7342,114), (16569,18), (6618,512)] (by decide +kernel)
private theorem r54790 : OptReplay.Span certDb 54790 54791 :=
  OptReplay.advanceRup certDb 54790 [(54789,10), (41855,82), (28439,512)] (by decide +kernel)
private theorem r54791 : OptReplay.Span certDb 54791 54792 :=
  OptReplay.advanceRup certDb 54791 [(44209,43), (54772,371), (7305,298), (7342,114), (4656,331), (45061,315), (54764,512)] (by decide +kernel)
private theorem r54792 : OptReplay.Span certDb 54792 54793 :=
  OptReplay.advanceRup certDb 54792 [(28574,321), (7409,198), (861,239), (1261,236), (988,191), (54723,71), (48807,7), (48823,143), (1252,212), (7272,22), (49255,47), (47012,149), (40106,119), (35810,78), (42192,126), (49214,63), (1246,188), (29482,221), (47538,197), (1255,94), (46560,15), (41374,103), (1148,31), (54733,258), (1258,228), (5838,165), (54788,323), (7319,66), (37808,3), (54790,99), (7336,354), (54791,11), (7278,266), (24540,275), (4011,371), (44233,363), (7342,114), (13987,74), (53869,83), (50041,19), (48810,35), (39265,107), (16569,512)] (by decide +kernel)
private theorem r54793 : OptReplay.Span certDb 54793 54794 :=
  OptReplay.advanceRup certDb 54793 [(54698,255), (54586,327), (54596,281), (25243,289), (23661,257), (36761,305), (616,329), (28574,321), (7503,352), (494,369), (438,377), (54702,193), (7409,198), (54753,310), (633,279), (632,303), (628,335), (52770,375), (54754,383), (7443,248), (809,169), (800,233), (805,217), (54756,286), (25330,271), (38458,319), (553,359), (4748,351), (4965,263), (41299,128), (47469,137), (41914,145), (54705,207), (41917,161), (14017,158), (54757,167), (54758,215), (48823,143), (41269,174), (7360,264), (4906,273), (7370,150), (52866,297), (861,239), (988,191), (50303,246), (6044,223), (5953,231), (54722,38), (48807,7), (54723,71), (54783,111), (54792,86), (37475,127), (45684,31), (31750,55), (33498,95), (47544,47), (34844,79), (32184,14), (41812,118), (1090,512)] (by decide +kernel)
private theorem r54794 : OptReplay.Span certDb 54794 54795 :=
  OptReplay.advanceRup certDb 54794 [(47637,95), (1088,55), (49951,23), (1090,15), (50068,127), (52149,103), (7309,62), (41471,71), (7321,78), (37002,87), (36589,238), (7272,6), (49852,207), (861,151), (34831,31), (33648,512)] (by decide +kernel)
private theorem r54795 : OptReplay.Span certDb 54795 54796 :=
  OptReplay.advanceRup certDb 54795 [(1252,214), (52218,512)] (by decide +kernel)
private theorem r54796 : OptReplay.Span certDb 54796 54797 :=
  OptReplay.advanceRup certDb 54796 [(40102,79), (26753,512)] (by decide +kernel)
private theorem r54797 : OptReplay.Span certDb 54797 54798 :=
  OptReplay.advanceRup certDb 54797 [(54795,212), (1234,148), (47012,512)] (by decide +kernel)
private theorem r54798 : OptReplay.Span certDb 54798 54799 :=
  OptReplay.advanceRup certDb 54798 [(54796,23), (49400,7), (1249,204), (7272,70), (5869,189), (41471,63), (1246,512)] (by decide +kernel)
private theorem r54799 : OptReplay.Span certDb 54799 54800 :=
  OptReplay.advanceRup certDb 54799 [(45746,7), (6553,15), (7271,512)] (by decide +kernel)
private theorem r54800 : OptReplay.Span certDb 54800 54801 :=
  OptReplay.advanceRup certDb 54800 [(54794,39), (54796,23), (54797,150), (861,239), (48998,215), (988,191), (1261,236), (41269,174), (6193,167), (1240,164), (54798,78), (54799,71), (7272,6), (50311,158), (5953,231), (54722,512)] (by decide +kernel)
private theorem r54801 : OptReplay.Span certDb 54801 54802 :=
  OptReplay.advanceRup certDb 54801 [(54796,23), (54800,206), (888,231), (948,215), (41279,158), (1252,212), (6156,151), (47012,149), (1234,512)] (by decide +kernel)
private theorem r54802 : OptReplay.Span certDb 54802 54803 :=
  OptReplay.advanceRup certDb 54802 [(54796,23), (54794,39), (54801,86), (38393,7), (1086,55), (37002,79), (1048,127), (7271,14), (7309,62), (32130,102), (52719,245), (38791,71), (40767,156), (54490,149), (1234,150), (861,239), (48998,215), (988,191), (36671,236), (7399,174), (17617,205), (6153,207), (1249,512)] (by decide +kernel)
private theorem r54803 : OptReplay.Span certDb 54803 54804 :=
  OptReplay.advanceRup certDb 54803 [(7468,366), (890,159), (33742,239), (46163,247), (41281,318), (7439,240), (45904,383), (39037,335), (7443,248), (43276,512)] (by decide +kernel)
private theorem r54804 : OptReplay.Span certDb 54804 54805 :=
  OptReplay.advanceRup certDb 54804 [(7468,366), (28574,321), (54586,327), (7409,192), (54793,185), (54698,255), (54596,281), (23661,257), (36761,305), (494,369), (438,377), (54803,231), (41279,158), (51243,166), (6160,191), (40094,247), (918,223), (978,143), (40422,214), (7439,240), (45814,151), (7370,272), (4906,265), (36802,313), (7405,318), (53926,129), (4221,263), (41299,512)] (by decide +kernel)
private theorem r54805 : OptReplay.Span certDb 54805 54806 :=
  OptReplay.advanceRup certDb 54805 [(41589,201), (5769,177), (7416,334), (41271,310), (628,512)] (by decide +kernel)
private theorem r54806 : OptReplay.Span certDb 54806 54807 :=
  OptReplay.advanceRup certDb 54806 [(54805,129), (41299,262), (36020,383), (4216,335), (7443,248), (7416,200), (5479,512)] (by decide +kernel)
private theorem r54807 : OptReplay.Span certDb 54807 54808 :=
  OptReplay.advanceRup certDb 54807 [(7468,366), (7414,238), (41279,158), (51243,166), (36454,191), (5634,151), (815,143), (7370,272), (4906,265), (36802,313), (7405,318), (4221,263), (4220,311), (45904,383), (39037,335), (41299,128), (51274,512)] (by decide +kernel)
private theorem r54808 : OptReplay.Span certDb 54808 54809 :=
  OptReplay.advanceRup certDb 54808 [(7468,366), (28574,321), (54586,327), (7409,192), (54793,185), (54698,255), (54596,281), (23661,257), (36761,305), (494,369), (438,377), (616,329), (54804,207), (54806,241), (7439,246), (54807,230), (46618,159), (41281,318), (4221,263), (39037,335), (41299,128), (7416,200), (41589,512)] (by decide +kernel)
private theorem r54809 : OptReplay.Span certDb 54809 54810 :=
  OptReplay.advanceRup certDb 54809 [(28574,321), (54586,327), (7409,192), (54698,255), (23661,257), (36761,305), (494,369), (438,377), (616,329), (7468,366), (54808,144), (997,129), (41299,262), (36020,383), (4216,335), (7443,248), (5555,153), (5485,241), (5523,225), (41282,286), (7439,246), (4965,311), (41271,176), (6181,201), (52879,238), (7416,206), (45880,512)] (by decide +kernel)
private theorem r54810 : OptReplay.Span certDb 54810 54811 :=
  OptReplay.advanceRup certDb 54810 [(54793,185), (54698,255), (54586,327), (23661,257), (36761,305), (494,369), (28574,321), (438,377), (616,329), (7409,192), (54809,278), (635,263), (633,311), (41299,128), (41271,176), (997,145), (910,225), (41589,201), (38537,153), (5769,241), (41282,286), (7439,246), (4943,335), (48642,151), (7416,206), (41285,214), (40725,512)] (by decide +kernel)
private theorem r54811 : OptReplay.Span certDb 54811 54812 :=
  OptReplay.advanceRup certDb 54811 [(41271,176), (811,169), (812,153), (803,225), (46813,201), (46925,241), (46799,161), (41278,512)] (by decide +kernel)
private theorem r54812 : OptReplay.Span certDb 54812 54813 :=
  OptReplay.advanceRup certDb 54812 [(54810,198), (54698,255), (40420,167), (40388,143), (41292,174), (40418,191), (857,239), (888,231), (54793,185), (54596,281), (25243,289), (23661,257), (36761,305), (494,369), (438,377), (635,263), (633,311), (41299,128), (7457,294), (41271,176), (4959,319), (52786,264), (7405,312), (4924,297), (54811,249), (7443,382), (41771,232), (3245,367), (3313,287), (16710,168), (52834,201), (973,209), (44963,224), (5893,512)] (by decide +kernel)
private theorem r54813 : OptReplay.Span certDb 54813 54814 :=
  OptReplay.advanceRup certDb 54813 [(54698,255), (54596,281), (25243,289), (23661,257), (36761,305), (494,369), (438,377), (41271,176), (54811,249), (7443,382), (20124,319), (52786,264), (4906,273), (7370,144), (1044,137), (852,241), (14015,512)] (by decide +kernel)
private theorem r54814 : OptReplay.Span certDb 54814 54815 :=
  OptReplay.advanceRup certDb 54814 [(7468,366), (54793,185), (54698,255), (54586,327), (23661,257), (438,377), (41299,128), (54813,310), (54754,383), (45731,319), (7443,248), (7405,312), (36802,264), (4906,273), (7370,144), (1044,137), (48348,160), (41913,233), (14015,240), (44680,512)] (by decide +kernel)
private theorem r54815 : OptReplay.Span certDb 54815 54816 :=
  OptReplay.advanceRup certDb 54815 [(438,377), (54698,255), (54814,262), (36020,383), (7443,248), (23661,257), (54813,310), (47439,286), (4965,512)] (by decide +kernel)
private theorem r54816 : OptReplay.Span certDb 54816 54817 :=
  OptReplay.advanceRup certDb 54816 [(36802,264), (4906,273), (438,377), (54698,255), (36020,383), (7443,248), (54596,281), (25243,289), (616,329), (28574,321), (7503,352), (23661,257), (4965,287), (4963,295), (47497,137), (7381,160), (14015,240), (845,225), (5493,153), (44103,512)] (by decide +kernel)
private theorem r54817 : OptReplay.Span certDb 54817 54818 :=
  OptReplay.advanceRup certDb 54817 [(54810,198), (54793,185), (54698,255), (54596,281), (25243,289), (23661,257), (36761,305), (494,369), (438,377), (40388,143), (888,231), (40420,167), (857,239), (41292,174), (40418,191), (6153,151), (54812,279), (7468,366), (54814,262), (36020,383), (4221,319), (7443,248), (7405,312), (36802,264), (4906,273), (7370,144), (54815,129), (54816,311), (41271,176), (852,241), (5528,225), (41278,160), (14015,136), (6202,193), (49183,512)] (by decide +kernel)
private theorem r54818 : OptReplay.Span certDb 54818 54819 :=
  OptReplay.advanceRup certDb 54818 [(41279,158), (988,191), (54400,223), (54722,38), (54723,71), (49464,79), (34845,103), (7321,512)] (by decide +kernel)
private theorem r54819 : OptReplay.Span certDb 54819 54820 :=
  OptReplay.advanceRup certDb 54819 [(40106,23), (47501,167), (54802,46), (41279,158), (54818,151), (54797,86), (34619,95), (37002,79), (1048,127), (40667,103), (45453,63), (33291,38), (38635,30), (38596,512)] (by decide +kernel)
private theorem r54820 : OptReplay.Span certDb 54820 54821 :=
  OptReplay.advanceRup certDb 54820 [(49021,215), (54819,230), (856,239), (5592,151), (5591,191), (5581,223), (46617,512)] (by decide +kernel)
private theorem r54821 : OptReplay.Span certDb 54821 54822 :=
  OptReplay.advanceRup certDb 54821 [(36020,383), (4216,335), (7443,248), (7416,200), (796,225), (5480,177), (5482,153), (41271,310), (41282,286), (4965,512)] (by decide +kernel)
private theorem r54822 : OptReplay.Span certDb 54822 54823 :=
  OptReplay.advanceRup certDb 54822 [(628,335), (54754,383), (7416,200), (7443,248), (5479,193), (33473,217), (41895,233), (7383,160), (44680,512)] (by decide +kernel)
private theorem r54823 : OptReplay.Span certDb 54823 54824 :=
  OptReplay.advanceRup certDb 54823 [(7468,366), (54821,263), (41299,128), (7457,294), (54822,311), (41271,176), (5769,193), (39041,249), (40798,232), (7443,382), (5715,201), (47677,335), (7416,512)] (by decide +kernel)
private theorem r54824 : OptReplay.Span certDb 54824 54825 :=
  OptReplay.advanceRup certDb 54824 [(54823,278), (635,263), (633,311), (41299,128), (41271,176), (5769,193), (844,225), (54547,153), (39041,249), (41282,286), (7443,382), (3313,512)] (by decide +kernel)
private theorem r54825 : OptReplay.Span certDb 54825 54826 :=
  OptReplay.advanceRup certDb 54825 [(54810,198), (54793,185), (54698,255), (54586,327), (23661,257), (36761,305), (494,369), (438,377), (616,329), (54817,207), (54820,247), (7439,240), (54824,512)] (by decide +kernel)
private theorem r54826 : OptReplay.Span certDb 54826 54827 :=
  OptReplay.advanceRup certDb 54826 [(54793,185), (54698,255), (54586,327), (54596,281), (25243,289), (23661,257), (36761,305), (494,369), (438,377), (616,329), (54810,198), (54825,302), (632,311), (24342,263), (44865,335), (41271,176), (7486,294), (41299,128), (7507,366), (32381,286), (38539,383), (7443,248), (811,169), (812,153), (803,225), (44779,145), (46813,201), (41349,158), (46925,241), (46799,161), (7416,206), (6154,167), (890,231), (41278,512)] (by decide +kernel)
private theorem r54827 : OptReplay.Span certDb 54827 54828 :=
  OptReplay.advanceRup certDb 54827 [(54793,185), (54698,255), (54586,327), (54596,281), (25243,289), (23661,257), (36761,305), (494,369), (438,377), (616,329), (54826,270), (39070,335), (23657,319), (7507,366), (4222,311), (34710,263), (40809,383), (49402,279), (41271,176), (41299,128), (7443,248), (811,169), (812,153), (803,225), (44779,145), (46813,201), (41281,158), (46925,241), (46799,161), (7416,206), (890,231), (7439,246), (5625,167), (41278,512)] (by decide +kernel)
private theorem r54828 : OptReplay.Span certDb 54828 54829 :=
  OptReplay.advanceRup certDb 54828 [(31791,307), (3529,363), (49149,107), (7339,512)] (by decide +kernel)
private theorem r54829 : OptReplay.Span certDb 54829 54830 :=
  OptReplay.advanceRup certDb 54829 [(48709,19), (53988,51), (1077,27), (35800,107), (7312,306), (7291,282), (7339,362), (31771,512)] (by decide +kernel)
private theorem r54830 : OptReplay.Span certDb 54830 54831 :=
  OptReplay.advanceRup certDb 54830 [(48709,19), (37808,67), (13944,338), (29041,283), (24057,378), (7291,26), (50261,291), (7194,35), (7296,512)] (by decide +kernel)
private theorem r54831 : OptReplay.Span certDb 54831 54832 :=
  OptReplay.advanceRup certDb 54831 [(649,339), (7312,50), (31072,370), (37735,379), (44596,363), (44670,291), (53946,19), (7339,106), (7296,34), (44591,123), (1102,115), (45500,91), (47696,512)] (by decide +kernel)
private theorem r54832 : OptReplay.Span certDb 54832 54833 :=
  OptReplay.advanceRup certDb 54832 [(51163,83), (37808,3), (7220,19), (52758,122), (52203,512)] (by decide +kernel)
private theorem r54833 : OptReplay.Span certDb 54833 54834 :=
  OptReplay.advanceRup certDb 54833 [(4938,295), (3301,383), (7381,160), (7443,248), (5506,512)] (by decide +kernel)
private theorem r54834 : OptReplay.Span certDb 54834 54835 :=
  OptReplay.advanceRup certDb 54834 [(49275,255), (40803,158), (891,167), (47110,512)] (by decide +kernel)
private theorem r54835 : OptReplay.Span certDb 54835 54836 :=
  OptReplay.advanceRup certDb 54835 [(1234,148), (47012,213), (52168,47), (44587,103), (34737,15), (1168,79), (23600,63), (54504,512)] (by decide +kernel)
private theorem r54836 : OptReplay.Span certDb 54836 54837 :=
  OptReplay.advanceRup certDb 54836 [(28449,11), (45596,42), (7278,266), (52202,123), (27312,379), (7345,512)] (by decide +kernel)
private theorem r54837 : OptReplay.Span certDb 54837 54838 :=
  OptReplay.advanceRup certDb 54837 [(41949,127), (36206,7), (36328,223), (47291,63), (43588,79), (34311,38), (34253,103), (34557,512)] (by decide +kernel)
private theorem r54838 : OptReplay.Span certDb 54838 54839 :=
  OptReplay.advanceRup certDb 54838 [(6003,225), (6135,153), (974,129), (7350,512)] (by decide +kernel)
private theorem r54839 : OptReplay.Span certDb 54839 54840 :=
  OptReplay.advanceRup certDb 54839 [(37808,3), (1201,55), (13954,106), (36817,99), (45049,75), (43515,51), (48855,35), (47560,59), (42022,91), (24902,259), (7324,330), (7312,306), (7333,346), (53628,512)] (by decide +kernel)
private theorem r54840 : OptReplay.Span certDb 54840 54841 :=
  OptReplay.advanceRup certDb 54840 [(52202,123), (1201,55), (7217,51), (6618,99), (32391,91), (50041,75), (7312,306), (7333,346), (24902,259), (41786,512)] (by decide +kernel)
private theorem r54841 : OptReplay.Span certDb 54841 54842 :=
  OptReplay.advanceRup certDb 54841 [(52202,123), (54840,19), (13954,106), (54839,82), (6585,512)] (by decide +kernel)
private theorem r54842 : OptReplay.Span certDb 54842 54843 :=
  OptReplay.advanceRup certDb 54842 [(49103,299), (24540,259), (32170,347), (7333,90), (1158,75), (45702,51), (7324,330), (7312,306), (23815,512)] (by decide +kernel)
private theorem r54843 : OptReplay.Span certDb 54843 54844 :=
  OptReplay.advanceRup certDb 54843 [(7342,114), (36784,23), (7281,110), (49865,79), (37475,127), (1152,95), (1201,55), (46240,11), (54841,266), (54842,275), (7286,18), (7217,51), (6618,99), (32391,91), (50041,75), (7312,306), (7333,346), (7324,330), (27312,322), (607,512)] (by decide +kernel)
private theorem r54844 : OptReplay.Span certDb 54844 54845 :=
  OptReplay.advanceRup certDb 54844 [(7342,114), (37808,3), (37475,127), (7345,378), (54843,43), (23545,35), (45596,50), (7268,10), (51163,83), (51122,512)] (by decide +kernel)
private theorem r54845 : OptReplay.Span certDb 54845 54846 :=
  OptReplay.advanceRup certDb 54845 [(37808,3), (36784,23), (7281,110), (49865,79), (1152,95), (7342,114), (54844,122), (1061,99), (43463,19), (43423,91), (53897,27), (44278,107), (7333,346), (52553,75), (13954,266), (51597,331), (7324,512)] (by decide +kernel)
private theorem r54846 : OptReplay.Span certDb 54846 54847 :=
  OptReplay.advanceRup certDb 54846 [(1152,95), (1193,71), (1201,55), (7333,90), (7319,66), (7312,50), (45702,512)] (by decide +kernel)
private theorem r54847 : OptReplay.Span certDb 54847 54848 :=
  OptReplay.advanceRup certDb 54847 [(37808,3), (1118,99), (7270,26), (43515,51), (6800,91), (7312,54), (7333,94), (1212,47), (42406,512)] (by decide +kernel)
private theorem r54848 : OptReplay.Span certDb 54848 54849 :=
  OptReplay.advanceRup certDb 54848 [(45500,35), (7339,110), (50478,98), (1107,103), (37788,512)] (by decide +kernel)
private theorem r54849 : OptReplay.Span certDb 54849 54850 :=
  OptReplay.advanceRup certDb 54849 [(35316,43), (43591,99), (1109,111), (7339,106), (20467,123), (6805,19), (48856,82), (13979,62), (7286,22), (42247,95), (23557,512)] (by decide +kernel)
private theorem r54850 : OptReplay.Span certDb 54850 54851 :=
  OptReplay.advanceRup certDb 54850 [(7286,22), (52759,103), (1079,119), (24876,512)] (by decide +kernel)
private theorem r54851 : OptReplay.Span certDb 54851 54852 :=
  OptReplay.advanceRup certDb 54851 [(3494,299), (35372,259), (45759,331), (7324,74), (1120,43), (7305,46), (45049,67), (486,275), (414,339), (6711,87), (44270,63), (54850,18), (42777,83), (6824,27), (16608,54), (52166,22), (44587,103), (23654,512)] (by decide +kernel)
private theorem r54852 : OptReplay.Span certDb 54852 54853 :=
  OptReplay.advanceRup certDb 54852 [(49400,7), (7321,70), (48482,63), (24611,87), (46555,55), (42663,127), (16608,82), (54647,512)] (by decide +kernel)
private theorem r54853 : OptReplay.Span certDb 54853 54854 :=
  OptReplay.advanceRup certDb 54853 [(42777,19), (53867,123), (52759,86), (13979,62), (24880,512)] (by decide +kernel)
private theorem r54854 : OptReplay.Span certDb 54854 54855 :=
  OptReplay.advanceRup certDb 54854 [(6821,51), (6590,115), (45049,67), (54853,83), (7329,122), (49107,27), (7291,30), (6876,87), (49163,79), (42093,55), (16608,512)] (by decide +kernel)
private theorem r54855 : OptReplay.Span certDb 54855 54856 :=
  OptReplay.advanceRup certDb 54855 [(7305,46), (46560,15), (48310,22), (54854,75), (47164,123), (7324,78), (13979,62), (1169,87), (41631,119), (28826,512)] (by decide +kernel)
private theorem r54856 : OptReplay.Span certDb 54856 54857 :=
  OptReplay.advanceRup certDb 54856 [(19885,99), (47164,123), (38668,19), (7324,78), (13979,62), (7286,22), (44795,512)] (by decide +kernel)
private theorem r54857 : OptReplay.Span certDb 54857 54858 :=
  OptReplay.advanceRup certDb 54857 [(35372,259), (45759,331), (486,275), (43511,363), (3494,299), (33363,283), (31812,291), (3490,315), (414,339), (7305,46), (41368,39), (7296,34), (54855,103), (54856,74), (6821,51), (54852,78), (41631,119), (49647,22), (52687,512)] (by decide +kernel)
private theorem r54858 : OptReplay.Span certDb 54858 54859 :=
  OptReplay.advanceRup certDb 54858 [(1126,11), (1066,123), (1120,75), (43514,51), (20412,99), (41898,19), (7324,78), (24440,39), (24172,7), (1145,87), (7296,34), (13944,66), (6830,512)] (by decide +kernel)
private theorem r54859 : OptReplay.Span certDb 54859 54860 :=
  OptReplay.advanceRup certDb 54859 [(35372,259), (45759,331), (31812,291), (3494,299), (414,339), (54858,43), (7305,46), (54857,110), (1109,79), (46559,71), (6711,87), (7324,74), (49255,39), (7296,34), (54851,50), (6821,512)] (by decide +kernel)
private theorem r54860 : OptReplay.Span certDb 54860 54861 :=
  OptReplay.advanceRup certDb 54860 [(37808,3), (1139,99), (43194,11), (7174,27), (25699,18), (7270,122), (43463,512)] (by decide +kernel)
private theorem r54861 : OptReplay.Span certDb 54861 54862 :=
  OptReplay.advanceRup certDb 54861 [(7339,110), (35810,23), (37699,103), (38635,30), (34823,86), (46259,127), (755,279), (383,383), (45048,351), (7286,274), (7345,378), (690,259), (20117,315), (32188,347), (7333,94), (6711,47), (1152,63), (16612,512)] (by decide +kernel)
private theorem r54862 : OptReplay.Span certDb 54862 54863 :=
  OptReplay.advanceRup certDb 54862 [(7491,306), (7339,110), (35810,23), (37699,103), (38635,30), (34823,86), (44451,7), (46259,127), (54861,263), (7267,258), (53624,347), (690,275), (39182,315), (7286,278), (48275,383), (38059,351), (7333,94), (6711,47), (1152,63), (16612,512)] (by decide +kernel)
private theorem r54863 : OptReplay.Span certDb 54863 54864 :=
  OptReplay.advanceRup certDb 54863 [(37824,278), (7457,262), (635,512)] (by decide +kernel)
private theorem r54864 : OptReplay.Span certDb 54864 54865 :=
  OptReplay.advanceRup certDb 54864 [(7496,342), (7491,306), (7339,110), (35810,23), (37699,103), (38635,30), (34823,86), (7507,358), (7324,74), (755,279), (36509,375), (45048,351), (7286,274), (486,371), (724,283), (23648,355), (7504,322), (13985,66), (4869,347), (37808,3), (1158,91), (7333,94), (6711,47), (47637,119), (7305,42), (7342,114), (52202,123), (50037,99), (50036,59), (54862,512)] (by decide +kernel)
private theorem r54865 : OptReplay.Span certDb 54865 54866 :=
  OptReplay.advanceRup certDb 54865 [(23648,355), (7504,322), (13985,66), (690,259), (37808,3), (7267,512)] (by decide +kernel)
private theorem r54866 : OptReplay.Span certDb 54866 54867 :=
  OptReplay.advanceRup certDb 54866 [(35810,23), (44451,7), (7339,110), (37699,103), (7491,306), (54865,275), (7286,278), (38059,351), (24881,375), (38635,30), (34823,86), (7267,258), (53624,347), (52818,355), (38774,371), (44662,283), (13985,66), (1158,91), (7333,94), (6711,47), (47637,119), (7305,42), (7342,114), (52202,123), (50037,99), (50036,59), (54862,512)] (by decide +kernel)
private theorem r54867 : OptReplay.Span certDb 54867 54868 :=
  OptReplay.advanceRup certDb 54867 [(7333,94), (7329,114), (1152,63), (31823,42), (38424,27), (29082,50), (1189,512)] (by decide +kernel)
private theorem r54868 : OptReplay.Span certDb 54868 54869 :=
  OptReplay.advanceRup certDb 54868 [(51629,83), (47582,27), (54436,11), (43593,99), (7039,43), (50478,51), (7305,46), (13961,62), (44270,512)] (by decide +kernel)
private theorem r54869 : OptReplay.Span certDb 54869 54870 :=
  OptReplay.advanceRup certDb 54869 [(35810,23), (44451,7), (7339,110), (37699,103), (7491,306), (54865,275), (7286,278), (38059,351), (4531,287), (48275,383), (38635,30), (34823,86), (54866,2), (37808,67), (51629,83), (13985,354), (569,259), (4661,315), (478,371), (42096,378), (23704,347), (54868,91), (7333,94), (54867,122), (6711,47), (1076,43), (7305,512)] (by decide +kernel)
private theorem r54870 : OptReplay.Span certDb 54870 54871 :=
  OptReplay.advanceRup certDb 54870 [(7496,342), (7491,306), (7339,110), (37699,103), (7507,358), (7324,74), (44451,7), (54864,263), (54865,275), (54869,323), (7504,354), (7451,258), (478,371), (38506,267), (29402,512)] (by decide +kernel)
private theorem r54871 : OptReplay.Span certDb 54871 54872 :=
  OptReplay.advanceRup certDb 54871 [(18403,375), (54863,294), (7468,278), (4530,512)] (by decide +kernel)
private theorem r54872 : OptReplay.Span certDb 54872 54873 :=
  OptReplay.advanceRup certDb 54872 [(50041,115), (1158,91), (43463,123), (7329,512)] (by decide +kernel)
private theorem r54873 : OptReplay.Span certDb 54873 54874 :=
  OptReplay.advanceRup certDb 54873 [(6480,63), (6481,47), (7305,42), (1189,51), (28625,27), (13961,512)] (by decide +kernel)
private theorem r54874 : OptReplay.Span certDb 54874 54875 :=
  OptReplay.advanceRup certDb 54874 [(7491,306), (7339,110), (35810,23), (37699,103), (38635,30), (34823,86), (7507,358), (7324,74), (44451,7), (7496,342), (54871,270), (54870,18), (48709,3), (50041,115), (41803,83), (54872,67), (13985,354), (478,371), (23648,275), (22839,315), (49263,259), (7267,262), (54501,287), (54873,119), (36509,375), (7342,512)] (by decide +kernel)
private theorem r54875 : OptReplay.Span certDb 54875 54876 :=
  OptReplay.advanceRup certDb 54875 [(7339,110), (37699,103), (7507,358), (7324,74), (44451,7), (35810,23), (7491,306), (54874,310), (23553,263), (17709,383), (54865,275), (7497,318), (698,279), (7286,18), (48709,3), (41803,83), (7267,258), (54872,67), (53624,347), (52818,355), (13985,512)] (by decide +kernel)
private theorem r54876 : OptReplay.Span certDb 54876 54877 :=
  OptReplay.advanceRup certDb 54876 [(535,363), (35788,291), (27308,322), (25619,512)] (by decide +kernel)
private theorem r54877 : OptReplay.Span certDb 54877 54878 :=
  OptReplay.advanceRup certDb 54877 [(22673,419), (85,493), (42080,512)] (by decide +kernel)
private theorem r54878 : OptReplay.Span certDb 54878 54879 :=
  OptReplay.advanceRup certDb 54878 [(7297,114), (22665,107), (22634,474), (41861,18), (41450,418), (50041,75), (23356,59), (23565,91), (52249,123), (37860,512)] (by decide +kernel)
private theorem r54879 : OptReplay.Span certDb 54879 54880 :=
  OptReplay.advanceRup certDb 54879 [(7297,114), (22665,107), (22634,474), (41778,405), (93,437), (27224,477), (21,509), (50193,389), (26531,461), (54878,445), (49791,485), (21720,443), (1257,482), (1245,58), (54513,395), (28486,451), (32168,507), (52776,467), (27426,83), (32629,402), (37976,426), (22673,419), (21708,492), (31529,459), (1239,420), (8893,498), (87,397), (1248,74), (37650,11), (27822,90), (45403,512)] (by decide +kernel)
private theorem r54880 : OptReplay.Span certDb 54880 54881 :=
  OptReplay.advanceRup certDb 54880 [(809,169), (5519,201), (7392,512)] (by decide +kernel)
private theorem r54881 : OptReplay.Span certDb 54881 54882 :=
  OptReplay.advanceRup certDb 54881 [(961,197), (52093,165), (7387,512)] (by decide +kernel)
private theorem r54882 : OptReplay.Span certDb 54882 54883 :=
  OptReplay.advanceRup certDb 54882 [(20274,493), (1260,490), (26607,443), (1245,58), (31772,459), (24221,477), (89,485), (40157,405), (31435,461), (49780,115), (1233,18), (1248,74), (31380,123), (27345,91), (7329,82), (41803,512)] (by decide +kernel)
private theorem r54883 : OptReplay.Span certDb 54883 54884 :=
  OptReplay.advanceRup certDb 54883 [(20274,493), (1260,490), (26607,443), (1245,58), (89,485), (23230,466), (28426,427), (2590,483), (2366,403), (1257,98), (50317,27), (54882,429), (1242,42), (7563,508), (1206,51), (1419,413), (8885,436), (49975,397), (37304,460), (1401,512)] (by decide +kernel)
private theorem r54884 : OptReplay.Span certDb 54884 54885 :=
  OptReplay.advanceRup certDb 54884 [(964,173), (48907,244), (47592,237), (35019,204), (5685,512)] (by decide +kernel)
private theorem r54885 : OptReplay.Span certDb 54885 54886 :=
  OptReplay.advanceRup certDb 54885 [(1013,145), (40626,193), (7349,512)] (by decide +kernel)
private theorem r54886 : OptReplay.Span certDb 54886 54887 :=
  OptReplay.advanceRup certDb 54886 [(23230,466), (28426,427), (27655,499), (33475,395), (1242,42), (48383,459), (1263,114), (32485,75), (1248,512)] (by decide +kernel)
private theorem r54887 : OptReplay.Span certDb 54887 54888 :=
  OptReplay.advanceRup certDb 54887 [(47732,403), (24824,512)] (by decide +kernel)
private theorem r54888 : OptReplay.Span certDb 54888 54889 :=
  OptReplay.advanceRup certDb 54888 [(45575,405), (40784,493), (16942,507), (54887,418), (23230,466), (28426,427), (54886,91), (33475,395), (1242,42), (48383,459), (1254,474), (1248,74), (26607,443), (48387,512)] (by decide +kernel)
private theorem r54889 : OptReplay.Span certDb 54889 54890 :=
  OptReplay.advanceRup certDb 54889 [(40784,493), (1260,106), (45575,405), (16942,507), (34957,451), (34564,499), (1263,114), (35196,59), (23658,75), (37490,403), (1248,458), (19933,443), (37491,512)] (by decide +kernel)
private theorem r54890 : OptReplay.Span certDb 54890 54891 :=
  OptReplay.advanceRup certDb 54890 [(1239,34), (19885,99), (39267,3), (23190,19), (44591,123), (7270,26), (46595,395), (21380,426), (40784,493), (16942,507), (23492,451), (19932,443), (2045,499), (1263,114), (35196,59), (25633,91), (23780,67), (16479,512)] (by decide +kernel)
private theorem r54891 : OptReplay.Span certDb 54891 54892 :=
  OptReplay.advanceRup certDb 54891 [(1412,501), (40558,477), (40784,493), (7562,468), (49993,453), (54888,491), (1260,106), (54889,419), (1239,34), (24824,402), (39267,3), (19885,99), (23190,19), (44591,123), (7270,26), (54890,459), (1248,74), (47582,91), (27672,115), (6819,59), (48810,82), (1254,474), (1263,498), (50054,451), (47039,411), (34084,443), (45552,512)] (by decide +kernel)
private theorem r54892 : OptReplay.Span certDb 54892 54893 :=
  OptReplay.advanceRup certDb 54892 [(47592,157), (47069,149), (871,189), (48893,181), (7374,512)] (by decide +kernel)
private theorem r54893 : OptReplay.Span certDb 54893 54894 :=
  OptReplay.advanceRup certDb 54893 [(6189,201), (6209,145), (48784,233), (14022,512)] (by decide +kernel)
private theorem r54894 : OptReplay.Span certDb 54894 54895 :=
  OptReplay.advanceRup certDb 54894 [(41578,477), (32,429), (21,501), (44827,461), (40148,437), (24957,396), (54891,512)] (by decide +kernel)
private theorem r54895 : OptReplay.Span certDb 54895 54896 :=
  OptReplay.advanceRup certDb 54895 [(48281,425), (7408,452), (7390,428), (35993,512)] (by decide +kernel)
private theorem r54896 : OptReplay.Span certDb 54896 54897 :=
  OptReplay.advanceRup certDb 54896 [(460,375), (48275,343), (743,287), (7439,368), (7420,336), (7377,280), (49274,512)] (by decide +kernel)
private theorem r54897 : OptReplay.Span certDb 54897 54898 :=
  OptReplay.advanceRup certDb 54897 [(371,393), (24397,505), (7442,508), (7460,394), (38363,411), (46540,466), (50403,429), (27415,427), (1242,512)] (by decide +kernel)
private theorem r54898 : OptReplay.Span certDb 54898 54899 :=
  OptReplay.advanceRup certDb 54898 [(46595,403), (46540,466), (1233,404), (27415,427), (47352,500), (31288,460), (1949,429), (1242,512)] (by decide +kernel)
private theorem r54899 : OptReplay.Span certDb 54899 54900 :=
  OptReplay.advanceRup certDb 54899 [(867,197), (7346,388), (45711,421), (16635,208), (7369,144), (972,177), (6009,161), (14034,188), (7380,164), (5838,512)] (by decide +kernel)
private theorem r54900 : OptReplay.Span certDb 54900 54901 :=
  OptReplay.advanceRup certDb 54900 [(7346,388), (45711,421), (369,401), (68,441), (1723,465), (38863,448), (1659,489), (1736,417), (7434,236), (54899,148), (47012,213), (5845,165), (40730,160), (7419,208), (14004,144), (6009,512)] (by decide +kernel)
private theorem r54901 : OptReplay.Span certDb 54901 54902 :=
  OptReplay.advanceRup certDb 54901 [(47012,213), (5987,197), (49343,237), (5993,165), (7408,448), (7434,488), (2432,465), (31773,417), (43931,144), (7419,208), (7380,160), (6009,512)] (by decide +kernel)
private theorem r54902 : OptReplay.Span certDb 54902 54903 :=
  OptReplay.advanceRup certDb 54902 [(47018,283), (653,339), (7476,280), (7510,336), (40833,288), (5065,305), (38038,329), (21391,298), (7508,330), (5165,512)] (by decide +kernel)
private theorem r54903 : OptReplay.Span certDb 54903 54904 :=
  OptReplay.advanceRup certDb 54903 [(49274,369), (5065,305), (7522,370), (31834,329), (26709,339), (7508,330), (21391,298), (4044,323), (53542,512)] (by decide +kernel)
private theorem r54904 : OptReplay.Span certDb 54904 54905 :=
  OptReplay.advanceRup certDb 54904 [(712,315), (22389,507), (7510,338), (26709,371), (3583,379), (37958,331), (5036,299), (7522,368), (7508,328), (7492,362), (36496,312), (4350,355), (4382,347), (14123,360), (14127,376), (434,512)] (by decide +kernel)
private theorem r54905 : OptReplay.Span certDb 54905 54906 :=
  OptReplay.advanceRup certDb 54905 [(26709,371), (3583,379), (37958,331), (7522,368), (31720,362), (22555,361), (4350,355), (14123,512)] (by decide +kernel)
private theorem r54906 : OptReplay.Span certDb 54906 54907 :=
  OptReplay.advanceRup certDb 54906 [(724,307), (7522,368), (22555,361), (7520,362), (41794,323), (4382,347), (28545,299), (38617,512)] (by decide +kernel)
private theorem r54907 : OptReplay.Span certDb 54907 54908 :=
  OptReplay.advanceRup certDb 54907 [(22389,507), (7476,282), (38747,321), (54904,336), (38043,289), (54905,339), (54906,370), (476,363), (45531,331), (7520,360), (7508,328), (23672,512)] (by decide +kernel)
private theorem r54908 : OptReplay.Span certDb 54908 54909 :=
  OptReplay.advanceRup certDb 54908 [(22389,507), (54902,259), (54907,280), (446,377), (54903,337), (38926,379), (7510,338), (23238,331), (26709,371), (7508,328), (7522,368), (14127,346), (38613,361), (29419,321), (19545,363), (7520,512)] (by decide +kernel)
private theorem r54909 : OptReplay.Span certDb 54909 54910 :=
  OptReplay.advanceRup certDb 54909 [(24502,329), (42274,512)] (by decide +kernel)
private theorem r54910 : OptReplay.Span certDb 54910 54911 :=
  OptReplay.advanceRup certDb 54910 [(446,377), (22389,507), (7522,368), (14127,346), (54909,362), (23039,267), (4343,355), (51570,331), (7508,328), (38613,361), (29419,321), (14123,512)] (by decide +kernel)
private theorem r54911 : OptReplay.Span certDb 54911 54912 :=
  OptReplay.advanceRup certDb 54911 [(475,355), (3967,331), (7508,328), (38036,368), (38613,361), (29419,321), (14123,512)] (by decide +kernel)
private theorem r54912 : OptReplay.Span certDb 54912 54913 :=
  OptReplay.advanceRup certDb 54912 [(33969,289), (7510,338), (754,265), (67,425), (58,489), (68,409), (41711,473), (7558,432), (7539,392), (40381,401), (31779,481), (54910,370), (54911,363), (7520,360), (14095,368), (42274,328), (38613,512)] (by decide +kernel)
private theorem r54913 : OptReplay.Span certDb 54913 54914 :=
  OptReplay.advanceRup certDb 54913 [(7408,196), (39807,209), (36811,213), (7419,512)] (by decide +kernel)
private theorem r54914 : OptReplay.Span certDb 54914 54915 :=
  OptReplay.advanceRup certDb 54914 [(784,253), (903,181), (7442,248), (7400,176), (54913,192), (43517,145), (48931,213), (7369,148), (7419,208), (5993,165), (5540,161), (7380,512)] (by decide +kernel)
private theorem r54915 : OptReplay.Span certDb 54915 54916 :=
  OptReplay.advanceRup certDb 54915 [(909,161), (47020,177), (7380,164), (7400,180), (48932,144), (5476,253), (5523,249), (7442,512)] (by decide +kernel)
private theorem r54916 : OptReplay.Span certDb 54916 54917 :=
  OptReplay.advanceRup certDb 54916 [(49287,157), (44743,173), (7376,152), (7390,168), (6008,512)] (by decide +kernel)
private theorem r54917 : OptReplay.Span certDb 54917 54918 :=
  OptReplay.advanceRup certDb 54917 [(43682,237), (51553,213), (7419,208), (54916,181), (7400,176), (912,153), (5994,217), (7376,156), (7426,220), (788,512)] (by decide +kernel)
private theorem r54918 : OptReplay.Span certDb 54918 54919 :=
  OptReplay.advanceRup certDb 54918 [(54917,253), (7442,248), (802,153), (47442,177), (7376,156), (7400,180), (6196,165), (53711,213), (7380,160), (7419,208), (5517,512)] (by decide +kernel)
private theorem r54919 : OptReplay.Span certDb 54919 54920 :=
  OptReplay.advanceRup certDb 54919 [(7430,224), (54918,197), (7408,192), (909,161), (47020,177), (7380,164), (7400,180), (54295,209), (837,245), (7419,212), (53163,133), (47012,149), (6054,221), (5463,253), (7355,156), (7369,144), (7426,216), (54915,152), (6094,512)] (by decide +kernel)
private theorem r54920 : OptReplay.Span certDb 54920 54921 :=
  OptReplay.advanceRup certDb 54920 [(806,217), (5541,209), (5554,161), (7426,220), (7419,212), (7380,164), (39639,512)] (by decide +kernel)
private theorem r54921 : OptReplay.Span certDb 54921 54922 :=
  OptReplay.advanceRup certDb 54921 [(54920,249), (7442,252), (52973,181), (781,237), (7400,176), (51553,213), (6139,209), (7419,512)] (by decide +kernel)
private theorem r54922 : OptReplay.Span certDb 54922 54923 :=
  OptReplay.advanceRup certDb 54922 [(900,165), (778,245), (52973,181), (52094,512)] (by decide +kernel)
private theorem r54923 : OptReplay.Span certDb 54923 54924 :=
  OptReplay.advanceRup certDb 54923 [(54914,157), (7376,152), (54921,193), (7408,196), (36811,213), (867,237), (897,205), (54922,253), (7442,248), (50663,172), (54913,177), (5986,181), (7400,512)] (by decide +kernel)
private theorem r54924 : OptReplay.Span certDb 54924 54925 :=
  OptReplay.advanceRup certDb 54924 [(54919,228), (54923,512)] (by decide +kernel)
private theorem r54925 : OptReplay.Span certDb 54925 54926 :=
  OptReplay.advanceRup certDb 54925 [(35117,449), (58,505), (27702,401), (166,425), (7527,384), (7558,456), (2458,417), (48338,481), (2440,409), (24418,496), (2058,473), (54924,512)] (by decide +kernel)
private theorem r54926 : OptReplay.Span certDb 54926 54927 :=
  OptReplay.advanceRup certDb 54926 [(7408,196), (36811,213), (867,237), (54922,253), (7442,248), (50663,172), (54913,177), (5986,181), (7400,512)] (by decide +kernel)
private theorem r54927 : OptReplay.Span certDb 54927 54928 :=
  OptReplay.advanceRup certDb 54927 [(5499,233), (5541,153), (969,145), (7434,236), (7376,156), (7369,148), (49343,512)] (by decide +kernel)
private theorem r54928 : OptReplay.Span certDb 54928 54929 :=
  OptReplay.advanceRup certDb 54928 [(54927,209), (7419,212), (47012,149), (48931,177), (7369,144), (7400,180), (5555,153), (903,157), (7376,512)] (by decide +kernel)
private theorem r54929 : OptReplay.Span certDb 54929 54930 :=
  OptReplay.advanceRup certDb 54929 [(36263,205), (54926,192), (54928,249), (7442,252), (52973,181), (781,237), (7400,176), (51553,213), (35389,209), (7419,512)] (by decide +kernel)
private theorem r54930 : OptReplay.Span certDb 54930 54931 :=
  OptReplay.advanceRup certDb 54930 [(878,233), (47020,177), (7434,236), (7400,180), (40610,173), (53746,141), (40718,149), (7390,168), (7369,144), (6005,209), (6020,137), (5522,249), (7419,212), (7442,252), (51554,512)] (by decide +kernel)
private theorem r54931 : OptReplay.Span certDb 54931 54932 :=
  OptReplay.advanceRup certDb 54931 [(54929,229), (7430,224), (54930,193), (7408,196), (54917,253), (7442,248), (799,233), (47442,177), (7434,236), (7400,180), (48893,512)] (by decide +kernel)
private theorem r54932 : OptReplay.Span certDb 54932 54933 :=
  OptReplay.advanceRup certDb 54932 [(54917,253), (7442,248), (802,153), (799,233), (7376,156), (7434,236), (5856,221), (48893,181), (7426,216), (7400,176), (5512,512)] (by decide +kernel)
private theorem r54933 : OptReplay.Span certDb 54933 54934 :=
  OptReplay.advanceRup certDb 54933 [(5522,169), (5511,217), (7390,172), (7426,220), (49548,512)] (by decide +kernel)
private theorem r54934 : OptReplay.Span certDb 54934 54935 :=
  OptReplay.advanceRup certDb 54934 [(7430,224), (54932,197), (7408,192), (878,233), (909,161), (7434,236), (7380,164), (54295,209), (7419,212), (39628,156), (54933,249), (7442,252), (40625,177), (5426,181), (7400,512)] (by decide +kernel)
private theorem r54935 : OptReplay.Span certDb 54935 54936 :=
  OptReplay.advanceRup certDb 54935 [(7376,152), (54921,512)] (by decide +kernel)
private theorem r54936 : OptReplay.Span certDb 54936 54937 :=
  OptReplay.advanceRup certDb 54936 [(806,217), (5505,233), (5541,209), (7426,220), (7434,236), (7419,212), (5829,512)] (by decide +kernel)
private theorem r54937 : OptReplay.Span certDb 54937 54938 :=
  OptReplay.advanceRup certDb 54937 [(5975,173), (5962,221), (7390,168), (7426,216), (5534,512)] (by decide +kernel)
private theorem r54938 : OptReplay.Span certDb 54938 54939 :=
  OptReplay.advanceRup certDb 54938 [(54934,228), (36263,205), (54926,192), (54935,156), (784,253), (903,181), (7442,248), (7400,176), (54937,213), (7419,208), (7396,172), (5499,233), (5844,237), (7434,512)] (by decide +kernel)
private theorem r54939 : OptReplay.Span certDb 54939 54940 :=
  OptReplay.advanceRup certDb 54939 [(7528,384), (54931,400), (36067,417), (54938,512)] (by decide +kernel)
private theorem r54940 : OptReplay.Span certDb 54940 54941 :=
  OptReplay.advanceRup certDb 54940 [(47442,177), (799,233), (7400,180), (7434,236), (48893,512)] (by decide +kernel)
private theorem r54941 : OptReplay.Span certDb 54941 54942 :=
  OptReplay.advanceRup certDb 54941 [(54929,229), (7430,224), (54930,193), (7408,196), (54940,249), (7442,252), (43682,237), (51553,213), (7434,232), (7419,208), (5887,177), (54916,181), (7400,512)] (by decide +kernel)
private theorem r54942 : OptReplay.Span certDb 54942 54943 :=
  OptReplay.advanceRup certDb 54942 [(7566,456), (54939,472), (2109,401), (54941,512)] (by decide +kernel)
private theorem r54943 : OptReplay.Span certDb 54943 54944 :=
  OptReplay.advanceRup certDb 54943 [(54940,249), (7442,252), (43682,237), (51553,213), (7434,232), (7419,208), (5889,145), (5887,177), (5883,217), (7369,148), (7400,180), (7426,220), (6064,205), (32833,512)] (by decide +kernel)
private theorem r54944 : OptReplay.Span certDb 54944 54945 :=
  OptReplay.advanceRup certDb 54944 [(7430,224), (54943,197), (7408,192), (47020,177), (878,233), (909,161), (7400,180), (7434,236), (7380,164), (5880,149), (5425,253), (7369,144), (7442,248), (5523,512)] (by decide +kernel)
private theorem r54945 : OptReplay.Span certDb 54945 54946 :=
  OptReplay.advanceRup certDb 54945 [(7528,384), (54925,489), (7566,456), (24418,496), (54942,424), (2826,473), (2143,401), (337,417), (54944,228), (36263,205), (54926,192), (54935,156), (784,253), (903,181), (7442,248), (7400,176), (54927,209), (43517,145), (7419,212), (7369,148), (47012,512)] (by decide +kernel)
private theorem r54946 : OptReplay.Span certDb 54946 54947 :=
  OptReplay.advanceRup certDb 54946 [(54928,249), (54935,156), (7442,252), (784,512)] (by decide +kernel)
private theorem r54947 : OptReplay.Span certDb 54947 54948 :=
  OptReplay.advanceRup certDb 54947 [(49928,175), (45001,255), (446,377), (753,273), (754,265), (21890,297), (7443,382), (7370,278), (7391,302), (3344,271), (40051,327), (7360,142), (7409,198), (6111,167), (40803,158), (54758,512)] (by decide +kernel)
private theorem r54948 : OptReplay.Span certDb 54948 54949 :=
  OptReplay.advanceRup certDb 54948 [(25076,275), (3584,339), (20058,363), (25707,306), (7510,336), (14095,368), (47723,512)] (by decide +kernel)
private theorem r54949 : OptReplay.Span certDb 54949 54950 :=
  OptReplay.advanceRup certDb 54949 [(7460,266), (751,259), (54948,379), (7524,376), (47024,512)] (by decide +kernel)
private theorem r54950 : OptReplay.Span certDb 54950 54951 :=
  OptReplay.advanceRup certDb 54950 [(54949,264), (25752,305), (38966,361), (48788,377), (21379,306), (7520,362), (7524,378), (35710,322), (31771,512)] (by decide +kernel)
private theorem r54951 : OptReplay.Span certDb 54951 54952 :=
  OptReplay.advanceRup certDb 54951 [(22389,507), (52560,321), (54947,281), (7476,282), (54950,512)] (by decide +kernel)
private theorem r54952 : OptReplay.Span certDb 54952 54953 :=
  OptReplay.advanceRup certDb 54952 [(7524,378), (7443,382), (391,303), (7391,296), (545,361), (43360,305), (7520,362), (21379,306), (41781,339), (20058,512)] (by decide +kernel)
private theorem r54953 : OptReplay.Span certDb 54953 54954 :=
  OptReplay.advanceRup certDb 54953 [(49928,175), (45001,255), (54952,376), (35131,361), (41974,305), (7520,362), (31115,369), (21379,306), (38409,267), (724,275), (571,355), (30236,379), (7286,278), (49304,246), (682,327), (49021,199), (7409,512)] (by decide +kernel)
private theorem r54954 : OptReplay.Span certDb 54954 54955 :=
  OptReplay.advanceRup certDb 54954 [(1252,214), (948,207), (54795,512)] (by decide +kernel)
private theorem r54955 : OptReplay.Span certDb 54955 54956 :=
  OptReplay.advanceRup certDb 54955 [(54953,265), (7409,326), (7460,266), (682,279), (25076,275), (7286,512)] (by decide +kernel)
private theorem r54956 : OptReplay.Span certDb 54956 54957 :=
  OptReplay.advanceRup certDb 54956 [(7286,274), (7370,272), (724,307), (25076,267), (542,361), (21379,304), (7460,264), (7520,362), (39847,329), (4382,347), (14098,512)] (by decide +kernel)
private theorem r54957 : OptReplay.Span certDb 54957 54958 :=
  OptReplay.advanceRup certDb 54957 [(7278,14), (14098,346), (1080,111), (52785,31), (43485,323), (1261,238), (7319,70), (6553,79), (37030,247), (40351,512)] (by decide +kernel)
private theorem r54958 : OptReplay.Span certDb 54958 54959 :=
  OptReplay.advanceRup certDb 54958 [(22389,507), (37976,426), (29417,329), (36684,361), (7520,362), (54957,266), (751,259), (674,331), (38409,307), (34760,290), (38042,299), (21379,304), (27313,379), (4363,355), (7524,376), (50125,297), (21399,352), (21413,336), (41515,512)] (by decide +kernel)
private theorem r54959 : OptReplay.Span certDb 54959 54960 :=
  OptReplay.advanceRup certDb 54959 [(31210,345), (28524,329), (7462,512)] (by decide +kernel)
private theorem r54960 : OptReplay.Span certDb 54960 54961 :=
  OptReplay.advanceRup certDb 54960 [(7541,474), (54956,278), (682,327), (755,271), (54958,265), (7460,266), (25076,275), (54959,305), (34686,369), (21379,306), (14095,362), (38409,512)] (by decide +kernel)
private theorem r54961 : OptReplay.Span certDb 54961 54962 :=
  OptReplay.advanceRup certDb 54961 [(25076,275), (25079,378), (34746,339), (38409,363), (3613,299), (7510,336), (14095,368), (36702,512)] (by decide +kernel)
private theorem r54962 : OptReplay.Span certDb 54962 54963 :=
  OptReplay.advanceRup certDb 54962 [(22389,507), (7460,266), (54961,307), (21379,304), (25707,379), (676,329), (7524,376), (27347,512)] (by decide +kernel)
private theorem r54963 : OptReplay.Span certDb 54963 54964 :=
  OptReplay.advanceRup certDb 54963 [(49928,175), (726,273), (25755,376), (7370,278), (3732,297), (3629,369), (7391,302), (5101,335), (3848,375), (7416,206), (7439,246), (40725,512)] (by decide +kernel)
private theorem r54964 : OptReplay.Span certDb 54964 54965 :=
  OptReplay.advanceRup certDb 54964 [(54954,199), (1252,214), (40770,23), (7528,384), (25788,425), (34004,393), (22389,507), (54955,320), (54960,280), (54962,264), (29417,329), (52805,337), (36684,361), (7510,338), (54963,305), (28549,377), (21379,306), (25228,267), (7524,378), (30236,512)] (by decide +kernel)
private theorem r54965 : OptReplay.Span certDb 54965 54966 :=
  OptReplay.advanceRup certDb 54965 [(7528,384), (29417,329), (52805,337), (36684,361), (7510,338), (54963,305), (28549,377), (21379,306), (25228,267), (7524,378), (21388,354), (49317,323), (20431,512)] (by decide +kernel)
private theorem r54966 : OptReplay.Span certDb 54966 54967 :=
  OptReplay.advanceRup certDb 54966 [(22389,507), (22750,363), (7520,360), (34481,377), (7524,378), (21388,354), (25294,339), (3553,299), (21391,512)] (by decide +kernel)
private theorem r54967 : OptReplay.Span certDb 54967 54968 :=
  OptReplay.advanceRup certDb 54967 [(7528,384), (25788,425), (54966,328), (32084,337), (3716,377), (49277,361), (7510,338), (25228,512)] (by decide +kernel)
private theorem r54968 : OptReplay.Span certDb 54968 54969 :=
  OptReplay.advanceRup certDb 54968 [(54967,304), (5052,337), (52909,361), (7510,338), (7520,362), (48399,512)] (by decide +kernel)
private theorem r54969 : OptReplay.Span certDb 54969 54970 :=
  OptReplay.advanceRup certDb 54969 [(7476,280), (7528,384), (34004,393), (19059,496), (22389,507), (54965,265), (7460,266), (54968,307), (24074,329), (21379,304), (27347,377), (52909,361), (7524,378), (21388,354), (7520,362), (44269,512)] (by decide +kernel)
private theorem r54970 : OptReplay.Span certDb 54970 54971 :=
  OptReplay.advanceRup certDb 54970 [(7528,384), (34004,393), (19059,496), (25788,425), (243,473), (312,401), (1260,106), (1236,26), (18505,99), (44369,19), (22389,507), (778,245), (52973,181), (781,237), (784,157), (54922,197), (49876,148), (53545,141), (7400,176), (51553,213), (7434,232), (7376,152), (5443,189), (7419,208), (5724,241), (984,201), (6146,129), (1021,145), (5507,249), (45609,137), (971,169), (6080,217), (7390,172), (7426,220), (44738,205), (5446,165), (36480,118), (48543,87), (40770,23), (1252,214), (50009,151), (54951,257), (41299,262), (54954,199), (54964,283), (7476,280), (54969,321), (7409,326), (682,279), (7286,274), (7370,272), (726,305), (22747,369), (21379,306), (31574,339), (7510,336), (3711,377), (7524,378), (21388,354), (35825,512)] (by decide +kernel)
private theorem r54971 : OptReplay.Span certDb 54971 54972 :=
  OptReplay.advanceRup certDb 54971 [(40770,23), (54954,199), (7409,326), (682,279), (7286,274), (7370,272), (651,339), (726,305), (753,257), (7510,336), (41271,310), (4904,345), (44966,319), (38923,313), (7405,512)] (by decide +kernel)
private theorem r54972 : OptReplay.Span certDb 54972 54973 :=
  OptReplay.advanceRup certDb 54972 [(37093,79), (37092,207), (1249,512)] (by decide +kernel)
private theorem r54973 : OptReplay.Span certDb 54973 54974 :=
  OptReplay.advanceRup certDb 54973 [(54954,199), (7409,326), (54971,307), (21379,304), (682,279), (726,273), (7370,512)] (by decide +kernel)
private theorem r54974 : OptReplay.Span certDb 54974 54975 :=
  OptReplay.advanceRup certDb 54974 [(54954,199), (7409,326), (54973,263), (41299,256), (21890,297), (753,273), (7391,302), (7370,278), (44736,271), (47832,319), (53844,311), (7405,312), (41271,304), (715,512)] (by decide +kernel)
private theorem r54975 : OptReplay.Span certDb 54975 54976 :=
  OptReplay.advanceRup certDb 54975 [(49928,175), (7419,208), (807,169), (804,217), (808,129), (39807,177), (7390,172), (7426,220), (7400,180), (54323,133), (979,205), (53612,141), (1004,189), (5681,245), (50447,151), (6066,197), (6070,157), (51562,165), (40610,237), (7376,152), (43579,191), (810,185), (5547,145), (48944,87), (54972,118), (40770,23), (54954,199), (7409,326), (54974,281), (7476,282), (54950,257), (41299,262), (682,279), (7286,274), (7370,272), (724,307), (25076,267), (21379,304), (7460,264), (45235,512)] (by decide +kernel)
private theorem r54976 : OptReplay.Span certDb 54976 54977 :=
  OptReplay.advanceRup certDb 54976 [(36811,197), (47012,149), (36930,181), (7374,156), (7387,220), (5962,512)] (by decide +kernel)
private theorem r54977 : OptReplay.Span certDb 54977 54978 :=
  OptReplay.advanceRup certDb 54977 [(5960,181), (5829,237), (7400,176), (7434,232), (5508,512)] (by decide +kernel)
private theorem r54978 : OptReplay.Span certDb 54978 54979 :=
  OptReplay.advanceRup certDb 54978 [(53427,437), (46217,477), (368,413), (373,405), (41723,493), (47012,149), (7369,144), (54977,221), (7426,216), (48356,180), (903,157), (7376,152), (806,512)] (by decide +kernel)
private theorem r54979 : OptReplay.Span certDb 54979 54980 :=
  OptReplay.advanceRup certDb 54979 [(52909,361), (28524,329), (7520,362), (31771,307), (43485,347), (31785,379), (14098,266), (19551,512)] (by decide +kernel)
private theorem r54980 : OptReplay.Span certDb 54980 54981 :=
  OptReplay.advanceRup certDb 54980 [(54956,278), (682,327), (7319,322), (54979,305), (21379,306), (41271,310), (724,275), (31771,363), (27624,375), (47418,111), (3340,383), (41379,367), (40540,512)] (by decide +kernel)
private theorem r54981 : OptReplay.Span certDb 54981 54982 :=
  OptReplay.advanceRup certDb 54981 [(45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54945,448), (7528,384), (34004,393), (19059,496), (25788,425), (243,473), (312,401), (35186,417), (54925,489), (52922,500), (41729,444), (40549,491), (1260,106), (49053,123), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (46308,467), (40550,499), (36387,115), (54946,193), (54970,253), (7442,248), (54978,213), (7419,208), (807,169), (804,217), (808,129), (798,241), (39807,177), (7390,172), (7426,220), (7400,180), (54323,133), (979,205), (53612,141), (5681,245), (6066,197), (6070,157), (51562,165), (40610,237), (1004,189), (43579,191), (48944,87), (7376,152), (7434,232), (1246,62), (1252,214), (5503,201), (5547,145), (54975,320), (50447,151), (54972,118), (52560,257), (40770,23), (43581,78), (41299,262), (44870,71), (54969,282), (54980,280), (54962,264), (29417,329), (626,345), (52805,337), (36684,361), (7510,338), (54963,305), (33562,377), (25228,267), (21379,306), (37512,331), (25639,259), (7524,378), (30253,512)] (by decide +kernel)
private theorem r54982 : OptReplay.Span certDb 54982 54983 :=
  OptReplay.advanceRup certDb 54982 [(47442,177), (799,233), (807,169), (7400,180), (7434,236), (7390,172), (40610,512)] (by decide +kernel)
private theorem r54983 : OptReplay.Span certDb 54983 54984 :=
  OptReplay.advanceRup certDb 54983 [(44738,205), (783,237), (7413,512)] (by decide +kernel)
private theorem r54984 : OptReplay.Span certDb 54984 54985 :=
  OptReplay.advanceRup certDb 54984 [(54982,249), (7442,252), (54983,173), (7390,168), (971,177), (6007,161), (5888,233), (7400,180), (7380,164), (7434,236), (5425,512)] (by decide +kernel)
private theorem r54985 : OptReplay.Span certDb 54985 54986 :=
  OptReplay.advanceRup certDb 54985 [(47012,149), (51553,236), (786,221), (5417,205), (53548,141), (782,189), (5419,181), (48518,512)] (by decide +kernel)
private theorem r54986 : OptReplay.Span certDb 54986 54987 :=
  OptReplay.advanceRup certDb 54986 [(53383,22), (48998,238), (45814,207), (36826,79), (1249,512)] (by decide +kernel)
private theorem r54987 : OptReplay.Span certDb 54987 54988 :=
  OptReplay.advanceRup certDb 54987 [(40725,247), (915,223), (1264,118), (1255,94), (41797,63), (51481,71), (35045,512)] (by decide +kernel)
private theorem r54988 : OptReplay.Span certDb 54988 54989 :=
  OptReplay.advanceRup certDb 54988 [(47012,149), (49928,175), (54985,253), (7442,248), (47442,177), (799,233), (802,153), (7400,180), (7434,236), (7376,156), (958,205), (5866,189), (962,173), (6055,221), (1243,46), (52983,39), (54986,151), (1234,22), (54987,207), (1249,78), (35813,87), (20166,127), (49401,7), (7160,31), (7140,71), (40102,119), (7273,102), (40715,512)] (by decide +kernel)
private theorem r54989 : OptReplay.Span certDb 54989 54990 :=
  OptReplay.advanceRup certDb 54989 [(50218,63), (40102,119), (44692,70), (49111,512)] (by decide +kernel)
private theorem r54990 : OptReplay.Span certDb 54990 54991 :=
  OptReplay.advanceRup certDb 54990 [(48823,143), (54563,255), (1234,22), (41285,198), (40803,158), (45869,167), (45870,246), (41292,174), (54989,79), (1249,206), (53705,191), (918,223), (1246,62), (1255,94), (44853,512)] (by decide +kernel)
private theorem r54991 : OptReplay.Span certDb 54991 54992 :=
  OptReplay.advanceRup certDb 54991 [(1249,206), (35810,39), (53705,191), (1246,62), (42059,94), (41797,119), (44861,247), (1264,512)] (by decide +kernel)
private theorem r54992 : OptReplay.Span certDb 54992 54993 :=
  OptReplay.advanceRup certDb 54992 [(54991,78), (35813,87), (40102,119), (1264,246), (37063,239), (49111,71), (44857,191), (54989,175), (44692,62), (47540,39), (45819,206), (35022,95), (42059,512)] (by decide +kernel)
private theorem r54993 : OptReplay.Span certDb 54993 54994 :=
  OptReplay.advanceRup certDb 54993 [(44857,191), (814,239), (44752,15), (45839,111), (44986,31), (7281,118), (54495,87), (44809,103), (1258,230), (35935,94), (49647,47), (39839,512)] (by decide +kernel)
private theorem r54994 : OptReplay.Span certDb 54994 54995 :=
  OptReplay.advanceRup certDb 54994 [(29417,329), (52805,337), (36684,361), (50079,313), (7420,342), (36606,289), (7405,318), (50219,512)] (by decide +kernel)
private theorem r54995 : OptReplay.Span certDb 54995 54996 :=
  OptReplay.advanceRup certDb 54995 [(7528,384), (34004,393), (25788,425), (52560,257), (48823,143), (54994,265), (7460,266), (54962,283), (7360,270), (54968,307), (739,295), (21379,304), (7381,288), (5052,337), (31210,345), (31225,512)] (by decide +kernel)
private theorem r54996 : OptReplay.Span certDb 54996 54997 :=
  OptReplay.advanceRup certDb 54996 [(7476,282), (7377,286), (392,383), (555,359), (7345,378), (7336,354), (418,512)] (by decide +kernel)
private theorem r54997 : OptReplay.Span certDb 54997 54998 :=
  OptReplay.advanceRup certDb 54997 [(29417,329), (52805,337), (36684,361), (7416,334), (7420,342), (7435,366), (4216,512)] (by decide +kernel)
private theorem r54998 : OptReplay.Span certDb 54998 54999 :=
  OptReplay.advanceRup certDb 54998 [(7528,384), (34004,393), (25788,425), (52560,257), (48823,143), (47637,39), (49647,47), (35024,127), (6526,55), (1243,174), (37617,159), (52059,255), (7425,222), (21632,167), (54996,280), (54995,190), (53705,207), (863,239), (54997,265), (7460,266), (54962,283), (7360,270), (54968,307), (739,295), (21379,304), (7381,288), (5052,337), (31210,345), (31225,512)] (by decide +kernel)
private theorem r54999 : OptReplay.Span certDb 54999 55000 :=
  OptReplay.advanceRup certDb 54999 [(1255,222), (7528,384), (34004,393), (25788,425), (52560,257), (48823,143), (53705,207), (22850,14), (863,239), (40029,159), (922,167), (6316,127), (54996,280), (54997,265), (7460,266), (54962,283), (7360,270), (54968,307), (739,295), (21379,304), (7381,288), (5052,337), (31210,345), (31225,512)] (by decide +kernel)
private theorem r55000 : OptReplay.Span certDb 55000 55001 :=
  OptReplay.advanceRup certDb 55000 [(1255,222), (52299,174), (40422,207), (5826,239), (33815,159), (44752,15), (8882,512)] (by decide +kernel)
private theorem r55001 : OptReplay.Span certDb 55001 55002 :=
  OptReplay.advanceRup certDb 55001 [(7476,282), (54996,126), (7377,286), (6316,15), (25388,279), (54501,271), (7286,274), (7278,266), (25076,512)] (by decide +kernel)
private theorem r55002 : OptReplay.Span certDb 55002 55003 :=
  OptReplay.advanceRup certDb 55002 [(41299,262), (751,259), (25076,275), (32596,347), (7286,278), (7333,350), (682,327), (46184,367), (40019,311), (7319,322), (41271,304), (54979,512)] (by decide +kernel)
private theorem r55003 : OptReplay.Span certDb 55003 55004 :=
  OptReplay.advanceRup certDb 55003 [(7528,384), (34004,393), (25788,425), (52560,257), (41299,262), (48823,143), (44870,71), (54993,247), (1264,118), (37002,87), (44809,103), (1258,230), (54998,95), (1255,222), (42847,255), (54999,191), (55000,167), (54995,281), (7476,282), (55001,158), (5953,199), (5793,239), (53468,207), (44752,15), (55002,267), (7460,264), (7278,270), (29417,329), (36684,361), (7416,334), (7435,366), (507,512)] (by decide +kernel)
private theorem r55004 : OptReplay.Span certDb 55004 55005 :=
  OptReplay.advanceRup certDb 55004 [(55003,63), (1246,190), (44857,247), (53705,207), (35704,230), (1264,118), (34606,30), (54499,15), (1148,95), (22850,512)] (by decide +kernel)
private theorem r55005 : OptReplay.Span certDb 55005 55006 :=
  OptReplay.advanceRup certDb 55005 [(1249,206), (53705,191), (1246,62), (1255,222), (47539,118), (48763,7), (43534,46), (47105,159), (42895,255), (47595,87), (7272,70), (1057,127), (40422,167), (34982,103), (54996,280), (54995,512)] (by decide +kernel)
private theorem r55006 : OptReplay.Span certDb 55006 55007 :=
  OptReplay.advanceRup certDb 55006 [(7528,384), (34004,393), (25788,425), (52560,257), (47012,149), (53746,141), (958,205), (5866,189), (962,173), (5419,253), (7390,168), (7442,248), (811,129), (809,185), (801,233), (5529,161), (5527,177), (5520,201), (5561,153), (5553,193), (5492,241), (41673,137), (41299,262), (7380,164), (7376,156), (6054,221), (54990,150), (54992,23), (55004,79), (1249,206), (53705,191), (1246,62), (55005,94), (48310,103), (52846,47), (35024,127), (34999,512)] (by decide +kernel)
private theorem r55007 : OptReplay.Span certDb 55007 55008 :=
  OptReplay.advanceRup certDb 55007 [(48823,143), (1249,206), (44874,95), (33863,247), (918,159), (40422,167), (48763,7), (1264,118), (54995,281), (7272,86), (7476,282), (7377,286), (1048,127), (392,383), (25388,279), (54501,271), (7443,376), (7345,378), (7286,274), (7360,264), (35131,361), (3612,299), (3583,339), (7520,362), (38617,512)] (by decide +kernel)
private theorem r55008 : OptReplay.Span certDb 55008 55009 :=
  OptReplay.advanceRup certDb 55008 [(52299,174), (33863,247), (42061,239), (918,159), (917,199), (40422,167), (1264,118), (41279,230), (37391,39), (54995,281), (37002,87), (32408,6), (7476,282), (55001,102), (7377,286), (23785,15), (25388,279), (54501,271), (7286,274), (7278,266), (25076,512)] (by decide +kernel)
private theorem r55009 : OptReplay.Span certDb 55009 55010 :=
  OptReplay.advanceRup certDb 55009 [(37002,87), (50110,14), (55001,102), (29161,512)] (by decide +kernel)
private theorem r55010 : OptReplay.Span certDb 55010 55011 :=
  OptReplay.advanceRup certDb 55010 [(7360,264), (7278,266), (29417,329), (751,259), (25076,275), (32596,347), (7416,334), (7286,278), (7333,350), (4767,512)] (by decide +kernel)
private theorem r55011 : OptReplay.Span certDb 55011 55012 :=
  OptReplay.advanceRup certDb 55011 [(755,279), (739,295), (7286,274), (7381,288), (724,307), (622,345), (40822,313), (21379,304), (34693,361), (7405,318), (7435,366), (34704,311), (43603,512)] (by decide +kernel)
private theorem r55012 : OptReplay.Span certDb 55012 55013 :=
  OptReplay.advanceRup certDb 55012 [(37002,87), (52157,150), (54400,230), (7476,282), (55009,158), (5793,239), (5610,247), (33815,167), (55011,271), (55010,14), (6316,127), (39851,512)] (by decide +kernel)
private theorem r55013 : OptReplay.Span certDb 55013 55014 :=
  OptReplay.advanceRup certDb 55013 [(7528,384), (34004,393), (25788,425), (52560,257), (48823,143), (19059,496), (312,401), (22389,507), (54994,265), (7460,266), (54962,283), (7360,270), (54968,307), (755,279), (24074,329), (21379,304), (7286,274), (27347,377), (34797,379), (7524,512)] (by decide +kernel)
private theorem r55014 : OptReplay.Span certDb 55014 55015 :=
  OptReplay.advanceRup certDb 55014 [(7476,282), (47012,149), (7386,164), (5417,205), (52157,150), (39628,156), (788,221), (44863,222), (44871,71), (50220,255), (48823,143), (7528,384), (34004,393), (55008,207), (54400,230), (55012,119), (1264,246), (47530,86), (814,239), (5583,159), (819,167), (48800,127), (7377,286), (55011,271), (392,383), (25388,279), (7360,264), (7345,378), (7286,274), (29417,329), (34781,259), (3612,299), (49301,291), (25076,267), (7450,512)] (by decide +kernel)
private theorem r55015 : OptReplay.Span certDb 55015 55016 :=
  OptReplay.advanceRup certDb 55015 [(47012,149), (7386,164), (5417,205), (52157,150), (39628,156), (788,221), (44863,222), (44871,71), (50220,255), (7528,384), (34004,393), (19059,496), (243,473), (312,401), (55007,78), (55013,281), (55014,94), (48310,103), (50119,118), (6526,55), (55001,158), (40017,512)] (by decide +kernel)
private theorem r55016 : OptReplay.Span certDb 55016 55017 :=
  OptReplay.advanceRup certDb 55016 [(7528,384), (34004,393), (25788,425), (1233,402), (46595,395), (52560,257), (312,401), (7419,212), (47012,149), (7369,144), (243,473), (52990,245), (35186,417), (54918,197), (19059,496), (46308,467), (55006,181), (7400,176), (7386,164), (47442,249), (1013,185), (852,241), (1021,153), (5894,233), (911,161), (907,201), (48934,129), (45016,189), (39628,156), (7442,252), (39809,137), (41299,262), (49281,141), (788,221), (5477,173), (52157,150), (5417,205), (44859,191), (1246,62), (44863,222), (50220,255), (52299,174), (55015,22), (54991,78), (50218,512)] (by decide +kernel)
private theorem r55017 : OptReplay.Span certDb 55017 55018 :=
  OptReplay.advanceRup certDb 55017 [(47012,149), (49939,141), (7365,512)] (by decide +kernel)
private theorem r55018 : OptReplay.Span certDb 55018 55019 :=
  OptReplay.advanceRup certDb 55018 [(799,249), (5894,177), (7442,252), (7400,180), (5419,512)] (by decide +kernel)
private theorem r55019 : OptReplay.Span certDb 55019 55020 :=
  OptReplay.advanceRup certDb 55019 [(724,307), (25076,267), (567,331), (418,379), (27442,265), (7460,512)] (by decide +kernel)
private theorem r55020 : OptReplay.Span certDb 55020 55021 :=
  OptReplay.advanceRup certDb 55020 [(7460,264), (7278,270), (53411,383), (41704,512)] (by decide +kernel)
private theorem r55021 : OptReplay.Span certDb 55021 55022 :=
  OptReplay.advanceRup certDb 55021 [(44845,111), (46560,15), (49647,47), (35024,127), (6526,55), (54802,199), (33625,159), (54996,280), (7409,326), (682,279), (631,343), (24431,359), (7286,274), (7420,336), (7336,354), (55019,283), (55020,266), (3555,379), (7345,382), (54876,307), (35988,310), (46388,512)] (by decide +kernel)
private theorem r55022 : OptReplay.Span certDb 55022 55023 :=
  OptReplay.advanceRup certDb 55022 [(681,295), (52161,319), (40423,375), (7381,288), (7405,312), (7439,368), (17288,512)] (by decide +kernel)
private theorem r55023 : OptReplay.Span certDb 55023 55024 :=
  OptReplay.advanceRup certDb 55023 [(861,239), (6153,207), (50311,512)] (by decide +kernel)
private theorem r55024 : OptReplay.Span certDb 55024 55025 :=
  OptReplay.advanceRup certDb 55024 [(44870,71), (7272,6), (48823,143), (55001,280), (55023,199), (7409,326), (682,279), (631,343), (24431,359), (55022,383), (7286,274), (7420,336), (7336,354), (41704,271), (7360,264), (678,329), (52809,377), (40616,305), (7524,378), (21379,306), (35825,512)] (by decide +kernel)
private theorem r55025 : OptReplay.Span certDb 55025 55026 :=
  OptReplay.advanceRup certDb 55025 [(5419,253), (962,173), (37002,87), (44809,103), (5866,189), (1246,62), (48823,143), (22389,507), (42847,255), (52299,174), (55021,95), (55000,167), (55024,158), (5953,199), (5793,239), (7409,326), (44752,15), (682,279), (631,343), (681,295), (24431,359), (55022,383), (7286,274), (7420,336), (7381,288), (7336,354), (41704,271), (7360,264), (7278,266), (44223,377), (3555,379), (7524,512)] (by decide +kernel)
private theorem r55026 : OptReplay.Span certDb 55026 55027 :=
  OptReplay.advanceRup certDb 55026 [(958,205), (962,173), (55017,236), (5419,253), (5866,189), (1246,62), (6054,221), (47540,39), (47012,149), (54993,247), (1264,118), (37002,87), (44845,111), (44809,103), (40757,31), (1258,230), (55025,223), (1255,94), (7425,254), (35022,207), (49275,512)] (by decide +kernel)
private theorem r55027 : OptReplay.Span certDb 55027 55028 :=
  OptReplay.advanceRup certDb 55027 [(52059,175), (42895,223), (1243,46), (1255,94), (48310,103), (52846,512)] (by decide +kernel)
private theorem r55028 : OptReplay.Span certDb 55028 55029 :=
  OptReplay.advanceRup certDb 55028 [(6054,221), (55017,236), (5866,189), (1246,62), (5419,253), (962,173), (958,205), (48823,143), (47012,149), (7528,384), (22389,507), (55026,79), (1249,206), (55027,255), (40422,167), (41292,174), (5624,247), (6153,199), (1264,118), (7425,222), (7409,326), (23559,95), (682,279), (631,343), (681,295), (55022,383), (43534,46), (7286,274), (7420,336), (7381,288), (41704,271), (1057,127), (39820,15), (7360,264), (7278,266), (7345,378), (44223,377), (34797,512)] (by decide +kernel)
private theorem r55029 : OptReplay.Span certDb 55029 55030 :=
  OptReplay.advanceRup certDb 55029 [(33969,336), (5063,305), (5285,313), (47454,369), (41271,310), (48619,512)] (by decide +kernel)
private theorem r55030 : OptReplay.Span certDb 55030 55031 :=
  OptReplay.advanceRup certDb 55030 [(48823,143), (22389,507), (55028,256), (54950,283), (7476,280), (446,377), (754,265), (7524,378), (7460,266), (7360,270), (755,279), (7286,274), (55029,289), (40833,337), (7510,338), (43324,290), (3582,512)] (by decide +kernel)
private theorem r55031 : OptReplay.Span certDb 55031 55032 :=
  OptReplay.advanceRup certDb 55031 [(7510,338), (3515,363), (3582,291), (7520,360), (43324,275), (41666,329), (42274,512)] (by decide +kernel)
private theorem r55032 : OptReplay.Span certDb 55032 55033 :=
  OptReplay.advanceRup certDb 55032 [(22389,507), (54950,283), (7476,280), (446,377), (754,265), (7524,378), (7460,266), (55031,336), (49274,369), (40833,288), (5065,305), (38038,329), (21379,306), (22750,363), (27312,322), (14095,274), (49306,512)] (by decide +kernel)
private theorem r55033 : OptReplay.Span certDb 55033 55034 :=
  OptReplay.advanceRup certDb 55033 [(914,153), (48934,177), (803,249), (7376,156), (7400,180), (7442,252), (5426,512)] (by decide +kernel)
private theorem r55034 : OptReplay.Span certDb 55034 55035 :=
  OptReplay.advanceRup certDb 55034 [(55017,236), (958,205), (5866,189), (962,173), (5419,253), (47084,221), (7390,168), (48790,164), (7442,248), (54992,23), (809,185), (5529,161), (5527,177), (5492,241), (41673,137), (55030,512)] (by decide +kernel)
private theorem r55035 : OptReplay.Span certDb 55035 55036 :=
  OptReplay.advanceRup certDb 55035 [(22389,507), (34797,376), (44222,305), (42727,329), (21379,306), (27312,322), (49306,512)] (by decide +kernel)
private theorem r55036 : OptReplay.Span certDb 55036 55037 :=
  OptReplay.advanceRup certDb 55036 [(22389,507), (7460,266), (7360,270), (755,279), (7286,274), (535,363), (25076,283), (7520,360), (7476,280), (55035,379), (7524,376), (54876,307), (44222,305), (21379,512)] (by decide +kernel)
private theorem r55037 : OptReplay.Span certDb 55037 55038 :=
  OptReplay.advanceRup certDb 55037 [(22389,507), (678,329), (52809,377), (40616,305), (25639,259), (7524,378), (21379,306), (37512,331), (25294,339), (30253,266), (21391,298), (3553,355), (3613,283), (21388,512)] (by decide +kernel)
private theorem r55038 : OptReplay.Span certDb 55038 55039 :=
  OptReplay.advanceRup certDb 55038 [(392,287), (7377,158), (6044,199), (5610,247), (6049,167), (7409,326), (55022,512)] (by decide +kernel)
private theorem r55039 : OptReplay.Span certDb 55039 55040 :=
  OptReplay.advanceRup certDb 55039 [(44589,371), (34781,259), (426,315), (20058,338), (38040,291), (41973,512)] (by decide +kernel)
private theorem r55040 : OptReplay.Span certDb 55040 55041 :=
  OptReplay.advanceRup certDb 55040 [(55036,264), (55037,281), (7476,282), (55038,383), (7443,376), (35131,361), (41974,305), (31115,369), (41979,273), (7520,362), (21379,306), (19323,329), (22750,267), (44589,371), (724,275), (16772,512)] (by decide +kernel)
private theorem r55041 : OptReplay.Span certDb 55041 55042 :=
  OptReplay.advanceRup certDb 55041 [(55032,257), (48823,143), (55040,337), (7510,338), (7420,342), (631,327), (635,279), (7319,322), (7286,274), (24629,512)] (by decide +kernel)
private theorem r55042 : OptReplay.Span certDb 55042 55043 :=
  OptReplay.advanceRup certDb 55042 [(1233,402), (46595,395), (46308,467), (55032,257), (7419,212), (52990,245), (55017,236), (55033,129), (41299,262), (47012,149), (7369,144), (54918,197), (7376,156), (54915,193), (55034,181), (7400,176), (7386,164), (47442,249), (1013,185), (852,241), (911,161), (45016,189), (7442,252), (39809,137), (1246,62), (786,221), (5417,205), (44863,222), (50220,255), (44871,71), (52299,174), (55041,22), (54991,78), (50218,512)] (by decide +kernel)
private theorem r55043 : OptReplay.Span certDb 55043 55044 :=
  OptReplay.advanceRup certDb 55043 [(802,249), (912,177), (7442,252), (7400,180), (5419,512)] (by decide +kernel)
private theorem r55044 : OptReplay.Span certDb 55044 55045 :=
  OptReplay.advanceRup certDb 55044 [(55017,236), (47012,149), (54983,173), (786,221), (5417,205), (782,189), (5419,181), (44859,512)] (by decide +kernel)
private theorem r55045 : OptReplay.Span certDb 55045 55046 :=
  OptReplay.advanceRup certDb 55045 [(7419,212), (52990,245), (55017,236), (55043,153), (7376,156), (54915,193), (1233,402), (46595,395), (46308,467), (55032,257), (55033,129), (41299,262), (47012,149), (7369,144), (55018,233), (48823,143), (54918,197), (55042,190), (44857,247), (863,239), (40029,159), (988,199), (7409,326), (631,343), (7420,336), (55044,253), (7442,248), (47442,177), (41673,137), (7400,180), (958,205), (5866,189), (962,173), (47084,221), (7390,168), (54992,23), (53705,207), (5520,201), (55036,264), (55037,281), (47080,329), (7377,286), (7416,334), (36312,512)] (by decide +kernel)
private theorem r55046 : OptReplay.Span certDb 55046 55047 :=
  OptReplay.advanceRup certDb 55046 [(7419,212), (52990,245), (55017,236), (55043,153), (7376,156), (47012,149), (54918,197), (55045,151), (52157,253), (7442,248), (47442,177), (7400,180), (958,205), (5866,189), (47084,221), (54990,512)] (by decide +kernel)
private theorem r55047 : OptReplay.Span certDb 55047 55048 :=
  OptReplay.advanceRup certDb 55047 [(45711,421), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54925,489), (41723,493), (52922,500), (41729,444), (40549,491), (1260,106), (40550,499), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (7541,474), (53457,34), (35170,59), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (7528,384), (54945,448), (34004,393), (35186,417), (312,401), (243,473), (25788,425), (54981,229), (7430,224), (54918,197), (54984,209), (7419,212), (47012,149), (52990,245), (7369,144), (54988,215), (55017,236), (55016,321), (55043,153), (7376,156), (55046,140), (53580,253), (936,221), (875,173), (53588,181), (7442,248), (48356,512)] (by decide +kernel)
private theorem r55048 : OptReplay.Span certDb 55048 55049 :=
  OptReplay.advanceRup certDb 55048 [(47012,149), (7369,144), (47442,177), (5523,193), (7400,180), (14067,204), (958,512)] (by decide +kernel)
private theorem r55049 : OptReplay.Span certDb 55049 55050 :=
  OptReplay.advanceRup certDb 55049 [(47012,149), (55043,153), (7369,144), (55018,233), (55048,249), (7442,252), (33676,156), (5417,205), (54915,193), (14067,512)] (by decide +kernel)
private theorem r55050 : OptReplay.Span certDb 55050 55051 :=
  OptReplay.advanceRup certDb 55050 [(54983,173), (36449,221), (47589,133), (7353,164), (7426,216), (5425,181), (5994,177), (7400,512)] (by decide +kernel)
private theorem r55051 : OptReplay.Span certDb 55051 55052 :=
  OptReplay.advanceRup certDb 55051 [(7430,224), (30499,245), (55049,213), (7419,208), (52968,141), (49344,157), (55050,253), (7442,248), (7355,132), (5517,161), (53163,165), (7380,512)] (by decide +kernel)
private theorem r55052 : OptReplay.Span certDb 55052 55053 :=
  OptReplay.advanceRup certDb 55052 [(246,473), (7570,496), (2154,417), (41934,401), (7430,224), (54944,448), (54943,197), (3067,457), (55051,237), (7434,232), (7413,204), (799,249), (7442,252), (51553,213), (7419,208), (5887,177), (5883,217), (5889,145), (7400,180), (7426,220), (7369,148), (6064,512)] (by decide +kernel)
private theorem r55053 : OptReplay.Span certDb 55053 55054 :=
  OptReplay.advanceRup certDb 55053 [(7434,232), (799,249), (7442,252), (52973,181), (51553,213), (7400,176), (7419,208), (5887,512)] (by decide +kernel)
private theorem r55054 : OptReplay.Span certDb 55054 55055 :=
  OptReplay.advanceRup certDb 55054 [(55053,236), (781,253), (7442,248), (47442,177), (7400,180), (5834,213), (902,165), (7419,208), (7380,160), (5517,512)] (by decide +kernel)
private theorem r55055 : OptReplay.Span certDb 55055 55056 :=
  OptReplay.advanceRup certDb 55055 [(21378,258), (53410,264), (37827,307), (29403,363), (47030,361), (7520,512)] (by decide +kernel)
private theorem r55056 : OptReplay.Span certDb 55056 55057 :=
  OptReplay.advanceRup certDb 55056 [(22389,507), (682,279), (24431,359), (7286,274), (7336,354), (55055,256), (41338,377), (7524,378), (48381,265), (3555,267), (7460,512)] (by decide +kernel)
private theorem r55057 : OptReplay.Span certDb 55057 55058 :=
  OptReplay.advanceRup certDb 55057 [(22389,507), (55056,263), (41299,256), (7267,258), (41338,377), (7524,378), (24480,355), (424,339), (49329,328), (7336,358), (7510,336), (31834,368), (504,367), (38038,289), (22555,361), (7435,512)] (by decide +kernel)
private theorem r55058 : OptReplay.Span certDb 55058 55059 :=
  OptReplay.advanceRup certDb 55058 [(38747,280), (27489,377), (658,337), (28492,265), (7524,378), (55031,267), (7460,512)] (by decide +kernel)
private theorem r55059 : OptReplay.Span certDb 55059 55060 :=
  OptReplay.advanceRup certDb 55059 [(781,253), (7442,248), (867,197), (827,245), (866,205), (246,473), (7570,496), (2154,417), (2156,393), (41934,401), (22389,507), (807,169), (804,217), (808,129), (7426,220), (5829,213), (5832,157), (5831,165), (5830,189), (7380,160), (5540,193), (47422,137), (5545,177), (54926,448), (7400,180), (35181,385), (3067,457), (40610,173), (5842,149), (16700,200), (47077,79), (5498,233), (1249,206), (40769,23), (54237,199), (51584,150), (49959,143), (40768,86), (40740,247), (53429,95), (1264,118), (36951,39), (50344,7), (43580,63), (40712,103), (40767,15), (1240,166), (1246,190), (1002,175), (922,223), (863,239), (55057,327), (7409,320), (51609,345), (7427,350), (55058,257), (53410,264), (41299,262), (29417,329), (36684,361), (7508,330), (7520,362), (7435,366), (525,355), (43837,310), (7336,358), (44590,275), (4559,279), (7286,512)] (by decide +kernel)
private theorem r55060 : OptReplay.Span certDb 55060 55061 :=
  OptReplay.advanceRup certDb 55060 [(45711,421), (41723,493), (373,405), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (352,429), (368,413), (54925,489), (55047,408), (55052,228), (246,473), (41934,401), (52922,500), (41729,444), (40549,491), (1260,106), (40550,499), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (7541,474), (53457,34), (35170,59), (49053,123), (31974,82), (40493,75), (52457,11), (51629,3), (46308,467), (781,253), (7442,248), (55059,209), (7419,212), (47012,149), (5834,181), (5829,221), (7369,144), (48356,512)] (by decide +kernel)
private theorem r55061 : OptReplay.Span certDb 55061 55062 :=
  OptReplay.advanceRup certDb 55061 [(7434,232), (47012,149), (51553,253), (7369,144), (7442,248), (887,137), (48824,160), (5497,217), (54977,221), (7426,512)] (by decide +kernel)
private theorem r55062 : OptReplay.Span certDb 55062 55063 :=
  OptReplay.advanceRup certDb 55062 [(246,473), (41934,401), (804,217), (5499,193), (5500,177), (5501,145), (7426,220), (7400,180), (7369,148), (5965,197), (47058,133), (7408,448), (14004,384), (35181,512)] (by decide +kernel)
private theorem r55063 : OptReplay.Span certDb 55063 55064 :=
  OptReplay.advanceRup certDb 55063 [(45711,421), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54925,489), (41723,493), (55047,408), (41934,401), (246,473), (7570,496), (2156,393), (2154,417), (55052,228), (55054,225), (55060,237), (7434,232), (55061,213), (7419,208), (55062,249), (7442,252), (785,133), (52973,181), (54922,197), (7400,176), (53685,384), (35389,193), (35181,449), (7408,512)] (by decide +kernel)
private theorem r55064 : OptReplay.Span certDb 55064 55065 :=
  OptReplay.advanceRup certDb 55064 [(246,473), (2099,497), (7570,512)] (by decide +kernel)
private theorem r55065 : OptReplay.Span certDb 55065 55066 :=
  OptReplay.advanceRup certDb 55065 [(35389,177), (969,145), (938,217), (7400,180), (7369,148), (7426,220), (5453,512)] (by decide +kernel)
private theorem r55066 : OptReplay.Span certDb 55066 55067 :=
  OptReplay.advanceRup certDb 55066 [(44743,173), (49287,157), (7390,168), (7376,152), (5911,145), (5904,217), (7369,148), (7426,220), (5453,512)] (by decide +kernel)
private theorem r55067 : OptReplay.Span certDb 55067 55068 :=
  OptReplay.advanceRup certDb 55067 [(52265,201), (7442,252), (55065,193), (7408,196), (54918,225), (7410,232), (55066,181), (7400,176), (972,145), (971,169), (7369,148), (36906,512)] (by decide +kernel)
private theorem r55068 : OptReplay.Span certDb 55068 55069 :=
  OptReplay.advanceRup certDb 55068 [(54925,489), (55067,248), (54927,193), (807,169), (804,217), (39807,177), (7408,196), (7390,172), (7426,220), (7400,180), (6066,512)] (by decide +kernel)
private theorem r55069 : OptReplay.Span certDb 55069 55070 :=
  OptReplay.advanceRup certDb 55069 [(927,221), (53711,181), (48356,512)] (by decide +kernel)
private theorem r55070 : OptReplay.Span certDb 55070 55071 :=
  OptReplay.advanceRup certDb 55070 [(46013,460), (38382,509), (21492,453), (46217,477), (368,413), (352,429), (41723,493), (55069,197), (7408,192), (5555,153), (5553,169), (5533,217), (883,233), (7376,156), (7390,172), (7426,220), (7434,236), (5858,512)] (by decide +kernel)
private theorem r55071 : OptReplay.Span certDb 55071 55072 :=
  OptReplay.advanceRup certDb 55071 [(55063,480), (55064,409), (45711,421), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54925,489), (41723,493), (7570,496), (26812,449), (31127,393), (2100,401), (2098,425), (116,417), (7539,456), (55068,209), (7419,212), (47012,149), (7369,144), (55070,249), (7442,252), (51553,236), (786,221), (5419,181), (51554,136), (7426,216), (7400,176), (35116,512)] (by decide +kernel)
private theorem r55072 : OptReplay.Span certDb 55072 55073 :=
  OptReplay.advanceRup certDb 55072 [(7419,212), (51553,236), (5417,205), (780,245), (5419,181), (43682,197), (53548,141), (7400,176), (14052,168), (7408,192), (5918,233), (49008,145), (14022,512)] (by decide +kernel)
private theorem r55073 : OptReplay.Span certDb 55073 55074 :=
  OptReplay.advanceRup certDb 55073 [(51553,236), (5419,181), (43682,197), (7400,176), (7408,192), (35389,512)] (by decide +kernel)
private theorem r55074 : OptReplay.Span certDb 55074 55075 :=
  OptReplay.advanceRup certDb 55074 [(7442,252), (781,229), (43682,197), (777,245), (53548,141), (47589,133), (7408,192), (49344,157), (14022,232), (48887,129), (16637,224), (878,512)] (by decide +kernel)
private theorem r55075 : OptReplay.Span certDb 55075 55076 :=
  OptReplay.advanceRup certDb 55075 [(7442,252), (47385,201), (35389,177), (970,129), (878,225), (5712,241), (7400,180), (39429,169), (52973,229), (44743,173), (16700,204), (980,157), (52999,133), (16637,512)] (by decide +kernel)
private theorem r55076 : OptReplay.Span certDb 55076 55077 :=
  OptReplay.advanceRup certDb 55076 [(7442,252), (55072,208), (55073,213), (55074,237), (7434,232), (55075,193), (7408,196), (14004,132), (36898,149), (53677,141), (793,173), (53187,245), (7365,512)] (by decide +kernel)
private theorem r55077 : OptReplay.Span certDb 55077 55078 :=
  OptReplay.advanceRup certDb 55077 [(7442,252), (55072,208), (55076,144), (969,193), (972,177), (54838,201), (7408,196), (7400,180), (43682,237), (44743,173), (7434,232), (5889,225), (5911,169), (50368,512)] (by decide +kernel)
private theorem r55078 : OptReplay.Span certDb 55078 55079 :=
  OptReplay.advanceRup certDb 55078 [(807,169), (7434,232), (799,225), (5500,177), (5501,145), (5498,201), (5499,193), (7400,180), (7408,196), (50368,172), (36898,149), (53711,213), (53612,141), (14004,132), (7365,244), (53359,512)] (by decide +kernel)
private theorem r55079 : OptReplay.Span certDb 55079 55080 :=
  OptReplay.advanceRup certDb 55079 [(39807,177), (7408,196), (7400,180), (48893,512)] (by decide +kernel)
private theorem r55080 : OptReplay.Span certDb 55080 55081 :=
  OptReplay.advanceRup certDb 55080 [(807,169), (808,129), (798,241), (55078,236), (55079,192), (5499,233), (5541,153), (969,145), (5515,225), (7361,136), (7376,156), (48615,176), (47592,133), (14006,252), (53682,244), (777,512)] (by decide +kernel)
private theorem r55081 : OptReplay.Span certDb 55081 55082 :=
  OptReplay.advanceRup certDb 55081 [(7419,212), (47012,149), (53710,141), (14022,244), (53708,156), (53688,132), (53614,512)] (by decide +kernel)
private theorem r55082 : OptReplay.Span certDb 55082 55083 :=
  OptReplay.advanceRup certDb 55082 [(45603,153), (14006,132), (52546,245), (53163,512)] (by decide +kernel)
private theorem r55083 : OptReplay.Span certDb 55083 55084 :=
  OptReplay.advanceRup certDb 55083 [(5489,241), (5534,217), (1020,161), (7380,164), (55082,224), (5527,512)] (by decide +kernel)
private theorem r55084 : OptReplay.Span certDb 55084 55085 :=
  OptReplay.advanceRup certDb 55084 [(49365,132), (5505,153), (47592,157), (7376,512)] (by decide +kernel)
private theorem r55085 : OptReplay.Span certDb 55085 55086 :=
  OptReplay.advanceRup certDb 55085 [(7419,212), (47012,149), (53710,141), (55081,137), (14022,244), (53553,177), (53708,156), (5654,181), (7400,512)] (by decide +kernel)
private theorem r55086 : OptReplay.Span certDb 55086 55087 :=
  OptReplay.advanceRup certDb 55086 [(7419,212), (55085,168), (55083,177), (7400,180), (53746,141), (835,245), (14022,512)] (by decide +kernel)
private theorem r55087 : OptReplay.Span certDb 55087 55088 :=
  OptReplay.advanceRup certDb 55087 [(55084,233), (55086,144), (5523,225), (5555,153), (7376,156), (14006,132), (47592,512)] (by decide +kernel)
private theorem r55088 : OptReplay.Span certDb 55088 55089 :=
  OptReplay.advanceRup certDb 55088 [(41723,493), (352,429), (373,405), (53427,437), (46235,469), (46013,460), (38382,509), (21492,453), (368,413), (38374,485), (55077,248), (55080,209), (55072,253), (7419,212), (45711,421), (55087,193), (7408,196), (53711,181), (961,133), (868,205), (7400,176), (48347,161), (14052,168), (54703,185), (5534,217), (7383,512)] (by decide +kernel)
private theorem r55089 : OptReplay.Span certDb 55089 55090 :=
  OptReplay.advanceRup certDb 55089 [(53711,181), (957,205), (14052,512)] (by decide +kernel)
private theorem r55090 : OptReplay.Span certDb 55090 55091 :=
  OptReplay.advanceRup certDb 55090 [(45711,421), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54925,489), (41723,493), (55063,480), (55064,409), (55071,472), (243,449), (2084,497), (46222,385), (7527,400), (47703,393), (2827,457), (2670,417), (55077,248), (55080,209), (7419,212), (55072,253), (55088,237), (7434,232), (801,169), (55089,197), (7408,192), (49365,132), (5505,153), (54884,157), (7376,512)] (by decide +kernel)
private theorem r55091 : OptReplay.Span certDb 55091 55092 :=
  OptReplay.advanceRup certDb 55091 [(1680,481), (19480,416), (23530,401), (23596,512)] (by decide +kernel)
private theorem r55092 : OptReplay.Span certDb 55092 55093 :=
  OptReplay.advanceRup certDb 55092 [(54933,225), (7430,228), (54936,153), (7376,156), (903,181), (54937,177), (7400,512)] (by decide +kernel)
private theorem r55093 : OptReplay.Span certDb 55093 55094 :=
  OptReplay.advanceRup certDb 55093 [(55090,504), (67,425), (7558,456), (55091,473), (1729,393), (23528,449), (1680,481), (68,409), (45711,421), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54925,489), (41723,493), (7419,212), (55070,145), (55092,193), (7408,196), (7349,128), (53574,141), (36811,229), (803,225), (47470,137), (39778,512)] (by decide +kernel)
private theorem r55094 : OptReplay.Span certDb 55094 55095 :=
  OptReplay.advanceRup certDb 55094 [(39807,177), (7408,196), (7400,180), (6066,512)] (by decide +kernel)
private theorem r55095 : OptReplay.Span certDb 55095 55096 :=
  OptReplay.advanceRup certDb 55095 [(55090,504), (67,425), (7558,456), (55091,473), (1729,393), (23528,449), (1680,481), (68,409), (45711,421), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54925,489), (41723,493), (55093,208), (807,169), (804,217), (7390,172), (7426,220), (55094,192), (5499,233), (5541,153), (5515,225), (7434,236), (7376,156), (7430,228), (5832,512)] (by decide +kernel)
private theorem r55096 : OptReplay.Span certDb 55096 55097 :=
  OptReplay.advanceRup certDb 55096 [(52559,323), (7319,326), (682,279), (7370,272), (7286,274), (657,337), (653,339), (7510,512)] (by decide +kernel)
private theorem r55097 : OptReplay.Span certDb 55097 55098 :=
  OptReplay.advanceRup certDb 55097 [(25732,305), (38017,369), (21379,306), (7522,370), (38774,512)] (by decide +kernel)
private theorem r55098 : OptReplay.Span certDb 55098 55099 :=
  OptReplay.advanceRup certDb 55098 [(40725,207), (48945,512)] (by decide +kernel)
private theorem r55099 : OptReplay.Span certDb 55099 55100 :=
  OptReplay.advanceRup certDb 55099 [(569,355), (690,275), (7522,370), (49304,378), (3489,512)] (by decide +kernel)
private theorem r55100 : OptReplay.Span certDb 55100 55101 :=
  OptReplay.advanceRup certDb 55100 [(21378,258), (41299,262), (55096,321), (7502,322), (690,275), (649,339), (7286,278), (7510,336), (55099,368), (31122,377), (497,305), (7443,382), (41271,310), (3340,512)] (by decide +kernel)
private theorem r55101 : OptReplay.Span certDb 55101 55102 :=
  OptReplay.advanceRup certDb 55101 [(7272,6), (1252,214), (49928,175), (44229,207), (925,223), (48952,110), (8904,126), (41949,512)] (by decide +kernel)
private theorem r55102 : OptReplay.Span certDb 55102 55103 :=
  OptReplay.advanceRup certDb 55102 [(755,263), (35839,382), (569,355), (49385,359), (7336,512)] (by decide +kernel)
private theorem r55103 : OptReplay.Span certDb 55103 55104 :=
  OptReplay.advanceRup certDb 55103 [(3344,303), (48275,343), (49385,359), (7391,296), (25252,319), (7431,352), (4109,313), (7405,512)] (by decide +kernel)
private theorem r55104 : OptReplay.Span certDb 55104 55105 :=
  OptReplay.advanceRup certDb 55104 [(49022,310), (39261,512)] (by decide +kernel)
private theorem r55105 : OptReplay.Span certDb 55105 55106 :=
  OptReplay.advanceRup certDb 55105 [(1252,214), (45001,255), (49928,175), (7399,238), (33967,126), (890,207), (1045,111), (48952,512)] (by decide +kernel)
private theorem r55106 : OptReplay.Span certDb 55106 55107 :=
  OptReplay.advanceRup certDb 55106 [(970,129), (969,145), (35389,177), (1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (7390,172), (40610,237), (44743,253), (962,213), (53612,141), (979,205), (1004,189), (6066,197), (5681,245), (6070,157), (7434,232), (35215,165), (7413,228), (53195,133), (7376,152), (878,225), (882,185), (5712,241), (50132,137), (43579,191), (48944,87), (1246,62), (1252,214), (45001,255), (49928,175), (54972,118), (50012,151), (7399,238), (40770,23), (43581,78), (52032,39), (43582,31), (41280,158), (44870,71), (1240,166), (7272,6), (55098,247), (55100,256), (52560,321), (7502,322), (52563,266), (21675,275), (52564,265), (7286,278), (55101,143), (7360,270), (460,375), (55104,382), (55105,231), (7439,368), (55103,512)] (by decide +kernel)
private theorem r55107 : OptReplay.Span certDb 55107 55108 :=
  OptReplay.advanceRup certDb 55107 [(1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (46595,395), (35389,177), (969,145), (938,217), (7400,180), (7426,220), (55106,168), (6140,161), (6005,225), (40766,233), (7430,228), (830,245), (53811,141), (14022,512)] (by decide +kernel)
private theorem r55108 : OptReplay.Span certDb 55108 55109 :=
  OptReplay.advanceRup certDb 55108 [(971,177), (7400,180), (53711,213), (48893,237), (46210,140), (7434,232), (53760,133), (5911,145), (14004,512)] (by decide +kernel)
private theorem r55109 : OptReplay.Span certDb 55109 55110 :=
  OptReplay.advanceRup certDb 55109 [(53425,180), (53612,512)] (by decide +kernel)
private theorem r55110 : OptReplay.Span certDb 55110 55111 :=
  OptReplay.advanceRup certDb 55110 [(55108,169), (7390,172), (53195,133), (55109,141), (46210,181), (7400,176), (972,145), (14004,212), (36898,149), (5865,237), (7365,512)] (by decide +kernel)
private theorem r55111 : OptReplay.Span certDb 55111 55112 :=
  OptReplay.advanceRup certDb 55111 [(49548,221), (5662,229), (5865,237), (7426,216), (7430,224), (7434,232), (5883,512)] (by decide +kernel)
private theorem r55112 : OptReplay.Span certDb 55112 55113 :=
  OptReplay.advanceRup certDb 55112 [(972,145), (14004,132), (47770,237), (54323,229), (7434,232), (7430,224), (5887,512)] (by decide +kernel)
private theorem r55113 : OptReplay.Span certDb 55113 55114 :=
  OptReplay.advanceRup certDb 55113 [(55111,213), (55112,177), (7400,180), (48893,237), (6066,221), (5986,229), (7434,232), (7426,216), (7430,224), (5883,512)] (by decide +kernel)
private theorem r55114 : OptReplay.Span certDb 55114 55115 :=
  OptReplay.advanceRup certDb 55114 [(55107,193), (7408,196), (55110,244), (55113,173), (7390,168), (971,177), (7400,180), (53711,213), (48893,237), (830,229), (5692,205), (50663,252), (7430,224), (54917,512)] (by decide +kernel)
private theorem r55115 : OptReplay.Span certDb 55115 55116 :=
  OptReplay.advanceRup certDb 55115 [(7419,212), (927,221), (53711,181), (47538,189), (14075,244), (7400,176), (39804,172), (45661,512)] (by decide +kernel)
private theorem r55116 : OptReplay.Span certDb 55116 55117 :=
  OptReplay.advanceRup certDb 55116 [(49548,221), (962,181), (7426,216), (7400,176), (6091,512)] (by decide +kernel)
private theorem r55117 : OptReplay.Span certDb 55117 55118 :=
  OptReplay.advanceRup certDb 55117 [(40625,225), (5918,233), (6091,217), (7430,228), (7434,236), (7426,220), (5829,512)] (by decide +kernel)
private theorem r55118 : OptReplay.Span certDb 55118 55119 :=
  OptReplay.advanceRup certDb 55118 [(7419,212), (55115,197), (7408,192), (55117,177), (7400,180), (835,245), (14075,220), (6055,157), (5960,229), (6051,189), (7376,152), (49941,141), (7430,224), (6021,145), (878,233), (14022,512)] (by decide +kernel)
private theorem r55119 : OptReplay.Span certDb 55119 55120 :=
  OptReplay.advanceRup certDb 55119 [(1234,150), (53383,215), (863,239), (53705,207), (52002,79), (1249,512)] (by decide +kernel)
private theorem r55120 : OptReplay.Span certDb 55120 55121 :=
  OptReplay.advanceRup certDb 55120 [(1234,150), (49959,143), (1261,110), (49950,127), (28772,71), (47013,119), (7272,6), (7330,94), (17282,15), (44861,247), (16464,512)] (by decide +kernel)
private theorem r55121 : OptReplay.Span certDb 55121 55122 :=
  OptReplay.advanceRup certDb 55121 [(1246,62), (1234,150), (49959,143), (7366,156), (1249,206), (52658,87), (55120,238), (33742,231), (35883,103), (1258,512)] (by decide +kernel)
private theorem r55122 : OptReplay.Span certDb 55122 55123 :=
  OptReplay.advanceRup certDb 55122 [(53415,141), (1234,150), (53383,215), (55119,191), (1246,62), (55121,78), (37145,87), (47530,118), (52030,238), (52004,206), (35889,102), (47712,512)] (by decide +kernel)
private theorem r55123 : OptReplay.Span certDb 55123 55124 :=
  OptReplay.advanceRup certDb 55123 [(1261,238), (7387,196), (37145,87), (50119,95), (52004,206), (51346,223), (1255,512)] (by decide +kernel)
private theorem r55124 : OptReplay.Span certDb 55124 55125 :=
  OptReplay.advanceRup certDb 55124 [(1261,238), (55123,79), (1249,206), (8894,174), (858,512)] (by decide +kernel)
private theorem r55125 : OptReplay.Span certDb 55125 55126 :=
  OptReplay.advanceRup certDb 55125 [(49956,7), (755,263), (460,375), (47832,319), (23641,382), (46257,351), (7267,258), (7405,312), (37873,307), (51655,305), (21379,512)] (by decide +kernel)
private theorem r55126 : OptReplay.Span certDb 55126 55127 :=
  OptReplay.advanceRup certDb 55126 [(38017,337), (31091,305), (490,361), (502,265), (7510,338), (21379,306), (7520,362), (7460,266), (48399,512)] (by decide +kernel)
private theorem r55127 : OptReplay.Span certDb 55127 55128 :=
  OptReplay.advanceRup certDb 55127 [(44410,310), (34107,303), (3822,335), (3224,319), (7391,296), (7324,330), (7405,312), (443,377), (48300,305), (5283,257), (37512,328), (44602,512)] (by decide +kernel)
private theorem r55128 : OptReplay.Span certDb 55128 55129 :=
  OptReplay.advanceRup certDb 55128 [(1114,111), (51604,55), (49956,7), (39588,31), (44239,94), (35363,46), (55125,279), (7370,272), (55126,369), (7439,374), (55127,383), (54520,343), (34968,319), (53921,313), (7405,512)] (by decide +kernel)
private theorem r55129 : OptReplay.Span certDb 55129 55130 :=
  OptReplay.advanceRup certDb 55129 [(55126,369), (546,361), (7522,370), (7520,362), (477,512)] (by decide +kernel)
private theorem r55130 : OptReplay.Span certDb 55130 55131 :=
  OptReplay.advanceRup certDb 55130 [(47012,149), (1246,62), (41797,119), (1114,111), (49956,7), (51604,55), (1261,238), (55124,214), (45001,255), (49928,175), (54986,151), (54403,79), (50028,247), (1249,206), (44239,94), (19338,223), (948,199), (44229,143), (46560,15), (26696,71), (52558,326), (55128,271), (7360,264), (7278,266), (55129,273), (7370,278), (682,263), (47832,319), (7267,258), (7405,312), (751,283), (7476,280), (754,257), (5281,297), (47824,512)] (by decide +kernel)
private theorem r55131 : OptReplay.Span certDb 55131 55132 :=
  OptReplay.advanceRup certDb 55131 [(40509,255), (7367,238), (41623,175), (36357,166), (860,199), (36486,207), (48533,214), (1249,78), (52476,119), (49401,7), (36936,63), (49111,71), (52558,326), (682,263), (47832,319), (7267,258), (7315,314), (751,283), (5271,307), (7476,280), (21379,304), (52911,363), (754,257), (40616,337), (7520,360), (7448,320), (36684,512)] (by decide +kernel)
private theorem r55132 : OptReplay.Span certDb 55132 55133 :=
  OptReplay.advanceRup certDb 55132 [(40509,255), (55131,246), (46912,159), (41334,231), (41279,512)] (by decide +kernel)
private theorem r55133 : OptReplay.Span certDb 55133 55134 :=
  OptReplay.advanceRup certDb 55133 [(36936,63), (1148,31), (6988,55), (41289,512)] (by decide +kernel)
private theorem r55134 : OptReplay.Span certDb 55134 55135 :=
  OptReplay.advanceRup certDb 55134 [(48823,214), (50238,159), (37191,94), (55133,79), (1249,206), (35810,39), (35392,167), (1240,512)] (by decide +kernel)
private theorem r55135 : OptReplay.Span certDb 55135 55136 :=
  OptReplay.advanceRup certDb 55135 [(46560,95), (27738,111), (1255,222), (1261,238), (37182,512)] (by decide +kernel)
private theorem r55136 : OptReplay.Span certDb 55136 55137 :=
  OptReplay.advanceRup certDb 55136 [(55134,143), (55135,15), (7360,264), (55132,267), (7278,512)] (by decide +kernel)
private theorem r55137 : OptReplay.Span certDb 55137 55138 :=
  OptReplay.advanceRup certDb 55137 [(1255,222), (37191,215), (920,199), (41285,512)] (by decide +kernel)
private theorem r55138 : OptReplay.Span certDb 55138 55139 :=
  OptReplay.advanceRup certDb 55138 [(39232,207), (37182,239), (1249,78), (52002,512)] (by decide +kernel)
private theorem r55139 : OptReplay.Span certDb 55139 55140 :=
  OptReplay.advanceRup certDb 55139 [(1261,110), (7367,246), (1079,119), (43577,207), (53439,512)] (by decide +kernel)
private theorem r55140 : OptReplay.Span certDb 55140 55141 :=
  OptReplay.advanceRup certDb 55140 [(43511,379), (48593,339), (13992,512)] (by decide +kernel)
private theorem r55141 : OptReplay.Span certDb 55141 55142 :=
  OptReplay.advanceRup certDb 55141 [(755,263), (460,375), (7342,370), (7267,258), (5085,335), (44736,303), (46257,351), (55140,363), (7416,328), (7391,296), (7520,360), (539,512)] (by decide +kernel)
private theorem r55142 : OptReplay.Span certDb 55142 55143 :=
  OptReplay.advanceRup certDb 55142 [(55134,143), (55139,238), (40509,255), (42333,247), (36486,207), (1249,78), (55137,94), (36357,166), (5785,231), (1258,102), (41374,39), (24109,127), (860,199), (41285,214), (52476,119), (49111,71), (52558,326), (49401,7), (862,175), (36785,87), (55135,15), (55141,271), (7360,264), (7278,266), (55136,272), (55129,512)] (by decide +kernel)
private theorem r55143 : OptReplay.Span certDb 55143 55144 :=
  OptReplay.advanceRup certDb 55143 [(7278,266), (7360,264), (55129,512)] (by decide +kernel)
private theorem r55144 : OptReplay.Span certDb 55144 55145 :=
  OptReplay.advanceRup certDb 55144 [(41928,330), (50776,512)] (by decide +kernel)
private theorem r55145 : OptReplay.Span certDb 55145 55146 :=
  OptReplay.advanceRup certDb 55145 [(55135,15), (40509,255), (55134,143), (55137,94), (55139,238), (860,199), (42333,247), (41285,214), (36486,207), (52476,119), (1249,78), (49401,7), (49111,71), (1148,31), (6988,55), (52558,326), (55142,279), (7370,272), (55126,369), (7522,370), (7439,374), (55143,270), (40476,263), (34968,319), (7267,258), (55144,267), (7460,264), (24653,257), (52720,329), (7416,334), (47558,302), (38947,382), (36576,512)] (by decide +kernel)
private theorem r55146 : OptReplay.Span certDb 55146 55147 :=
  OptReplay.advanceRup certDb 55146 [(55090,504), (67,425), (7558,456), (55091,473), (1729,393), (23528,449), (1680,481), (68,409), (45711,421), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (54925,489), (41723,493), (52922,500), (41729,444), (40549,491), (1260,106), (40550,499), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (7541,474), (53457,34), (35170,59), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (46308,467), (36387,115), (40699,400), (23744,385), (1630,497), (55095,249), (55114,209), (7419,212), (47012,149), (55118,169), (7390,172), (789,253), (49548,221), (962,181), (959,205), (14075,244), (7400,176), (53415,141), (5688,189), (5662,229), (5691,165), (5644,237), (7430,224), (7434,232), (35994,137), (41534,185), (5894,145), (911,161), (40625,193), (907,201), (844,241), (55122,22), (55130,190), (55145,150), (54986,215), (863,239), (53705,207), (1249,78), (52002,512)] (by decide +kernel)
private theorem r55147 : OptReplay.Span certDb 55147 55148 :=
  OptReplay.advanceRup certDb 55147 [(7430,224), (7413,196), (5883,209), (54917,253), (5885,161), (7419,212), (7397,172), (7380,164), (6126,512)] (by decide +kernel)
private theorem r55148 : OptReplay.Span certDb 55148 55149 :=
  OptReplay.advanceRup certDb 55148 [(831,245), (900,197), (902,181), (7408,192), (53544,253), (7400,176), (7424,212), (48931,512)] (by decide +kernel)
private theorem r55149 : OptReplay.Span certDb 55149 55150 :=
  OptReplay.advanceRup certDb 55149 [(7426,216), (55147,228), (55148,165), (7380,160), (7387,196), (54976,213), (5905,145), (54922,253), (50663,172), (7369,148), (43566,512)] (by decide +kernel)
private theorem r55150 : OptReplay.Span certDb 55150 55151 :=
  OptReplay.advanceRup certDb 55150 [(7397,172), (54976,213), (5966,157), (5965,181), (5657,245), (36979,38), (36947,87), (40770,119), (35810,78), (1252,214), (1264,246), (51591,512)] (by decide +kernel)
private theorem r55151 : OptReplay.Span certDb 55151 55152 :=
  OptReplay.advanceRup certDb 55151 [(54976,213), (7397,172), (54323,133), (55150,197), (7408,192), (5919,177), (7400,180), (53612,141), (830,245), (903,157), (43579,512)] (by decide +kernel)
private theorem r55152 : OptReplay.Span certDb 55152 55153 :=
  OptReplay.advanceRup certDb 55152 [(7380,160), (54976,213), (55151,252), (778,245), (36480,118), (40770,512)] (by decide +kernel)
private theorem r55153 : OptReplay.Span certDb 55153 55154 :=
  OptReplay.advanceRup certDb 55153 [(55152,164), (5961,213), (900,197), (902,181), (7419,208), (7408,192), (7400,176), (5909,512)] (by decide +kernel)
private theorem r55154 : OptReplay.Span certDb 55154 55155 :=
  OptReplay.advanceRup certDb 55154 [(7430,224), (32833,149), (55147,217), (799,249), (841,241), (7369,144), (7421,208), (5889,512)] (by decide +kernel)
private theorem r55155 : OptReplay.Span certDb 55155 55156 :=
  OptReplay.advanceRup certDb 55155 [(55153,191), (1246,62), (51606,245), (41797,119), (1114,111), (39588,31), (51604,55), (1264,246), (1261,238), (815,143), (45880,207), (36328,223), (1249,78), (7368,158), (49111,71), (33221,512)] (by decide +kernel)
private theorem r55156 : OptReplay.Span certDb 55156 55157 :=
  OptReplay.advanceRup certDb 55156 [(7434,232), (55149,220), (55154,228), (55155,512)] (by decide +kernel)
private theorem r55157 : OptReplay.Span certDb 55157 55158 :=
  OptReplay.advanceRup certDb 55157 [(5831,165), (867,197), (5829,213), (7380,160), (7408,192), (7419,208), (40367,232), (6140,169), (5919,177), (7390,172), (7400,180), (40610,512)] (by decide +kernel)
private theorem r55158 : OptReplay.Span certDb 55158 55159 :=
  OptReplay.advanceRup certDb 55158 [(36449,253), (5856,157), (54892,133), (7355,512)] (by decide +kernel)
private theorem r55159 : OptReplay.Span certDb 55159 55160 :=
  OptReplay.advanceRup certDb 55159 [(55157,229), (7430,224), (55158,197), (7408,192), (909,161), (54250,149), (47020,177), (7380,164), (54294,133), (7400,180), (7354,212), (6054,512)] (by decide +kernel)
private theorem r55160 : OptReplay.Span certDb 55160 55161 :=
  OptReplay.advanceRup certDb 55160 [(54990,150), (54992,512)] (by decide +kernel)
private theorem r55161 : OptReplay.Span certDb 55161 55162 :=
  OptReplay.advanceRup certDb 55161 [(55160,214), (49928,175), (52983,39), (54987,207), (1243,46), (1249,78), (7140,71), (35813,87), (40102,119), (52687,102), (40715,512)] (by decide +kernel)
private theorem r55162 : OptReplay.Span certDb 55162 55163 :=
  OptReplay.advanceRup certDb 55162 [(7408,192), (7387,164), (47020,177), (938,209), (7400,180), (7419,212), (40610,173), (835,245), (5880,149), (5463,253), (53613,141), (39628,156), (55161,512)] (by decide +kernel)
private theorem r55163 : OptReplay.Span certDb 55163 55164 :=
  OptReplay.advanceRup certDb 55163 [(1264,246), (41269,174), (53439,191), (50218,63), (1246,512)] (by decide +kernel)
private theorem r55164 : OptReplay.Span certDb 55164 55165 :=
  OptReplay.advanceRup certDb 55164 [(53705,191), (43520,95), (33863,223), (1255,512)] (by decide +kernel)
private theorem r55165 : OptReplay.Span certDb 55165 55166 :=
  OptReplay.advanceRup certDb 55165 [(1264,246), (53444,143), (50028,215), (55164,207), (1249,78), (55163,512)] (by decide +kernel)
private theorem r55166 : OptReplay.Span certDb 55166 55167 :=
  OptReplay.advanceRup certDb 55166 [(7430,224), (55162,196), (43682,253), (48893,181), (872,149), (54892,133), (53551,141), (7400,176), (911,161), (7380,164), (5649,245), (5877,173), (55165,118), (41797,63), (40102,79), (1089,55), (48139,127), (49951,39), (54796,46), (1246,190), (1249,206), (39824,94), (51482,71), (53705,214), (45814,151), (6102,159), (33494,31), (41289,512)] (by decide +kernel)
private theorem r55167 : OptReplay.Span certDb 55167 55168 :=
  OptReplay.advanceRup certDb 55167 [(55156,236), (55159,221), (7426,216), (55166,228), (33008,212), (55148,165), (54976,512)] (by decide +kernel)
private theorem r55168 : OptReplay.Span certDb 55168 55169 :=
  OptReplay.advanceRup certDb 55168 [(868,197), (55159,221), (7408,192), (7387,164), (47020,177), (5871,181), (7400,512)] (by decide +kernel)
private theorem r55169 : OptReplay.Span certDb 55169 55170 :=
  OptReplay.advanceRup certDb 55169 [(36263,229), (7430,224), (55168,237), (7434,232), (878,193), (7408,196), (957,213), (928,221), (7419,208), (7426,216), (5883,512)] (by decide +kernel)
private theorem r55170 : OptReplay.Span certDb 55170 55171 :=
  OptReplay.advanceRup certDb 55170 [(546,361), (626,281), (40796,321), (36803,305), (7476,282), (24398,512)] (by decide +kernel)
private theorem r55171 : OptReplay.Span certDb 55171 55172 :=
  OptReplay.advanceRup certDb 55171 [(7370,272), (7286,274), (55126,369), (7439,374), (454,351), (7427,344), (7333,346), (55170,265), (7460,266), (24540,259), (3568,379), (51597,331), (7267,262), (52935,512)] (by decide +kernel)
private theorem r55172 : OptReplay.Span certDb 55172 55173 :=
  OptReplay.advanceRup certDb 55172 [(41299,256), (7267,258), (52560,321), (36389,377), (7502,322), (7409,326), (7443,382), (52563,266), (52506,379), (29148,512)] (by decide +kernel)
private theorem r55173 : OptReplay.Span certDb 55173 55174 :=
  OptReplay.advanceRup certDb 55173 [(24540,275), (751,283), (569,355), (4411,363), (21388,376), (38965,512)] (by decide +kernel)
private theorem r55174 : OptReplay.Span certDb 55174 55175 :=
  OptReplay.advanceRup certDb 55174 [(32268,345), (34481,361), (7427,350), (7520,362), (4781,319), (24206,315), (7315,512)] (by decide +kernel)
private theorem r55175 : OptReplay.Span certDb 55175 55176 :=
  OptReplay.advanceRup certDb 55175 [(682,327), (7409,320), (7319,322), (55174,377), (7443,382), (3299,351), (3334,319), (7333,346), (7315,314), (610,512)] (by decide +kernel)
private theorem r55176 : OptReplay.Span certDb 55176 55177 :=
  OptReplay.advanceRup certDb 55176 [(915,223), (40725,247), (948,199), (50012,151), (45001,255), (7558,456), (50241,86), (6101,167), (49642,63), (51573,15), (38423,103), (38393,7), (34619,95), (1240,38), (6539,71), (55172,262), (55175,279), (7370,272), (7286,274), (55171,271), (55126,369), (7278,266), (24540,259), (535,363), (25076,283), (7520,360), (7476,280), (542,321), (4483,329), (753,257), (726,305), (7502,322), (21379,306), (31574,339), (31147,378), (49306,512)] (by decide +kernel)
private theorem r55177 : OptReplay.Span certDb 55177 55178 :=
  OptReplay.advanceRup certDb 55177 [(1249,206), (55176,191), (1246,62), (43581,86), (43580,512)] (by decide +kernel)
private theorem r55178 : OptReplay.Span certDb 55178 55179 :=
  OptReplay.advanceRup certDb 55178 [(7374,148), (53551,141), (45001,255), (49928,175), (50012,151), (55177,78), (37002,87), (53566,30), (52032,39), (33605,127), (42031,111), (1240,166), (43686,191), (1246,62), (16477,46), (20453,6), (23810,512)] (by decide +kernel)
private theorem r55179 : OptReplay.Span certDb 55179 55180 :=
  OptReplay.advanceRup certDb 55179 [(55178,215), (1252,86), (43580,63), (37002,79), (1086,55), (1246,190), (1249,206), (8894,174), (40418,512)] (by decide +kernel)
private theorem r55180 : OptReplay.Span certDb 55180 55181 :=
  OptReplay.advanceRup certDb 55180 [(48823,143), (1246,190), (43577,207), (41334,231), (44857,151), (49275,255), (41269,174), (33357,239), (41279,158), (54324,55), (1002,167), (39623,31), (7288,512)] (by decide +kernel)
private theorem r55181 : OptReplay.Span certDb 55181 55182 :=
  OptReplay.advanceRup certDb 55181 [(43577,207), (1249,78), (33357,239), (44485,111), (1261,512)] (by decide +kernel)
private theorem r55182 : OptReplay.Span certDb 55182 55183 :=
  OptReplay.advanceRup certDb 55182 [(55181,191), (1249,78), (44485,111), (51541,150), (1261,238), (814,512)] (by decide +kernel)
private theorem r55183 : OptReplay.Span certDb 55183 55184 :=
  OptReplay.advanceRup certDb 55183 [(1252,86), (55180,62), (55182,206), (45880,239), (46003,254), (53999,512)] (by decide +kernel)
private theorem r55184 : OptReplay.Span certDb 55184 55185 :=
  OptReplay.advanceRup certDb 55184 [(41723,493), (7434,232), (7526,384), (46013,460), (52922,500), (352,429), (41729,444), (40549,491), (1260,106), (40550,499), (373,405), (368,413), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (53427,437), (45711,421), (46235,469), (46595,395), (7541,474), (53457,34), (35170,59), (38374,485), (38382,509), (46217,477), (21492,453), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (46308,467), (36811,213), (54922,253), (901,133), (900,165), (5966,157), (5965,181), (5657,245), (7419,208), (36412,172), (53551,141), (7380,160), (7376,152), (7400,176), (7374,148), (5909,193), (972,145), (849,241), (6146,129), (5545,249), (6097,217), (55179,119), (1264,246), (55183,214), (50012,151), (37092,207), (1249,78), (51591,191), (1246,62), (51541,87), (47530,512)] (by decide +kernel)
private theorem r55185 : OptReplay.Span certDb 55185 55186 :=
  OptReplay.advanceRup certDb 55185 [(7370,272), (7286,274), (24629,339), (7510,336), (25732,305), (662,257), (21379,306), (41271,310), (52017,376), (724,283), (3711,281), (7476,512)] (by decide +kernel)
private theorem r55186 : OptReplay.Span certDb 55186 55187 :=
  OptReplay.advanceRup certDb 55186 [(755,271), (47418,311), (7360,264), (41271,304), (39847,329), (43360,297), (7416,334), (7391,302), (5101,512)] (by decide +kernel)
private theorem r55187 : OptReplay.Span certDb 55187 55188 :=
  OptReplay.advanceRup certDb 55187 [(35985,377), (25752,265), (7443,382), (7360,270), (55103,369), (460,375), (7439,512)] (by decide +kernel)
private theorem r55188 : OptReplay.Span certDb 55188 55189 :=
  OptReplay.advanceRup certDb 55188 [(44557,103), (44270,47), (41280,158), (54437,127), (44870,71), (7502,322), (55185,278), (55186,263), (41299,256), (52563,266), (55187,305), (21379,306), (41271,310), (47060,377), (25619,378), (27624,375), (698,319), (7443,382), (7439,368), (3294,351), (3281,359), (3337,303), (55103,271), (54438,259), (54430,512)] (by decide +kernel)
private theorem r55189 : OptReplay.Span certDb 55189 55190 :=
  OptReplay.advanceRup certDb 55189 [(55188,320), (52560,257), (41299,262), (48947,305), (41271,310), (47418,279), (51706,376), (7370,272), (3725,297), (40111,303), (7391,512)] (by decide +kernel)
private theorem r55190 : OptReplay.Span certDb 55190 55191 :=
  OptReplay.advanceRup certDb 55190 [(41280,158), (1240,166), (43581,78), (44870,71), (7272,6), (55105,231), (55101,143), (54954,199), (1252,214), (49928,175), (45001,255), (41294,222), (48952,110), (44138,95), (55189,512)] (by decide +kernel)
private theorem r55191 : OptReplay.Span certDb 55191 55192 :=
  OptReplay.advanceRup certDb 55191 [(21379,306), (41271,310), (450,359), (33942,327), (457,295), (7319,322), (52120,512)] (by decide +kernel)
private theorem r55192 : OptReplay.Span certDb 55192 55193 :=
  OptReplay.advanceRup certDb 55192 [(41299,262), (40111,303), (7391,296), (55191,304), (726,281), (49042,377), (51809,351), (48301,361), (7476,282), (7333,346), (7520,362), (4382,512)] (by decide +kernel)
private theorem r55193 : OptReplay.Span certDb 55193 55194 :=
  OptReplay.advanceRup certDb 55193 [(7370,272), (7286,274), (55126,369), (7439,374), (55192,256), (52560,321), (662,337), (7502,322), (7510,338), (24629,512)] (by decide +kernel)
private theorem r55194 : OptReplay.Span certDb 55194 55195 :=
  OptReplay.advanceRup certDb 55194 [(43813,265), (55187,305), (7360,270), (41271,310), (43803,383), (39261,512)] (by decide +kernel)
private theorem r55195 : OptReplay.Span certDb 55195 55196 :=
  OptReplay.advanceRup certDb 55195 [(755,271), (21379,306), (41271,310), (4559,359), (27624,375), (7336,354), (38391,512)] (by decide +kernel)
private theorem r55196 : OptReplay.Span certDb 55196 55197 :=
  OptReplay.advanceRup certDb 55196 [(41723,493), (352,429), (373,405), (368,413), (46217,477), (53427,437), (46235,469), (38374,485), (46013,460), (38382,509), (21492,453), (7526,384), (7550,496), (40362,401), (45711,421), (55169,205), (55167,23), (52922,500), (41729,444), (40549,491), (1260,106), (49053,123), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (46308,467), (36387,115), (7434,232), (55149,220), (55154,228), (55184,197), (7408,192), (41970,129), (54928,249), (878,225), (882,185), (879,201), (883,145), (7350,152), (7369,148), (5921,137), (5903,217), (5920,177), (47012,213), (47058,133), (54325,172), (7400,180), (7419,208), (44743,253), (53612,141), (830,245), (21633,165), (903,157), (5712,241), (43579,191), (48944,87), (39429,169), (1246,62), (1252,214), (45001,255), (49928,175), (54972,118), (50012,151), (7399,238), (43581,78), (52032,39), (41280,158), (43582,31), (44870,71), (1240,166), (55098,247), (7272,6), (55101,143), (55105,231), (55190,206), (915,223), (43689,126), (35009,95), (1045,111), (38977,47), (34721,103), (6316,15), (55193,278), (55194,257), (41299,262), (755,271), (7278,266), (7360,264), (55195,304), (36803,345), (7427,350), (3299,383), (3806,375), (4781,319), (7443,376), (7439,368), (7405,312), (3624,512)] (by decide +kernel)
private theorem r55197 : OptReplay.Span certDb 55197 55198 :=
  OptReplay.advanceRup certDb 55197 [(1234,148), (51584,172), (48351,245), (32860,512)] (by decide +kernel)
private theorem r55198 : OptReplay.Span certDb 55198 55199 :=
  OptReplay.advanceRup certDb 55198 [(47012,213), (49343,157), (43666,512)] (by decide +kernel)
private theorem r55199 : OptReplay.Span certDb 55199 55200 :=
  OptReplay.advanceRup certDb 55199 [(883,193), (7408,196), (867,229), (48893,181), (7430,224), (7400,176), (5894,512)] (by decide +kernel)
private theorem r55200 : OptReplay.Span certDb 55200 55201 :=
  OptReplay.advanceRup certDb 55200 [(52299,174), (41279,158), (52124,198), (6044,512)] (by decide +kernel)
private theorem r55201 : OptReplay.Span certDb 55201 55202 :=
  OptReplay.advanceRup certDb 55201 [(38393,87), (48763,78), (55000,167), (44809,103), (44845,111), (40757,31), (8895,54), (45589,127), (25129,15), (39826,512)] (by decide +kernel)
private theorem r55202 : OptReplay.Span certDb 55202 55203 :=
  OptReplay.advanceRup certDb 55202 [(7425,222), (48893,181), (867,229), (43682,253), (55201,94), (48310,103), (40008,127), (6526,55), (21632,167), (17623,512)] (by decide +kernel)
private theorem r55203 : OptReplay.Span certDb 55203 55204 :=
  OptReplay.advanceRup certDb 55203 [(39824,94), (6531,512)] (by decide +kernel)
private theorem r55204 : OptReplay.Span certDb 55204 55205 :=
  OptReplay.advanceRup certDb 55204 [(43682,253), (1246,62), (47540,39), (1264,118), (48893,181), (867,229), (55198,149), (55197,150), (54986,215), (55203,47), (1243,174), (55202,254), (52059,512)] (by decide +kernel)
private theorem r55205 : OptReplay.Span certDb 55205 55206 :=
  OptReplay.advanceRup certDb 55205 [(52059,175), (55027,78), (1243,46), (48522,512)] (by decide +kernel)
private theorem r55206 : OptReplay.Span certDb 55206 55207 :=
  OptReplay.advanceRup certDb 55206 [(39824,94), (48522,79), (44874,512)] (by decide +kernel)
private theorem r55207 : OptReplay.Span certDb 55207 55208 :=
  OptReplay.advanceRup certDb 55207 [(1264,118), (48893,181), (867,229), (43682,253), (55198,149), (55197,150), (54986,215), (1246,62), (47540,39), (55204,7), (55205,255), (7425,222), (55206,47), (41471,71), (7271,14), (7272,86), (46560,95), (39831,127), (37002,79), (34999,207), (1249,512)] (by decide +kernel)
private theorem r55208 : OptReplay.Span certDb 55208 55209 :=
  OptReplay.advanceRup certDb 55208 [(55197,150), (54986,215), (41723,493), (52922,500), (352,429), (41729,444), (40549,491), (1260,106), (368,413), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (46235,469), (38382,509), (45711,421), (46217,477), (373,405), (53427,437), (46013,460), (21492,453), (49053,123), (1233,402), (46595,395), (31974,82), (51629,3), (46308,467), (5536,249), (6093,193), (972,209), (6098,161), (1021,153), (6089,201), (852,241), (1013,185), (35116,137), (52641,129), (7408,196), (7419,212), (7380,164), (43682,253), (867,229), (48893,181), (53574,141), (5865,173), (5642,245), (1264,118), (55207,190), (40509,255), (53705,207), (863,239), (988,199), (7425,222), (1249,78), (45480,263), (35704,230), (922,167), (37002,87), (44809,103), (8895,54), (37437,39), (43524,95), (55172,6), (25129,15), (22850,512)] (by decide +kernel)
private theorem r55209 : OptReplay.Span certDb 55209 55210 :=
  OptReplay.advanceRup certDb 55209 [(52560,321), (44064,377), (43827,265), (7502,322), (7443,382), (7460,266), (7360,270), (54896,279), (7286,274), (690,259), (24629,339), (25076,283), (4874,347), (23548,306), (7510,336), (7476,280), (25126,378), (47723,369), (31834,329), (5065,305), (49306,512)] (by decide +kernel)
private theorem r55210 : OptReplay.Span certDb 55210 55211 :=
  OptReplay.advanceRup certDb 55210 [(41271,310), (729,303), (739,295), (40745,335), (55191,375), (7381,288), (7416,328), (7439,368), (31915,512)] (by decide +kernel)
private theorem r55211 : OptReplay.Span certDb 55211 55212 :=
  OptReplay.advanceRup certDb 55211 [(21379,306), (41271,310), (651,339), (7510,336), (55210,271), (7360,264), (678,329), (54997,321), (52809,377), (49305,512)] (by decide +kernel)
private theorem r55212 : OptReplay.Span certDb 55212 55213 :=
  OptReplay.advanceRup certDb 55212 [(54997,321), (40616,337), (46580,512)] (by decide +kernel)
private theorem r55213 : OptReplay.Span certDb 55213 55214 :=
  OptReplay.advanceRup certDb 55213 [(676,329), (7416,334), (55212,265), (7360,270), (27347,377), (32220,383), (7443,512)] (by decide +kernel)
private theorem r55214 : OptReplay.Span certDb 55214 55215 :=
  OptReplay.advanceRup certDb 55214 [(55197,150), (863,239), (37002,87), (37437,39), (54986,215), (7425,222), (922,167), (40029,159), (53705,207), (55200,230), (7366,156), (55198,149), (49959,143), (41629,47), (22850,14), (54799,71), (39831,127), (54996,280), (55213,305), (41271,310), (55211,275), (7286,278), (53571,328), (755,271), (678,265), (7360,512)] (by decide +kernel)
private theorem r55215 : OptReplay.Span certDb 55215 55216 :=
  OptReplay.advanceRup certDb 55215 [(55197,150), (54986,215), (7425,222), (55200,230), (48893,197), (7387,164), (837,245), (1264,118), (5425,253), (53746,141), (40610,173), (49959,143), (53705,207), (863,239), (40029,159), (922,167), (19327,78), (52883,111), (37002,87), (44809,103), (37437,39), (55209,257), (41299,262), (55214,94), (46560,15), (49647,47), (40008,127), (1147,71), (54996,280), (55213,305), (55211,275), (7286,278), (755,271), (55195,267), (7278,512)] (by decide +kernel)
private theorem r55216 : OptReplay.Span certDb 55216 55217 :=
  OptReplay.advanceRup certDb 55216 [(635,343), (5295,295), (3340,383), (7420,336), (49209,512)] (by decide +kernel)
private theorem r55217 : OptReplay.Span certDb 55217 55218 :=
  OptReplay.advanceRup certDb 55217 [(55216,279), (7286,274), (724,283), (651,339), (7476,280), (34299,321), (678,329), (52809,377), (7502,322), (43175,354), (49438,512)] (by decide +kernel)
private theorem r55218 : OptReplay.Span certDb 55218 55219 :=
  OptReplay.advanceRup certDb 55218 [(21379,306), (41271,310), (55217,265), (7360,270), (54501,287), (739,295), (40745,335), (34704,319), (7381,288), (32347,375), (7405,312), (7439,368), (17288,512)] (by decide +kernel)
private theorem r55219 : OptReplay.Span certDb 55219 55220 :=
  OptReplay.advanceRup certDb 55219 [(54501,287), (739,295), (7377,280), (7381,288), (726,273), (715,313), (44664,353), (7405,318), (44663,345), (45534,383), (31225,336), (7443,376), (3708,512)] (by decide +kernel)
private theorem r55220 : OptReplay.Span certDb 55220 55221 :=
  OptReplay.advanceRup certDb 55220 [(499,369), (714,313), (40842,376), (5062,337), (7439,374), (7405,318), (46190,361), (7420,342), (3749,367), (7435,512)] (by decide +kernel)
private theorem r55221 : OptReplay.Span certDb 55221 55222 :=
  OptReplay.advanceRup certDb 55221 [(3332,383), (4244,367), (7443,376), (7435,360), (46190,512)] (by decide +kernel)
private theorem r55222 : OptReplay.Span certDb 55222 55223 :=
  OptReplay.advanceRup certDb 55222 [(22389,507), (55209,257), (55218,304), (55219,271), (7360,264), (55220,289), (7381,294), (55221,319), (7405,312), (23568,375), (4159,369), (7439,512)] (by decide +kernel)
private theorem r55223 : OptReplay.Span certDb 55223 55224 :=
  OptReplay.advanceRup certDb 55223 [(554,359), (739,271), (681,327), (55221,319), (7336,354), (7278,266), (7319,322), (23568,375), (526,363), (47545,275), (13950,512)] (by decide +kernel)
private theorem r55224 : OptReplay.Span certDb 55224 55225 :=
  OptReplay.advanceRup certDb 55224 [(49959,143), (714,305), (41271,310), (55218,256), (43827,265), (5285,281), (48616,336), (38043,512)] (by decide +kernel)
private theorem r55225 : OptReplay.Span certDb 55225 55226 :=
  OptReplay.advanceRup certDb 55225 [(41271,310), (55218,256), (34704,271), (43827,265), (7360,512)] (by decide +kernel)
private theorem r55226 : OptReplay.Span certDb 55226 55227 :=
  OptReplay.advanceRup certDb 55226 [(47013,111), (7425,222), (52299,174), (49959,143), (22389,507), (55222,158), (6162,207), (1249,78), (37002,87), (44809,103), (54466,95), (44870,71), (44752,15), (55223,295), (7381,288), (55224,313), (7405,318), (55225,304), (55213,281), (55220,265), (7476,282), (7460,266), (7360,270), (25076,275), (755,279), (7286,512)] (by decide +kernel)
private theorem r55227 : OptReplay.Span certDb 55227 55228 :=
  OptReplay.advanceRup certDb 55227 [(41461,335), (3224,375), (45904,367), (25949,351), (7416,328), (7439,368), (7435,360), (7333,346), (38613,281), (4875,259), (32596,283), (7476,512)] (by decide +kernel)
private theorem r55228 : OptReplay.Span certDb 55228 55229 :=
  OptReplay.advanceRup certDb 55228 [(25076,275), (751,259), (32596,347), (7286,278), (7333,350), (48400,512)] (by decide +kernel)
private theorem r55229 : OptReplay.Span certDb 55229 55230 :=
  OptReplay.advanceRup certDb 55229 [(7425,222), (52299,174), (49959,143), (55226,263), (41299,256), (52560,321), (44064,377), (43827,265), (55209,158), (7502,322), (7443,382), (7460,266), (7360,270), (6162,207), (1249,78), (54466,95), (55227,319), (7405,312), (55228,283), (7476,280), (715,305), (5285,289), (41271,310), (47453,512)] (by decide +kernel)
private theorem r55230 : OptReplay.Span certDb 55230 55231 :=
  OptReplay.advanceRup certDb 55230 [(5285,289), (47453,512)] (by decide +kernel)
private theorem r55231 : OptReplay.Span certDb 55231 55232 :=
  OptReplay.advanceRup certDb 55231 [(715,305), (41271,310), (55230,257), (41299,262), (55218,512)] (by decide +kernel)
private theorem r55232 : OptReplay.Span certDb 55232 55233 :=
  OptReplay.advanceRup certDb 55232 [(7443,382), (55231,313), (7405,318), (41461,335), (45534,263), (7416,328), (41299,256), (24083,360), (41666,512)] (by decide +kernel)
private theorem r55233 : OptReplay.Span certDb 55233 55234 :=
  OptReplay.advanceRup certDb 55233 [(41299,262), (55219,305), (55218,512)] (by decide +kernel)
private theorem r55234 : OptReplay.Span certDb 55234 55235 :=
  OptReplay.advanceRup certDb 55234 [(55232,376), (446,512)] (by decide +kernel)
private theorem r55235 : OptReplay.Span certDb 55235 55236 :=
  OptReplay.advanceRup certDb 55235 [(7460,266), (7360,270), (55233,256), (55234,281), (7476,282), (7377,286), (25076,275), (743,279), (7286,512)] (by decide +kernel)
private theorem r55236 : OptReplay.Span certDb 55236 55237 :=
  OptReplay.advanceRup certDb 55236 [(7558,456), (7476,282), (54996,263), (41299,256), (52560,321), (25752,305), (38966,361), (24398,512)] (by decide +kernel)
private theorem r55237 : OptReplay.Span certDb 55237 55238 :=
  OptReplay.advanceRup certDb 55237 [(7425,222), (52299,174), (7366,156), (49959,143), (22389,507), (55229,238), (5827,159), (858,207), (1249,78), (37002,87), (44809,103), (44870,71), (7272,6), (42842,127), (55235,264), (55236,280), (754,257), (41299,262), (55218,304), (54994,321), (40616,337), (31370,512)] (by decide +kernel)
private theorem r55238 : OptReplay.Span certDb 55238 55239 :=
  OptReplay.advanceRup certDb 55238 [(48893,197), (7387,164), (837,245), (1264,118), (5425,253), (53746,141), (40610,173), (55197,150), (54986,215), (7425,222), (52299,174), (55215,191), (1246,62), (47540,39), (55237,166), (40422,207), (5826,239), (1249,78), (55000,94), (49647,47), (40008,127), (8889,512)] (by decide +kernel)
private theorem r55239 : OptReplay.Span certDb 55239 55240 :=
  OptReplay.advanceRup certDb 55239 [(53427,437), (38374,485), (46013,460), (38382,509), (21492,453), (373,405), (7526,384), (7550,496), (40362,401), (45711,421), (41723,493), (352,429), (46235,469), (55159,221), (55198,149), (7369,144), (55199,233), (52922,500), (41729,444), (40549,491), (1260,106), (40550,499), (368,413), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (7541,474), (53457,34), (35170,59), (46217,477), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (46308,467), (36387,115), (55208,177), (7400,180), (48893,197), (40610,173), (39865,229), (53746,141), (7408,192), (7387,164), (52173,137), (7430,224), (41970,129), (909,161), (942,185), (939,201), (5511,249), (5727,241), (938,209), (6021,153), (837,245), (5425,253), (1264,118), (55238,254), (49275,206), (52059,175), (40509,191), (1243,46), (1246,62), (47595,87), (55027,78), (44809,103), (35022,95), (1258,230), (1255,222), (42847,512)] (by decide +kernel)
private theorem r55240 : OptReplay.Span certDb 55240 55241 :=
  OptReplay.advanceRup certDb 55240 [(49275,206), (52054,166), (46171,110), (5326,159), (46175,512)] (by decide +kernel)
private theorem r55241 : OptReplay.Span certDb 55241 55242 :=
  OptReplay.advanceRup certDb 55241 [(55197,150), (814,239), (44857,191), (1246,62), (55240,255), (7399,174), (5624,207), (1249,78), (55198,149), (7369,144), (7426,216), (41970,129), (43517,177), (943,161), (23604,137), (7348,168), (7400,180), (7380,164), (51554,253), (55116,173), (39865,229), (53746,141), (54993,512)] (by decide +kernel)
private theorem r55242 : OptReplay.Span certDb 55242 55243 :=
  OptReplay.advanceRup certDb 55242 [(45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (53427,437), (46235,469), (38374,485), (46013,460), (38382,509), (21492,453), (55169,205), (55167,23), (55159,221), (55197,150), (44857,191), (1246,62), (814,239), (55240,255), (7399,174), (5624,207), (1249,78), (44986,31), (55198,149), (7369,144), (1237,156), (41279,230), (54457,212), (55070,249), (55241,193), (7408,196), (46215,140), (53574,512)] (by decide +kernel)
private theorem r55243 : OptReplay.Span certDb 55243 55244 :=
  OptReplay.advanceRup certDb 55243 [(7526,384), (7550,496), (40362,401), (46013,460), (38382,509), (21492,453), (38374,485), (46235,469), (53427,437), (46217,477), (368,413), (373,405), (352,429), (41723,493), (45711,421), (55169,205), (55167,23), (55196,236), (55159,221), (7426,216), (55197,150), (54986,215), (55239,246), (44857,191), (814,239), (1246,62), (55240,255), (7399,174), (5624,207), (1249,78), (45839,111), (55242,158), (5610,223), (1255,94), (51373,198), (49647,47), (50119,118), (54802,512)] (by decide +kernel)
private theorem r55244 : OptReplay.Span certDb 55244 55245 :=
  OptReplay.advanceRup certDb 55244 [(871,197), (55159,221), (874,149), (7408,192), (50153,181), (7369,144), (43517,177), (7400,512)] (by decide +kernel)
private theorem r55245 : OptReplay.Span certDb 55245 55246 :=
  OptReplay.advanceRup certDb 55245 [(41970,129), (878,225), (5496,249), (5903,153), (7350,512)] (by decide +kernel)
private theorem r55246 : OptReplay.Span certDb 55246 55247 :=
  OptReplay.advanceRup certDb 55246 [(55245,193), (7408,196), (47538,213), (991,149), (990,165), (7419,208), (7369,144), (7380,160), (6083,512)] (by decide +kernel)
private theorem r55247 : OptReplay.Span certDb 55247 55248 :=
  OptReplay.advanceRup certDb 55247 [(55244,237), (7434,232), (55246,217), (7426,220), (931,197), (933,165), (7408,192), (7380,160), (878,225), (5919,177), (7430,228), (7400,180), (5967,512)] (by decide +kernel)
private theorem r55248 : OptReplay.Span certDb 55248 55249 :=
  OptReplay.advanceRup certDb 55248 [(46013,460), (38382,509), (21492,453), (38374,485), (46235,469), (53427,437), (46217,477), (368,413), (373,405), (352,429), (41723,493), (45711,421), (54925,489), (55090,504), (68,409), (67,425), (7558,456), (1729,393), (1680,481), (23528,449), (55091,473), (55146,417), (7550,496), (7526,384), (40362,401), (55243,188), (55247,512)] (by decide +kernel)
private theorem r55249 : OptReplay.Span certDb 55249 55250 :=
  OptReplay.advanceRup certDb 55249 [(55246,217), (7426,220), (931,197), (787,253), (934,157), (7408,192), (7442,248), (7376,152), (5505,512)] (by decide +kernel)
private theorem r55250 : OptReplay.Span certDb 55250 55251 :=
  OptReplay.advanceRup certDb 55250 [(55249,233), (7434,236), (871,197), (873,173), (782,253), (874,149), (7408,192), (7390,168), (7442,248), (7369,144), (5553,512)] (by decide +kernel)
private theorem r55251 : OptReplay.Span certDb 55251 55252 :=
  OptReplay.advanceRup certDb 55251 [(54927,209), (7419,212), (47012,149), (54933,225), (7369,144), (7430,228), (5533,217), (5829,221), (7426,512)] (by decide +kernel)
private theorem r55252 : OptReplay.Span certDb 55252 55253 :=
  OptReplay.advanceRup certDb 55252 [(678,329), (54994,321), (49305,376), (52809,512)] (by decide +kernel)
private theorem r55253 : OptReplay.Span certDb 55253 55254 :=
  OptReplay.advanceRup certDb 55253 [(819,167), (33863,207), (814,239), (49959,143), (55213,305), (41271,310), (55252,265), (7360,270), (48616,336), (739,295), (34704,319), (40745,335), (7381,288), (7405,312), (7416,328), (31926,512)] (by decide +kernel)
private theorem r55254 : OptReplay.Span certDb 55254 55255 :=
  OptReplay.advanceRup certDb 55254 [(819,167), (33863,207), (814,239), (49959,143), (55253,263), (41299,256), (44064,377), (55058,321), (43827,265), (7524,378), (7443,382), (7502,322), (7460,266), (7360,270), (28708,306), (55031,336), (47723,369), (43825,305), (31834,329), (5061,313), (41271,310), (7416,334), (7405,318), (44600,326), (23667,512)] (by decide +kernel)
private theorem r55255 : OptReplay.Span certDb 55255 55256 :=
  OptReplay.advanceRup certDb 55255 [(44064,377), (43827,265), (7524,378), (7460,266), (54948,512)] (by decide +kernel)
private theorem r55256 : OptReplay.Span certDb 55256 55257 :=
  OptReplay.advanceRup certDb 55256 [(52299,174), (1246,62), (49959,143), (814,239), (5610,159), (33863,207), (819,167), (1249,78), (54989,23), (55254,281), (7476,282), (7377,286), (55255,257), (41299,262), (392,383), (25388,279), (54501,271), (55001,102), (7443,376), (7286,274), (7360,264), (38590,86), (35131,361), (48800,127), (7520,362), (7345,378), (46272,330), (25700,338), (3511,512)] (by decide +kernel)
private theorem r55257 : OptReplay.Span certDb 55257 55258 :=
  OptReplay.advanceRup certDb 55257 [(55039,307), (20058,338), (25707,267), (31785,323), (25297,290), (7502,320), (49301,328), (29417,512)] (by decide +kernel)
private theorem r55258 : OptReplay.Span certDb 55258 55259 :=
  OptReplay.advanceRup certDb 55258 [(29417,321), (39847,305), (39048,353), (24065,369), (26472,288), (44223,337), (41271,310), (7439,374), (7420,342), (52770,512)] (by decide +kernel)
private theorem r55259 : OptReplay.Span certDb 55259 55260 :=
  OptReplay.advanceRup certDb 55259 [(43485,323), (4382,275), (7319,326), (7286,278), (682,512)] (by decide +kernel)
private theorem r55260 : OptReplay.Span certDb 55260 55261 :=
  OptReplay.advanceRup certDb 55260 [(7361,144), (35131,361), (7520,362), (7435,366), (55258,329), (55259,347), (14098,266), (25076,275), (7286,278), (55216,311), (42320,512)] (by decide +kernel)
private theorem r55261 : OptReplay.Span certDb 55261 55262 :=
  OptReplay.advanceRup certDb 55261 [(22389,507), (7524,378), (7443,382), (46191,319), (55257,363), (53458,375), (7520,360), (7439,368), (491,512)] (by decide +kernel)
private theorem r55262 : OptReplay.Span certDb 55262 55263 :=
  OptReplay.advanceRup certDb 55262 [(49959,143), (55261,376), (35131,361), (55258,329), (55260,166), (7435,366), (40422,207), (6207,159), (7416,334), (7377,286), (4231,512)] (by decide +kernel)
private theorem r55263 : OptReplay.Span certDb 55263 55264 :=
  OptReplay.advanceRup certDb 55263 [(41797,23), (52157,150), (5417,205), (5827,159), (858,207), (1249,78), (55001,102), (55009,94), (48310,512)] (by decide +kernel)
private theorem r55264 : OptReplay.Span certDb 55264 55265 :=
  OptReplay.advanceRup certDb 55264 [(7476,282), (777,245), (1264,118), (41797,23), (52157,150), (49959,143), (41299,262), (55263,239), (55262,265), (7460,266), (7360,270), (25076,275), (755,279), (7286,512)] (by decide +kernel)
private theorem r55265 : OptReplay.Span certDb 55265 55266 :=
  OptReplay.advanceRup certDb 55265 [(7460,266), (54948,379), (25076,275), (7524,376), (19551,363), (38965,512)] (by decide +kernel)
private theorem r55266 : OptReplay.Span certDb 55266 55267 :=
  OptReplay.advanceRup certDb 55266 [(22389,507), (7476,282), (55264,256), (38747,321), (7502,322), (55265,264), (38966,361), (48788,377), (7520,362), (7524,378), (55257,512)] (by decide +kernel)
private theorem r55267 : OptReplay.Span certDb 55267 55268 :=
  OptReplay.advanceRup certDb 55267 [(42227,326), (34955,512)] (by decide +kernel)
private theorem r55268 : OptReplay.Span certDb 55268 55269 :=
  OptReplay.advanceRup certDb 55268 [(49959,143), (754,265), (446,377), (7460,266), (7360,270), (7524,378), (55031,336), (49274,369), (5061,313), (40833,288), (5065,305), (7439,374), (7405,318), (55029,263), (41271,310), (55267,512)] (by decide +kernel)
private theorem r55269 : OptReplay.Span certDb 55269 55270 :=
  OptReplay.advanceRup certDb 55269 [(3227,383), (34704,271), (52770,343), (7443,376), (7360,264), (7420,336), (54455,512)] (by decide +kernel)
private theorem r55270 : OptReplay.Span certDb 55270 55271 :=
  OptReplay.advanceRup certDb 55270 [(54994,321), (40616,337), (46580,512)] (by decide +kernel)
private theorem r55271 : OptReplay.Span certDb 55271 55272 :=
  OptReplay.advanceRup certDb 55271 [(49959,143), (55269,311), (41271,304), (676,329), (55270,265), (7360,270), (27347,377), (3224,383), (7443,512)] (by decide +kernel)
private theorem r55272 : OptReplay.Span certDb 55272 55273 :=
  OptReplay.advanceRup certDb 55272 [(55271,319), (7405,312), (53458,383), (444,377), (7443,512)] (by decide +kernel)
private theorem r55273 : OptReplay.Span certDb 55273 55274 :=
  OptReplay.advanceRup certDb 55273 [(715,305), (444,377), (4163,265), (40830,296), (41271,310), (48616,336), (39917,512)] (by decide +kernel)
private theorem r55274 : OptReplay.Span certDb 55274 55275 :=
  OptReplay.advanceRup certDb 55274 [(34848,295), (45534,271), (38703,512)] (by decide +kernel)
private theorem r55275 : OptReplay.Span certDb 55275 55276 :=
  OptReplay.advanceRup certDb 55275 [(52157,150), (47012,149), (33676,156), (5417,205), (36449,221), (53548,141), (777,245), (781,229), (22389,507), (7387,164), (5425,181), (54985,215), (55044,191), (1246,62), (44863,222), (50220,255), (44871,71), (52299,174), (55256,247), (55266,280), (55268,257), (41299,262), (55272,375), (7439,368), (55273,313), (7405,318), (55274,383), (7443,376), (3629,305), (31122,337), (41271,310), (31115,265), (52923,512)] (by decide +kernel)
private theorem r55276 : OptReplay.Span certDb 55276 55277 :=
  OptReplay.advanceRup certDb 55276 [(45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (55250,189), (52922,500), (41729,444), (40549,491), (1260,106), (53427,437), (49053,123), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (46308,467), (40550,499), (41970,129), (55251,249), (7442,252), (781,229), (783,173), (36449,221), (7430,224), (7390,168), (7426,216), (47020,177), (909,161), (40360,137), (5727,241), (6005,209), (6016,185), (939,201), (7419,212), (43682,197), (878,233), (7361,144), (55275,152), (6094,512)] (by decide +kernel)
private theorem r55277 : OptReplay.Span certDb 55277 55278 :=
  OptReplay.advanceRup certDb 55277 [(1246,62), (43682,253), (53551,141), (868,205), (867,229), (55158,221), (1264,118), (55207,22), (41797,512)] (by decide +kernel)
private theorem r55278 : OptReplay.Span certDb 55278 55279 :=
  OptReplay.advanceRup certDb 55278 [(5865,173), (5642,245), (43682,253), (53551,141), (868,205), (867,229), (55158,221), (872,149), (48893,181), (1246,62), (55277,246), (55164,207), (46215,231), (1249,78), (54400,223), (35424,23), (54993,512)] (by decide +kernel)
private theorem r55279 : OptReplay.Span certDb 55279 55280 :=
  OptReplay.advanceRup certDb 55279 [(5865,173), (5642,245), (43682,253), (53551,141), (868,205), (867,229), (55158,221), (872,149), (48893,181), (55278,190), (53705,207), (44857,247), (863,239), (1249,78), (41269,174), (35704,230), (1264,118), (37002,87), (1002,167), (40102,23), (48522,47), (37437,39), (44809,103), (50319,31), (54799,71), (43524,95), (8895,54), (38662,6), (22850,14), (25129,512)] (by decide +kernel)
private theorem r55280 : OptReplay.Span certDb 55280 55281 :=
  OptReplay.advanceRup certDb 55280 [(45870,246), (33191,512)] (by decide +kernel)
private theorem r55281 : OptReplay.Span certDb 55281 55282 :=
  OptReplay.advanceRup certDb 55281 [(5865,173), (5642,245), (43682,253), (53551,141), (868,205), (867,229), (55158,221), (872,149), (48893,181), (55279,151), (1234,22), (41285,198), (55165,118), (41797,63), (40102,79), (1089,55), (1246,190), (55280,159), (54563,255), (40803,512)] (by decide +kernel)
private theorem r55282 : OptReplay.Span certDb 55282 55283 :=
  OptReplay.advanceRup certDb 55282 [(45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (55250,189), (55276,193), (7408,196), (43682,253), (867,229), (48893,181), (872,149), (55158,221), (868,205), (7442,248), (53551,141), (7430,224), (7369,144), (7426,216), (5518,209), (5513,161), (7419,212), (7380,164), (5642,245), (5865,173), (55281,214), (49928,175), (52983,39), (54986,151), (1243,46), (1234,22), (39824,94), (55165,118), (41797,63), (41631,79), (51481,71), (1089,55), (1246,190), (1249,206), (33494,31), (6102,159), (41289,512)] (by decide +kernel)
private theorem r55283 : OptReplay.Span certDb 55283 55284 :=
  OptReplay.advanceRup certDb 55283 [(47012,149), (51553,253), (7369,144), (7442,248), (7397,172), (41913,129), (47776,217), (49548,221), (7426,512)] (by decide +kernel)
private theorem r55284 : OptReplay.Span certDb 55284 55285 :=
  OptReplay.advanceRup certDb 55284 [(55245,193), (804,249), (5900,145), (5883,225), (5899,169), (7408,196), (7442,252), (7369,148), (36906,512)] (by decide +kernel)
private theorem r55285 : OptReplay.Span certDb 55285 55286 :=
  OptReplay.advanceRup certDb 55285 [(6101,167), (43571,94), (1240,38), (36429,512)] (by decide +kernel)
private theorem r55286 : OptReplay.Span certDb 55286 55287 :=
  OptReplay.advanceRup certDb 55286 [(1249,78), (44614,102), (8901,110), (44557,512)] (by decide +kernel)
private theorem r55287 : OptReplay.Span certDb 55287 55288 :=
  OptReplay.advanceRup certDb 55287 [(55285,207), (1249,78), (52030,238), (51591,247), (51587,223), (52032,39), (1240,166), (5785,231), (38836,143), (55286,70), (44870,63), (1128,103), (23457,55), (41272,512)] (by decide +kernel)
private theorem r55288 : OptReplay.Span certDb 55288 55289 :=
  OptReplay.advanceRup certDb 55288 [(6489,55), (42031,31), (8886,512)] (by decide +kernel)
private theorem r55289 : OptReplay.Span certDb 55289 55290 :=
  OptReplay.advanceRup certDb 55289 [(715,305), (444,377), (41271,310), (52017,512)] (by decide +kernel)
private theorem r55290 : OptReplay.Span certDb 55290 55291 :=
  OptReplay.advanceRup certDb 55290 [(7443,382), (52017,311), (3334,279), (41271,304), (7370,272), (726,512)] (by decide +kernel)
private theorem r55291 : OptReplay.Span certDb 55291 55292 :=
  OptReplay.advanceRup certDb 55291 [(55289,313), (7405,318), (55290,376), (26664,345), (46190,361), (7427,350), (7520,362), (588,327), (4517,359), (7319,322), (7336,354), (526,512)] (by decide +kernel)
private theorem r55292 : OptReplay.Span certDb 55292 55293 :=
  OptReplay.advanceRup certDb 55292 [(4781,279), (25949,383), (42344,271), (4746,343), (7345,378), (7278,266), (43283,512)] (by decide +kernel)
private theorem r55293 : OptReplay.Span certDb 55293 55294 :=
  OptReplay.advanceRup certDb 55293 [(55292,351), (7333,346), (55259,363), (7520,360), (50977,305), (46190,377), (41271,310), (52017,512)] (by decide +kernel)
private theorem r55294 : OptReplay.Span certDb 55294 55295 :=
  OptReplay.advanceRup certDb 55294 [(7427,344), (7333,346), (25226,377), (621,321), (7524,378), (7502,322), (45604,291), (48871,512)] (by decide +kernel)
private theorem r55295 : OptReplay.Span certDb 55295 55296 :=
  OptReplay.advanceRup certDb 55295 [(7443,382), (52017,311), (34920,512)] (by decide +kernel)
private theorem r55296 : OptReplay.Span certDb 55296 55297 :=
  OptReplay.advanceRup certDb 55296 [(55291,281), (7476,282), (55293,319), (7405,312), (55294,350), (55295,376), (443,297), (45761,369), (7391,302), (7439,374), (3803,512)] (by decide +kernel)
private theorem r55297 : OptReplay.Span certDb 55297 55298 :=
  OptReplay.advanceRup certDb 55297 [(55296,256), (55058,321), (43813,265), (7502,322), (7360,270), (55265,283), (755,279), (7476,280), (7370,272), (753,512)] (by decide +kernel)
private theorem r55298 : OptReplay.Span certDb 55298 55299 :=
  OptReplay.advanceRup certDb 55298 [(55297,263), (41299,256), (55058,321), (43813,265), (7502,322), (7360,270), (55265,283), (7476,280), (753,273), (21890,297), (446,377), (7370,278), (7391,302), (7443,382), (3344,512)] (by decide +kernel)
private theorem r55299 : OptReplay.Span certDb 55299 55300 :=
  OptReplay.advanceRup certDb 55299 [(41280,158), (29578,223), (42318,247), (788,157), (779,245), (48543,87), (7272,6), (49928,175), (45001,255), (36480,118), (8901,230), (44230,143), (49838,103), (49839,30), (54499,15), (55298,512)] (by decide +kernel)
private theorem r55300 : OptReplay.Span certDb 55300 55301 :=
  OptReplay.advanceRup certDb 55300 [(55194,279), (753,273), (7370,512)] (by decide +kernel)
private theorem r55301 : OptReplay.Span certDb 55301 55302 :=
  OptReplay.advanceRup certDb 55301 [(49928,175), (45001,255), (40111,303), (726,305), (7391,296), (41271,310), (3738,377), (25293,313), (7443,382), (7405,318), (3330,512)] (by decide +kernel)
private theorem r55302 : OptReplay.Span certDb 55302 55303 :=
  OptReplay.advanceRup certDb 55302 [(49928,175), (45001,255), (55300,257), (41299,262), (55301,273), (7370,278), (755,271), (7360,264), (626,345), (7427,350), (4781,319), (3299,383), (7405,312), (7443,376), (444,512)] (by decide +kernel)
private theorem r55303 : OptReplay.Span certDb 55303 55304 :=
  OptReplay.advanceRup certDb 55303 [(755,271), (682,327), (635,343), (7278,266), (7319,322), (751,259), (32596,347), (7333,350), (38693,339), (3299,383), (3806,375), (16629,370), (20045,512)] (by decide +kernel)
private theorem r55304 : OptReplay.Span certDb 55304 55305 :=
  OptReplay.advanceRup certDb 55304 [(55303,279), (7370,272), (7286,274), (40111,303), (25076,267), (7391,296), (7460,264), (7278,270), (40115,377), (43760,383), (7443,512)] (by decide +kernel)
private theorem r55305 : OptReplay.Span certDb 55305 55306 :=
  OptReplay.advanceRup certDb 55305 [(55058,321), (43813,265), (7502,322), (55265,512)] (by decide +kernel)
private theorem r55306 : OptReplay.Span certDb 55306 55307 :=
  OptReplay.advanceRup certDb 55306 [(788,157), (779,245), (48543,87), (1252,214), (49928,175), (36480,118), (50012,151), (54954,199), (5450,197), (5453,181), (5429,205), (5432,165), (55287,191), (44242,166), (45001,255), (7399,238), (41280,158), (54325,172), (43643,141), (51538,127), (52032,39), (44870,71), (7272,6), (55288,111), (42318,247), (29578,223), (39489,95), (55299,206), (40402,143), (33742,231), (55302,281), (7476,282), (55305,257), (41299,262), (55304,14), (52785,31), (23785,103), (54491,512)] (by decide +kernel)
private theorem r55307 : OptReplay.Span certDb 55307 55308 :=
  OptReplay.advanceRup certDb 55307 [(779,245), (788,157), (48543,87), (1252,214), (50012,151), (49928,175), (45001,255), (368,413), (7376,152), (36480,118), (46235,469), (7419,208), (41723,493), (7434,232), (52922,500), (352,429), (41729,444), (40549,491), (1260,106), (45711,421), (53427,437), (38374,485), (38382,509), (46217,477), (373,405), (46013,460), (21492,453), (49053,123), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (7541,474), (53457,34), (46308,467), (40550,499), (36387,115), (5450,197), (5453,181), (7408,192), (41970,129), (878,225), (882,185), (879,201), (883,145), (5909,177), (5712,241), (54927,249), (5921,137), (7430,228), (39429,169), (5429,205), (5432,165), (40770,23), (55287,191), (1246,62), (7399,238), (55306,79), (1249,206), (23559,95), (37031,30), (37030,247), (33742,231), (48763,7), (54499,15), (7272,70), (25084,103), (1193,39), (49861,512)] (by decide +kernel)
private theorem r55308 : OptReplay.Span certDb 55308 55309 :=
  OptReplay.advanceRup certDb 55308 [(46217,477), (7426,220), (46235,469), (373,405), (38382,509), (45711,421), (41723,493), (352,429), (368,413), (38374,485), (46013,460), (21492,453), (55250,189), (55282,237), (7434,232), (55283,213), (7419,208), (788,157), (779,245), (53194,133), (55307,149), (7354,196), (7374,180), (55066,512)] (by decide +kernel)
private theorem r55309 : OptReplay.Span certDb 55309 55310 :=
  OptReplay.advanceRup certDb 55309 [(7397,172), (40770,119), (36979,38), (44284,111), (49111,79), (34975,512)] (by decide +kernel)
private theorem r55310 : OptReplay.Span certDb 55310 55311 :=
  OptReplay.advanceRup certDb 55310 [(49928,175), (54563,255), (53551,141), (928,205), (49193,39), (37092,207), (1249,78), (53566,30), (54717,512)] (by decide +kernel)
private theorem r55311 : OptReplay.Span certDb 55311 55312 :=
  OptReplay.advanceRup certDb 55311 [(52030,238), (52032,39), (44870,63), (37091,247), (52027,512)] (by decide +kernel)
private theorem r55312 : OptReplay.Span certDb 55312 55313 :=
  OptReplay.advanceRup certDb 55312 [(53551,141), (928,205), (55310,118), (55311,79), (1249,206), (50241,191), (1246,62), (43581,512)] (by decide +kernel)
private theorem r55313 : OptReplay.Span certDb 55313 55314 :=
  OptReplay.advanceRup certDb 55313 [(6068,181), (7397,172), (6198,165), (53551,141), (928,205), (55312,86), (45662,127), (1167,79), (1249,206), (37092,118), (51540,63), (6539,39), (1246,190), (1240,166), (6101,512)] (by decide +kernel)
private theorem r55314 : OptReplay.Span certDb 55314 55315 :=
  OptReplay.advanceRup certDb 55314 [(54563,255), (5657,245), (5966,157), (47058,133), (6068,181), (7397,172), (6198,165), (53551,141), (928,205), (55309,23), (55313,215), (55183,247), (41285,198), (45870,159), (40803,512)] (by decide +kernel)
private theorem r55315 : OptReplay.Span certDb 55315 55316 :=
  OptReplay.advanceRup certDb 55315 [(54563,255), (55183,247), (41285,198), (45870,159), (40803,512)] (by decide +kernel)
private theorem r55316 : OptReplay.Span certDb 55316 55317 :=
  OptReplay.advanceRup certDb 55316 [(25076,275), (751,259), (674,331), (7286,278), (32596,347), (7324,334), (7333,350), (4767,512)] (by decide +kernel)
private theorem r55317 : OptReplay.Span certDb 55317 55318 :=
  OptReplay.advanceRup certDb 55317 [(55316,267), (7460,264), (7278,270), (755,279), (729,303), (7370,272), (7391,296), (546,361), (677,329), (7520,362), (14098,346), (55259,512)] (by decide +kernel)
private theorem r55318 : OptReplay.Span certDb 55318 55319 :=
  OptReplay.advanceRup certDb 55318 [(22389,507), (7476,282), (55317,263), (41299,256), (7267,258), (41338,377), (34781,379), (7524,512)] (by decide +kernel)
private theorem r55319 : OptReplay.Span certDb 55319 55320 :=
  OptReplay.advanceRup certDb 55319 [(41299,256), (7267,258), (41338,377), (55058,321), (754,265), (7524,378), (7502,322), (7460,266), (55031,336), (3530,363), (28708,306), (31791,275), (49274,369), (14095,512)] (by decide +kernel)
private theorem r55320 : OptReplay.Span certDb 55320 55321 :=
  OptReplay.advanceRup certDb 55320 [(26664,345), (34481,361), (3726,289), (7520,362), (44522,355), (7336,358), (24431,327), (4517,319), (14050,512)] (by decide +kernel)
private theorem r55321 : OptReplay.Span certDb 55321 55322 :=
  OptReplay.advanceRup certDb 55321 [(26664,345), (7427,350), (55320,321), (7409,326), (682,279), (32420,271), (34506,310), (7370,272), (51771,512)] (by decide +kernel)
private theorem r55322 : OptReplay.Span certDb 55322 55323 :=
  OptReplay.advanceRup certDb 55322 [(7502,322), (7409,326), (682,279), (24431,359), (7286,274), (7336,354), (3597,299), (52778,512)] (by decide +kernel)
private theorem r55323 : OptReplay.Span certDb 55323 55324 :=
  OptReplay.advanceRup certDb 55323 [(7370,272), (7286,274), (657,337), (49298,339), (7510,512)] (by decide +kernel)
private theorem r55324 : OptReplay.Span certDb 55324 55325 :=
  OptReplay.advanceRup certDb 55324 [(7524,378), (55323,278), (755,271), (682,327), (7278,266), (7319,322), (55316,283), (28708,306), (26742,354), (45762,331), (23704,347), (7324,334), (7333,350), (4767,512)] (by decide +kernel)
private theorem r55325 : OptReplay.Span certDb 55325 55326 :=
  OptReplay.advanceRup certDb 55325 [(54499,15), (49928,175), (7566,456), (7527,384), (39227,505), (296,409), (7538,496), (22389,507), (1249,206), (46341,7), (48289,103), (915,223), (6101,167), (7321,110), (48494,95), (55318,280), (55319,262), (55321,377), (7524,378), (55322,320), (55324,256), (55058,512)] (by decide +kernel)
private theorem r55326 : OptReplay.Span certDb 55326 55327 :=
  OptReplay.advanceRup certDb 55326 [(1264,118), (54563,255), (1237,30), (40803,199), (41280,190), (55325,78), (37002,87), (50239,222), (51587,512)] (by decide +kernel)
private theorem r55327 : OptReplay.Span certDb 55327 55328 :=
  OptReplay.advanceRup certDb 55327 [(49928,175), (915,207), (923,191), (5930,231), (1249,78), (54437,127), (54434,512)] (by decide +kernel)
private theorem r55328 : OptReplay.Span certDb 55328 55329 :=
  OptReplay.advanceRup certDb 55328 [(1264,118), (54563,255), (53551,141), (928,205), (37002,87), (52032,39), (8904,126), (53566,30), (33605,512)] (by decide +kernel)
private theorem r55329 : OptReplay.Span certDb 55329 55330 :=
  OptReplay.advanceRup certDb 55329 [(7397,172), (928,205), (53551,141), (6198,165), (55315,214), (49928,175), (6068,181), (1264,118), (55326,158), (44934,238), (55327,223), (55328,79), (1249,206), (5808,191), (1246,62), (49642,87), (43581,512)] (by decide +kernel)
private theorem r55330 : OptReplay.Span certDb 55330 55331 :=
  OptReplay.advanceRup certDb 55330 [(55314,71), (54563,255), (5657,245), (5966,157), (47058,133), (6068,181), (7397,172), (6198,165), (53551,141), (928,205), (55315,214), (49928,175), (55329,246), (818,223), (40725,207), (1249,78), (51591,191), (49050,158), (1246,62), (44228,143), (44621,87), (49096,47), (51538,127), (36459,39), (53566,30), (48559,110), (38601,512)] (by decide +kernel)
private theorem r55331 : OptReplay.Span certDb 55331 55332 :=
  OptReplay.advanceRup certDb 55331 [(5657,245), (5966,157), (6068,181), (7397,172), (6198,165), (928,205), (55330,22), (55150,191), (36979,38), (1246,62), (35810,78), (42192,126), (51538,512)] (by decide +kernel)
private theorem r55332 : OptReplay.Span certDb 55332 55333 :=
  OptReplay.advanceRup certDb 55332 [(55248,432), (22557,473), (40381,401), (46013,460), (41723,493), (52922,500), (352,429), (41729,444), (40549,491), (1260,106), (40550,499), (373,405), (368,413), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (53427,437), (45711,421), (46235,469), (46595,395), (7541,474), (53457,34), (35170,59), (38374,485), (38382,509), (46217,477), (21492,453), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (46308,467), (19406,393), (7566,456), (7527,384), (295,425), (296,409), (39227,505), (55250,189), (55282,237), (7434,232), (55283,213), (7419,208), (55284,217), (7426,220), (55308,253), (7442,248), (7397,172), (5499,193), (799,225), (801,169), (800,185), (795,241), (5501,145), (5500,177), (808,129), (7408,196), (7430,228), (7369,148), (928,205), (53551,141), (6198,165), (47058,133), (5966,157), (5657,245), (55331,150), (50009,215), (1252,86), (45662,127), (36947,23), (55183,247), (1264,118), (43668,159), (49642,63), (37002,79), (38393,7), (8877,230), (1246,190), (1249,206), (5949,512)] (by decide +kernel)
private theorem r55333 : OptReplay.Span certDb 55333 55334 :=
  OptReplay.advanceRup certDb 55333 [(900,165), (5657,245), (14045,512)] (by decide +kernel)
private theorem r55334 : OptReplay.Span certDb 55334 55335 :=
  OptReplay.advanceRup certDb 55334 [(1249,206), (40418,175), (43578,118), (8894,54), (1086,512)] (by decide +kernel)
private theorem r55335 : OptReplay.Span certDb 55335 55336 :=
  OptReplay.advanceRup certDb 55335 [(54323,133), (49548,213), (55333,197), (7354,148), (1252,86), (14045,164), (5990,189), (42167,205), (935,141), (902,181), (1249,206), (55334,191), (1246,62), (49642,246), (55240,255), (46003,512)] (by decide +kernel)
private theorem r55336 : OptReplay.Span certDb 55336 55337 :=
  OptReplay.advanceRup certDb 55336 [(44873,257), (52909,305), (538,329), (21378,258), (46042,512)] (by decide +kernel)
private theorem r55337 : OptReplay.Span certDb 55337 55338 :=
  OptReplay.advanceRup certDb 55337 [(7443,382), (383,359), (7336,354), (44522,363), (7520,360), (55336,321), (7409,326), (682,279), (52161,319), (40423,375), (7286,274), (7405,312), (7439,368), (54908,257), (4493,265), (543,297), (40830,512)] (by decide +kernel)
private theorem r55338 : OptReplay.Span certDb 55338 55339 :=
  OptReplay.advanceRup certDb 55338 [(55337,376), (446,257), (444,313), (21378,258), (7405,318), (46190,361), (7520,362), (48960,279), (44522,355), (7286,274), (7336,358), (3529,379), (383,383), (7345,512)] (by decide +kernel)
private theorem r55339 : OptReplay.Span certDb 55339 55340 :=
  OptReplay.advanceRup certDb 55339 [(55338,263), (41299,256), (54908,275), (754,265), (446,377), (7286,278), (7360,270), (7443,382), (460,375), (3344,303), (7439,368), (47452,512)] (by decide +kernel)
private theorem r55340 : OptReplay.Span certDb 55340 55341 :=
  OptReplay.advanceRup certDb 55340 [(573,355), (49864,359), (7336,512)] (by decide +kernel)
private theorem r55341 : OptReplay.Span certDb 55341 55342 :=
  OptReplay.advanceRup certDb 55341 [(5656,205), (1249,206), (54323,133), (49548,213), (7354,148), (5700,189), (830,181), (778,253), (50447,215), (1252,86), (45662,127), (43539,157), (49959,143), (1246,62), (51623,110), (51607,159), (37117,95), (6480,119), (35876,239), (1237,30), (48763,7), (47490,103), (45066,15), (34111,55), (33835,247), (33570,199), (8894,174), (51619,222), (52059,255), (6041,167), (55339,281), (7476,282), (55340,259), (21378,256), (54907,275), (7267,262), (38747,321), (7286,278), (7409,326), (682,512)] (by decide +kernel)
private theorem r55342 : OptReplay.Span certDb 55342 55343 :=
  OptReplay.advanceRup certDb 55342 [(7430,228), (55333,197), (49548,213), (50447,215), (55335,244), (5656,205), (1249,206), (55341,190), (44857,247), (40029,159), (5949,231), (51652,255), (41279,512)] (by decide +kernel)
private theorem r55343 : OptReplay.Span certDb 55343 55344 :=
  OptReplay.advanceRup certDb 55343 [(828,245), (5859,165), (14045,512)] (by decide +kernel)
private theorem r55344 : OptReplay.Span certDb 55344 55345 :=
  OptReplay.advanceRup certDb 55344 [(14045,164), (52026,188), (5990,512)] (by decide +kernel)
private theorem r55345 : OptReplay.Span certDb 55345 55346 :=
  OptReplay.advanceRup certDb 55345 [(7476,282), (38747,321), (55340,259), (7409,326), (7267,262), (682,512)] (by decide +kernel)
private theorem r55346 : OptReplay.Span certDb 55346 55347 :=
  OptReplay.advanceRup certDb 55346 [(54908,275), (7286,278), (55345,280), (754,265), (446,377), (7360,270), (7443,382), (755,263), (460,375), (3344,303), (7439,368), (47452,512)] (by decide +kernel)
private theorem r55347 : OptReplay.Span certDb 55347 55348 :=
  OptReplay.advanceRup certDb 55347 [(49959,143), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (54123,144), (887,137), (885,185), (842,241), (7383,160), (5896,225), (5925,177), (5927,129), (5926,169), (7430,228), (7390,172), (54323,133), (49548,213), (7419,208), (50447,215), (5501,249), (1252,86), (55333,197), (7354,148), (55343,237), (45662,127), (55342,78), (1167,71), (37514,7), (37002,119), (1169,47), (1145,95), (55344,244), (51622,63), (5700,189), (1246,190), (44692,247), (24483,103), (46436,30), (52871,15), (7309,110), (988,199), (51652,255), (40486,174), (1002,167), (55346,257), (21378,258), (41299,262), (52694,266), (55340,283), (47079,271), (52672,331), (7476,280), (7360,264), (7508,328), (678,512)] (by decide +kernel)
private theorem r55348 : OptReplay.Span certDb 55348 55349 :=
  OptReplay.advanceRup certDb 55348 [(21378,258), (41299,262), (52694,266), (55340,283), (47079,271), (52672,331), (7476,280), (7360,264), (7508,328), (678,512)] (by decide +kernel)
private theorem r55349 : OptReplay.Span certDb 55349 55350 :=
  OptReplay.advanceRup certDb 55349 [(754,265), (446,377), (7360,270), (7443,382), (755,263), (460,375), (3344,303), (7439,368), (47452,512)] (by decide +kernel)
private theorem r55350 : OptReplay.Span certDb 55350 55351 :=
  OptReplay.advanceRup certDb 55350 [(47012,213), (7430,228), (54325,172), (50447,215), (1252,86), (55343,237), (45662,127), (55333,197), (49959,143), (67,425), (68,409), (1167,71), (37514,7), (37002,119), (1169,47), (1145,95), (55344,244), (51622,63), (5700,189), (1246,190), (44692,247), (24483,103), (46436,30), (52871,15), (7309,110), (51652,255), (40486,174), (1002,167), (55348,256), (54908,275), (7286,278), (55349,281), (7476,282), (38747,321), (55340,259), (7267,262), (755,271), (682,327), (7360,264), (7278,266), (7319,322), (38966,361), (52747,371), (40831,354), (568,291), (34671,512)] (by decide +kernel)
private theorem r55351 : OptReplay.Span certDb 55351 55352 :=
  OptReplay.advanceRup certDb 55351 [(1249,206), (1246,190), (51632,47), (51652,255), (33334,54), (54324,512)] (by decide +kernel)
private theorem r55352 : OptReplay.Span certDb 55352 55353 :=
  OptReplay.advanceRup certDb 55352 [(37117,95), (44419,7), (36463,15), (55340,259), (7267,262), (55316,267), (755,271), (7278,512)] (by decide +kernel)
private theorem r55353 : OptReplay.Span certDb 55353 55354 :=
  OptReplay.advanceRup certDb 55353 [(44270,47), (1249,206), (35876,239), (50447,215), (1252,86), (6480,119), (37117,95), (44785,31), (35944,223), (37699,39), (44587,55), (45638,191), (51619,512)] (by decide +kernel)
private theorem r55354 : OptReplay.Span certDb 55354 55355 :=
  OptReplay.advanceRup certDb 55354 [(54908,275), (7286,278), (55352,283), (7476,280), (55349,512)] (by decide +kernel)
private theorem r55355 : OptReplay.Span certDb 55355 55356 :=
  OptReplay.advanceRup certDb 55355 [(755,271), (682,327), (7278,266), (7319,322), (55173,512)] (by decide +kernel)
private theorem r55356 : OptReplay.Span certDb 55356 55357 :=
  OptReplay.advanceRup certDb 55356 [(49959,143), (55332,448), (55248,432), (19457,504), (68,409), (23725,457), (36565,385), (40805,497), (67,425), (22557,473), (40381,401), (46013,460), (41723,493), (52922,500), (352,429), (41729,444), (40549,491), (1260,106), (40550,499), (373,405), (368,413), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (53427,437), (45711,421), (46235,469), (46595,395), (7541,474), (53457,34), (35170,59), (38374,485), (38382,509), (46217,477), (21492,453), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (46308,467), (36387,115), (7426,220), (55347,192), (41970,129), (878,225), (883,145), (7430,228), (7369,148), (54325,172), (54323,133), (47012,213), (7419,208), (53685,177), (50447,215), (5712,241), (54927,249), (50132,137), (55333,197), (55343,237), (1252,86), (39429,169), (45662,127), (55350,79), (43539,157), (55335,244), (778,253), (830,181), (831,165), (5656,205), (5700,189), (1249,206), (55351,62), (37117,95), (51599,110), (6480,119), (28772,71), (35876,239), (48763,7), (44270,47), (33835,247), (55353,103), (23600,55), (36463,15), (33334,191), (8894,174), (51619,222), (52059,255), (6041,167), (55354,257), (21378,258), (41299,262), (55355,279), (7286,274), (24540,267), (690,323), (7278,270), (7319,326), (32420,351), (40476,375), (42678,371), (7342,512)] (by decide +kernel)
private theorem r55357 : OptReplay.Span certDb 55357 55358 :=
  OptReplay.advanceRup certDb 55357 [(7419,212), (47012,149), (47776,249), (16635,196), (927,221), (5687,245), (44710,512)] (by decide +kernel)
private theorem r55358 : OptReplay.Span certDb 55358 55359 :=
  OptReplay.advanceRup certDb 55358 [(67,425), (68,409), (55245,193), (54123,144), (5900,209), (5905,161), (7419,212), (7380,164), (54294,133), (55357,128), (36002,225), (7430,228), (53832,169), (5974,173), (7390,512)] (by decide +kernel)
private theorem r55359 : OptReplay.Span certDb 55359 55360 :=
  OptReplay.advanceRup certDb 55359 [(1249,206), (47012,213), (49642,87), (50241,191), (43581,512)] (by decide +kernel)
private theorem r55360 : OptReplay.Span certDb 55360 55361 :=
  OptReplay.advanceRup certDb 55360 [(5432,253), (37368,205), (900,197), (831,245), (935,141), (933,189), (6072,181), (5859,237), (47012,213), (55335,214), (1249,206), (54972,118), (40725,247), (36985,39), (55359,63), (1246,190), (5808,239), (50241,86), (1261,110), (32738,512)] (by decide +kernel)
private theorem r55361 : OptReplay.Span certDb 55361 55362 :=
  OptReplay.advanceRup certDb 55361 [(34606,30), (33494,512)] (by decide +kernel)
private theorem r55362 : OptReplay.Span certDb 55362 55363 :=
  OptReplay.advanceRup certDb 55362 [(52036,127), (42031,111), (51621,512)] (by decide +kernel)
private theorem r55363 : OptReplay.Span certDb 55363 55364 :=
  OptReplay.advanceRup certDb 55363 [(935,141), (933,189), (1234,148), (6072,181), (43535,157), (5859,237), (47012,213), (5889,225), (5911,169), (7430,228), (7390,172), (5432,253), (831,245), (900,197), (37368,205), (55360,78), (55344,87), (1252,214), (54972,118), (52032,39), (55311,71), (52030,238), (55361,62), (55362,31), (55098,247), (1237,158), (52031,206), (6102,191), (43689,126), (51538,512)] (by decide +kernel)
private theorem r55364 : OptReplay.Span certDb 55364 55365 :=
  OptReplay.advanceRup certDb 55364 [(1234,148), (47012,213), (5859,237), (43535,157), (6072,181), (933,189), (935,141), (7376,152), (55363,145), (54195,225), (7430,228), (54325,172), (5432,253), (831,245), (900,197), (37368,205), (55360,78), (55344,87), (1252,214), (54972,118), (52032,39), (55311,71), (52030,238), (55361,62), (55362,31), (55098,247), (1237,158), (52031,206), (6102,191), (43689,126), (51538,512)] (by decide +kernel)
private theorem r55365 : OptReplay.Span certDb 55365 55366 :=
  OptReplay.advanceRup certDb 55365 [(878,193), (6009,145), (54123,512)] (by decide +kernel)
private theorem r55366 : OptReplay.Span certDb 55366 55367 :=
  OptReplay.advanceRup certDb 55366 [(51622,126), (51626,512)] (by decide +kernel)
private theorem r55367 : OptReplay.Span certDb 55367 55368 :=
  OptReplay.advanceRup certDb 55367 [(7370,272), (7286,274), (54908,257), (21378,258), (47018,283), (653,339), (7476,280), (7510,336), (726,305), (3711,377), (30660,329), (46042,512)] (by decide +kernel)
private theorem r55368 : OptReplay.Span certDb 55368 55369 :=
  OptReplay.advanceRup certDb 55368 [(47018,283), (653,339), (7476,280), (7510,336), (678,329), (54455,377), (40616,305), (46042,512)] (by decide +kernel)
private theorem r55369 : OptReplay.Span certDb 55369 55370 :=
  OptReplay.advanceRup certDb 55369 [(678,329), (626,345), (7416,334), (7427,350), (4767,512)] (by decide +kernel)
private theorem r55370 : OptReplay.Span certDb 55370 55371 :=
  OptReplay.advanceRup certDb 55370 [(21378,258), (41299,262), (755,271), (7360,264), (55368,275), (55369,281), (7476,282), (573,355), (7336,358), (4555,319), (3790,375), (7315,314), (13950,362), (7342,370), (44588,512)] (by decide +kernel)
private theorem r55371 : OptReplay.Span certDb 55371 55372 :=
  OptReplay.advanceRup certDb 55371 [(1234,148), (54325,172), (5700,189), (55366,63), (1246,190), (47012,213), (54563,255), (1252,214), (49928,175), (51633,126), (51587,223), (55285,207), (50068,39), (32527,95), (33605,31), (49472,111), (1240,166), (7300,70), (44883,119), (45485,238), (38836,143), (1128,103), (55370,256), (43813,265), (7360,270), (460,375), (55104,382), (7439,368), (49832,311), (3344,303), (41271,304), (7391,296), (4167,281), (18545,512)] (by decide +kernel)
private theorem r55372 : OptReplay.Span certDb 55372 55373 :=
  OptReplay.advanceRup certDb 55372 [(7476,282), (38747,321), (55340,259), (7267,262), (755,271), (7278,266), (52747,371), (32596,347), (7342,374), (7333,350), (3806,512)] (by decide +kernel)
private theorem r55373 : OptReplay.Span certDb 55373 55374 :=
  OptReplay.advanceRup certDb 55373 [(3235,263), (3223,319), (377,351), (45006,359), (7267,258), (7315,314), (7333,346), (7336,354), (4637,512)] (by decide +kernel)
private theorem r55374 : OptReplay.Span certDb 55374 55375 :=
  OptReplay.advanceRup certDb 55374 [(67,425), (68,409), (54908,275), (55372,280), (446,377), (7443,382), (55373,375), (7439,368), (7342,370), (4167,305), (49274,337), (41271,310), (7510,338), (54912,258), (3294,351), (52769,330), (47686,347), (7333,512)] (by decide +kernel)
private theorem r55375 : OptReplay.Span certDb 55375 55376 :=
  OptReplay.advanceRup certDb 55375 [(68,409), (67,425), (55367,278), (1234,148), (54325,172), (5700,189), (5656,205), (50234,157), (54563,255), (22389,507), (55366,63), (1246,190), (51659,247), (55371,86), (24483,103), (45662,127), (1167,71), (37514,7), (37002,119), (1145,95), (52871,15), (55374,257), (21378,258), (41299,262), (55355,512)] (by decide +kernel)
private theorem r55376 : OptReplay.Span certDb 55376 55377 :=
  OptReplay.advanceRup certDb 55376 [(45662,127), (1234,148), (50234,157), (54563,255), (68,409), (22389,507), (1246,190), (51659,247), (36486,239), (48324,199), (33090,159), (1261,110), (41285,214), (1237,30), (47710,103), (43575,119), (35045,70), (52779,15), (28972,95), (33939,7), (55374,257), (21378,258), (41299,262), (755,271), (7278,266), (55173,323), (50380,379), (7345,382), (55373,375), (383,359), (7342,370), (7336,354), (4011,512)] (by decide +kernel)
private theorem r55377 : OptReplay.Span certDb 55377 55378 :=
  OptReplay.advanceRup certDb 55377 [(41299,262), (55355,512)] (by decide +kernel)
private theorem r55378 : OptReplay.Span certDb 55378 55379 :=
  OptReplay.advanceRup certDb 55378 [(682,327), (383,359), (7319,322), (7336,354), (569,512)] (by decide +kernel)
private theorem r55379 : OptReplay.Span certDb 55379 55380 :=
  OptReplay.advanceRup certDb 55379 [(754,265), (7520,360), (14095,368), (4091,297), (41666,329), (4167,305), (49274,337), (7489,512)] (by decide +kernel)
private theorem r55380 : OptReplay.Span certDb 55380 55381 :=
  OptReplay.advanceRup certDb 55380 [(22389,507), (55377,256), (54908,275), (446,377), (7443,382), (55379,362), (44522,355), (7336,358), (44349,327), (45006,375), (7319,322), (7342,370), (3977,512)] (by decide +kernel)
private theorem r55381 : OptReplay.Span certDb 55381 55382 :=
  OptReplay.advanceRup certDb 55381 [(37117,95), (48763,7), (67,425), (68,409), (23600,55), (45453,47), (7273,30), (23916,71), (45066,15), (50000,119), (46591,110), (55352,283), (7476,280), (55380,259), (21378,256), (7267,262), (54908,275), (47418,311), (54912,336), (41271,304), (5065,512)] (by decide +kernel)
private theorem r55382 : OptReplay.Span certDb 55382 55383 :=
  OptReplay.advanceRup certDb 55382 [(54563,255), (21378,256), (7267,262), (43813,265), (755,271), (7360,512)] (by decide +kernel)
private theorem r55383 : OptReplay.Span certDb 55383 55384 :=
  OptReplay.advanceRup certDb 55383 [(43577,247), (33090,512)] (by decide +kernel)
private theorem r55384 : OptReplay.Span certDb 55384 55385 :=
  OptReplay.advanceRup certDb 55384 [(48366,38), (37699,512)] (by decide +kernel)
private theorem r55385 : OptReplay.Span certDb 55385 55386 :=
  OptReplay.advanceRup certDb 55385 [(5656,205), (1249,206), (1234,148), (54325,172), (5700,189), (830,181), (778,253), (50234,157), (47012,213), (54563,255), (45662,127), (55376,62), (55381,102), (44785,31), (38423,14), (1237,158), (52719,119), (55383,191), (51623,110), (55384,512)] (by decide +kernel)
private theorem r55386 : OptReplay.Span certDb 55386 55387 :=
  OptReplay.advanceRup certDb 55386 [(68,409), (1234,148), (50234,157), (7376,152), (5656,205), (778,253), (54325,172), (47012,213), (54563,255), (67,425), (1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (46595,395), (14004,192), (882,185), (879,201), (5712,241), (54927,249), (50132,137), (6140,169), (55367,278), (55375,79), (1249,206), (55385,87), (1252,214), (51627,62), (43689,126), (55285,191), (49928,175), (40725,247), (915,223), (49950,111), (1057,47), (44913,238), (44229,143), (43581,119), (49400,7), (36453,103), (33742,231), (55382,258), (55302,281), (55194,257), (7476,282), (41299,262), (573,355), (7336,358), (383,383), (4555,319), (3790,375), (7443,376), (7405,312), (7439,368), (45761,512)] (by decide +kernel)
private theorem r55387 : OptReplay.Span certDb 55387 55388 :=
  OptReplay.advanceRup certDb 55387 [(22389,507), (21378,258), (41299,262), (755,271), (682,327), (7360,264), (7409,320), (36684,361), (40796,345), (29417,329), (7520,362), (7427,350), (7508,330), (525,355), (4781,319), (4401,283), (21388,376), (7405,312), (7476,280), (444,512)] (by decide +kernel)
private theorem r55388 : OptReplay.Span certDb 55388 55389 :=
  OptReplay.advanceRup certDb 55388 [(55387,256), (41338,377), (48948,310), (7443,382), (49832,512)] (by decide +kernel)
private theorem r55389 : OptReplay.Span certDb 55389 55390 :=
  OptReplay.advanceRup certDb 55389 [(858,175), (857,199), (45880,247), (55388,279), (7286,274), (54908,257), (21378,258), (41299,262), (47018,283), (653,339), (55368,265), (7476,280), (7510,336), (7360,270), (48264,313), (729,303), (7405,318), (7391,296), (45534,383), (441,377), (7443,512)] (by decide +kernel)
private theorem r55390 : OptReplay.Span certDb 55390 55391 :=
  OptReplay.advanceRup certDb 55390 [(1234,148), (54325,172), (5700,189), (5656,205), (778,253), (47012,213), (54563,255), (67,425), (68,409), (1246,62), (41280,158), (55366,79), (1249,206), (918,223), (890,231), (978,143), (55389,239), (1261,110), (44913,127), (28772,71), (47013,119), (47710,103), (43689,86), (36463,15), (44419,7), (55381,279), (37117,95), (7286,274), (54908,257), (21378,258), (41299,262), (24540,267), (690,323), (7278,270), (7319,326), (32420,351), (40476,375), (42678,371), (7342,512)] (by decide +kernel)
private theorem r55391 : OptReplay.Span certDb 55391 55392 :=
  OptReplay.advanceRup certDb 55391 [(441,377), (659,305), (656,329), (46042,512)] (by decide +kernel)
private theorem r55392 : OptReplay.Span certDb 55392 55393 :=
  OptReplay.advanceRup certDb 55392 [(21378,258), (690,323), (47018,283), (22389,507), (21388,354), (7490,360), (42030,298), (55336,321), (5165,331), (41978,371), (7508,328), (24175,512)] (by decide +kernel)
private theorem r55393 : OptReplay.Span certDb 55393 55394 :=
  OptReplay.advanceRup certDb 55393 [(54908,257), (21378,258), (47018,283), (690,323), (653,339), (55368,265), (7476,280), (7510,336), (48264,313), (55391,297), (7447,288), (55392,376), (37521,353), (31122,369), (44876,321), (3711,273), (3708,305), (7522,370), (39050,329), (476,363), (16824,354), (32612,512)] (by decide +kernel)
private theorem r55394 : OptReplay.Span certDb 55394 55395 :=
  OptReplay.advanceRup certDb 55394 [(682,327), (755,271), (7522,370), (477,267), (3977,323), (475,355), (7278,14), (7319,70), (48877,103), (38791,87), (37347,111), (52779,31), (7336,358), (45485,238), (22859,247), (3790,375), (7439,512)] (by decide +kernel)
private theorem r55395 : OptReplay.Span certDb 55395 55396 :=
  OptReplay.advanceRup certDb 55395 [(38965,362), (55394,368), (31122,337), (429,361), (7510,338), (48593,371), (48258,355), (24082,331), (7508,328), (14123,320), (38553,280), (3716,512)] (by decide +kernel)
private theorem r55396 : OptReplay.Span certDb 55396 55397 :=
  OptReplay.advanceRup certDb 55396 [(21378,258), (41299,262), (755,271), (55395,377), (7443,382), (391,303), (3299,351), (3235,375), (3340,311), (41271,304), (44661,329), (7508,330), (48333,339), (7510,336), (55391,297), (497,369), (36761,345), (7391,174), (7439,246), (7427,222), (5606,512)] (by decide +kernel)
private theorem r55397 : OptReplay.Span certDb 55397 55398 :=
  OptReplay.advanceRup certDb 55397 [(5656,205), (43577,207), (51659,62), (1249,78), (55366,512)] (by decide +kernel)
private theorem r55398 : OptReplay.Span certDb 55398 55399 :=
  OptReplay.advanceRup certDb 55398 [(661,297), (7391,302), (3229,375), (3337,311), (7439,368), (41271,304), (497,512)] (by decide +kernel)
private theorem r55399 : OptReplay.Span certDb 55399 55400 :=
  OptReplay.advanceRup certDb 55399 [(54563,255), (40803,158), (40029,214), (6107,512)] (by decide +kernel)
private theorem r55400 : OptReplay.Span certDb 55400 55401 :=
  OptReplay.advanceRup certDb 55400 [(649,323), (7409,326), (40658,287), (40051,303), (17624,375), (7391,296), (7439,368), (21890,281), (4091,361), (7476,282), (7520,362), (19545,347), (751,267), (32073,315), (7482,512)] (by decide +kernel)
private theorem r55401 : OptReplay.Span certDb 55401 55402 :=
  OptReplay.advanceRup certDb 55401 [(22389,507), (7443,382), (55398,337), (7510,338), (42088,291), (55400,320), (44873,361), (29419,329), (7520,362), (7508,330), (48593,371), (24082,512)] (by decide +kernel)
private theorem r55402 : OptReplay.Span certDb 55402 55403 :=
  OptReplay.advanceRup certDb 55402 [(27489,321), (35985,305), (445,297), (48788,265), (7409,326), (41271,310), (7391,302), (49482,375), (50308,287), (33780,382), (3337,512)] (by decide +kernel)
private theorem r55403 : OptReplay.Span certDb 55403 55404 :=
  OptReplay.advanceRup certDb 55403 [(14045,244), (1234,148), (55343,237), (54563,255), (1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (7286,278), (67,425), (68,409), (1233,402), (46308,467), (46595,395), (54325,172), (55333,197), (50234,157), (5700,189), (55386,144), (883,193), (887,137), (885,185), (842,241), (5501,249), (5911,169), (55390,190), (55396,256), (55397,247), (41623,175), (55399,199), (55402,377), (7443,382), (55401,259), (55398,337), (54912,281), (38747,321), (7409,326), (682,263), (40658,287), (47952,351), (40051,303), (7267,6), (17624,375), (7391,296), (48345,222), (923,159), (37182,239), (1237,30), (48814,512)] (by decide +kernel)
private theorem r55404 : OptReplay.Span certDb 55404 55405 :=
  OptReplay.advanceRup certDb 55404 [(55403,229), (7430,512)] (by decide +kernel)
private theorem r55405 : OptReplay.Span certDb 55405 55406 :=
  OptReplay.advanceRup certDb 55405 [(45723,451), (41723,493), (52922,500), (352,429), (41729,444), (40549,491), (40544,459), (40550,499), (7567,482), (40574,411), (373,405), (1260,106), (368,413), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (55248,432), (22557,473), (55332,448), (19457,504), (68,409), (67,425), (23725,457), (34728,392), (40805,497), (36565,385), (55393,275), (40381,401), (46013,460), (53427,437), (45711,421), (46235,469), (46595,395), (7541,474), (53457,34), (35170,59), (38374,485), (38382,509), (46217,477), (21492,453), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (36387,115), (55358,217), (7426,220), (55356,151), (1234,148), (47012,213), (7419,208), (54137,133), (53685,177), (48887,129), (55364,165), (7380,160), (55365,225), (55404,512)] (by decide +kernel)
private theorem r55406 : OptReplay.Span certDb 55406 55407 :=
  OptReplay.advanceRup certDb 55406 [(47012,213), (49343,157), (5859,165), (7419,208), (7376,152), (7380,160), (53618,137), (40346,145), (32828,241), (7361,512)] (by decide +kernel)
private theorem r55407 : OptReplay.Span certDb 55407 55408 :=
  OptReplay.advanceRup certDb 55407 [(969,193), (40346,153), (54146,228), (7376,156), (5832,512)] (by decide +kernel)
private theorem r55408 : OptReplay.Span certDb 55408 55409 :=
  OptReplay.advanceRup certDb 55408 [(6182,201), (6021,153), (7362,512)] (by decide +kernel)
private theorem r55409 : OptReplay.Span certDb 55409 55410 :=
  OptReplay.advanceRup certDb 55409 [(67,425), (68,409), (7426,220), (55406,149), (7369,144), (55407,209), (7419,212), (49548,173), (926,205), (927,197), (5829,229), (7390,168), (7430,224), (53591,161), (49338,137), (55408,193), (41713,512)] (by decide +kernel)
private theorem r55410 : OptReplay.Span certDb 55410 55411 :=
  OptReplay.advanceRup certDb 55410 [(7419,212), (47012,149), (7434,236), (68,409), (36565,385), (67,425), (14067,204), (54183,173), (5861,189), (42057,245), (926,221), (868,197), (7390,168), (44710,248), (16635,128), (811,512)] (by decide +kernel)
private theorem r55411 : OptReplay.Span certDb 55411 55412 :=
  OptReplay.advanceRup certDb 55411 [(44064,377), (43827,265), (7443,382), (7360,270), (54896,512)] (by decide +kernel)
private theorem r55412 : OptReplay.Span certDb 55412 55413 :=
  OptReplay.advanceRup certDb 55412 [(49959,143), (40509,255), (53705,207), (44857,247), (863,239), (40029,159), (41269,174), (1002,167), (55411,257), (21378,258), (41299,262), (25388,287), (635,343), (755,271), (7377,280), (7420,336), (7360,264), (678,329), (55213,305), (54455,377), (46042,512)] (by decide +kernel)
private theorem r55413 : OptReplay.Span certDb 55413 55414 :=
  OptReplay.advanceRup certDb 55413 [(3334,319), (3235,375), (3340,311), (7405,312), (7439,368), (41271,304), (4159,512)] (by decide +kernel)
private theorem r55414 : OptReplay.Span certDb 55414 55415 :=
  OptReplay.advanceRup certDb 55414 [(21378,258), (41299,262), (635,343), (755,271), (7420,336), (7360,264), (55413,383), (7443,376), (38965,362), (55258,329), (54455,281), (7508,330), (7476,282), (4401,512)] (by decide +kernel)
private theorem r55415 : OptReplay.Span certDb 55415 55416 :=
  OptReplay.advanceRup certDb 55415 [(49959,143), (44064,238), (446,281), (35985,305), (5827,159), (41271,310), (7377,286), (720,512)] (by decide +kernel)
private theorem r55416 : OptReplay.Span certDb 55416 55417 :=
  OptReplay.advanceRup certDb 55416 [(3340,263), (698,319), (720,287), (633,343), (44107,367), (7405,312), (7377,158), (7420,336), (4473,361), (5793,239), (7435,512)] (by decide +kernel)
private theorem r55417 : OptReplay.Span certDb 55417 55418 :=
  OptReplay.advanceRup certDb 55417 [(41271,304), (50938,270), (460,375), (48275,343), (7439,368), (7420,336), (497,512)] (by decide +kernel)
private theorem r55418 : OptReplay.Span certDb 55418 55419 :=
  OptReplay.advanceRup certDb 55418 [(909,161), (7348,168), (49959,143), (7425,222), (52299,174), (55200,230), (55414,256), (55415,377), (7443,382), (55417,310), (27624,375), (633,343), (55416,280), (7439,368), (7420,336), (49274,512)] (by decide +kernel)
private theorem r55419 : OptReplay.Span certDb 55419 55420 :=
  OptReplay.advanceRup certDb 55419 [(49275,206), (49853,223), (55027,78), (1255,94), (35022,512)] (by decide +kernel)
private theorem r55420 : OptReplay.Span certDb 55420 55421 :=
  OptReplay.advanceRup certDb 55420 [(909,161), (7419,212), (47012,149), (1234,150), (68,409), (36565,385), (67,425), (44710,244), (53383,215), (5641,205), (780,253), (829,141), (5690,189), (55412,191), (1246,62), (55419,255), (55418,246), (814,239), (54993,79), (7399,174), (1249,206), (5624,512)] (by decide +kernel)
private theorem r55421 : OptReplay.Span certDb 55421 55422 :=
  OptReplay.advanceRup certDb 55421 [(7380,164), (832,245), (6054,181), (16692,512)] (by decide +kernel)
private theorem r55422 : OptReplay.Span certDb 55422 55423 :=
  OptReplay.advanceRup certDb 55422 [(67,425), (7434,236), (7419,212), (47012,149), (7369,144), (54267,133), (55409,216), (1260,106), (1236,26), (18505,99), (44369,19), (7286,278), (68,409), (1233,402), (46595,395), (7430,224), (55410,192), (41970,129), (909,161), (55251,249), (43517,177), (995,185), (939,201), (23604,137), (5745,241), (6094,153), (7380,164), (7376,156), (55421,221), (44710,244), (55420,172), (5691,512)] (by decide +kernel)
private theorem r55423 : OptReplay.Span certDb 55423 55424 :=
  OptReplay.advanceRup certDb 55423 [(7434,236), (55409,216), (68,409), (36565,385), (67,425), (7419,212), (47012,149), (7369,144), (54267,133), (55422,228), (5829,221), (36811,197), (827,245), (14075,248), (47773,129), (55251,193), (16635,512)] (by decide +kernel)
private theorem r55424 : OptReplay.Span certDb 55424 55425 :=
  OptReplay.advanceRup certDb 55424 [(1246,62), (33008,212), (5835,173), (827,245), (781,253), (866,205), (39865,181), (53383,215), (814,239), (55240,255), (55164,207), (7399,174), (1249,78), (54337,167), (44752,15), (45839,111), (50102,231), (51243,198), (7281,118), (54820,512)] (by decide +kernel)
private theorem r55425 : OptReplay.Span certDb 55425 55426 :=
  OptReplay.advanceRup certDb 55425 [(43827,265), (44873,321), (7360,270), (7409,326), (460,375), (5085,335), (38056,310), (7439,368), (47661,295), (4092,289), (7381,512)] (by decide +kernel)
private theorem r55426 : OptReplay.Span certDb 55426 55427 :=
  OptReplay.advanceRup certDb 55426 [(21378,258), (55377,512)] (by decide +kernel)
private theorem r55427 : OptReplay.Span certDb 55427 55428 :=
  OptReplay.advanceRup certDb 55427 [(827,245), (1264,118), (37002,87), (54466,95), (19120,199), (46184,367), (55425,361), (7435,512)] (by decide +kernel)
private theorem r55428 : OptReplay.Span certDb 55428 55429 :=
  OptReplay.advanceRup certDb 55428 [(44870,71), (866,205), (827,245), (33008,212), (5835,173), (781,253), (47540,39), (53383,215), (49959,143), (44752,15), (44986,31), (55426,256), (55427,166), (55000,94), (49647,47), (40008,127), (8889,512)] (by decide +kernel)
private theorem r55429 : OptReplay.Span certDb 55429 55430 :=
  OptReplay.advanceRup certDb 55429 [(460,375), (743,287), (7439,368), (7377,280), (49274,337), (33969,289), (4167,305), (7381,294), (41271,310), (5294,512)] (by decide +kernel)
private theorem r55430 : OptReplay.Span certDb 55430 55431 :=
  OptReplay.advanceRup certDb 55430 [(55429,271), (7360,264), (754,281), (25752,305), (7377,286), (41271,310), (720,512)] (by decide +kernel)
private theorem r55431 : OptReplay.Span certDb 55431 55432 :=
  OptReplay.advanceRup certDb 55431 [(49343,149), (1234,150), (53383,215), (5989,189), (866,205), (53595,141), (55424,247), (7425,222), (55200,230), (52299,174), (827,245), (1264,118), (1246,62), (33008,212), (5835,173), (781,253), (49959,143), (22389,507), (1249,78), (44870,71), (37002,87), (7272,6), (44809,103), (55428,238), (5827,159), (861,199), (5789,167), (42842,127), (55430,257), (21378,258), (41299,262), (755,271), (682,327), (55001,280), (55378,383), (7360,264), (7409,320), (7319,322), (678,329), (7345,378), (7508,330), (37344,512)] (by decide +kernel)
private theorem r55432 : OptReplay.Span certDb 55432 55433 :=
  OptReplay.advanceRup certDb 55432 [(49343,149), (1234,150), (5989,189), (866,205), (53595,141), (55424,247), (33008,212), (5835,173), (53383,215), (49959,143), (7425,222), (55431,206), (54237,199), (40422,167), (918,159), (42061,239), (46184,367), (55430,257), (7435,360), (41299,262), (755,271), (682,327), (7360,264), (7409,320), (36684,512)] (by decide +kernel)
private theorem r55433 : OptReplay.Span certDb 55433 55434 :=
  OptReplay.advanceRup certDb 55433 [(49343,149), (866,205), (53595,141), (5989,189), (33008,212), (5835,173), (827,245), (781,253), (39865,181), (1234,150), (53383,215), (49959,143), (22389,507), (1246,62), (55424,247), (1264,118), (55432,254), (49275,206), (50224,199), (52054,166), (52059,175), (55027,78), (43520,95), (46184,367), (1243,46), (44870,71), (39479,222), (47105,159), (6565,15), (42847,231), (5340,239), (55426,256), (7435,360), (44873,321), (38966,265), (7409,326), (7360,270), (38056,310), (460,375), (743,287), (5294,295), (7439,368), (7377,280), (40472,512)] (by decide +kernel)
private theorem r55434 : OptReplay.Span certDb 55434 55435 :=
  OptReplay.advanceRup certDb 55434 [(45723,451), (41723,493), (52922,500), (352,429), (41729,444), (40549,491), (40544,459), (40550,499), (7567,482), (40574,411), (373,405), (1260,106), (368,413), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (55248,432), (22557,473), (55332,448), (19457,504), (68,409), (67,425), (23725,457), (34728,392), (40805,497), (36565,385), (55393,275), (40381,401), (45711,421), (53427,437), (38374,485), (46235,469), (38382,509), (46217,477), (46013,460), (21492,453), (49053,123), (46595,395), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (7286,278), (55405,233), (7434,236), (55409,216), (55423,208), (47642,177), (804,249), (937,201), (846,241), (938,193), (48609,129), (7410,224), (5995,161), (5996,153), (7380,164), (7376,156), (49343,149), (7369,144), (1234,150), (55407,221), (6077,185), (54146,228), (49959,143), (53383,215), (39865,181), (33008,212), (7393,168), (36811,197), (866,205), (781,253), (827,245), (5835,173), (5989,189), (53595,141), (8648,137), (55433,190), (40509,255), (53705,207), (44857,247), (988,199), (40029,159), (7425,222), (1249,78), (1264,118), (922,167), (44750,62), (44870,71), (37002,87), (55430,257), (44809,103), (7272,6), (21378,258), (41299,262), (42842,127), (755,271), (682,327), (55001,280), (55378,383), (7360,264), (7409,320), (7319,322), (678,329), (7345,378), (7508,330), (37344,512)] (by decide +kernel)
private theorem r55435 : OptReplay.Span certDb 55435 55436 :=
  OptReplay.advanceRup certDb 55435 [(1246,62), (41797,119), (44853,95), (47539,512)] (by decide +kernel)
private theorem r55436 : OptReplay.Span certDb 55436 55437 :=
  OptReplay.advanceRup certDb 55436 [(55435,190), (41792,215), (49488,231), (55383,207), (54990,150), (35704,512)] (by decide +kernel)
private theorem r55437 : OptReplay.Span certDb 55437 55438 :=
  OptReplay.advanceRup certDb 55437 [(49959,143), (44857,247), (5956,167), (55430,512)] (by decide +kernel)
private theorem r55438 : OptReplay.Span certDb 55438 55439 :=
  OptReplay.advanceRup certDb 55438 [(1246,62), (41280,150), (41797,119), (51604,55), (47539,94), (1264,246), (33195,78), (50119,512)] (by decide +kernel)
private theorem r55439 : OptReplay.Span certDb 55439 55440 :=
  OptReplay.advanceRup certDb 55439 [(44857,247), (5949,207), (1264,118), (1249,78), (40102,512)] (by decide +kernel)
private theorem r55440 : OptReplay.Span certDb 55440 55441 :=
  OptReplay.advanceRup certDb 55440 [(68,409), (36565,385), (55358,233), (937,201), (938,193), (7434,236), (7410,224), (5995,161), (5996,153), (7380,164), (7376,156), (49343,149), (7369,144), (55407,221), (54146,228), (39865,181), (33008,212), (36811,197), (866,205), (781,253), (827,245), (5835,173), (5989,189), (53595,141), (55436,159), (55438,190), (40509,255), (41279,230), (55439,151), (54990,214), (55137,94), (48516,512)] (by decide +kernel)
private theorem r55441 : OptReplay.Span certDb 55441 55442 :=
  OptReplay.advanceRup certDb 55441 [(5829,213), (5831,165), (5830,189), (866,205), (867,197), (827,245), (5832,157), (40770,119), (1237,30), (1264,246), (39588,63), (40357,111), (44692,70), (34277,512)] (by decide +kernel)
private theorem r55442 : OptReplay.Span certDb 55442 55443 :=
  OptReplay.advanceRup certDb 55442 [(7434,232), (7380,160), (54976,213), (40770,119), (53162,249), (55365,225), (36480,253), (14045,176), (7397,172), (55112,192), (35389,512)] (by decide +kernel)
private theorem r55443 : OptReplay.Span certDb 55443 55444 :=
  OptReplay.advanceRup certDb 55443 [(55441,237), (55442,164), (5961,213), (900,197), (5968,157), (1237,30), (39588,63), (40357,111), (1246,190), (51602,215), (1261,238), (51601,150), (863,512)] (by decide +kernel)
private theorem r55444 : OptReplay.Span certDb 55444 55445 :=
  OptReplay.advanceRup certDb 55444 [(55441,237), (7434,232), (55443,188), (933,165), (5967,181), (7380,160), (51567,133), (55365,225), (14045,176), (53685,212), (5925,145), (47012,149), (7369,512)] (by decide +kernel)
private theorem r55445 : OptReplay.Span certDb 55445 55446 :=
  OptReplay.advanceRup certDb 55445 [(51628,62), (51606,512)] (by decide +kernel)
private theorem r55446 : OptReplay.Span certDb 55446 55447 :=
  OptReplay.advanceRup certDb 55446 [(55441,237), (7434,232), (55445,245), (55444,204), (49867,133), (926,213), (5964,165), (53685,177), (7380,160), (14045,224), (55365,512)] (by decide +kernel)
private theorem r55447 : OptReplay.Span certDb 55447 55448 :=
  OptReplay.advanceRup certDb 55447 [(6010,145), (7369,148), (54195,512)] (by decide +kernel)
private theorem r55448 : OptReplay.Span certDb 55448 55449 :=
  OptReplay.advanceRup certDb 55448 [(45994,149), (35004,512)] (by decide +kernel)
private theorem r55449 : OptReplay.Span certDb 55449 55450 :=
  OptReplay.advanceRup certDb 55449 [(7430,224), (55447,153), (7376,156), (929,205), (49311,169), (7390,172), (6073,165), (5858,237), (7380,160), (7434,232), (55365,512)] (by decide +kernel)
private theorem r55450 : OptReplay.Span certDb 55450 55451 :=
  OptReplay.advanceRup certDb 55450 [(55445,245), (929,205), (934,189), (5832,237), (5968,165), (55442,512)] (by decide +kernel)
private theorem r55451 : OptReplay.Span certDb 55451 55452 :=
  OptReplay.advanceRup certDb 55451 [(7380,160), (14045,176), (53158,249), (35389,193), (972,145), (53416,232), (54123,512)] (by decide +kernel)
private theorem r55452 : OptReplay.Span certDb 55452 55453 :=
  OptReplay.advanceRup certDb 55452 [(41792,215), (45999,247), (40029,512)] (by decide +kernel)
private theorem r55453 : OptReplay.Span certDb 55453 55454 :=
  OptReplay.advanceRup certDb 55453 [(55445,245), (36412,172), (55452,191), (1246,62), (39588,31), (51604,55), (51607,151), (8886,512)] (by decide +kernel)
private theorem r55454 : OptReplay.Span certDb 55454 55455 :=
  OptReplay.advanceRup certDb 55454 [(68,409), (36565,385), (67,425), (55440,217), (7426,220), (55449,228), (55445,245), (55446,158), (55450,157), (7376,152), (55447,225), (55451,164), (933,189), (5961,213), (5831,237), (900,197), (5432,253), (902,181), (55453,204), (37368,512)] (by decide +kernel)
private theorem r55455 : OptReplay.Span certDb 55455 55456 :=
  OptReplay.advanceRup certDb 55455 [(36811,197), (47012,149), (7369,144), (49548,173), (5961,165), (7390,168), (7380,160), (54173,512)] (by decide +kernel)
private theorem r55456 : OptReplay.Span certDb 55456 55457 :=
  OptReplay.advanceRup certDb 55456 [(7419,212), (47012,149), (7369,144), (67,425), (68,409), (36811,197), (54255,133), (55455,221), (7426,216), (55358,233), (7434,236), (827,245), (14075,248), (47773,129), (55251,193), (16635,512)] (by decide +kernel)
private theorem r55457 : OptReplay.Span certDb 55457 55458 :=
  OptReplay.advanceRup certDb 55457 [(693,289), (42072,305), (38747,280), (41271,310), (47453,512)] (by decide +kernel)
private theorem r55458 : OptReplay.Span certDb 55458 55459 :=
  OptReplay.advanceRup certDb 55458 [(48823,143), (47453,288), (55230,313), (38033,360), (23888,345), (7405,318), (43823,512)] (by decide +kernel)
private theorem r55459 : OptReplay.Span certDb 55459 55460 :=
  OptReplay.advanceRup certDb 55459 [(48823,143), (7360,270), (753,273), (55458,311), (41271,304), (41437,367), (48210,358), (4167,369), (16666,374), (45006,512)] (by decide +kernel)
private theorem r55460 : OptReplay.Span certDb 55460 55461 :=
  OptReplay.advanceRup certDb 55460 [(41271,304), (48210,358), (44410,327), (43825,337), (383,263), (7319,322), (7510,338), (7267,258), (649,512)] (by decide +kernel)
private theorem r55461 : OptReplay.Span certDb 55461 55462 :=
  OptReplay.advanceRup certDb 55461 [(48823,143), (7360,270), (37340,369), (43825,337), (7522,370), (14095,362), (7510,338), (52923,263), (48593,259), (7267,512)] (by decide +kernel)
private theorem r55462 : OptReplay.Span certDb 55462 55463 :=
  OptReplay.advanceRup certDb 55462 [(751,267), (7510,338), (52933,291), (4855,347), (649,323), (32073,315), (7482,512)] (by decide +kernel)
private theorem r55463 : OptReplay.Span certDb 55463 55464 :=
  OptReplay.advanceRup certDb 55463 [(22389,507), (573,355), (34781,379), (45495,328), (20215,368), (55462,336), (31802,361), (31720,362), (14123,330), (4401,512)] (by decide +kernel)
private theorem r55464 : OptReplay.Span certDb 55464 55465 :=
  OptReplay.advanceRup certDb 55464 [(48823,143), (54563,255), (7393,168), (44064,377), (43827,265), (7443,382), (7360,270), (55457,321), (55459,281), (7476,282), (55460,310), (55461,305), (55463,259), (7267,262), (392,287), (47665,295), (46191,319), (3261,367), (32220,335), (3227,375), (54027,512)] (by decide +kernel)
private theorem r55465 : OptReplay.Span certDb 55465 55466 :=
  OptReplay.advanceRup certDb 55465 [(48823,143), (7443,382), (36020,343), (47665,295), (46191,319), (7420,336), (7381,288), (7405,312), (31926,329), (714,305), (46042,512)] (by decide +kernel)
private theorem r55466 : OptReplay.Span certDb 55466 55467 :=
  OptReplay.advanceRup certDb 55466 [(36020,343), (47665,295), (7420,336), (7381,288), (54456,313), (3708,305), (7405,318), (41271,310), (3330,512)] (by decide +kernel)
private theorem r55467 : OptReplay.Span certDb 55467 55468 :=
  OptReplay.advanceRup certDb 55467 [(54563,255), (55464,257), (21378,258), (41299,262), (55465,376), (38965,362), (55466,383), (7345,378), (3530,267), (44533,326), (7278,270), (41704,512)] (by decide +kernel)
private theorem r55468 : OptReplay.Span certDb 55468 55469 :=
  OptReplay.advanceRup certDb 55468 [(54563,255), (49956,7), (51604,55), (41797,119), (829,141), (22389,507), (48823,143), (54454,79), (48582,206), (45870,246), (35810,39), (44239,94), (8894,174), (36042,167), (33863,223), (890,231), (35639,239), (35002,87), (19062,127), (46560,15), (26696,71), (55467,278), (55426,256), (44064,377), (43827,265), (7443,382), (7360,270), (48400,351), (48275,343), (755,263), (460,375), (25252,319), (7420,336), (7267,258), (7342,370), (7405,312), (4473,361), (55140,363), (7520,512)] (by decide +kernel)
private theorem r55469 : OptReplay.Span certDb 55469 55470 :=
  OptReplay.advanceRup certDb 55469 [(460,375), (48400,351), (48275,343), (7439,368), (7342,370), (25252,319), (55140,363), (7405,312), (7520,360), (55379,281), (34562,321), (38966,265), (4086,305), (7476,282), (55463,512)] (by decide +kernel)
private theorem r55470 : OptReplay.Span certDb 55470 55471 :=
  OptReplay.advanceRup certDb 55470 [(55469,271), (50938,310), (7360,264), (43673,296), (738,512)] (by decide +kernel)
private theorem r55471 : OptReplay.Span certDb 55471 55472 :=
  OptReplay.advanceRup certDb 55471 [(50938,310), (38708,327), (7458,342), (54754,512)] (by decide +kernel)
private theorem r55472 : OptReplay.Span certDb 55472 55473 :=
  OptReplay.advanceRup certDb 55472 [(28492,321), (24653,273), (13996,512)] (by decide +kernel)
private theorem r55473 : OptReplay.Span certDb 55473 55474 :=
  OptReplay.advanceRup certDb 55473 [(662,337), (753,281), (55462,283), (7476,512)] (by decide +kernel)
private theorem r55474 : OptReplay.Span certDb 55474 55475 :=
  OptReplay.advanceRup certDb 55474 [(55472,265), (13996,320), (34028,318), (28468,345), (43823,512)] (by decide +kernel)
private theorem r55475 : OptReplay.Span certDb 55475 55476 :=
  OptReplay.advanceRup certDb 55475 [(47548,15), (19062,127), (54563,255), (49956,7), (51604,55), (1114,111), (41797,119), (22389,507), (7267,258), (55470,279), (55471,270), (55473,273), (55474,342), (52400,327), (384,351), (3246,367), (41434,335), (34628,375), (37208,295), (38480,303), (54754,311), (7319,322), (7507,358), (37873,307), (54831,512)] (by decide +kernel)
private theorem r55476 : OptReplay.Span certDb 55476 55477 :=
  OptReplay.advanceRup certDb 55476 [(383,359), (755,279), (44600,311), (48210,512)] (by decide +kernel)
private theorem r55477 : OptReplay.Span certDb 55477 55478 :=
  OptReplay.advanceRup certDb 55477 [(49928,175), (54563,255), (7393,168), (909,161), (7443,382), (55475,262), (52479,327), (55476,271), (50938,310), (7360,264), (23625,375), (3339,295), (53878,369), (7439,512)] (by decide +kernel)
private theorem r55478 : OptReplay.Span certDb 55478 55479 :=
  OptReplay.advanceRup certDb 55478 [(32449,345), (48788,265), (7360,270), (51610,351), (445,297), (49928,175), (52479,327), (41341,303), (34704,319), (32509,367), (55476,383), (7497,512)] (by decide +kernel)
private theorem r55479 : OptReplay.Span certDb 55479 55480 :=
  OptReplay.advanceRup certDb 55479 [(49956,7), (909,161), (55477,376), (446,281), (27489,321), (35985,305), (49485,361), (38965,362), (7476,282), (41271,310), (55478,263), (7267,258), (573,355), (4401,331), (14123,512)] (by decide +kernel)
private theorem r55480 : OptReplay.Span certDb 55480 55481 :=
  OptReplay.advanceRup certDb 55480 [(40831,323), (14123,330), (7319,326), (4401,283), (44966,319), (7476,280), (7405,312), (444,512)] (by decide +kernel)
private theorem r55481 : OptReplay.Span certDb 55481 55482 :=
  OptReplay.advanceRup certDb 55481 [(525,331), (569,323), (24480,379), (48258,339), (7324,334), (7319,326), (7345,382), (48211,512)] (by decide +kernel)
private theorem r55482 : OptReplay.Span certDb 55482 55483 :=
  OptReplay.advanceRup certDb 55482 [(434,313), (46190,319), (7405,512)] (by decide +kernel)
private theorem r55483 : OptReplay.Span certDb 55483 55484 :=
  OptReplay.advanceRup certDb 55483 [(444,281), (33575,329), (7476,282), (7508,330), (4401,512)] (by decide +kernel)
private theorem r55484 : OptReplay.Span certDb 55484 55485 :=
  OptReplay.advanceRup certDb 55484 [(55481,355), (55480,320), (55483,313), (7405,318), (34704,271), (44966,327), (52662,323), (7319,512)] (by decide +kernel)
private theorem r55485 : OptReplay.Span certDb 55485 55486 :=
  OptReplay.advanceRup certDb 55485 [(30923,345), (55483,313), (27490,329), (7405,318), (7508,330), (47063,280), (726,273), (3732,297), (53459,512)] (by decide +kernel)
private theorem r55486 : OptReplay.Span certDb 55486 55487 :=
  OptReplay.advanceRup certDb 55486 [(21378,258), (38965,362), (55482,361), (55484,311), (41271,304), (55485,321), (44222,337), (41974,265), (7510,338), (39842,369), (48593,371), (7522,512)] (by decide +kernel)
private theorem r55487 : OptReplay.Span certDb 55487 55488 :=
  OptReplay.advanceRup certDb 55487 [(7475,318), (7496,334), (42546,512)] (by decide +kernel)
private theorem r55488 : OptReplay.Span certDb 55488 55489 :=
  OptReplay.advanceRup certDb 55488 [(51604,55), (39588,31), (1114,111), (41797,119), (23604,137), (939,201), (909,161), (22389,507), (54563,255), (55468,214), (49928,175), (49841,231), (44934,238), (50028,247), (52983,39), (1243,46), (1258,102), (42059,94), (19062,127), (47548,15), (44795,79), (34982,71), (36785,87), (1249,206), (19338,223), (46578,143), (948,199), (55479,257), (21378,258), (41299,262), (55426,279), (55486,377), (7443,382), (21421,379), (392,287), (36020,343), (383,359), (391,303), (55487,310), (3227,375), (3322,335), (3330,319), (7439,368), (7324,330), (38637,355), (7405,312), (21388,282), (55462,336), (4401,363), (48264,281), (31720,512)] (by decide +kernel)
private theorem r55489 : OptReplay.Span certDb 55489 55490 :=
  OptReplay.advanceRup certDb 55489 [(51604,55), (41797,119), (55488,150), (54986,215), (54454,79), (1249,206), (8894,174), (6162,512)] (by decide +kernel)
private theorem r55490 : OptReplay.Span certDb 55490 55491 :=
  OptReplay.advanceRup certDb 55490 [(5690,189), (780,253), (5641,205), (835,181), (47012,149), (55489,190), (49488,231), (923,223), (55383,207), (35424,79), (1249,512)] (by decide +kernel)
private theorem r55491 : OptReplay.Span certDb 55491 55492 :=
  OptReplay.advanceRup certDb 55491 [(21378,258), (7443,382), (21421,379), (392,287), (36020,343), (391,303), (47665,295), (55487,310), (49305,328), (3227,375), (3322,335), (44661,305), (7439,368), (41268,352), (44772,320), (38614,512)] (by decide +kernel)
private theorem r55492 : OptReplay.Span certDb 55492 55493 :=
  OptReplay.advanceRup certDb 55492 [(47665,295), (52016,297), (3227,375), (41297,270), (7342,370), (3300,351), (55140,512)] (by decide +kernel)
private theorem r55493 : OptReplay.Span certDb 55493 55494 :=
  OptReplay.advanceRup certDb 55493 [(55492,383), (7345,378), (3530,267), (24480,355), (38053,306), (416,315), (7278,270), (37338,331), (53583,512)] (by decide +kernel)
private theorem r55494 : OptReplay.Span certDb 55494 55495 :=
  OptReplay.advanceRup certDb 55494 [(7345,378), (52490,327), (44533,512)] (by decide +kernel)
private theorem r55495 : OptReplay.Span certDb 55495 55496 :=
  OptReplay.advanceRup certDb 55495 [(21378,258), (41299,262), (55426,279), (55491,376), (38965,362), (55493,311), (41271,304), (30923,345), (55494,382), (392,287), (36020,343), (391,303), (35988,327), (55487,378), (44533,512)] (by decide +kernel)
private theorem r55496 : OptReplay.Span certDb 55496 55497 :=
  OptReplay.advanceRup certDb 55496 [(446,281), (27489,321), (35985,305), (49485,361), (26552,337), (38965,362), (7476,282), (41271,310), (7510,338), (55478,263), (19545,347), (7267,258), (40283,355), (4401,331), (14123,512)] (by decide +kernel)
private theorem r55497 : OptReplay.Span certDb 55497 55498 :=
  OptReplay.advanceRup certDb 55497 [(55472,265), (13996,320), (7360,270), (658,337), (28468,345), (43823,319), (7510,338), (7315,314), (4390,512)] (by decide +kernel)
private theorem r55498 : OptReplay.Span certDb 55498 55499 :=
  OptReplay.advanceRup certDb 55498 [(55497,342), (384,351), (34628,375), (7342,370), (55140,512)] (by decide +kernel)
private theorem r55499 : OptReplay.Span certDb 55499 55500 :=
  OptReplay.advanceRup certDb 55499 [(22389,507), (7267,258), (55473,273), (55498,363), (7520,360), (55379,281), (44873,321), (38966,265), (7476,282), (14095,368), (55462,336), (55463,304), (497,512)] (by decide +kernel)
private theorem r55500 : OptReplay.Span certDb 55500 55501 :=
  OptReplay.advanceRup certDb 55500 [(5690,189), (780,253), (5641,205), (835,181), (7393,168), (23604,137), (939,201), (909,161), (47012,149), (22389,507), (55490,63), (1246,190), (40509,255), (49488,231), (923,223), (55383,207), (46912,247), (1258,102), (1255,94), (1249,78), (35704,151), (45870,214), (41623,175), (55399,199), (49480,7), (6883,15), (1128,71), (41374,39), (36785,87), (32527,127), (44691,119), (50238,143), (55495,256), (55496,377), (7443,382), (55499,262), (52479,327), (55476,271), (50938,310), (7360,264), (23625,375), (49305,328), (3339,295), (25752,305), (738,297), (38748,312), (23734,353), (41268,512)] (by decide +kernel)
private theorem r55501 : OptReplay.Span certDb 55501 55502 :=
  OptReplay.advanceRup certDb 55501 [(40102,119), (1255,94), (7368,142), (6988,55), (1148,31), (50119,63), (49959,151), (41289,512)] (by decide +kernel)
private theorem r55502 : OptReplay.Span certDb 55502 55503 :=
  OptReplay.advanceRup certDb 55502 [(52507,327), (55476,512)] (by decide +kernel)
private theorem r55503 : OptReplay.Span certDb 55503 55504 :=
  OptReplay.advanceRup certDb 55503 [(48823,143), (7360,270), (7319,322), (44600,311), (48828,368), (41271,304), (37340,512)] (by decide +kernel)
private theorem r55504 : OptReplay.Span certDb 55504 55505 :=
  OptReplay.advanceRup certDb 55504 [(7267,258), (7522,370), (7439,374), (14095,362), (48828,323), (48593,339), (450,359), (23567,343), (16542,512)] (by decide +kernel)
private theorem r55505 : OptReplay.Span certDb 55505 55506 :=
  OptReplay.advanceRup certDb 55505 [(48823,143), (44064,377), (43827,265), (7443,382), (7360,270), (55502,263), (7267,258), (55503,326), (44410,310), (55504,368), (37340,305), (41639,280), (47454,289), (47453,512)] (by decide +kernel)
private theorem r55506 : OptReplay.Span certDb 55506 55507 :=
  OptReplay.advanceRup certDb 55506 [(7443,382), (46191,319), (392,287), (47665,295), (7475,310), (53458,375), (7377,280), (7381,288), (49305,328), (7439,368), (45520,512)] (by decide +kernel)
private theorem r55507 : OptReplay.Span certDb 55507 55508 :=
  OptReplay.advanceRup certDb 55507 [(48823,143), (392,287), (36020,343), (7377,280), (7420,336), (55213,305), (444,313), (31122,369), (54455,265), (41271,310), (48619,271), (7360,512)] (by decide +kernel)
private theorem r55508 : OptReplay.Span certDb 55508 55509 :=
  OptReplay.advanceRup certDb 55508 [(40102,119), (49111,71), (49401,7), (35813,87), (46560,15), (41612,46), (49952,39), (20166,127), (7345,378), (3530,267), (3521,323), (424,339), (43511,371), (7278,270), (48141,375), (7342,512)] (by decide +kernel)
private theorem r55509 : OptReplay.Span certDb 55509 55510 :=
  OptReplay.advanceRup certDb 55509 [(34507,14), (48796,512)] (by decide +kernel)
private theorem r55510 : OptReplay.Span certDb 55510 55511 :=
  OptReplay.advanceRup certDb 55510 [(40509,255), (41279,230), (829,141), (1249,78), (35813,87), (49401,7), (40102,119), (49111,71), (44804,111), (55501,222), (5582,247), (920,199), (37182,239), (922,167), (50319,31), (54452,215), (48823,143), (41285,150), (55412,279), (41269,174), (55505,257), (21378,258), (41299,262), (55506,376), (38965,362), (55507,383), (55508,95), (41630,47), (32408,38), (55509,62), (46213,512)] (by decide +kernel)
private theorem r55511 : OptReplay.Span certDb 55511 55512 :=
  OptReplay.advanceRup certDb 55511 [(7443,376), (7345,378), (38965,362), (43511,371), (7522,368), (7342,374), (429,361), (31122,337), (7435,366), (7510,338), (32522,271), (3515,267), (7278,512)] (by decide +kernel)
private theorem r55512 : OptReplay.Span certDb 55512 55513 :=
  OptReplay.advanceRup certDb 55512 [(7522,368), (7342,374), (429,361), (26669,367), (7435,512)] (by decide +kernel)
private theorem r55513 : OptReplay.Span certDb 55513 55514 :=
  OptReplay.advanceRup certDb 55513 [(26669,367), (3224,319), (7435,360), (53458,263), (49485,257), (41299,512)] (by decide +kernel)
private theorem r55514 : OptReplay.Span certDb 55514 55515 :=
  OptReplay.advanceRup certDb 55514 [(55512,370), (477,267), (7278,270), (55513,375), (7439,368), (429,361), (31122,337), (7435,366), (7510,338), (3261,263), (48593,259), (7267,512)] (by decide +kernel)
private theorem r55515 : OptReplay.Span certDb 55515 55516 :=
  OptReplay.advanceRup certDb 55515 [(3261,263), (7267,258), (38967,351), (55140,512)] (by decide +kernel)
private theorem r55516 : OptReplay.Span certDb 55516 55517 :=
  OptReplay.advanceRup certDb 55516 [(7267,258), (13996,342), (55140,350), (384,512)] (by decide +kernel)
private theorem r55517 : OptReplay.Span certDb 55517 55518 :=
  OptReplay.advanceRup certDb 55517 [(7439,368), (7342,370), (477,267), (7278,270), (55515,367), (7435,360), (55336,321), (490,273), (55516,262), (392,287), (45534,319), (7377,280), (14065,296), (23610,512)] (by decide +kernel)
private theorem r55518 : OptReplay.Span certDb 55518 55519 :=
  OptReplay.advanceRup certDb 55518 [(3235,279), (53458,318), (40423,327), (45534,271), (7319,322), (44533,379), (7278,266), (19551,512)] (by decide +kernel)
private theorem r55519 : OptReplay.Span certDb 55519 55520 :=
  OptReplay.advanceRup certDb 55519 [(22389,507), (55514,377), (55517,374), (26669,367), (34628,343), (7435,360), (55336,321), (55518,263), (41299,256), (7267,258), (13996,272), (55473,512)] (by decide +kernel)
private theorem r55520 : OptReplay.Span certDb 55520 55521 :=
  OptReplay.advanceRup certDb 55520 [(41299,256), (7267,258), (13996,272), (55473,512)] (by decide +kernel)
private theorem r55521 : OptReplay.Span certDb 55521 55522 :=
  OptReplay.advanceRup certDb 55521 [(34628,343), (55520,262), (3232,295), (40423,327), (3227,311), (7381,288), (41271,304), (48857,265), (499,369), (14095,512)] (by decide +kernel)
private theorem r55522 : OptReplay.Span certDb 55522 55523 :=
  OptReplay.advanceRup certDb 55522 [(7520,360), (491,265), (38965,377), (55336,321), (55379,257), (38613,329), (21378,258), (39842,305), (46042,512)] (by decide +kernel)
private theorem r55523 : OptReplay.Span certDb 55523 55524 :=
  OptReplay.advanceRup certDb 55523 [(67,425), (68,409), (22389,507), (37976,426), (40509,255), (41279,230), (55510,206), (53705,214), (43577,247), (40418,175), (36486,239), (48324,199), (45690,223), (6101,167), (5949,151), (52983,39), (37191,94), (1243,46), (46560,15), (36785,87), (44691,119), (52389,7), (24876,102), (50915,31), (48325,62), (35024,127), (26696,71), (55511,382), (55519,363), (7520,360), (38965,377), (55336,321), (55521,375), (7439,368), (7342,370), (489,353), (55522,281), (7476,282), (7449,256), (7377,286), (52747,267), (4091,297), (38466,319), (7278,270), (14065,366), (38976,512)] (by decide +kernel)
private theorem r55524 : OptReplay.Span certDb 55524 55525 :=
  OptReplay.advanceRup certDb 55524 [(38374,485), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (46013,460), (21492,453), (55248,432), (40381,401), (22557,473), (55332,448), (19457,504), (40805,497), (68,409), (23725,457), (36565,385), (53427,437), (55434,22), (55454,209), (55456,229), (7430,224), (7419,212), (47012,149), (7369,144), (45723,451), (52922,500), (41729,444), (40549,491), (40544,459), (40550,499), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (67,425), (34728,392), (55393,275), (46595,395), (7541,474), (53457,34), (35170,59), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (37976,426), (36387,115), (7426,216), (55358,233), (7434,236), (54267,133), (55410,192), (41970,129), (909,161), (55251,249), (43517,177), (995,185), (939,201), (23604,137), (5745,241), (6094,153), (7380,164), (44710,244), (7376,156), (5691,173), (835,181), (5641,205), (780,253), (5687,197), (5690,189), (55500,159), (55523,191), (1246,62), (41280,150), (41797,119), (51604,55), (49956,7), (54986,215), (54454,79), (35810,39), (44239,94), (1249,206), (33195,247), (8894,174), (19062,127), (46560,15), (36785,87), (26696,71), (54397,167), (52059,255), (858,239), (55511,382), (55418,279), (55505,257), (21378,258), (41299,262), (55465,376), (55466,512)] (by decide +kernel)
private theorem r55525 : OptReplay.Span certDb 55525 55526 :=
  OptReplay.advanceRup certDb 55525 [(7430,224), (43517,177), (5736,241), (55421,512)] (by decide +kernel)
private theorem r55526 : OptReplay.Span certDb 55526 55527 :=
  OptReplay.advanceRup certDb 55526 [(55248,432), (22557,473), (40381,401), (46013,460), (38382,509), (21492,453), (38374,485), (46235,469), (53427,437), (46217,477), (368,413), (373,405), (352,429), (41723,493), (45711,421), (55332,448), (19457,504), (68,409), (67,425), (23725,457), (40805,497), (36565,385), (55434,22), (55454,209), (7419,212), (47012,149), (7369,144), (55456,229), (7430,224), (55524,220), (49548,173), (832,245), (926,205), (927,197), (7390,168), (55017,236), (54144,133), (53591,161), (55525,193), (14067,232), (16635,128), (36002,512)] (by decide +kernel)
private theorem r55527 : OptReplay.Span certDb 55527 55528 :=
  OptReplay.advanceRup certDb 55527 [(55248,432), (40381,401), (55526,416), (35186,449), (7566,456), (7527,384), (3088,512)] (by decide +kernel)
private theorem r55528 : OptReplay.Span certDb 55528 55529 :=
  OptReplay.advanceRup certDb 55528 [(7419,212), (47012,149), (36811,229), (957,205), (7369,144), (7430,224), (14067,232), (36002,512)] (by decide +kernel)
private theorem r55529 : OptReplay.Span certDb 55529 55530 :=
  OptReplay.advanceRup certDb 55529 [(41970,193), (7408,196), (55528,208), (808,249), (974,145), (973,169), (7442,252), (7369,148), (7390,172), (5471,512)] (by decide +kernel)
private theorem r55530 : OptReplay.Span certDb 55530 55531 :=
  OptReplay.advanceRup certDb 55530 [(6198,165), (5471,253), (7380,160), (7442,248), (53158,244), (5517,225), (5667,229), (7430,512)] (by decide +kernel)
private theorem r55531 : OptReplay.Span certDb 55531 55532 :=
  OptReplay.advanceRup certDb 55531 [(872,237), (991,189), (55530,173), (7390,168), (7397,252), (54922,229), (39211,157), (7430,224), (48936,165), (49288,512)] (by decide +kernel)
private theorem r55532 : OptReplay.Span certDb 55532 55533 :=
  OptReplay.advanceRup certDb 55532 [(969,145), (58,505), (35117,449), (807,249), (6005,225), (6140,161), (7442,252), (7430,228), (7380,164), (40766,233), (778,245), (53572,141), (52077,512)] (by decide +kernel)
private theorem r55533 : OptReplay.Span certDb 55533 55534 :=
  OptReplay.advanceRup certDb 55533 [(969,145), (44743,181), (39211,157), (54983,228), (5410,245), (5446,165), (53545,141), (7376,152), (14022,232), (6006,225), (5920,177), (14045,512)] (by decide +kernel)
private theorem r55534 : OptReplay.Span certDb 55534 55535 :=
  OptReplay.advanceRup certDb 55534 [(2060,497), (246,409), (166,425), (58,505), (35117,449), (55531,197), (7408,192), (969,145), (55532,169), (7390,172), (55533,253), (7442,248), (5499,233), (5540,161), (53620,165), (7380,512)] (by decide +kernel)
private theorem r55535 : OptReplay.Span certDb 55535 55536 :=
  OptReplay.advanceRup certDb 55535 [(1234,22), (55501,222), (36751,512)] (by decide +kernel)
private theorem r55536 : OptReplay.Span certDb 55536 55537 :=
  OptReplay.advanceRup certDb 55536 [(446,281), (27489,321), (26552,337), (48788,265), (36389,259), (7476,282), (7502,322), (7510,338), (7460,266), (32596,347), (38693,512)] (by decide +kernel)
private theorem r55537 : OptReplay.Span certDb 55537 55538 :=
  OptReplay.advanceRup certDb 55537 [(738,265), (661,337), (7460,266), (7510,338), (3573,331), (3584,283), (414,371), (7508,328), (7476,280), (7522,368), (29419,321), (23610,512)] (by decide +kernel)
private theorem r55538 : OptReplay.Span certDb 55538 55539 :=
  OptReplay.advanceRup certDb 55538 [(24629,323), (26709,371), (7319,326), (7522,368), (7342,374), (3633,265), (33942,311), (31114,305), (41271,512)] (by decide +kernel)
private theorem r55539 : OptReplay.Span certDb 55539 55540 :=
  OptReplay.advanceRup certDb 55539 [(41299,262), (441,337), (7510,338), (22388,259), (55538,275), (21387,322), (645,331), (7508,328), (24055,305), (41271,310), (40665,272), (51771,512)] (by decide +kernel)
private theorem r55540 : OptReplay.Span certDb 55540 55541 :=
  OptReplay.advanceRup certDb 55540 [(3843,375), (4557,359), (695,319), (7439,368), (54391,191), (45761,313), (7405,512)] (by decide +kernel)
private theorem r55541 : OptReplay.Span certDb 55541 55542 :=
  OptReplay.advanceRup certDb 55541 [(7439,368), (7342,370), (31122,337), (31091,273), (24840,329), (49293,331), (7508,512)] (by decide +kernel)
private theorem r55542 : OptReplay.Span certDb 55542 55543 :=
  OptReplay.advanceRup certDb 55542 [(49217,199), (40102,119), (49111,71), (49928,175), (55536,257), (41299,262), (55539,297), (7391,302), (729,271), (55540,311), (41271,304), (30923,345), (55541,374), (3803,351), (3787,359), (7427,222), (39240,191), (5776,231), (1246,62), (7431,352), (7153,15), (28826,103), (430,369), (41515,337), (7278,266), (42071,323), (7522,370), (21387,274), (488,512)] (by decide +kernel)
private theorem r55543 : OptReplay.Span certDb 55543 55544 :=
  OptReplay.advanceRup certDb 55543 [(4552,359), (5255,287), (41282,512)] (by decide +kernel)
private theorem r55544 : OptReplay.Span certDb 55544 55545 :=
  OptReplay.advanceRup certDb 55544 [(7391,302), (55543,319), (14065,366), (4192,359), (4255,287), (41282,512)] (by decide +kernel)
private theorem r55545 : OptReplay.Span certDb 55545 55546 :=
  OptReplay.advanceRup certDb 55545 [(22389,507), (7524,378), (44661,329), (659,337), (7508,330), (7510,338), (49298,275), (23673,512)] (by decide +kernel)
private theorem r55546 : OptReplay.Span certDb 55546 55547 :=
  OptReplay.advanceRup certDb 55546 [(5289,287), (4557,359), (41282,512)] (by decide +kernel)
private theorem r55547 : OptReplay.Span certDb 55547 55548 :=
  OptReplay.advanceRup certDb 55547 [(25388,279), (3845,375), (13944,338), (7342,370), (414,512)] (by decide +kernel)
private theorem r55548 : OptReplay.Span certDb 55548 55549 :=
  OptReplay.advanceRup certDb 55548 [(22389,507), (7524,378), (41299,262), (25639,259), (55544,296), (55545,305), (41271,310), (44947,327), (55547,287), (41282,358), (4559,279), (450,375), (13944,338), (7342,370), (414,512)] (by decide +kernel)
private theorem r55549 : OptReplay.Span certDb 55549 55550 :=
  OptReplay.advanceRup certDb 55549 [(49015,311), (44131,286), (31047,367), (34684,319), (14065,512)] (by decide +kernel)
private theorem r55550 : OptReplay.Span certDb 55550 55551 :=
  OptReplay.advanceRup certDb 55550 [(55109,141), (972,177), (850,241), (969,193), (22389,507), (7442,248), (804,217), (5501,233), (5547,153), (5518,225), (5544,185), (7376,156), (7430,228), (55333,221), (903,181), (899,205), (5992,165), (5844,237), (5988,189), (36811,213), (7424,244), (52660,207), (49275,255), (1249,78), (52019,87), (1252,214), (49928,175), (50447,151), (1234,22), (46758,238), (49401,7), (40102,119), (49217,199), (50028,247), (55535,158), (55542,377), (7524,378), (55548,256), (55537,297), (34915,321), (7391,302), (7502,322), (7409,326), (55549,263), (7267,258), (690,275), (3521,363), (34781,283), (3489,371), (37735,306), (7463,266), (7476,280), (7522,368), (25638,328), (52387,360), (38613,512)] (by decide +kernel)
private theorem r55551 : OptReplay.Span certDb 55551 55552 :=
  OptReplay.advanceRup certDb 55551 [(46013,460), (38382,509), (21492,453), (373,405), (7369,144), (969,193), (7408,196), (45711,421), (41723,493), (352,429), (46235,469), (38374,485), (55529,129), (52922,500), (41729,444), (40549,491), (1260,106), (53427,437), (368,413), (46217,477), (49053,123), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (46308,467), (40550,499), (36387,115), (7390,172), (55550,252), (54922,229), (5470,165), (7430,224), (7380,160), (6009,512)] (by decide +kernel)
private theorem r55552 : OptReplay.Span certDb 55552 55553 :=
  OptReplay.advanceRup certDb 55552 [(55527,488), (55248,432), (40381,401), (35117,449), (7527,384), (23728,457), (58,505), (34794,472), (2060,497), (246,409), (45315,417), (45380,393), (166,425), (46013,460), (38382,509), (21492,453), (38374,485), (46235,469), (53427,437), (368,413), (373,405), (352,429), (41723,493), (45711,421), (55534,149), (7369,144), (969,193), (7408,196), (55551,168), (6147,161), (807,249), (6148,153), (7380,164), (7442,252), (7376,156), (5472,512)] (by decide +kernel)
private theorem r55553 : OptReplay.Span certDb 55553 55554 :=
  OptReplay.advanceRup certDb 55553 [(36811,229), (957,205), (5458,253), (7430,224), (7442,248), (799,233), (5553,193), (14067,512)] (by decide +kernel)
private theorem r55554 : OptReplay.Span certDb 55554 55555 :=
  OptReplay.advanceRup certDb 55554 [(47012,149), (7369,144), (55553,197), (7408,192), (48931,177), (6203,161), (5553,249), (7442,252), (49876,229), (51553,236), (780,245), (5425,181), (7430,224), (16692,240), (5736,512)] (by decide +kernel)
private theorem r55555 : OptReplay.Span certDb 55555 55556 :=
  OptReplay.advanceRup certDb 55555 [(47012,149), (7369,144), (55554,165), (7380,160), (6203,193), (7408,196), (36811,229), (957,205), (53591,512)] (by decide +kernel)
private theorem r55556 : OptReplay.Span certDb 55556 55557 :=
  OptReplay.advanceRup certDb 55556 [(7430,224), (799,233), (909,193), (14067,512)] (by decide +kernel)
private theorem r55557 : OptReplay.Span certDb 55557 55558 :=
  OptReplay.advanceRup certDb 55557 [(959,205), (373,405), (47012,149), (7369,144), (41723,493), (52922,500), (46013,460), (38382,509), (21492,453), (38374,485), (368,413), (352,429), (45711,421), (7380,160), (55556,228), (36811,197), (5975,157), (5662,245), (7408,192), (7376,152), (48931,177), (5523,225), (46123,512)] (by decide +kernel)
private theorem r55558 : OptReplay.Span certDb 55558 55559 :=
  OptReplay.advanceRup certDb 55558 [(55248,432), (40381,401), (46013,460), (38382,509), (21492,453), (38374,485), (46235,469), (53427,437), (368,413), (373,405), (352,429), (41723,493), (45711,421), (55527,488), (35117,449), (58,505), (166,425), (34794,472), (45315,417), (7527,384), (246,409), (2060,497), (23728,457), (55552,209), (7419,212), (47012,149), (7369,144), (55555,169), (7390,172), (789,253), (7442,248), (55557,164), (5974,229), (6126,197), (7430,224), (7408,192), (5523,512)] (by decide +kernel)
private theorem r55559 : OptReplay.Span certDb 55559 55560 :=
  OptReplay.advanceRup certDb 55559 [(31779,393), (2634,473), (16954,512)] (by decide +kernel)
private theorem r55560 : OptReplay.Span certDb 55560 55561 :=
  OptReplay.advanceRup certDb 55560 [(55248,432), (55558,480), (55559,512)] (by decide +kernel)
private theorem r55561 : OptReplay.Span certDb 55561 55562 :=
  OptReplay.advanceRup certDb 55561 [(7442,248), (5523,225), (5555,153), (14006,512)] (by decide +kernel)
private theorem r55562 : OptReplay.Span certDb 55562 55563 :=
  OptReplay.advanceRup certDb 55562 [(47012,149), (7369,144), (969,209), (883,233), (7434,236), (39628,156), (54884,133), (55561,252), (789,173), (786,221), (780,245), (7390,168), (14075,248), (5553,512)] (by decide +kernel)
private theorem r55563 : OptReplay.Span certDb 55563 55564 :=
  OptReplay.advanceRup certDb 55563 [(801,233), (5553,145), (5532,217), (5522,225), (5557,177), (7434,236), (7369,148), (7426,220), (55343,512)] (by decide +kernel)
private theorem r55564 : OptReplay.Span certDb 55564 55565 :=
  OptReplay.advanceRup certDb 55564 [(5854,221), (828,245), (7426,216), (14075,208), (938,512)] (by decide +kernel)
private theorem r55565 : OptReplay.Span certDb 55565 55566 :=
  OptReplay.advanceRup certDb 55565 [(8529,189), (48832,512)] (by decide +kernel)
private theorem r55566 : OptReplay.Span certDb 55566 55567 :=
  OptReplay.advanceRup certDb 55566 [(50217,204), (55564,237), (7434,232), (878,225), (53763,129), (16637,132), (55565,512)] (by decide +kernel)
private theorem r55567 : OptReplay.Span certDb 55567 55568 :=
  OptReplay.advanceRup certDb 55567 [(55562,213), (54983,173), (38859,157), (7390,168), (7376,152), (55563,249), (55566,149), (7369,144), (7354,132), (883,233), (47589,237), (7434,512)] (by decide +kernel)
private theorem r55568 : OptReplay.Span certDb 55568 55569 :=
  OptReplay.advanceRup certDb 55568 [(7369,144), (7354,132), (5555,153), (54236,157), (7376,512)] (by decide +kernel)
private theorem r55569 : OptReplay.Span certDb 55569 55570 :=
  OptReplay.advanceRup certDb 55569 [(55562,213), (55567,253), (7442,248), (55568,148), (43535,157), (53559,173), (7376,152), (7390,168), (55563,512)] (by decide +kernel)
private theorem r55570 : OptReplay.Span certDb 55570 55571 :=
  OptReplay.advanceRup certDb 55570 [(5845,237), (43535,157), (7434,232), (7376,152), (5903,217), (5505,249), (7426,220), (7442,252), (5432,512)] (by decide +kernel)
private theorem r55571 : OptReplay.Span certDb 55571 55572 :=
  OptReplay.advanceRup certDb 55571 [(55569,228), (904,133), (55570,149), (7369,144), (49876,253), (55561,512)] (by decide +kernel)
private theorem r55572 : OptReplay.Span certDb 55572 55573 :=
  OptReplay.advanceRup certDb 55572 [(7408,192), (55571,512)] (by decide +kernel)
private theorem r55573 : OptReplay.Span certDb 55573 55574 :=
  OptReplay.advanceRup certDb 55573 [(900,229), (43535,157), (6198,173), (872,237), (6197,181), (7376,152), (7390,168), (7434,232), (36562,221), (5904,217), (7426,512)] (by decide +kernel)
private theorem r55574 : OptReplay.Span certDb 55574 55575 :=
  OptReplay.advanceRup certDb 55574 [(990,189), (900,229), (992,133), (7376,152), (7355,252), (7374,180), (1021,177), (5897,225), (50217,204), (50366,512)] (by decide +kernel)
private theorem r55575 : OptReplay.Span certDb 55575 55576 :=
  OptReplay.advanceRup certDb 55575 [(7442,248), (799,225), (5509,153), (14006,512)] (by decide +kernel)
private theorem r55576 : OptReplay.Span certDb 55576 55577 :=
  OptReplay.advanceRup certDb 55576 [(992,133), (55574,156), (55575,252), (5472,512)] (by decide +kernel)
private theorem r55577 : OptReplay.Span certDb 55577 55578 :=
  OptReplay.advanceRup certDb 55577 [(55572,196), (900,229), (990,189), (55573,149), (7369,144), (55576,233), (7434,236), (55158,221), (43682,253), (48893,181), (868,205), (5649,245), (5877,173), (7424,212), (53551,141), (55281,214), (49928,175), (54986,151), (52983,39), (1243,46), (1234,22), (39824,94), (55165,118), (41797,63), (1089,55), (51481,71), (1246,190), (33494,31), (41792,159), (41289,512)] (by decide +kernel)
private theorem r55578 : OptReplay.Span certDb 55578 55579 :=
  OptReplay.advanceRup certDb 55578 [(867,229), (55158,221), (54892,133), (43682,253), (7426,216), (7442,248), (5513,225), (6100,153), (14006,512)] (by decide +kernel)
private theorem r55579 : OptReplay.Span certDb 55579 55580 :=
  OptReplay.advanceRup certDb 55579 [(55578,237), (7434,232), (5926,169), (5896,225), (5905,217), (5925,177), (7390,172), (7426,220), (46973,244), (5449,253), (53182,133), (55575,512)] (by decide +kernel)
private theorem r55580 : OptReplay.Span certDb 55580 55581 :=
  OptReplay.advanceRup certDb 55580 [(7380,160), (5497,217), (53162,244), (7426,220), (5677,512)] (by decide +kernel)
private theorem r55581 : OptReplay.Span certDb 55581 55582 :=
  OptReplay.advanceRup certDb 55581 [(7380,160), (55579,145), (7369,148), (872,237), (7434,232), (55580,249), (7442,252), (5450,221), (5471,173), (5403,245), (7426,216), (14075,208), (7390,168), (5899,512)] (by decide +kernel)
private theorem r55582 : OptReplay.Span certDb 55582 55583 :=
  OptReplay.advanceRup certDb 55582 [(909,225), (5504,249), (5919,177), (7442,252), (46973,244), (779,512)] (by decide +kernel)
private theorem r55583 : OptReplay.Span certDb 55583 55584 :=
  OptReplay.advanceRup certDb 55583 [(40381,401), (36331,417), (2963,385), (275,457), (279,425), (47322,497), (49398,489), (2634,473), (53461,409), (7539,392), (23869,505), (33818,449), (55577,165), (7380,160), (55581,197), (7408,192), (943,217), (7426,220), (55582,233), (7434,236), (36449,253), (40557,132), (7442,248), (47593,157), (5554,153), (7376,512)] (by decide +kernel)
private theorem r55584 : OptReplay.Span certDb 55584 55585 :=
  OptReplay.advanceRup certDb 55584 [(7442,248), (40557,132), (5554,153), (47593,157), (7376,512)] (by decide +kernel)
private theorem r55585 : OptReplay.Span certDb 55585 55586 :=
  OptReplay.advanceRup certDb 55585 [(47069,149), (47593,157), (47770,173), (7376,152), (50161,512)] (by decide +kernel)
private theorem r55586 : OptReplay.Span certDb 55586 55587 :=
  OptReplay.advanceRup certDb 55586 [(7380,160), (7442,248), (55584,193), (7408,448), (55585,133), (40552,169), (7390,172), (5639,245), (49548,213), (53158,209), (16723,240), (48395,512)] (by decide +kernel)
private theorem r55587 : OptReplay.Span certDb 55587 55588 :=
  OptReplay.advanceRup certDb 55587 [(7380,160), (7442,248), (55586,408), (2962,449), (7408,192), (40557,132), (5484,241), (47770,173), (40368,169), (7390,512)] (by decide +kernel)
private theorem r55588 : OptReplay.Span certDb 55588 55589 :=
  OptReplay.advanceRup certDb 55588 [(2964,409), (47692,449), (55584,193), (7408,512)] (by decide +kernel)
private theorem r55589 : OptReplay.Span certDb 55589 55590 :=
  OptReplay.advanceRup certDb 55589 [(2125,449), (2134,409), (7408,192), (55584,512)] (by decide +kernel)
private theorem r55590 : OptReplay.Span certDb 55590 55591 :=
  OptReplay.advanceRup certDb 55590 [(7380,160), (7442,248), (55588,425), (7526,392), (55589,497), (55587,216), (943,193), (5513,225), (806,153), (7408,448), (14006,132), (2956,409), (55585,512)] (by decide +kernel)
private theorem r55591 : OptReplay.Span certDb 55591 55592 :=
  OptReplay.advanceRup certDb 55591 [(7442,248), (7380,160), (55590,221), (7426,216), (7387,188), (5535,177), (50153,181), (7400,512)] (by decide +kernel)
private theorem r55592 : OptReplay.Span certDb 55592 55593 :=
  OptReplay.advanceRup certDb 55592 [(7426,216), (7387,188), (39017,512)] (by decide +kernel)
private theorem r55593 : OptReplay.Span certDb 55593 55594 :=
  OptReplay.advanceRup certDb 55593 [(47069,149), (47593,157), (50160,153), (7376,512)] (by decide +kernel)
private theorem r55594 : OptReplay.Span certDb 55594 55595 :=
  OptReplay.advanceRup certDb 55594 [(7442,248), (7434,236), (55591,416), (35186,449), (337,425), (2651,457), (116,497), (7408,192), (23726,392), (3181,409), (54927,209), (55592,220), (55593,133), (55561,145), (7369,148), (5854,205), (49343,157), (876,141), (40718,181), (48519,168), (7376,152), (7400,176), (5557,512)] (by decide +kernel)
private theorem r55595 : OptReplay.Span certDb 55595 55596 :=
  OptReplay.advanceRup certDb 55595 [(55594,488), (35117,449), (23529,392), (2405,417), (53799,409), (7408,192), (7380,160), (943,217), (55584,221), (7426,512)] (by decide +kernel)
private theorem r55596 : OptReplay.Span certDb 55596 55597 :=
  OptReplay.advanceRup certDb 55596 [(7442,248), (55595,472), (243,449), (44676,409), (2396,489), (2626,417), (7408,192), (7434,236), (7380,160), (40557,132), (5554,153), (47592,157), (7376,512)] (by decide +kernel)
private theorem r55597 : OptReplay.Span certDb 55597 55598 :=
  OptReplay.advanceRup certDb 55597 [(36449,221), (782,189), (7387,512)] (by decide +kernel)
private theorem r55598 : OptReplay.Span certDb 55598 55599 :=
  OptReplay.advanceRup certDb 55598 [(7380,160), (53799,409), (943,217), (909,225), (7426,220), (788,157), (779,245), (7376,152), (14045,176), (6201,512)] (by decide +kernel)
private theorem r55599 : OptReplay.Span certDb 55599 55600 :=
  OptReplay.advanceRup certDb 55599 [(55596,252), (55597,237), (7434,488), (35117,449), (2064,497), (2396,473), (23529,392), (7408,192), (55598,416), (2405,512)] (by decide +kernel)
private theorem r55600 : OptReplay.Span certDb 55600 55601 :=
  OptReplay.advanceRup certDb 55600 [(35117,449), (2064,497), (2396,473), (23529,392), (2405,417), (7408,192), (7380,160), (55598,253), (5504,249), (7442,512)] (by decide +kernel)
private theorem r55601 : OptReplay.Span certDb 55601 55602 :=
  OptReplay.advanceRup certDb 55601 [(801,169), (7380,160), (5504,193), (5497,217), (5506,177), (7408,448), (7400,180), (2956,409), (243,473), (26812,497), (2660,425), (7426,220), (53162,244), (7390,172), (5681,512)] (by decide +kernel)
private theorem r55602 : OptReplay.Span certDb 55602 55603 :=
  OptReplay.advanceRup certDb 55602 [(7442,248), (801,169), (55601,416), (35186,449), (337,425), (7408,192), (7390,172), (883,145), (49365,132), (7369,148), (50237,512)] (by decide +kernel)
private theorem r55603 : OptReplay.Span certDb 55603 55604 :=
  OptReplay.advanceRup certDb 55603 [(35186,449), (337,425), (2626,473), (116,497), (7408,192), (23726,392), (883,145), (3181,409), (7369,148), (39211,157), (7376,152), (5903,217), (5920,177), (7426,220), (7400,180), (5453,512)] (by decide +kernel)
private theorem r55604 : OptReplay.Span certDb 55604 55605 :=
  OptReplay.advanceRup certDb 55604 [(943,217), (5719,241), (5919,177), (40368,169), (7421,208), (7400,180), (55065,472), (44743,173), (2811,425), (7390,512)] (by decide +kernel)
private theorem r55605 : OptReplay.Span certDb 55605 55606 :=
  OptReplay.advanceRup certDb 55605 [(32550,31), (6526,55), (8886,512)] (by decide +kernel)
private theorem r55606 : OptReplay.Span certDb 55606 55607 :=
  OptReplay.advanceRup certDb 55606 [(738,265), (661,337), (52006,305), (7360,270), (21379,306), (46816,361), (7520,362), (44269,355), (35802,275), (7336,358), (7286,278), (49385,512)] (by decide +kernel)
private theorem r55607 : OptReplay.Span certDb 55607 55608 :=
  OptReplay.advanceRup certDb 55607 [(7524,378), (7443,382), (52005,296), (55606,257), (21378,258), (41299,262), (24480,355), (383,359), (7336,512)] (by decide +kernel)
private theorem r55608 : OptReplay.Span certDb 55608 55609 :=
  OptReplay.advanceRup certDb 55608 [(21378,258), (41299,262), (55340,283), (7476,280), (444,313), (26664,345), (7405,318), (7427,350), (588,327), (42344,271), (7409,320), (7319,322), (52662,512)] (by decide +kernel)
private theorem r55609 : OptReplay.Span certDb 55609 55610 :=
  OptReplay.advanceRup certDb 55609 [(7272,6), (48763,78), (51538,127), (45001,255), (49928,175), (7399,238), (22389,507), (8886,30), (1135,103), (38602,47), (52785,15), (40091,207), (48782,143), (55607,376), (55608,256), (446,281), (27489,321), (35985,305), (32449,345), (49485,361), (48788,265), (7476,282), (7409,326), (21379,306), (7427,350), (7520,362), (7360,270), (724,275), (709,315), (44589,371), (22897,382), (47697,512)] (by decide +kernel)
private theorem r55610 : OptReplay.Span certDb 55610 55611 :=
  OptReplay.advanceRup certDb 55610 [(55608,256), (27489,321), (32449,345), (34914,353), (48788,265), (7409,326), (7427,350), (7431,358), (7360,270), (46561,310), (39422,512)] (by decide +kernel)
private theorem r55611 : OptReplay.Span certDb 55611 55612 :=
  OptReplay.advanceRup certDb 55611 [(7370,272), (7286,274), (662,337), (753,281), (21675,267), (19547,339), (7476,282), (43398,347), (47455,298), (3612,512)] (by decide +kernel)
private theorem r55612 : OptReplay.Span certDb 55612 55613 :=
  OptReplay.advanceRup certDb 55612 [(7443,382), (7524,378), (37976,426), (55611,278), (55187,305), (43803,271), (21379,306), (7278,266), (7360,264), (27312,322), (754,281), (24653,273), (38966,361), (48382,418), (36390,329), (7471,312), (48869,368), (50174,512)] (by decide +kernel)
private theorem r55613 : OptReplay.Span certDb 55613 55614 :=
  OptReplay.advanceRup certDb 55613 [(55605,95), (45001,255), (49928,175), (7399,238), (41280,158), (22389,507), (7272,6), (48763,78), (52032,39), (51538,127), (55288,111), (42318,247), (55609,54), (1129,103), (1200,47), (33606,31), (31333,15), (49481,231), (8901,206), (978,143), (55610,377), (7524,378), (7443,382), (55612,257), (21378,258), (41299,262), (24480,355), (383,359), (7336,512)] (by decide +kernel)
private theorem r55614 : OptReplay.Span certDb 55614 55615 :=
  OptReplay.advanceRup certDb 55614 [(55597,237), (51553,213), (7426,220), (788,157), (36480,118), (779,245), (48543,87), (787,189), (7376,152), (53194,133), (1252,214), (7354,148), (45001,255), (49928,175), (50012,151), (5453,181), (48374,228), (54954,199), (7400,176), (5429,205), (1021,145), (36878,129), (911,225), (1012,185), (984,201), (45609,137), (1020,169), (851,241), (40770,23), (55287,191), (1246,62), (41280,158), (44242,166), (7399,238), (55327,223), (55613,70), (44870,79), (1193,39), (34982,103), (1249,206), (37030,247), (49861,230), (40421,512)] (by decide +kernel)
private theorem r55615 : OptReplay.Span certDb 55615 55616 :=
  OptReplay.advanceRup certDb 55615 [(1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (55599,232), (55600,489), (55602,252), (55603,417), (7380,160), (55601,249), (55604,193), (7408,448), (2956,409), (243,473), (196,457), (26812,497), (2660,425), (19059,392), (55614,216), (43987,169), (5905,145), (5885,225), (7390,172), (7369,148), (5410,245), (44743,181), (44738,205), (14045,176), (14052,208), (6079,512)] (by decide +kernel)
private theorem r55616 : OptReplay.Span certDb 55616 55617 :=
  OptReplay.advanceRup certDb 55616 [(6138,209), (5919,233), (53416,248), (53553,136), (1020,169), (7434,236), (50270,172), (48519,204), (869,512)] (by decide +kernel)
private theorem r55617 : OptReplay.Span certDb 55617 55618 :=
  OptReplay.advanceRup certDb 55617 [(55615,384), (278,449), (2434,489), (48799,417), (46222,473), (281,425), (2091,497), (2641,457), (37473,392), (7408,192), (7380,160), (909,225), (943,217), (7426,220), (55616,177), (7400,180), (14045,244), (779,253), (5682,157), (7442,248), (33986,512)] (by decide +kernel)
private theorem r55618 : OptReplay.Span certDb 55618 55619 :=
  OptReplay.advanceRup certDb 55618 [(5682,157), (838,149), (7376,152), (7369,144), (6204,512)] (by decide +kernel)
private theorem r55619 : OptReplay.Span certDb 55619 55620 :=
  OptReplay.advanceRup certDb 55619 [(55618,181), (7400,176), (6138,209), (6202,145), (1020,169), (7369,148), (7390,172), (43567,512)] (by decide +kernel)
private theorem r55620 : OptReplay.Span certDb 55620 55621 :=
  OptReplay.advanceRup certDb 55620 [(55617,504), (68,409), (58,489), (67,425), (23597,417), (40728,392), (1683,449), (1680,457), (54,497), (1674,473), (7380,160), (7408,192), (909,225), (943,217), (7426,220), (55619,245), (14045,176), (6138,209), (5919,233), (1020,169), (7434,236), (7390,172), (48519,204), (869,512)] (by decide +kernel)
private theorem r55621 : OptReplay.Span certDb 55621 55622 :=
  OptReplay.advanceRup certDb 55621 [(55620,400), (41934,409), (27696,385), (121,497), (2648,417), (2402,489), (1679,505), (312,449), (2812,473), (7380,160), (7408,192), (909,225), (943,217), (7426,220), (55584,252), (55597,237), (779,245), (7434,232), (14045,176), (5919,512)] (by decide +kernel)
private theorem r55622 : OptReplay.Span certDb 55622 55623 :=
  OptReplay.advanceRup certDb 55622 [(2648,417), (2402,489), (2812,473), (7380,160), (943,217), (5919,233), (7426,220), (7434,236), (867,229), (55158,512)] (by decide +kernel)
private theorem r55623 : OptReplay.Span certDb 55623 55624 :=
  OptReplay.advanceRup certDb 55623 [(55622,401), (943,217), (6138,209), (5919,233), (6202,145), (851,241), (7369,148), (47012,213), (872,237), (7434,488), (2064,497), (2396,473), (23529,392), (2405,417), (16723,252), (55598,512)] (by decide +kernel)
private theorem r55624 : OptReplay.Span certDb 55624 55625 :=
  OptReplay.advanceRup certDb 55624 [(867,229), (55158,512)] (by decide +kernel)
private theorem r55625 : OptReplay.Span certDb 55625 55626 :=
  OptReplay.advanceRup certDb 55625 [(55624,237), (7434,232), (883,145), (5920,153), (7369,148), (7376,156), (6069,512)] (by decide +kernel)
private theorem r55626 : OptReplay.Span certDb 55626 55627 :=
  OptReplay.advanceRup certDb 55626 [(337,425), (2405,489), (2626,473), (2651,457), (116,497), (23726,392), (3181,409), (55625,221), (7426,216), (938,209), (6091,169), (6093,145), (6092,153), (7390,172), (55089,213), (7369,148), (7376,156), (5471,253), (6195,181), (52022,512)] (by decide +kernel)
private theorem r55627 : OptReplay.Span certDb 55627 55628 :=
  OptReplay.advanceRup certDb 55627 [(55622,401), (55626,417), (7380,160), (5919,233), (6202,145), (55623,504), (7369,148), (58,489), (872,237), (7434,512)] (by decide +kernel)
private theorem r55628 : OptReplay.Span certDb 55628 55629 :=
  OptReplay.advanceRup certDb 55628 [(878,225), (882,185), (883,145), (53923,129), (7371,152), (5903,217), (5505,249), (7426,472), (62,505), (2627,409), (2628,385), (16637,512)] (by decide +kernel)
private theorem r55629 : OptReplay.Span certDb 55629 55630 :=
  OptReplay.advanceRup certDb 55629 [(55627,177), (7400,180), (48893,237), (46210,140), (53760,133), (53401,229), (53551,252), (53580,157), (53812,221), (55628,233), (7434,488), (2064,497), (2396,473), (23529,392), (2405,417), (55598,512)] (by decide +kernel)
private theorem r55630 : OptReplay.Span certDb 55630 55631 :=
  OptReplay.advanceRup certDb 55630 [(7400,180), (14045,224), (46210,140), (44821,129), (53401,229), (53551,252), (53612,173), (53580,157), (53812,221), (54916,209), (7390,168), (7376,152), (7349,144), (14075,248), (5561,512)] (by decide +kernel)
private theorem r55631 : OptReplay.Span certDb 55631 55632 :=
  OptReplay.advanceRup certDb 55631 [(41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (55560,464), (45711,421), (46013,460), (21492,453), (41729,444), (52922,500), (55583,433), (36387,115), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55621,196), (55629,193), (58,505), (2064,497), (2434,385), (166,425), (2396,473), (27885,457), (23529,392), (2405,417), (53799,409), (7380,160), (55630,176), (1020,169), (7390,172), (55109,141), (53195,133), (36880,205), (46210,181), (48347,252), (52094,512)] (by decide +kernel)
private theorem r55632 : OptReplay.Span certDb 55632 55633 :=
  OptReplay.advanceRup certDb 55632 [(1020,169), (6097,153), (7390,424), (7376,408), (2964,512)] (by decide +kernel)
private theorem r55633 : OptReplay.Span certDb 55633 55634 :=
  OptReplay.advanceRup certDb 55633 [(43682,237), (54922,229), (52094,180), (50134,157), (7434,232), (46210,140), (44743,173), (53812,221), (7426,216), (52049,128), (55632,161), (7380,416), (337,425), (116,497), (23726,392), (53763,408), (3181,512)] (by decide +kernel)
private theorem r55634 : OptReplay.Span certDb 55634 55635 :=
  OptReplay.advanceRup certDb 55634 [(337,425), (1678,505), (116,497), (23726,392), (7442,248), (3181,409), (5507,153), (7376,512)] (by decide +kernel)
private theorem r55635 : OptReplay.Span certDb 55635 55636 :=
  OptReplay.advanceRup certDb 55635 [(53551,141), (46210,181), (51567,133), (7353,172), (7386,228), (5984,189), (867,237), (36811,213), (7424,220), (7365,148), (897,205), (55315,214), (49928,175), (52022,157), (1246,62), (41280,158), (43580,87), (43581,78), (52032,39), (51538,127), (55288,111), (55328,246), (43689,207), (48559,46), (49096,512)] (by decide +kernel)
private theorem r55636 : OptReplay.Span certDb 55636 55637 :=
  OptReplay.advanceRup certDb 55636 [(21378,258), (41299,262), (55340,283), (391,303), (383,359), (55378,279), (7476,280), (7391,296), (7336,354), (7370,272), (49044,361), (44522,363), (7520,512)] (by decide +kernel)
private theorem r55637 : OptReplay.Span certDb 55637 55638 :=
  OptReplay.advanceRup certDb 55637 [(44522,363), (7520,360), (44873,321), (7502,322), (54947,281), (568,291), (7476,282), (55345,279), (34671,370), (7286,274), (4001,512)] (by decide +kernel)
private theorem r55638 : OptReplay.Span certDb 55638 55639 :=
  OptReplay.advanceRup certDb 55638 [(49928,175), (54563,255), (7443,382), (55636,256), (55637,355), (7336,358), (383,263), (45006,375), (7267,258), (55340,283), (7476,280), (753,273), (54947,320), (7370,278), (44873,361), (49385,271), (14015,512)] (by decide +kernel)
private theorem r55639 : OptReplay.Span certDb 55639 55640 :=
  OptReplay.advanceRup certDb 55639 [(446,281), (27489,321), (35985,305), (7476,282), (7502,322), (21379,306), (31771,512)] (by decide +kernel)
private theorem r55640 : OptReplay.Span certDb 55640 55641 :=
  OptReplay.advanceRup certDb 55640 [(53551,141), (46210,181), (51567,133), (7353,172), (7386,228), (5984,189), (867,237), (36811,213), (7424,220), (7365,148), (897,205), (55315,214), (49928,175), (55314,71), (52022,157), (55635,190), (50242,86), (45662,127), (37002,79), (40767,15), (38393,7), (1249,206), (7321,110), (43577,247), (36486,239), (6101,167), (55638,376), (42765,361), (7520,362), (55639,257), (21378,258), (41299,262), (55340,283), (55321,281), (7476,512)] (by decide +kernel)
private theorem r55641 : OptReplay.Span certDb 55641 55642 :=
  OptReplay.advanceRup certDb 55641 [(55327,159), (915,207), (1237,30), (36751,239), (1249,78), (1261,110), (37002,87), (1148,95), (39295,512)] (by decide +kernel)
private theorem r55642 : OptReplay.Span certDb 55642 55643 :=
  OptReplay.advanceRup certDb 55642 [(53551,141), (46210,181), (7386,228), (867,237), (7365,148), (51567,133), (7353,172), (36811,213), (52022,157), (7424,220), (5984,189), (897,205), (55314,71), (55315,214), (55641,223), (55635,190), (50242,86), (40712,103), (37002,79), (43580,63), (32667,30), (25151,38), (55640,198), (1249,206), (36986,247), (48324,512)] (by decide +kernel)
private theorem r55643 : OptReplay.Span certDb 55643 55644 :=
  OptReplay.advanceRup certDb 55643 [(53551,141), (46210,181), (51567,133), (7353,172), (7386,228), (36811,213), (52022,157), (5984,189), (897,205), (55642,150), (50447,215), (1252,86), (37002,79), (1086,55), (43580,63), (1249,206), (8894,174), (1246,190), (40418,512)] (by decide +kernel)
private theorem r55644 : OptReplay.Span certDb 55644 55645 :=
  OptReplay.advanceRup certDb 55644 [(53551,141), (46210,181), (7386,228), (867,237), (7365,148), (51567,133), (7353,172), (36811,213), (52022,157), (7424,220), (5984,189), (897,205), (55643,119), (1264,246), (55183,214), (40725,207), (50012,151), (1249,78), (55310,86), (51591,191), (51541,63), (1246,512)] (by decide +kernel)
private theorem r55645 : OptReplay.Span certDb 55645 55646 :=
  OptReplay.advanceRup certDb 55645 [(55631,489), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (55560,464), (45711,421), (46013,460), (21492,453), (41729,444), (52922,500), (55583,433), (36387,115), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55621,196), (55629,193), (51629,3), (53551,141), (46210,181), (51567,133), (7386,228), (7353,172), (36811,213), (897,205), (867,237), (5984,189), (7424,220), (52022,157), (7434,232), (55634,417), (7380,160), (49183,137), (1020,169), (1011,185), (851,241), (5925,145), (5506,249), (7442,504), (68,409), (1683,449), (1680,457), (61,385), (7376,152), (14052,208), (6097,217), (6146,129), (55644,22), (55152,191), (40770,119), (36947,87), (36979,38), (1246,62), (1264,246), (1252,214), (35810,78), (39588,31), (53438,151), (45001,255), (49928,175), (53566,512)] (by decide +kernel)
private theorem r55646 : OptReplay.Span certDb 55646 55647 :=
  OptReplay.advanceRup certDb 55646 [(55631,489), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41723,493), (52922,500), (36387,115), (45711,421), (41729,444), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55560,464), (55583,433), (55621,196), (55645,252), (43682,237), (54922,229), (52094,180), (50134,157), (55633,472), (7434,232), (46210,140), (44743,173), (62,505), (2627,409), (117,497), (2811,425), (2628,385), (2626,417), (53760,133), (7376,152), (53763,129), (53162,249), (912,225), (16637,512)] (by decide +kernel)
private theorem r55647 : OptReplay.Span certDb 55647 55648 :=
  OptReplay.advanceRup certDb 55647 [(36568,160), (5895,169), (6001,217), (7390,424), (7426,472), (2811,512)] (by decide +kernel)
private theorem r55648 : OptReplay.Span certDb 55648 55649 :=
  OptReplay.advanceRup certDb 55648 [(48799,417), (2091,497), (14045,512)] (by decide +kernel)
private theorem r55649 : OptReplay.Span certDb 55649 55650 :=
  OptReplay.advanceRup certDb 55649 [(47692,449), (47031,497), (337,417), (14045,512)] (by decide +kernel)
private theorem r55650 : OptReplay.Span certDb 55650 55651 :=
  OptReplay.advanceRup certDb 55650 [(7376,152), (55647,225), (55648,385), (55649,425), (7390,168), (53763,129), (801,249), (5904,217), (16637,504), (27486,473), (7426,512)] (by decide +kernel)
private theorem r55651 : OptReplay.Span certDb 55651 55652 :=
  OptReplay.advanceRup certDb 55651 [(352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41723,493), (52922,500), (36387,115), (45711,421), (41729,444), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55560,464), (55583,433), (55621,196), (55629,193), (55631,489), (55646,177), (7400,180), (48893,237), (46210,140), (7434,232), (53760,133), (53401,229), (53551,252), (53612,173), (53580,157), (53812,221), (55650,408), (246,473), (2099,497), (2668,425), (7426,216), (7390,168), (5899,209), (801,249), (14075,512)] (by decide +kernel)
private theorem r55652 : OptReplay.Span certDb 55652 55653 :=
  OptReplay.advanceRup certDb 55652 [(1020,177), (7400,180), (48893,237), (838,149), (7434,232), (7369,144), (5926,512)] (by decide +kernel)
private theorem r55653 : OptReplay.Span certDb 55653 55654 :=
  OptReplay.advanceRup certDb 55653 [(830,229), (53359,133), (44743,253), (7355,512)] (by decide +kernel)
private theorem r55654 : OptReplay.Span certDb 55654 55655 :=
  OptReplay.advanceRup certDb 55654 [(55653,181), (7400,176), (52549,217), (7426,220), (5677,149), (47068,512)] (by decide +kernel)
private theorem r55655 : OptReplay.Span certDb 55655 55656 :=
  OptReplay.advanceRup certDb 55655 [(368,413), (928,205), (5676,181), (5449,253), (53182,133), (48347,512)] (by decide +kernel)
private theorem r55656 : OptReplay.Span certDb 55656 55657 :=
  OptReplay.advanceRup certDb 55656 [(55651,244), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41723,493), (52922,500), (36387,115), (45711,421), (41729,444), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55560,464), (55583,433), (55621,196), (68,505), (41934,401), (246,473), (198,457), (2099,497), (204,385), (2668,425), (23726,392), (3181,417), (2459,489), (7380,160), (55652,169), (7390,172), (55654,156), (55655,221), (7426,216), (52549,177), (7400,180), (48893,237), (838,149), (5408,253), (53359,133), (7434,232), (7369,144), (55575,512)] (by decide +kernel)
private theorem r55657 : OptReplay.Span certDb 55657 55658 :=
  OptReplay.advanceRup certDb 55657 [(944,185), (943,193), (7442,248), (5497,233), (5535,177), (5513,225), (806,153), (7434,488), (49597,385), (14006,512)] (by decide +kernel)
private theorem r55658 : OptReplay.Span certDb 55658 55659 :=
  OptReplay.advanceRup certDb 55658 [(55657,504), (58,489), (1679,401), (7434,232), (7369,144), (5905,512)] (by decide +kernel)
private theorem r55659 : OptReplay.Span certDb 55659 55660 :=
  OptReplay.advanceRup certDb 55659 [(838,149), (830,229), (53359,133), (44743,253), (55658,161), (7380,416), (48799,385), (1678,505), (2405,489), (2966,401), (7434,232), (7369,144), (55575,512)] (by decide +kernel)
private theorem r55660 : OptReplay.Span certDb 55660 55661 :=
  OptReplay.advanceRup certDb 55660 [(2405,489), (2966,401), (50163,161), (7434,232), (7369,144), (53707,512)] (by decide +kernel)
private theorem r55661 : OptReplay.Span certDb 55661 55662 :=
  OptReplay.advanceRup certDb 55661 [(5699,189), (5692,205), (838,149), (830,229), (48893,237), (55659,173), (45660,252), (49287,157), (50151,133), (7376,152), (55660,417), (7380,160), (50164,169), (6100,145), (7390,424), (7369,400), (2965,512)] (by decide +kernel)
private theorem r55662 : OptReplay.Span certDb 55662 55663 :=
  OptReplay.advanceRup certDb 55662 [(48893,237), (838,149), (5676,221), (55661,217), (7426,472), (62,505), (2396,489), (2811,425), (2628,385), (2812,401), (2626,417), (7434,232), (7369,144), (7380,160), (5926,169), (7390,172), (53359,133), (44743,253), (55575,512)] (by decide +kernel)
private theorem r55663 : OptReplay.Span certDb 55663 55664 :=
  OptReplay.advanceRup certDb 55663 [(53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (36387,115), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55621,196), (55651,244), (55656,409), (55662,181), (7400,176), (5925,233), (7434,488), (53416,248), (58,505), (2434,385), (2396,473), (27885,457), (48356,220), (55655,512)] (by decide +kernel)
private theorem r55664 : OptReplay.Span certDb 55664 55665 :=
  OptReplay.advanceRup certDb 55664 [(55651,244), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41723,493), (52922,500), (36387,115), (45711,421), (41729,444), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55560,464), (55583,433), (55621,196), (27696,385), (1679,505), (2812,473), (2948,457), (55655,221), (7426,512)] (by decide +kernel)
private theorem r55665 : OptReplay.Span certDb 55665 55666 :=
  OptReplay.advanceRup certDb 55665 [(53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (36387,115), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55621,196), (55651,244), (55656,409), (55662,181), (7400,176), (1020,169), (972,209), (55663,236), (868,205), (5637,221), (14052,456), (7426,472), (31148,512)] (by decide +kernel)
private theorem r55666 : OptReplay.Span certDb 55666 55667 :=
  OptReplay.advanceRup certDb 55666 [(47012,213), (991,189), (5677,221), (5667,229), (5694,205), (49932,150), (50215,156), (54986,215), (43544,95), (52021,206), (1252,86), (1255,222), (53705,191), (33863,247), (52657,239), (49854,167), (51908,512)] (by decide +kernel)
private theorem r55667 : OptReplay.Span certDb 55667 55668 :=
  OptReplay.advanceRup certDb 55667 [(55560,464), (45711,421), (2648,417), (55664,161), (7380,512)] (by decide +kernel)
private theorem r55668 : OptReplay.Span certDb 55668 55669 :=
  OptReplay.advanceRup certDb 55668 [(53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (36387,115), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55621,196), (55651,244), (55656,409), (55662,181), (7400,176), (55666,149), (55667,401), (7369,144), (1013,185), (55665,161), (7380,416), (7383,192), (2405,489), (2626,473), (55625,221), (7426,512)] (by decide +kernel)
private theorem r55669 : OptReplay.Span certDb 55669 55670 :=
  OptReplay.advanceRup certDb 55669 [(352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41723,493), (52922,500), (36387,115), (45711,421), (41729,444), (49053,123), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (40493,75), (52457,11), (22389,507), (52485,67), (7541,474), (53457,34), (35170,59), (55560,464), (55583,433), (55621,196), (55651,244), (55656,409), (55662,181), (53425,141), (7400,176), (55668,173), (7353,132), (961,213), (53187,253), (53182,221), (7396,204), (7426,472), (45807,157), (62,505), (2626,417), (7376,152), (7442,248), (7380,160), (5559,512)] (by decide +kernel)
private theorem r55670 : OptReplay.Span certDb 55670 55671 :=
  OptReplay.advanceRup certDb 55670 [(53425,141), (7353,132), (54892,237), (961,213), (993,149), (7396,204), (45807,157), (7376,152), (55632,161), (55660,417), (7380,512)] (by decide +kernel)
private theorem r55671 : OptReplay.Span certDb 55671 55672 :=
  OptReplay.advanceRup certDb 55671 [(943,193), (1020,169), (5535,249), (6098,145), (6079,209), (7369,400), (1679,505), (2948,457), (7442,252), (14052,204), (52178,512)] (by decide +kernel)
private theorem r55672 : OptReplay.Span certDb 55672 55673 :=
  OptReplay.advanceRup certDb 55672 [(45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (40549,491), (1260,106), (40550,499), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (7541,474), (53457,34), (35170,59), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (36387,115), (55621,196), (55651,244), (55656,409), (55662,181), (7400,176), (55669,216), (55670,172), (55666,149), (55671,161), (7380,416), (35186,449), (337,425), (1678,505), (2405,489), (2651,457), (2966,401), (7369,144), (6093,193), (5536,249), (7442,252), (43682,237), (52523,224), (7434,232), (5894,512)] (by decide +kernel)
private theorem r55673 : OptReplay.Span certDb 55673 55674 :=
  OptReplay.advanceRup certDb 55673 [(38382,509), (46217,477), (368,413), (373,405), (352,429), (41723,493), (900,229), (55573,149), (5470,253), (5877,237), (17266,221), (7369,144), (21633,181), (7442,248), (48356,512)] (by decide +kernel)
private theorem r55674 : OptReplay.Span certDb 55674 55675 :=
  OptReplay.advanceRup certDb 55674 [(938,209), (7400,176), (14052,168), (6091,512)] (by decide +kernel)
private theorem r55675 : OptReplay.Span certDb 55675 55676 :=
  OptReplay.advanceRup certDb 55675 [(35215,236), (40610,512)] (by decide +kernel)
private theorem r55676 : OptReplay.Span certDb 55676 55677 :=
  OptReplay.advanceRup certDb 55676 [(5920,233), (6139,209), (7434,488), (14052,168), (58,505), (5557,249), (7442,512)] (by decide +kernel)
private theorem r55677 : OptReplay.Span certDb 55677 55678 :=
  OptReplay.advanceRup certDb 55677 [(55676,153), (7376,408), (68,505), (204,385), (7442,248), (14006,224), (34905,512)] (by decide +kernel)
private theorem r55678 : OptReplay.Span certDb 55678 55679 :=
  OptReplay.advanceRup certDb 55678 [(55677,456), (31148,473), (2641,385), (1710,505), (42273,409), (47658,489), (55570,512)] (by decide +kernel)
private theorem r55679 : OptReplay.Span certDb 55679 55680 :=
  OptReplay.advanceRup certDb 55679 [(55672,164), (1008,189), (55675,181), (52069,133), (53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (7400,176), (42167,205), (7413,228), (831,245), (5446,253), (5974,213), (5992,157), (39812,148), (55678,193), (7408,448), (2956,409), (35117,489), (1713,505), (196,457), (200,385), (7376,152), (7434,232), (7442,248), (48347,161), (35210,216), (806,512)] (by decide +kernel)
private theorem r55680 : OptReplay.Span certDb 55680 55681 :=
  OptReplay.advanceRup certDb 55680 [(39807,209), (14052,168), (5558,145), (48394,512)] (by decide +kernel)
private theorem r55681 : OptReplay.Span certDb 55681 55682 :=
  OptReplay.advanceRup certDb 55681 [(55680,249), (7442,504), (58,489), (1679,401), (7434,232), (7369,144), (5924,169), (972,209), (14052,512)] (by decide +kernel)
private theorem r55682 : OptReplay.Span certDb 55682 55683 :=
  OptReplay.advanceRup certDb 55682 [(55672,164), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (31148,473), (276,425), (2641,385), (2948,401), (1710,505), (42273,409), (47658,489), (55673,512)] (by decide +kernel)
private theorem r55683 : OptReplay.Span certDb 55683 55684 :=
  OptReplay.advanceRup certDb 55683 [(53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (55672,164), (55675,181), (7400,176), (42167,205), (55679,196), (900,229), (6198,149), (5470,253), (36562,221), (55682,457), (55681,192), (55674,217), (49008,145), (7426,472), (7369,400), (2812,512)] (by decide +kernel)
private theorem r55684 : OptReplay.Span certDb 55684 55685 :=
  OptReplay.advanceRup certDb 55684 [(7400,176), (55674,217), (49008,145), (7426,472), (7369,400), (2812,512)] (by decide +kernel)
private theorem r55685 : OptReplay.Span certDb 55685 55686 :=
  OptReplay.advanceRup certDb 55685 [(55684,456), (31148,473), (276,425), (2641,385), (2948,401), (1710,505), (47658,489), (2087,497), (55562,512)] (by decide +kernel)
private theorem r55686 : OptReplay.Span certDb 55686 55687 :=
  OptReplay.advanceRup certDb 55686 [(55672,164), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (42167,205), (1008,189), (55675,181), (7400,176), (52069,133), (55683,236), (5881,149), (5877,197), (783,253), (5857,221), (5843,229), (7354,212), (55685,193), (7408,448), (1713,505), (196,457), (7442,248), (55680,512)] (by decide +kernel)
private theorem r55687 : OptReplay.Span certDb 55687 55688 :=
  OptReplay.advanceRup certDb 55687 [(7408,448), (2956,409), (312,401), (1713,505), (243,473), (26812,497), (7369,144), (7442,252), (972,209), (33855,245), (14075,512)] (by decide +kernel)
private theorem r55688 : OptReplay.Span certDb 55688 55689 :=
  OptReplay.advanceRup certDb 55688 [(55687,196), (43682,253), (5649,245), (7442,504), (67,425), (54,497), (62,473), (7390,168), (14075,208), (971,512)] (by decide +kernel)
private theorem r55689 : OptReplay.Span certDb 55689 55690 :=
  OptReplay.advanceRup certDb 55689 [(927,197), (50213,253), (7408,448), (7442,504), (1713,512)] (by decide +kernel)
private theorem r55690 : OptReplay.Span certDb 55690 55691 :=
  OptReplay.advanceRup certDb 55690 [(7396,212), (55680,249), (47012,149), (55689,221), (55687,196), (55688,237), (5458,253), (55681,512)] (by decide +kernel)
private theorem r55691 : OptReplay.Span certDb 55691 55692 :=
  OptReplay.advanceRup certDb 55691 [(990,189), (6170,157), (7374,512)] (by decide +kernel)
private theorem r55692 : OptReplay.Span certDb 55692 55693 :=
  OptReplay.advanceRup certDb 55692 [(53427,437), (7400,176), (972,209), (46235,469), (38382,509), (48356,249), (14075,244), (7442,252), (777,512)] (by decide +kernel)
private theorem r55693 : OptReplay.Span certDb 55693 55694 :=
  OptReplay.advanceRup certDb 55693 [(53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (7400,176), (55686,173), (55672,164), (55691,197), (7408,448), (2956,409), (35117,489), (312,401), (1713,505), (243,473), (26812,497), (2660,425), (7369,144), (7390,168), (1021,153), (5924,233), (7376,156), (7434,236), (55692,220), (929,512)] (by decide +kernel)
private theorem r55694 : OptReplay.Span certDb 55694 55695 :=
  OptReplay.advanceRup certDb 55694 [(928,197), (5853,237), (933,189), (5964,229), (7408,448), (52069,133), (2956,409), (35117,489), (1713,505), (200,385), (2660,425), (7376,152), (7434,232), (912,225), (53763,129), (5507,249), (16637,512)] (by decide +kernel)
private theorem r55695 : OptReplay.Span certDb 55695 55696 :=
  OptReplay.advanceRup certDb 55695 [(2956,409), (243,473), (2660,425), (7376,152), (7426,216), (7390,168), (6096,512)] (by decide +kernel)
private theorem r55696 : OptReplay.Span certDb 55696 55697 :=
  OptReplay.advanceRup certDb 55696 [(912,225), (971,209), (44220,512)] (by decide +kernel)
private theorem r55697 : OptReplay.Span certDb 55697 55698 :=
  OptReplay.advanceRup certDb 55697 [(912,225), (984,201), (7410,232), (5724,241), (5507,249), (55696,169), (7390,424), (52180,497), (2811,473), (14075,208), (7426,216), (6080,512)] (by decide +kernel)
private theorem r55698 : OptReplay.Span certDb 55698 55699 :=
  OptReplay.advanceRup certDb 55698 [(53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (7400,176), (55686,173), (55672,164), (55693,148), (43535,157), (55694,221), (55695,449), (7408,196), (992,133), (900,229), (39803,245), (7355,252), (55697,153), (7376,408), (246,473), (2099,497), (2668,425), (7426,216), (7390,168), (5534,249), (971,209), (14075,512)] (by decide +kernel)
private theorem r55699 : OptReplay.Span certDb 55699 55700 :=
  OptReplay.advanceRup certDb 55699 [(24984,449), (31148,473), (276,425), (2641,385), (2948,401), (1710,505), (42273,409), (2947,417), (47658,489), (2087,497), (55577,512)] (by decide +kernel)
private theorem r55700 : OptReplay.Span certDb 55700 55701 :=
  OptReplay.advanceRup certDb 55700 [(53427,437), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55583,433), (7400,176), (55672,164), (55699,457), (55686,173), (55698,205), (55690,512)] (by decide +kernel)
private theorem r55701 : OptReplay.Span certDb 55701 55702 :=
  OptReplay.advanceRup certDb 55701 [(7400,176), (7396,212), (47012,149), (55684,220), (7369,400), (39639,156), (50213,253), (47593,133), (27696,385), (1679,505), (7442,248), (53683,137), (53553,512)] (by decide +kernel)
private theorem r55702 : OptReplay.Span certDb 55702 55703 :=
  OptReplay.advanceRup certDb 55702 [(2402,489), (2812,473), (7434,236), (7426,220), (39297,512)] (by decide +kernel)
private theorem r55703 : OptReplay.Span certDb 55703 55704 :=
  OptReplay.advanceRup certDb 55703 [(5853,237), (933,189), (5964,229), (7434,488), (52069,133), (58,505), (2434,385), (16637,512)] (by decide +kernel)
private theorem r55704 : OptReplay.Span certDb 55704 55705 :=
  OptReplay.advanceRup certDb 55704 [(7400,176), (6091,217), (6018,225), (6200,145), (5918,233), (55701,204), (55702,401), (7369,148), (43535,157), (7376,152), (38537,129), (5557,249), (55703,221), (7426,472), (62,505), (2396,489), (2628,385), (7442,252), (7434,236), (47589,133), (16637,228), (55695,449), (36263,512)] (by decide +kernel)
private theorem r55705 : OptReplay.Span certDb 55705 55706 :=
  OptReplay.advanceRup certDb 55705 [(6092,153), (6093,145), (7376,156), (7369,148), (43535,512)] (by decide +kernel)
private theorem r55706 : OptReplay.Span certDb 55706 55707 :=
  OptReplay.advanceRup certDb 55706 [(5853,237), (929,157), (7434,232), (7376,152), (5920,512)] (by decide +kernel)
private theorem r55707 : OptReplay.Span certDb 55707 55708 :=
  OptReplay.advanceRup certDb 55707 [(7400,176), (49008,145), (55701,512)] (by decide +kernel)
private theorem r55708 : OptReplay.Span certDb 55708 55709 :=
  OptReplay.advanceRup certDb 55708 [(55707,204), (7400,176), (55704,169), (55706,488), (7390,424), (166,512)] (by decide +kernel)
private theorem r55709 : OptReplay.Span certDb 55709 55710 :=
  OptReplay.advanceRup certDb 55709 [(55707,204), (7400,176), (5853,237), (55708,408), (2099,497), (2668,425), (23726,392), (7390,168), (2459,489), (5918,233), (7434,512)] (by decide +kernel)
private theorem r55710 : OptReplay.Span certDb 55710 55711 :=
  OptReplay.advanceRup certDb 55710 [(246,473), (2668,425), (7426,216), (7390,168), (6091,512)] (by decide +kernel)
private theorem r55711 : OptReplay.Span certDb 55711 55712 :=
  OptReplay.advanceRup certDb 55711 [(41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (55560,464), (55672,164), (55699,457), (55686,173), (45711,421), (55583,433), (7400,176), (55700,192), (55709,221), (55710,409), (55704,169), (7390,424), (2965,401), (2811,473), (55705,217), (7426,512)] (by decide +kernel)
private theorem r55712 : OptReplay.Span certDb 55712 55713 :=
  OptReplay.advanceRup certDb 55712 [(2965,401), (2811,473), (55705,217), (7426,512)] (by decide +kernel)
private theorem r55713 : OptReplay.Span certDb 55713 55714 :=
  OptReplay.advanceRup certDb 55713 [(55710,409), (55712,425), (7390,168), (6091,217), (6200,145), (5918,233), (7426,472), (2396,489), (2812,401), (7434,236), (7369,148), (5880,512)] (by decide +kernel)
private theorem r55714 : OptReplay.Span certDb 55714 55715 :=
  OptReplay.advanceRup certDb 55714 [(837,245), (935,141), (6054,213), (51562,512)] (by decide +kernel)
private theorem r55715 : OptReplay.Span certDb 55715 55716 :=
  OptReplay.advanceRup certDb 55715 [(55714,221), (837,245), (7424,252), (53572,141), (38859,157), (46210,197), (55695,449), (7408,512)] (by decide +kernel)
private theorem r55716 : OptReplay.Span certDb 55716 55717 :=
  OptReplay.advanceRup certDb 55716 [(55714,221), (55713,193), (55715,212), (47012,149), (53711,197), (958,205), (7408,448), (55687,248), (312,401), (2660,425), (7369,144), (7390,168), (5558,512)] (by decide +kernel)
private theorem r55717 : OptReplay.Span certDb 55717 55718 :=
  OptReplay.advanceRup certDb 55717 [(54997,265), (44876,337), (52923,512)] (by decide +kernel)
private theorem r55718 : OptReplay.Span certDb 55718 55719 :=
  OptReplay.advanceRup certDb 55718 [(37521,353), (7435,366), (44115,310), (55717,321), (37726,297), (7503,328), (51743,273), (676,305), (26532,512)] (by decide +kernel)
private theorem r55719 : OptReplay.Span certDb 55719 55720 :=
  OptReplay.advanceRup certDb 55719 [(49959,143), (44064,257), (21378,258), (41299,262), (55001,280), (444,313), (55718,360), (35131,265), (36555,305), (429,369), (7360,270), (41271,310), (48619,512)] (by decide +kernel)
private theorem r55720 : OptReplay.Span certDb 55720 55721 :=
  OptReplay.advanceRup certDb 55720 [(21378,258), (41299,262), (52454,267), (24480,355), (7278,270), (7336,358), (755,279), (46466,342), (24431,327), (44102,311), (7286,274), (34710,367), (54828,512)] (by decide +kernel)
private theorem r55721 : OptReplay.Span certDb 55721 55722 :=
  OptReplay.advanceRup certDb 55721 [(55001,280), (739,295), (55029,289), (7381,512)] (by decide +kernel)
private theorem r55722 : OptReplay.Span certDb 55722 55723 :=
  OptReplay.advanceRup certDb 55722 [(40833,337), (7381,294), (7420,342), (44715,321), (4954,327), (7409,512)] (by decide +kernel)
private theorem r55723 : OptReplay.Span certDb 55723 55724 :=
  OptReplay.advanceRup certDb 55723 [(55722,288), (38033,360), (693,321), (47454,369), (33969,336), (5063,305), (41666,329), (7409,326), (7439,374), (41271,310), (7416,334), (3822,512)] (by decide +kernel)
private theorem r55724 : OptReplay.Span certDb 55724 55725 :=
  OptReplay.advanceRup certDb 55724 [(863,239), (52883,111), (35704,230), (5956,167), (44857,247), (40029,159), (988,199), (49959,143), (22389,507), (46560,15), (1047,127), (41631,47), (1148,31), (1147,71), (7309,62), (52248,55), (55719,377), (7524,378), (55720,256), (55437,279), (7286,274), (48381,265), (21675,267), (7360,270), (55723,281), (7476,282), (38747,321), (3502,371), (3583,339), (43398,347), (20058,363), (7409,326), (7522,368), (52573,328), (7520,360), (47078,512)] (by decide +kernel)
private theorem r55725 : OptReplay.Span certDb 55725 55726 :=
  OptReplay.advanceRup certDb 55725 [(35704,230), (5956,167), (44857,247), (40029,159), (988,199), (49959,143), (55437,279), (7286,274), (48381,265), (21675,267), (7360,270), (55723,281), (7476,282), (7377,286), (43398,347), (593,351), (7333,512)] (by decide +kernel)
private theorem r55726 : OptReplay.Span certDb 55726 55727 :=
  OptReplay.advanceRup certDb 55726 [(1234,150), (53383,215), (22389,507), (40509,255), (53705,207), (44857,247), (35704,230), (863,239), (988,199), (1249,78), (41269,174), (1264,118), (40029,159), (7425,222), (5956,167), (52883,111), (44809,103), (55724,95), (8882,14), (41629,47), (39832,127), (6553,71), (7309,62), (55719,377), (7524,378), (55725,257), (21378,258), (41299,262), (24480,355), (55001,280), (7336,358), (554,295), (24431,327), (7381,288), (7409,320), (7319,322), (47762,329), (47064,512)] (by decide +kernel)
private theorem r55727 : OptReplay.Span certDb 55727 55728 :=
  OptReplay.advanceRup certDb 55727 [(21378,258), (41299,262), (52454,267), (24480,355), (7336,358), (24431,327), (7319,322), (37735,306), (49317,512)] (by decide +kernel)
private theorem r55728 : OptReplay.Span certDb 55728 55729 :=
  OptReplay.advanceRup certDb 55728 [(55023,158), (50303,512)] (by decide +kernel)
private theorem r55729 : OptReplay.Span certDb 55729 55730 :=
  OptReplay.advanceRup certDb 55729 [(658,337), (44715,343), (7420,512)] (by decide +kernel)
private theorem r55730 : OptReplay.Span certDb 55730 55731 :=
  OptReplay.advanceRup certDb 55730 [(5793,239), (35412,167), (7435,360), (7381,288), (4092,512)] (by decide +kernel)
private theorem r55731 : OptReplay.Span certDb 55731 55732 :=
  OptReplay.advanceRup certDb 55731 [(49959,143), (631,263), (28567,279), (46590,335), (7286,274), (7416,328), (48381,265), (7360,270), (4954,295), (40454,287), (54520,375), (32406,367), (7439,368), (55730,159), (7377,280), (47078,361), (676,305), (46539,362), (21379,306), (35802,512)] (by decide +kernel)
private theorem r55732 : OptReplay.Span certDb 55732 55733 :=
  OptReplay.advanceRup certDb 55732 [(40452,305), (21379,306), (41271,310), (47723,369), (45557,382), (20215,329), (52581,512)] (by decide +kernel)
private theorem r55733 : OptReplay.Span certDb 55733 55734 :=
  OptReplay.advanceRup certDb 55733 [(49959,143), (22389,507), (7524,378), (55727,256), (55729,321), (7409,326), (55731,343), (7420,336), (55732,271), (7360,264), (754,281), (25752,305), (38966,361), (7476,282), (21379,306), (7520,362), (55039,512)] (by decide +kernel)
private theorem r55734 : OptReplay.Span certDb 55734 55735 :=
  OptReplay.advanceRup certDb 55734 [(49959,143), (44064,238), (49880,158), (5807,512)] (by decide +kernel)
private theorem r55735 : OptReplay.Span certDb 55735 55736 :=
  OptReplay.advanceRup certDb 55735 [(49959,143), (55734,257), (21378,258), (41299,262), (55482,361), (24431,359), (682,279), (7520,362), (7336,354), (7286,274), (29403,306), (37827,512)] (by decide +kernel)
private theorem r55736 : OptReplay.Span certDb 55736 55737 :=
  OptReplay.advanceRup certDb 55736 [(1246,62), (1234,150), (53383,215), (22389,507), (49275,255), (1249,78), (41269,174), (44809,103), (54993,247), (44870,71), (1258,230), (7425,222), (7272,6), (55728,199), (55733,376), (55735,327), (7319,322), (7409,320), (27489,257), (34481,361), (21378,258), (7520,362), (52934,283), (47064,328), (7476,280), (3716,512)] (by decide +kernel)
private theorem r55737 : OptReplay.Span certDb 55737 55738 :=
  OptReplay.advanceRup certDb 55737 [(21378,258), (41299,262), (690,275), (755,279), (7286,512)] (by decide +kernel)
private theorem r55738 : OptReplay.Span certDb 55738 55739 :=
  OptReplay.advanceRup certDb 55738 [(49959,143), (53383,215), (22389,507), (1258,230), (890,159), (33742,239), (46163,247), (1264,118), (47013,111), (38649,31), (49400,78), (35022,95), (44752,15), (1255,222), (52662,270), (42847,255), (52299,174), (6041,167), (55737,256), (44064,377), (42072,305), (29419,329), (55721,263), (55457,383), (7524,378), (21379,306), (7508,330), (52850,512)] (by decide +kernel)
private theorem r55739 : OptReplay.Span certDb 55739 55740 :=
  OptReplay.advanceRup certDb 55739 [(36313,78), (44809,512)] (by decide +kernel)
private theorem r55740 : OptReplay.Span certDb 55740 55741 :=
  OptReplay.advanceRup certDb 55740 [(1258,230), (888,199), (7319,322), (55738,321), (7409,512)] (by decide +kernel)
private theorem r55741 : OptReplay.Span certDb 55741 55742 :=
  OptReplay.advanceRup certDb 55741 [(4954,295), (40454,287), (54520,375), (32406,367), (7381,288), (7439,368), (54040,512)] (by decide +kernel)
private theorem r55742 : OptReplay.Span certDb 55742 55743 :=
  OptReplay.advanceRup certDb 55742 [(49959,143), (53383,215), (22389,507), (7272,6), (55739,103), (1258,230), (890,159), (33742,239), (46163,247), (55740,326), (1264,118), (47013,111), (49400,78), (35022,95), (1255,222), (42847,255), (52299,174), (6041,167), (55735,377), (7524,378), (55727,256), (55430,279), (7286,274), (48381,265), (7360,270), (55721,263), (55741,343), (7420,336), (40452,305), (21379,306), (47723,369), (486,371), (7522,512)] (by decide +kernel)
private theorem r55743 : OptReplay.Span certDb 55743 55744 :=
  OptReplay.advanceRup certDb 55743 [(7267,258), (55741,343), (31791,307), (7420,336), (21379,304), (40452,512)] (by decide +kernel)
private theorem r55744 : OptReplay.Span certDb 55744 55745 :=
  OptReplay.advanceRup certDb 55744 [(55430,279), (7286,274), (48381,265), (7360,270), (55743,262), (52507,383), (41704,512)] (by decide +kernel)
private theorem r55745 : OptReplay.Span certDb 55745 55746 :=
  OptReplay.advanceRup certDb 55745 [(49959,143), (55735,377), (7524,378), (55744,257), (21378,258), (41299,262), (24480,355), (24431,359), (7336,512)] (by decide +kernel)
private theorem r55746 : OptReplay.Span certDb 55746 55747 :=
  OptReplay.advanceRup certDb 55746 [(21378,258), (41299,262), (52454,267), (24480,355), (7278,270), (7336,358), (739,295), (44102,311), (46466,342), (3776,375), (7381,288), (41271,304), (7439,368), (499,512)] (by decide +kernel)
private theorem r55747 : OptReplay.Span certDb 55747 55748 :=
  OptReplay.advanceRup certDb 55747 [(22389,507), (7524,378), (55746,256), (55430,279), (44873,361), (42072,305), (7286,274), (7520,362), (21379,306), (49437,355), (29008,290), (38040,512)] (by decide +kernel)
private theorem r55748 : OptReplay.Span certDb 55748 55749 :=
  OptReplay.advanceRup certDb 55748 [(1234,150), (49959,143), (53383,215), (200,385), (26812,497), (53163,133), (7355,156), (22389,507), (55726,191), (1246,62), (47540,39), (55736,206), (55742,70), (45746,7), (44870,79), (28772,111), (34982,103), (26696,95), (55027,255), (43534,46), (1258,230), (1255,222), (47105,159), (49852,199), (40422,167), (39820,15), (1057,127), (33742,239), (46163,247), (55745,327), (7409,320), (55747,376), (27489,257), (34481,361), (41299,262), (7435,366), (54996,280), (46184,279), (3716,329), (54994,265), (7286,274), (46243,304), (27347,512)] (by decide +kernel)
private theorem r55749 : OptReplay.Span certDb 55749 55750 :=
  OptReplay.advanceRup certDb 55749 [(53705,191), (1246,62), (47539,118), (37002,79), (47595,47), (43534,512)] (by decide +kernel)
private theorem r55750 : OptReplay.Span certDb 55750 55751 :=
  OptReplay.advanceRup certDb 55750 [(44831,126), (48800,512)] (by decide +kernel)
private theorem r55751 : OptReplay.Span certDb 55751 55752 :=
  OptReplay.advanceRup certDb 55751 [(55749,207), (1249,78), (55750,512)] (by decide +kernel)
private theorem r55752 : OptReplay.Span certDb 55752 55753 :=
  OptReplay.advanceRup certDb 55752 [(55714,221), (837,245), (53163,133), (1005,189), (902,229), (1233,402), (46308,467), (47012,149), (53711,197), (5463,253), (958,205), (55017,236), (7408,448), (53613,141), (7355,156), (55161,23), (2956,409), (35117,489), (312,401), (1713,505), (243,473), (26812,497), (200,385), (2660,425), (19059,392), (1234,150), (53383,215), (7369,144), (7442,248), (7426,216), (7390,168), (48041,129), (5492,241), (55575,233), (5561,153), (805,185), (804,209), (40365,137), (5531,201), (40552,161), (55748,86), (53429,95), (55751,512)] (by decide +kernel)
private theorem r55753 : OptReplay.Span certDb 55753 55754 :=
  OptReplay.advanceRup certDb 55753 [(55716,177), (55714,221), (837,245), (1260,106), (1236,26), (18505,99), (44369,19), (55752,213), (7424,252), (53572,141), (38859,157), (5425,237), (46210,197), (7408,448), (2956,409), (35117,489), (243,473), (2660,425), (7376,152), (7434,232), (7426,216), (7390,168), (5904,512)] (by decide +kernel)
private theorem r55754 : OptReplay.Span certDb 55754 55755 :=
  OptReplay.advanceRup certDb 55754 [(2064,497), (166,425), (2396,473), (7390,168), (7426,216), (938,209), (5532,249), (14075,512)] (by decide +kernel)
private theorem r55755 : OptReplay.Span certDb 55755 55756 :=
  OptReplay.advanceRup certDb 55755 [(55714,221), (837,245), (53163,133), (902,229), (5476,157), (5425,237), (55628,233), (7434,512)] (by decide +kernel)
private theorem r55756 : OptReplay.Span certDb 55756 55757 :=
  OptReplay.advanceRup certDb 55756 [(7442,504), (54,497), (1679,401), (62,473), (14075,208), (7369,144), (969,512)] (by decide +kernel)
private theorem r55757 : OptReplay.Span certDb 55757 55758 :=
  OptReplay.advanceRup certDb 55757 [(373,405), (38382,509), (46235,469), (55560,464), (55672,164), (55711,180), (837,245), (55714,221), (41723,493), (352,429), (368,413), (46217,477), (38374,485), (46013,460), (21492,453), (45711,421), (53427,437), (41729,444), (49053,123), (52922,500), (40549,491), (40544,459), (40550,499), (45723,451), (7567,482), (40574,411), (1260,106), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (51629,3), (53454,91), (40493,75), (52457,11), (22389,507), (52485,67), (55583,433), (55686,173), (55699,457), (55753,192), (55716,177), (55754,489), (55755,253), (21633,236), (5880,149), (55756,248), (7424,212), (68,409), (67,425), (1683,449), (1679,401), (62,473), (55070,145), (7369,512)] (by decide +kernel)
private theorem r55758 : OptReplay.Span certDb 55758 55759 :=
  OptReplay.advanceRup certDb 55758 [(938,209), (939,201), (5532,169), (7392,512)] (by decide +kernel)
private theorem r55759 : OptReplay.Span certDb 55759 55760 :=
  OptReplay.advanceRup certDb 55759 [(55560,464), (41723,493), (52922,500), (352,429), (41729,444), (40549,491), (1260,106), (45711,421), (53427,437), (368,413), (38374,485), (46235,469), (38382,509), (46217,477), (373,405), (46013,460), (21492,453), (49053,123), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (40550,499), (55583,433), (55672,164), (55686,173), (55699,457), (55711,180), (837,245), (53163,133), (55714,221), (55716,177), (55753,192), (55754,489), (55755,253), (21633,236), (5880,149), (55756,248), (55757,505), (55758,217), (7426,472), (2628,385), (2812,401), (55561,145), (7369,512)] (by decide +kernel)
private theorem r55760 : OptReplay.Span certDb 55760 55761 :=
  OptReplay.advanceRup certDb 55760 [(62,505), (246,409), (44822,392), (7528,384), (36696,512)] (by decide +kernel)
private theorem r55761 : OptReplay.Span certDb 55761 55762 :=
  OptReplay.advanceRup certDb 55761 [(5558,177), (5553,193), (801,233), (7400,180), (7408,196), (7434,236), (48893,512)] (by decide +kernel)
private theorem r55762 : OptReplay.Span certDb 55762 55763 :=
  OptReplay.advanceRup certDb 55762 [(55675,165), (40610,237), (53612,141), (7380,160), (7365,244), (7434,232), (5896,225), (830,229), (7430,512)] (by decide +kernel)
private theorem r55763 : OptReplay.Span certDb 55763 55764 :=
  OptReplay.advanceRup certDb 55763 [(7369,144), (55761,169), (7390,172), (55762,181), (7400,176), (43517,193), (5508,233), (5528,225), (7408,196), (7434,236), (7430,228), (867,512)] (by decide +kernel)
private theorem r55764 : OptReplay.Span certDb 55764 55765 :=
  OptReplay.advanceRup certDb 55764 [(47012,213), (5881,165), (49343,157), (872,197), (52155,193), (7408,512)] (by decide +kernel)
private theorem r55765 : OptReplay.Span certDb 55765 55766 :=
  OptReplay.advanceRup certDb 55765 [(5506,161), (5507,153), (7380,164), (7376,156), (5992,512)] (by decide +kernel)
private theorem r55766 : OptReplay.Span certDb 55766 55767 :=
  OptReplay.advanceRup certDb 55766 [(55764,237), (7434,232), (799,225), (795,241), (7430,228), (55765,177), (7382,160), (43566,220), (7400,180), (5504,193), (6066,197), (7408,512)] (by decide +kernel)
private theorem r55767 : OptReplay.Span certDb 55767 55768 :=
  OptReplay.advanceRup certDb 55767 [(55760,473), (23589,433), (278,449), (2434,489), (281,425), (27696,401), (24159,409), (39032,417), (55763,148), (47012,213), (55766,173), (7390,168), (807,209), (801,233), (811,129), (55761,145), (7434,236), (7349,192), (45963,229), (5522,225), (7430,512)] (by decide +kernel)
private theorem r55768 : OptReplay.Span certDb 55768 55769 :=
  OptReplay.advanceRup certDb 55768 [(5522,193), (5527,177), (7408,196), (7400,180), (48893,512)] (by decide +kernel)
private theorem r55769 : OptReplay.Span certDb 55769 55770 :=
  OptReplay.advanceRup certDb 55769 [(801,233), (55768,225), (7430,228), (867,197), (7408,192), (5553,145), (7369,148), (44816,512)] (by decide +kernel)
private theorem r55770 : OptReplay.Span certDb 55770 55771 :=
  OptReplay.advanceRup certDb 55770 [(55769,169), (7390,172), (783,253), (47770,133), (869,205), (40610,181), (7400,176), (55680,192), (53553,136), (53683,512)] (by decide +kernel)
private theorem r55771 : OptReplay.Span certDb 55771 55772 :=
  OptReplay.advanceRup certDb 55771 [(53553,136), (49365,233), (55561,145), (53683,204), (7369,148), (981,141), (5696,245), (49072,512)] (by decide +kernel)
private theorem r55772 : OptReplay.Span certDb 55772 55773 :=
  OptReplay.advanceRup certDb 55772 [(50237,149), (54323,229), (7369,144), (7430,224), (5528,512)] (by decide +kernel)
private theorem r55773 : OptReplay.Span certDb 55773 55774 :=
  OptReplay.advanceRup certDb 55773 [(7566,488), (7528,408), (41934,401), (7400,176), (55772,133), (55771,252), (44738,205), (14052,208), (34905,225), (52265,201), (5541,153), (5500,233), (16721,196), (52267,512)] (by decide +kernel)
private theorem r55774 : OptReplay.Span certDb 55774 55775 :=
  OptReplay.advanceRup certDb 55774 [(49365,233), (55561,145), (49072,244), (7369,148), (838,512)] (by decide +kernel)
private theorem r55775 : OptReplay.Span certDb 55775 55776 :=
  OptReplay.advanceRup certDb 55775 [(53359,245), (53195,512)] (by decide +kernel)
private theorem r55776 : OptReplay.Span certDb 55776 55777 :=
  OptReplay.advanceRup certDb 55776 [(44743,253), (53612,141), (55774,132), (55775,512)] (by decide +kernel)
private theorem r55777 : OptReplay.Span certDb 55777 55778 :=
  OptReplay.advanceRup certDb 55777 [(7566,488), (7528,408), (41934,401), (55776,181), (7400,176), (55773,168), (5534,217), (5527,225), (5557,153), (983,201), (55772,133), (801,233), (7426,220), (7430,228), (52267,197), (14006,252), (5429,205), (16721,512)] (by decide +kernel)
private theorem r55778 : OptReplay.Span certDb 55778 55779 :=
  OptReplay.advanceRup certDb 55778 [(46235,469), (53427,437), (373,405), (352,429), (7400,176), (55680,204), (6169,149), (928,221), (7369,144), (48356,512)] (by decide +kernel)
private theorem r55779 : OptReplay.Span certDb 55779 55780 :=
  OptReplay.advanceRup certDb 55779 [(41723,493), (352,429), (373,405), (368,413), (53427,437), (46235,469), (38374,485), (46013,460), (38382,509), (21492,453), (55759,481), (55560,464), (23589,433), (45711,421), (46217,477), (55767,385), (7528,408), (41934,401), (2956,449), (2130,497), (42273,457), (2964,425), (19371,393), (55770,237), (7550,416), (55760,473), (55777,193), (7408,196), (55778,180), (979,205), (44743,253), (55775,133), (6066,221), (5986,229), (7426,216), (42165,129), (14067,232), (47776,512)] (by decide +kernel)
private theorem r55780 : OptReplay.Span certDb 55780 55781 :=
  OptReplay.advanceRup certDb 55780 [(1252,214), (50012,151), (1234,22), (52081,119), (40750,247), (1264,512)] (by decide +kernel)
private theorem r55781 : OptReplay.Span certDb 55781 55782 :=
  OptReplay.advanceRup certDb 55781 [(1252,214), (50012,151), (1234,22), (1264,246), (49047,158), (52983,39), (1240,166), (5631,191), (1246,62), (51604,55), (55780,79), (37069,207), (49928,175), (1243,46), (47548,15), (21378,258), (41299,262), (53448,51), (53442,267), (53432,512)] (by decide +kernel)
private theorem r55782 : OptReplay.Span certDb 55782 55783 :=
  OptReplay.advanceRup certDb 55782 [(35062,345), (35985,305), (49485,361), (48788,265), (41271,310), (7460,266), (7360,270), (45557,382), (52387,259), (14028,286), (7267,262), (392,512)] (by decide +kernel)
private theorem r55783 : OptReplay.Span certDb 55783 55784 :=
  OptReplay.advanceRup certDb 55783 [(1252,214), (52983,39), (1240,166), (55780,79), (37069,207), (52626,199), (49928,175), (1243,46), (53428,223), (1255,94), (52389,7), (50012,151), (1234,22), (22389,507), (37976,426), (51629,3), (1264,246), (24876,102), (53444,143), (49047,158), (5631,191), (49067,127), (1246,62), (51482,71), (55781,256), (53674,306), (52519,321), (47059,378), (7502,322), (7409,326), (53451,335), (7324,330), (607,347), (3481,371), (55782,377), (7416,328), (37338,259), (645,339), (7522,368), (7342,374), (14127,336), (7267,262), (36496,312), (52107,271), (48451,265), (7360,512)] (by decide +kernel)
private theorem r55784 : OptReplay.Span certDb 55784 55785 :=
  OptReplay.advanceRup certDb 55784 [(24431,359), (7360,270), (42398,310), (40476,375), (54501,287), (32375,367), (18949,319), (40745,335), (7439,368), (14065,296), (14028,344), (39996,512)] (by decide +kernel)
private theorem r55785 : OptReplay.Span certDb 55785 55786 :=
  OptReplay.advanceRup certDb 55785 [(681,295), (25752,305), (41271,310), (33942,375), (7439,368), (53878,512)] (by decide +kernel)
private theorem r55786 : OptReplay.Span certDb 55786 55787 :=
  OptReplay.advanceRup certDb 55786 [(55785,265), (7360,270), (55784,376), (42398,310), (40745,335), (55782,512)] (by decide +kernel)
private theorem r55787 : OptReplay.Span certDb 55787 55788 :=
  OptReplay.advanceRup certDb 55787 [(22389,507), (37976,426), (53674,306), (52519,321), (47059,378), (7409,326), (55786,263), (7267,258), (37338,331), (40781,315), (7324,334), (7315,318), (23667,512)] (by decide +kernel)
private theorem r55788 : OptReplay.Span certDb 55788 55789 :=
  OptReplay.advanceRup certDb 55788 [(51629,3), (7541,474), (22389,507), (1252,214), (45001,255), (49928,175), (50012,151), (53428,223), (52983,39), (1243,46), (1234,22), (1255,94), (1240,166), (47548,15), (52389,7), (55780,79), (37069,207), (52626,199), (55783,118), (40106,247), (38055,55), (49843,190), (41797,63), (48139,127), (51481,71), (50327,238), (50990,143), (47521,231), (33494,31), (55787,257), (21378,258), (41299,262), (53448,51), (49007,279), (21720,443), (53432,266), (751,283), (53433,328), (52720,265), (7360,270), (53440,378), (45553,371), (3594,331), (3570,347), (7522,368), (52734,337), (32660,345), (49382,361), (14127,376), (16771,280), (52387,320), (3716,512)] (by decide +kernel)
private theorem r55789 : OptReplay.Span certDb 55789 55790 :=
  OptReplay.advanceRup certDb 55789 [(50344,7), (1170,71), (36784,39), (32419,14), (54016,512)] (by decide +kernel)
private theorem r55790 : OptReplay.Span certDb 55790 55791 :=
  OptReplay.advanceRup certDb 55790 [(922,191), (819,247), (5806,239), (1246,62), (1264,118), (1261,110), (47013,512)] (by decide +kernel)
private theorem r55791 : OptReplay.Span certDb 55791 55792 :=
  OptReplay.advanceRup certDb 55791 [(21378,258), (41299,262), (53448,51), (53410,264), (52670,320), (53432,266), (29417,329), (52672,331), (7508,512)] (by decide +kernel)
private theorem r55792 : OptReplay.Span certDb 55792 55793 :=
  OptReplay.advanceRup certDb 55792 [(53429,95), (1255,222), (55789,23), (1234,150), (55790,167), (1240,38), (53428,215), (48823,143), (50344,7), (45662,127), (22389,507), (37976,426), (51629,3), (52081,79), (47595,47), (40767,15), (1086,55), (43580,63), (40712,103), (6539,71), (45749,159), (1246,190), (37114,247), (53460,207), (988,199), (55791,256), (53674,306), (52519,321), (55430,279), (47059,378), (7502,322), (7286,274), (55322,263), (690,259), (7267,512)] (by decide +kernel)
private theorem r55793 : OptReplay.Span certDb 55793 55794 :=
  OptReplay.advanceRup certDb 55793 [(811,129), (801,233), (809,185), (807,209), (22389,507), (37976,426), (1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (51629,3), (7408,196), (48394,144), (45660,252), (53711,213), (5558,177), (5492,241), (5561,153), (52973,229), (49287,157), (52267,224), (14067,204), (5529,161), (5520,201), (41673,137), (6163,189), (52999,133), (6166,165), (6167,149), (5692,245), (928,221), (55788,86), (53429,95), (1255,222), (50344,7), (53428,215), (48823,143), (55789,23), (1234,150), (55790,167), (1240,38), (55792,119), (1264,246), (49303,207), (33310,191), (5604,199), (5610,159), (814,239), (1246,62), (1237,30), (1193,71), (1201,55), (45066,15), (37949,103), (55791,256), (53674,306), (52519,321), (44064,377), (47059,378), (7502,322), (7409,326), (55322,263), (52667,328), (49317,266), (7267,258), (751,283), (48154,371), (5161,331), (23811,347), (3530,363), (14127,336), (42279,512)] (by decide +kernel)
private theorem r55794 : OptReplay.Span certDb 55794 55795 :=
  OptReplay.advanceRup certDb 55794 [(7528,408), (41934,401), (1260,106), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (46308,467), (46595,395), (55793,192), (5553,145), (5522,225), (7369,148), (7430,228), (50228,512)] (by decide +kernel)
private theorem r55795 : OptReplay.Span certDb 55795 55796 :=
  OptReplay.advanceRup certDb 55795 [(55560,464), (55759,481), (55760,473), (23589,433), (46013,460), (41723,493), (52922,500), (352,429), (41729,444), (40549,491), (1260,106), (40550,499), (373,405), (368,413), (45723,451), (40544,459), (7567,482), (40574,411), (1236,26), (18505,99), (44369,19), (1233,402), (53427,437), (45711,421), (46235,469), (46595,395), (7541,474), (53457,34), (35170,59), (38374,485), (38382,509), (46217,477), (21492,453), (49053,123), (31974,82), (22389,507), (40493,75), (52485,67), (52457,11), (51629,3), (53454,91), (36387,115), (55767,385), (7528,408), (41934,401), (2956,449), (2130,497), (42273,457), (2964,425), (19371,393), (55770,237), (55779,173), (7390,168), (55794,181), (7400,176), (5534,217), (5558,145), (5527,225), (7426,220), (7369,148), (7430,228), (54325,512)] (by decide +kernel)
private theorem r55796 : OptReplay.Span certDb 55796 55797 :=
  OptReplay.advanceRup certDb 55796 [(58,489), (35092,512)] (by decide +kernel)
private theorem r55797 : OptReplay.Span certDb 55797 55798 :=
  OptReplay.advanceRup certDb 55797 [(2956,449), (42273,457), (7566,512)] (by decide +kernel)
private theorem r55798 : OptReplay.Span certDb 55798 55799 :=
  OptReplay.advanceRup certDb 55798 [(912,225), (5920,193), (7430,228), (7408,196), (54922,512)] (by decide +kernel)
private theorem r55799 : OptReplay.Span certDb 55799 55800 :=
  OptReplay.advanceRup certDb 55799 [(55798,177), (7400,180), (44743,173), (5453,221), (7390,168), (7426,216), (5904,512)] (by decide +kernel)
private theorem r55800 : OptReplay.Span certDb 55800 55801 :=
  OptReplay.advanceRup certDb 55800 [(39211,157), (7376,152), (55799,233), (7434,236), (36449,221), (43682,197), (5427,181), (7426,216), (7408,192), (7400,176), (6092,512)] (by decide +kernel)
private theorem r55801 : OptReplay.Span certDb 55801 55802 :=
  OptReplay.advanceRup certDb 55801 [(36449,221), (47589,133), (43682,197), (7426,216), (7408,192), (7354,212), (23604,137), (51554,512)] (by decide +kernel)
private theorem r55802 : OptReplay.Span certDb 55802 55803 :=
  OptReplay.advanceRup certDb 55802 [(55796,505), (55760,473), (23589,433), (55797,409), (45764,425), (7528,384), (278,449), (27696,401), (39032,417), (55800,149), (7369,144), (55801,237), (7434,232), (883,193), (7408,196), (54922,229), (7430,224), (5894,177), (5896,161), (5897,153), (7400,180), (7380,164), (7376,156), (6196,512)] (by decide +kernel)
private theorem r55803 : OptReplay.Span certDb 55803 55804 :=
  OptReplay.advanceRup certDb 55803 [(49287,157), (6166,205), (50217,512)] (by decide +kernel)
private theorem r55804 : OptReplay.Span certDb 55804 55805 :=
  OptReplay.advanceRup certDb 55804 [(22389,507), (37976,426), (53674,306), (52519,321), (55430,279), (47059,378), (7502,322), (7286,274), (55322,263), (690,259), (7267,512)] (by decide +kernel)
private theorem r55805 : OptReplay.Span certDb 55805 55806 :=
  OptReplay.advanceRup certDb 55805 [(1255,222), (49853,255), (1234,150), (53383,215), (1252,86), (50344,7), (49959,143), (1246,62), (45667,206), (1193,71), (49303,247), (47105,159), (917,199), (40422,167), (35944,103), (36463,15), (55804,257), (52670,320), (52532,327), (7319,322), (52662,270), (55737,512)] (by decide +kernel)
private theorem r55806 : OptReplay.Span certDb 55806 55807 :=
  OptReplay.advanceRup certDb 55806 [(1234,150), (53383,215), (1252,86), (50344,7), (1255,222), (49959,143), (55805,190), (53460,207), (44857,247), (863,239), (988,199), (923,159), (922,167), (1249,78), (45667,63), (1261,110), (1167,71), (24483,103), (55804,257), (21378,258), (41299,262), (53410,264), (52670,320), (52694,266), (29417,329), (52672,331), (7508,512)] (by decide +kernel)
private theorem r55807 : OptReplay.Span certDb 55807 55808 :=
  OptReplay.advanceRup certDb 55807 [(1234,150), (53383,215), (1252,86), (50344,7), (1255,222), (45662,127), (7366,140), (55806,118), (37002,79), (48725,239), (1249,206), (51345,110), (53705,191), (47013,63), (1246,512)] (by decide +kernel)
private theorem r55808 : OptReplay.Span certDb 55808 55809 :=
  OptReplay.advanceRup certDb 55808 [(1255,222), (55807,39), (1240,166), (922,191), (49854,207), (1246,62), (45667,512)] (by decide +kernel)
private theorem r55809 : OptReplay.Span certDb 55809 55810 :=
  OptReplay.advanceRup certDb 55809 [(1234,150), (53383,215), (1252,86), (55808,94), (1145,79), (51872,190), (1249,206), (53460,512)] (by decide +kernel)
private theorem r55810 : OptReplay.Span certDb 55810 55811 :=
  OptReplay.advanceRup certDb 55810 [(21378,258), (22389,507), (7508,328), (52720,265), (28524,305), (7360,270), (53440,378), (21379,306), (41271,310), (24480,355), (40781,315), (53583,512)] (by decide +kernel)
private theorem r55811 : OptReplay.Span certDb 55811 55812 :=
  OptReplay.advanceRup certDb 55811 [(28524,305), (32084,337), (21379,306), (49332,512)] (by decide +kernel)
private theorem r55812 : OptReplay.Span certDb 55812 55813 :=
  OptReplay.advanceRup certDb 55812 [(37338,379), (5161,267), (52726,265), (7460,512)] (by decide +kernel)
private theorem r55813 : OptReplay.Span certDb 55813 55814 :=
  OptReplay.advanceRup certDb 55813 [(7460,266), (7360,270), (53433,278), (755,512)] (by decide +kernel)
private theorem r55814 : OptReplay.Span certDb 55814 55815 :=
  OptReplay.advanceRup certDb 55814 [(53433,278), (3594,379), (682,327), (29148,323), (7319,512)] (by decide +kernel)
private theorem r55815 : OptReplay.Span certDb 55815 55816 :=
  OptReplay.advanceRup certDb 55815 [(21378,258), (45001,255), (22389,507), (51609,345), (55810,330), (55811,329), (7416,334), (55812,307), (55813,264), (55814,267), (7278,270), (22428,374), (40745,311), (52437,378), (40476,327), (49149,512)] (by decide +kernel)
private theorem r55816 : OptReplay.Span certDb 55816 55817 :=
  OptReplay.advanceRup certDb 55816 [(21378,258), (41299,262), (55815,321), (7502,322), (7409,326), (53430,266), (29148,378), (3489,371), (682,279), (52387,360), (7522,368), (53433,328), (49382,512)] (by decide +kernel)
private theorem r55817 : OptReplay.Span certDb 55817 55818 :=
  OptReplay.advanceRup certDb 55817 [(55785,265), (7360,270), (41704,382), (40476,375), (23820,319), (7342,370), (7315,314), (3490,512)] (by decide +kernel)
private theorem r55818 : OptReplay.Span certDb 55818 55819 :=
  OptReplay.advanceRup certDb 55818 [(36785,87), (1252,214), (52983,39), (1240,166), (36975,247), (52476,119), (49928,175), (1243,46), (52389,7), (54986,151), (46560,15), (22389,507), (37976,426), (53460,207), (922,223), (987,199), (1249,78), (45667,63), (50327,238), (50990,143), (53835,127), (24102,55), (7160,31), (7140,71), (5785,231), (55816,256), (53674,306), (52519,321), (47059,378), (7502,322), (7409,326), (49317,266), (55817,263), (7267,258), (37338,331), (35372,371), (49329,328), (34781,283), (52387,360), (3561,347), (7522,368), (38966,265), (41666,281), (24148,312), (4073,345), (16771,512)] (by decide +kernel)
private theorem r55819 : OptReplay.Span certDb 55819 55820 :=
  OptReplay.advanceRup certDb 55819 [(22389,507), (37976,426), (53674,306), (52519,321), (47059,378), (7502,322), (7409,326), (49317,266), (53451,335), (7324,330), (55782,377), (5161,259), (45762,355), (3481,371), (7443,382), (7267,262), (7342,374), (45477,270), (44410,310), (36122,512)] (by decide +kernel)
private theorem r55820 : OptReplay.Span certDb 55820 55821 :=
  OptReplay.advanceRup certDb 55820 [(7502,322), (53430,266), (29148,378), (3489,371), (3594,331), (52387,360), (7522,368), (7508,328), (49382,512)] (by decide +kernel)
private theorem r55821 : OptReplay.Span certDb 55821 55822 :=
  OptReplay.advanceRup certDb 55821 [(45001,255), (49928,175), (7399,238), (53606,267), (37735,323), (7278,270), (7319,326), (52486,383), (41704,512)] (by decide +kernel)
private theorem r55822 : OptReplay.Span certDb 55822 55823 :=
  OptReplay.advanceRup certDb 55822 [(55809,22), (22389,507), (46560,15), (36785,87), (1252,214), (45001,255), (49928,175), (54986,151), (52983,39), (1243,46), (1240,166), (52389,7), (36975,247), (52476,119), (24876,102), (55818,191), (1246,62), (41280,158), (7399,238), (1114,111), (39588,31), (45667,206), (36936,79), (19062,127), (34982,71), (46578,143), (857,199), (51346,223), (55819,257), (21378,258), (41299,262), (55820,320), (51609,345), (55810,330), (55811,329), (55812,307), (55821,379), (7345,382), (52515,327), (52486,271), (7319,322), (52662,512)] (by decide +kernel)
private theorem r55823 : OptReplay.Span certDb 55823 55824 :=
  OptReplay.advanceRup certDb 55823 [(7442,252), (55803,165), (49287,157), (44743,173), (54922,229), (51553,213), (14075,244), (5699,189), (55809,22), (55822,95), (55789,87), (1252,214), (52983,39), (37191,191), (1246,62), (42059,512)] (by decide +kernel)
private theorem r55824 : OptReplay.Span certDb 55824 55825 :=
  OptReplay.advanceRup certDb 55824 [(53812,141), (5676,245), (46210,512)] (by decide +kernel)
private theorem r55825 : OptReplay.Span certDb 55825 55826 :=
  OptReplay.advanceRup certDb 55825 [(7442,252), (54922,229), (55824,221), (887,137), (885,185), (842,241), (5896,161), (877,201), (5897,153), (5889,209), (53535,129), (14075,244), (55823,204), (5397,512)] (by decide +kernel)
private theorem r55826 : OptReplay.Span certDb 55826 55827 :=
  OptReplay.advanceRup certDb 55826 [(7408,196), (7442,252), (54922,229), (55824,221), (7426,216), (55803,165), (44743,173), (7390,168), (49287,157), (7430,224), (51553,213), (51629,3), (7567,482), (40574,411), (1260,106), (55825,233), (14067,204), (6163,189), (52999,133), (5692,245), (14075,208), (52265,201), (974,129), (6147,161), (6144,185), (6148,153), (846,241), (8648,137), (55788,86), (53429,95), (55792,119), (50344,7), (1255,222), (55789,23), (1264,246), (1234,150), (53444,143), (49303,207), (33310,191), (5604,199), (5610,159), (819,167), (1246,62), (1237,30), (1240,38), (1193,71), (1201,55), (45066,15), (37949,103), (55791,256), (52519,321), (53449,323), (7502,512)] (by decide +kernel)
private theorem r55827 : OptReplay.Span certDb 55827 55828 :=
  OptReplay.advanceRup certDb 55827 [(7442,252), (7408,196), (54922,229), (7430,224), (7528,408), (51629,3), (53454,91), (55824,221), (7426,216), (55826,176), (52514,245), (5994,209), (14075,512)] (by decide +kernel)
private theorem r55828 : OptReplay.Span certDb 55828 55829 :=
  OptReplay.advanceRup certDb 55828 [(7369,144), (55796,505), (7528,408), (19371,393), (7442,252), (55760,473), (23589,433), (1233,402), (46308,467), (46595,395), (31974,82), (7408,196), (54922,229), (7430,224), (55827,181), (7400,176), (53545,141), (52473,204), (7365,244), (5397,512)] (by decide +kernel)
private theorem r55829 : OptReplay.Span certDb 55829 55830 :=
  OptReplay.advanceRup certDb 55829 [(52519,321), (44064,377), (43827,265), (55430,279), (7502,322), (7443,382), (7360,270), (7286,274), (55502,263), (690,259), (7267,512)] (by decide +kernel)
private theorem r55830 : OptReplay.Span certDb 55830 55831 :=
  OptReplay.advanceRup certDb 55830 [(1255,222), (49853,255), (1234,150), (53383,215), (1252,86), (50344,7), (45662,127), (49959,143), (45667,206), (37145,79), (53705,191), (49303,247), (52657,239), (47105,159), (40422,167), (35944,103), (1240,38), (21520,15), (45453,47), (23917,71), (55829,257), (21378,258), (52532,327), (55820,320), (7319,322), (52662,270), (55737,512)] (by decide +kernel)
private theorem r55831 : OptReplay.Span certDb 55831 55832 :=
  OptReplay.advanceRup certDb 55831 [(1234,150), (53383,215), (1252,86), (49959,143), (1255,222), (50344,7), (49853,255), (55830,63), (1246,190), (55180,247), (46436,30), (53460,207), (863,239), (922,167), (923,159), (37949,103), (1249,78), (1261,110), (1240,38), (55829,257), (1167,71), (36434,119), (21378,258), (41299,262), (53410,264), (55820,320), (52694,266), (29417,329), (52672,331), (7508,512)] (by decide +kernel)
private theorem r55832 : OptReplay.Span certDb 55832 55833 :=
  OptReplay.advanceRup certDb 55832 [(1234,150), (53383,215), (1252,86), (55831,94), (1145,79), (51872,190), (1249,206), (53460,512)] (by decide +kernel)
private theorem r55833 : OptReplay.Span certDb 55833 55834 :=
  OptReplay.advanceRup certDb 55833 [(21378,258), (41299,262), (55820,320), (55815,512)] (by decide +kernel)
private theorem r55834 : OptReplay.Span certDb 55834 55835 :=
  OptReplay.advanceRup certDb 55834 [(49317,266), (35372,371), (49329,328), (52387,360), (37338,331), (34781,283), (3561,347), (7522,368), (38966,265), (41666,281), (24148,312), (4073,345), (16771,512)] (by decide +kernel)
private theorem r55835 : OptReplay.Span certDb 55835 55836 :=
  OptReplay.advanceRup certDb 55835 [(755,279), (55476,383), (13944,338), (7443,376), (52395,512)] (by decide +kernel)
private theorem r55836 : OptReplay.Span certDb 55836 55837 :=
  OptReplay.advanceRup certDb 55836 [(1252,214), (49928,175), (1243,46), (52389,7), (52983,39), (45001,255), (46560,15), (7393,168), (22389,507), (37976,426), (53460,207), (922,223), (1249,78), (50327,238), (50990,143), (53835,127), (24102,55), (7160,31), (7140,71), (5785,231), (55833,256), (53674,306), (52519,321), (47059,378), (7502,322), (55834,259), (7267,262), (52479,327), (55835,271), (50938,310), (7360,264), (55478,377), (25752,305), (738,297), (7443,382), (49305,328), (20215,368), (43673,279), (47665,295), (23625,375), (53878,512)] (by decide +kernel)
private theorem r55837 : OptReplay.Span certDb 55837 55838 :=
  OptReplay.advanceRup certDb 55837 [(49928,175), (45001,255), (7393,168), (22389,507), (37976,426), (53674,306), (52519,321), (47059,378), (55834,259), (7267,262), (55835,271), (50938,310), (7360,264), (55478,377), (738,297), (7443,382), (43673,279), (47665,295), (23625,375), (7439,368), (53878,512)] (by decide +kernel)
private theorem r55838 : OptReplay.Span certDb 55838 55839 :=
  OptReplay.advanceRup certDb 55838 [(55832,22), (22389,507), (37976,426), (46560,15), (36785,87), (1252,214), (45001,255), (49928,175), (54986,151), (52983,39), (1243,46), (1240,166), (52389,7), (36975,247), (52476,119), (55836,191), (1246,62), (41280,158), (7399,238), (39588,31), (45667,206), (36936,79), (49841,231), (19062,127), (26696,71), (46578,143), (857,199), (36840,223), (52518,327), (7319,322), (55837,257), (21378,258), (41299,262), (55820,320), (51609,345), (55810,330), (52662,270), (55811,329), (52486,383), (55812,307), (7345,378), (55821,512)] (by decide +kernel)
private theorem r55839 : OptReplay.Span certDb 55839 55840 :=
  OptReplay.advanceRup certDb 55839 [(52973,229), (44743,173), (51553,213), (837,165), (779,221), (5398,205), (5404,189), (5408,157), (55832,22), (55838,95), (55789,87), (1252,214), (52983,39), (37191,191), (1246,62), (42059,512)] (by decide +kernel)
private theorem r55840 : OptReplay.Span certDb 55840 55841 :=
  OptReplay.advanceRup certDb 55840 [(19371,393), (55796,505), (7442,252), (55760,473), (23589,433), (1233,402), (46595,395), (31974,82), (51629,3), (46308,467), (7567,482), (40574,411), (1260,106), (7369,144), (55828,192), (55065,209), (883,233), (997,129), (995,185), (7393,168), (6182,201), (6200,177), (6203,161), (7400,180), (48895,137), (52973,229), (7430,224), (5736,241), (6021,153), (55839,245), (7365,140), (14075,220), (53812,512)] (by decide +kernel)
private theorem r55841 : OptReplay.Span certDb 55841 55842 :=
  OptReplay.advanceRup certDb 55841 [(44743,173), (52973,229), (838,245), (5453,221), (7390,168), (7430,224), (14075,208), (55065,193), (49311,204), (7408,196), (6167,512)] (by decide +kernel)
private theorem r55842 : OptReplay.Span certDb 55842 55843 :=
  OptReplay.advanceRup certDb 55842 [(55065,193), (971,169), (7408,196), (7390,172), (5471,512)] (by decide +kernel)
private theorem r55843 : OptReplay.Span certDb 55843 55844 :=
  OptReplay.advanceRup certDb 55843 [(5450,221), (5403,245), (14075,512)] (by decide +kernel)
private theorem r55844 : OptReplay.Span certDb 55844 55845 :=
  OptReplay.advanceRup certDb 55844 [(55841,181), (7400,176), (53545,141), (55842,209), (55843,197), (7408,192), (50131,137), (40625,225), (34317,145), (7430,228), (778,245), (14022,232), (14075,220), (5918,169), (5429,205), (14052,512)] (by decide +kernel)
private theorem r55845 : OptReplay.Span certDb 55845 55846 :=
  OptReplay.advanceRup certDb 55845 [(45723,451), (45711,421), (41723,493), (352,429), (373,405), (368,413), (46217,477), (38382,509), (53427,437), (46235,469), (38374,485), (46013,460), (21492,453), (41729,444), (52922,500), (36387,115), (49053,123), (40549,491), (40544,459), (40550,499), (1260,106), (7567,482), (40574,411), (22389,507), (1236,26), (18505,99), (44369,19), (1233,402), (46595,395), (31974,82), (7541,474), (40493,75), (53457,34), (52457,11), (52485,67), (35170,59), (55560,464), (55759,481), (23589,433), (55760,473), (55796,505), (55795,249), (7442,252), (55802,488), (35117,449), (2064,497), (27702,401), (2434,385), (166,425), (47658,457), (19371,393), (55844,149), (7369,144), (55840,236), (55801,512)] (by decide +kernel)
private theorem r55846 : OptReplay.Span certDb 55846 55847 :=
  OptReplay.advanceRup certDb 55846 [(1233,402), (16462,394), (46595,512)] (by decide +kernel)
private theorem r55847 : OptReplay.Span certDb 55847 55848 :=
  OptReplay.advanceRup certDb 55847 [(36785,95), (55789,512)] (by decide +kernel)
private theorem r55848 : OptReplay.Span certDb 55848 55849 :=
  OptReplay.advanceRup certDb 55848 [(7532,388), (52922,492), (40406,413), (47352,405), (41698,476), (37934,509), (23575,461), (37493,485), (24597,469), (1248,74), (53392,395), (44096,115), (53391,499), (1263,512)] (by decide +kernel)
private theorem r55849 : OptReplay.Span certDb 55849 55850 :=
  OptReplay.advanceRup certDb 55849 [(23726,392), (2680,512)] (by decide +kernel)
private theorem r55850 : OptReplay.Span certDb 55850 55851 :=
  OptReplay.advanceRup certDb 55850 [(47012,213), (5694,205), (838,181), (7396,512)] (by decide +kernel)
private theorem r55851 : OptReplay.Span certDb 55851 55852 :=
  OptReplay.advanceRup certDb 55851 [(53425,141), (7396,212), (36353,189), (7353,132), (927,221), (54881,512)] (by decide +kernel)
private theorem r55852 : OptReplay.Span certDb 55852 55853 :=
  OptReplay.advanceRup certDb 55852 [(48709,3), (52553,75), (23356,512)] (by decide +kernel)
private theorem r55853 : OptReplay.Span certDb 55853 55854 :=
  OptReplay.advanceRup certDb 55853 [(1252,214), (40102,119), (36936,63), (49036,238), (1246,190), (49217,199), (37182,223), (36486,207), (45675,167), (55501,158), (51243,230), (49488,512)] (by decide +kernel)
private theorem r55854 : OptReplay.Span certDb 55854 55855 :=
  OptReplay.advanceRup certDb 55854 [(52475,247), (53415,141), (55847,87), (1252,214), (50447,151), (55853,79), (35810,39), (1249,206), (36840,223), (43689,126), (36355,111), (19062,63), (51367,191), (1246,512)] (by decide +kernel)
private theorem r55855 : OptReplay.Span certDb 55855 55856 :=
  OptReplay.advanceRup certDb 55855 [(26790,265), (32183,512)] (by decide +kernel)
private theorem r55856 : OptReplay.Span certDb 55856 55857 :=
  OptReplay.advanceRup certDb 55856 [(7391,174), (41270,206), (6162,512)] (by decide +kernel)
private theorem r55857 : OptReplay.Span certDb 55857 55858 :=
  OptReplay.advanceRup certDb 55857 [(50224,255), (917,223), (7425,512)] (by decide +kernel)
private theorem r55858 : OptReplay.Span certDb 55858 55859 :=
  OptReplay.advanceRup certDb 55858 [(1192,75), (52170,51), (13981,512)] (by decide +kernel)
private theorem r55859 : OptReplay.Span certDb 55859 55860 :=
  OptReplay.advanceRup certDb 55859 [(48709,19), (51629,512)] (by decide +kernel)
private theorem r55860 : OptReplay.Span certDb 55860 55861 :=
  OptReplay.advanceRup certDb 55860 [(7522,368), (41724,329), (497,305), (7508,456), (25078,512)] (by decide +kernel)
private theorem r55861 : OptReplay.Span certDb 55861 55862 :=
  OptReplay.advanceRup certDb 55861 [(19275,449), (7551,512)] (by decide +kernel)
private theorem r55862 : OptReplay.Span certDb 55862 55863 :=
  OptReplay.advanceRup certDb 55862 [(431,345), (42725,273), (7427,350), (7370,278), (4781,512)] (by decide +kernel)
private theorem r55863 : OptReplay.Span certDb 55863 55864 :=
  OptReplay.advanceRup certDb 55863 [(1109,111), (20166,127), (51621,512)] (by decide +kernel)
private theorem r55864 : OptReplay.Span certDb 55864 55865 :=
  OptReplay.advanceRup certDb 55864 [(3738,377), (37728,369), (48915,512)] (by decide +kernel)
private theorem r55865 : OptReplay.Span certDb 55865 55866 :=
  OptReplay.advanceRup certDb 55865 [(7470,402), (45530,394), (46595,512)] (by decide +kernel)
private theorem r55866 : OptReplay.Span certDb 55866 55867 :=
  OptReplay.advanceRup certDb 55866 [(3569,347), (24153,512)] (by decide +kernel)
private theorem r55867 : OptReplay.Span certDb 55867 55868 :=
  OptReplay.advanceRup certDb 55867 [(50049,58), (53255,512)] (by decide +kernel)
private theorem r55868 : OptReplay.Span certDb 55868 55869 :=
  OptReplay.advanceRup certDb 55868 [(34781,283), (7315,62), (6538,71), (50000,31), (54495,14), (7291,286), (1090,39), (36031,327), (38429,346), (7319,322), (3561,512)] (by decide +kernel)
private theorem r55869 : OptReplay.Span certDb 55869 55870 :=
  OptReplay.advanceRup certDb 55869 [(677,329), (7508,456), (22389,507), (34564,490), (100,403), (34647,466), (25311,443), (34957,451), (53994,465), (7502,448), (43360,305), (21391,424), (3073,401), (3066,441), (7470,272), (7500,312), (40113,512)] (by decide +kernel)
private theorem r55870 : OptReplay.Span certDb 55870 55871 :=
  OptReplay.advanceRup certDb 55870 [(24480,355), (7504,362), (424,339), (427,299), (7491,306), (35878,291), (48297,346), (22389,507), (34564,490), (100,403), (102,483), (25311,443), (35353,427), (34957,451), (40781,315), (31791,275), (677,329), (7508,456), (55869,320), (40797,353), (34474,313), (7518,480), (7500,440), (2652,401), (196,449), (2650,425), (7470,272), (36017,377), (44112,512)] (by decide +kernel)
private theorem r55871 : OptReplay.Span certDb 55871 55872 :=
  OptReplay.advanceRup certDb 55871 [(427,299), (7488,424), (54513,395), (7460,264), (22389,507), (424,339), (7491,306), (35878,291), (40781,315), (24480,355), (34915,257), (29417,329), (21386,416), (53902,441), (7508,456), (357,385), (2653,481), (7500,312), (3092,409), (21421,376), (7518,352), (3673,512)] (by decide +kernel)
private theorem r55872 : OptReplay.Span certDb 55872 55873 :=
  OptReplay.advanceRup certDb 55872 [(276,465), (3072,417), (44134,385), (1725,505), (3073,401), (53671,257), (21386,512)] (by decide +kernel)
private theorem r55873 : OptReplay.Span certDb 55873 55874 :=
  OptReplay.advanceRup certDb 55873 [(427,299), (7488,424), (50380,267), (35878,291), (40781,315), (24480,355), (48748,401), (21386,416), (53902,441), (25685,505), (44742,481), (7500,312), (51634,376), (7518,352), (33560,512)] (by decide +kernel)
private theorem r55874 : OptReplay.Span certDb 55874 55875 :=
  OptReplay.advanceRup certDb 55874 [(24480,355), (7504,362), (50380,267), (22389,507), (34564,490), (100,403), (25311,443), (54513,395), (102,483), (35353,427), (34957,451), (424,339), (427,299), (7491,306), (35878,291), (31791,275), (49447,371), (7460,264), (55870,297), (7488,424), (55871,321), (7502,448), (55872,457), (7508,328), (39847,305), (540,361), (55873,256), (24653,273), (48788,377), (24083,312), (7470,400), (23734,353), (50023,417), (7518,480), (21390,496), (37565,512)] (by decide +kernel)
private theorem r55875 : OptReplay.Span certDb 55875 55876 :=
  OptReplay.advanceRup certDb 55875 [(55874,392), (22389,507), (34564,490), (100,403), (102,483), (25311,443), (35353,427), (34957,451), (424,339), (427,299), (7491,306), (40781,315), (31791,275), (24480,355), (55870,297), (7488,424), (47083,457), (7508,328), (29417,321), (7502,448), (3138,441), (2663,481), (3149,401), (7500,312), (7518,352), (7470,272), (4111,369), (39272,336), (23736,512)] (by decide +kernel)
private theorem r55876 : OptReplay.Span certDb 55876 55877 :=
  OptReplay.advanceRup certDb 55876 [(3138,441), (2663,481), (3149,401), (7500,312), (7518,352), (7470,272), (33560,377), (4111,369), (23594,289), (39272,336), (31128,512)] (by decide +kernel)
private theorem r55877 : OptReplay.Span certDb 55877 55878 :=
  OptReplay.advanceRup certDb 55877 [(7488,424), (42620,417), (47083,457), (7508,328), (55876,449), (7502,320), (38954,497), (34915,257), (28524,305), (574,353), (21390,512)] (by decide +kernel)
private theorem r55878 : OptReplay.Span certDb 55878 55879 :=
  OptReplay.advanceRup certDb 55878 [(7508,328), (34309,408), (23444,280), (369,401), (5193,273), (7470,512)] (by decide +kernel)
private theorem r55879 : OptReplay.Span certDb 55879 55880 :=
  OptReplay.advanceRup certDb 55879 [(33575,313), (23444,280), (7500,440), (5193,273), (3086,401), (7470,512)] (by decide +kernel)
private theorem r55880 : OptReplay.Span certDb 55880 55881 :=
  OptReplay.advanceRup certDb 55880 [(34892,257), (22389,507), (7470,272), (22416,305), (3725,377), (692,313), (53901,464), (25077,433), (21388,480), (2087,497), (21408,280), (21390,352), (23889,512)] (by decide +kernel)
private theorem r55881 : OptReplay.Span certDb 55881 55882 :=
  OptReplay.advanceRup certDb 55881 [(54513,395), (55878,456), (40738,409), (47083,425), (242,473), (55879,329), (53896,417), (55880,400), (3079,449), (3086,441), (7551,512)] (by decide +kernel)
private theorem r55882 : OptReplay.Span certDb 55882 55883 :=
  OptReplay.advanceRup certDb 55882 [(47083,425), (3079,401), (3068,441), (24984,465), (7470,272), (7500,312), (5283,257), (443,377), (22779,328), (44602,512)] (by decide +kernel)
private theorem r55883 : OptReplay.Span certDb 55883 55884 :=
  OptReplay.advanceRup certDb 55883 [(50453,257), (443,377), (44602,512)] (by decide +kernel)
private theorem r55884 : OptReplay.Span certDb 55884 55885 :=
  OptReplay.advanceRup certDb 55884 [(24055,305), (656,337), (424,339), (427,299), (7491,306), (40781,315), (31791,275), (34781,283), (7470,272), (50453,257), (55883,313), (7500,440), (3140,409), (3142,385), (2147,497), (38552,344), (21408,432), (25783,504), (46932,377), (1683,481), (1713,465), (45486,512)] (by decide +kernel)
private theorem r55885 : OptReplay.Span certDb 55885 55886 :=
  OptReplay.advanceRup certDb 55885 [(22389,507), (34564,490), (100,403), (25311,443), (54513,395), (102,483), (38358,475), (35353,427), (34957,451), (424,339), (427,299), (7491,306), (35878,291), (40781,315), (31791,275), (49447,371), (24480,355), (34781,283), (55874,392), (55875,265), (55877,296), (55881,321), (7502,448), (55882,457), (7508,328), (24982,281), (55884,400), (2666,481), (53907,257), (312,441), (369,409), (42311,313), (7500,512)] (by decide +kernel)
private theorem r55886 : OptReplay.Span certDb 55886 55887 :=
  OptReplay.advanceRup certDb 55886 [(242,473), (7500,440), (14110,416), (3085,512)] (by decide +kernel)
private theorem r55887 : OptReplay.Span certDb 55887 55888 :=
  OptReplay.advanceRup certDb 55887 [(26669,367), (36025,327), (13985,512)] (by decide +kernel)
private theorem r55888 : OptReplay.Span certDb 55888 55889 :=
  OptReplay.advanceRup certDb 55888 [(1246,188), (39406,213), (41317,512)] (by decide +kernel)
private theorem r55889 : OptReplay.Span certDb 55889 55890 :=
  OptReplay.advanceRup certDb 55889 [(38064,75), (1209,59), (41455,500), (41452,443), (54500,466), (1245,444), (34512,490), (37866,477), (51152,512)] (by decide +kernel)
private theorem r55890 : OptReplay.Span certDb 55890 55891 :=
  OptReplay.advanceRup certDb 55890 [(46590,327), (3747,367), (13985,512)] (by decide +kernel)
private theorem r55891 : OptReplay.Span certDb 55891 55892 :=
  OptReplay.advanceRup certDb 55891 [(1095,51), (38424,27), (37349,512)] (by decide +kernel)
private theorem r55892 : OptReplay.Span certDb 55892 55893 :=
  OptReplay.advanceRup certDb 55892 [(45006,359), (460,279), (48210,512)] (by decide +kernel)
private theorem r55893 : OptReplay.Span certDb 55893 55894 :=
  OptReplay.advanceRup certDb 55893 [(974,145), (39271,185), (7371,512)] (by decide +kernel)
private theorem r55894 : OptReplay.Span certDb 55894 55895 :=
  OptReplay.advanceRup certDb 55894 [(7371,184), (41290,192), (882,512)] (by decide +kernel)
private theorem r55895 : OptReplay.Span certDb 55895 55896 :=
  OptReplay.advanceRup certDb 55895 [(31210,345), (31225,289), (52263,273), (52186,369), (14049,512)] (by decide +kernel)
private theorem r55896 : OptReplay.Span certDb 55896 55897 :=
  OptReplay.advanceRup certDb 55896 [(47642,217), (7435,238), (7427,222), (5802,512)] (by decide +kernel)
private theorem r55897 : OptReplay.Span certDb 55897 55898 :=
  OptReplay.advanceRup certDb 55897 [(54834,206), (888,512)] (by decide +kernel)
private theorem r55898 : OptReplay.Span certDb 55898 55899 :=
  OptReplay.advanceRup certDb 55898 [(1009,189), (49343,237), (43539,78), (6069,197), (5683,245), (52026,512)] (by decide +kernel)
private theorem r55899 : OptReplay.Span certDb 55899 55900 :=
  OptReplay.advanceRup certDb 55899 [(1264,118), (43580,63), (25642,71), (8898,512)] (by decide +kernel)
private theorem r55900 : OptReplay.Span certDb 55900 55901 :=
  OptReplay.advanceRup certDb 55900 [(51163,83), (45702,91), (49159,512)] (by decide +kernel)
private theorem r55901 : OptReplay.Span certDb 55901 55902 :=
  OptReplay.advanceRup certDb 55901 [(50129,508), (21,512)] (by decide +kernel)
private theorem r55902 : OptReplay.Span certDb 55902 55903 :=
  OptReplay.advanceRup certDb 55902 [(1711,505), (50359,385), (14006,512)] (by decide +kernel)
private theorem r55903 : OptReplay.Span certDb 55903 55904 :=
  OptReplay.advanceRup certDb 55903 [(43546,429), (31451,421), (7380,416), (55902,457), (14052,432), (346,401), (53461,481), (2972,385), (52267,504), (46537,393), (34685,449), (24844,512)] (by decide +kernel)
private theorem r55904 : OptReplay.Span certDb 55904 55905 :=
  OptReplay.advanceRup certDb 55904 [(53551,141), (7419,464), (55903,397), (7359,392), (371,385), (1723,505), (14006,512)] (by decide +kernel)
private theorem r55905 : OptReplay.Span certDb 55905 55906 :=
  OptReplay.advanceRup certDb 55905 [(1715,449), (56,497), (1723,393), (7408,452), (7438,500), (7359,396), (21492,508), (42928,512)] (by decide +kernel)
private theorem r55906 : OptReplay.Span certDb 55906 55907 :=
  OptReplay.advanceRup certDb 55906 [(48543,244), (779,512)] (by decide +kernel)
private theorem r55907 : OptReplay.Span certDb 55907 55908 :=
  OptReplay.advanceRup certDb 55907 [(196,481), (24984,465), (3076,417), (2140,497), (7380,420), (26698,385), (52048,453), (14004,512)] (by decide +kernel)
private theorem r55908 : OptReplay.Span certDb 55908 55909 :=
  OptReplay.advanceRup certDb 55908 [(834,141), (5703,165), (7359,392), (7380,416), (1721,512)] (by decide +kernel)
private theorem r55909 : OptReplay.Span certDb 55909 55910 :=
  OptReplay.advanceRup certDb 55909 [(56,497), (1721,417), (7438,500), (7380,420), (1950,512)] (by decide +kernel)
private theorem r55910 : OptReplay.Span certDb 55910 55911 :=
  OptReplay.advanceRup certDb 55910 [(1245,58), (54513,395), (27415,427), (21380,418), (47722,483), (47726,99), (1257,512)] (by decide +kernel)
private theorem r55911 : OptReplay.Span certDb 55911 55912 :=
  OptReplay.advanceRup certDb 55911 [(43577,247), (36486,239), (43544,157), (5859,237), (1237,30), (1261,110), (37795,103), (48814,7), (48494,512)] (by decide +kernel)
private theorem r55912 : OptReplay.Span certDb 55912 55913 :=
  OptReplay.advanceRup certDb 55912 [(43577,247), (36486,239), (40418,175), (45690,223), (46185,79), (36429,39), (1240,164), (55714,181), (935,141), (933,189), (52069,133), (55911,149), (51879,156), (54308,229), (6073,173), (929,205), (36562,197), (48517,244), (7396,212), (832,512)] (by decide +kernel)
private theorem r55913 : OptReplay.Span certDb 55913 55914 :=
  OptReplay.advanceRup certDb 55913 [(47083,457), (34935,433), (14052,512)] (by decide +kernel)
private theorem r55914 : OptReplay.Span certDb 55914 55915 :=
  OptReplay.advanceRup certDb 55914 [(55913,393), (14052,432), (40719,505), (23748,385), (14006,512)] (by decide +kernel)
private theorem r55915 : OptReplay.Span certDb 55915 55916 :=
  OptReplay.advanceRup certDb 55915 [(1681,505), (34896,385), (14006,512)] (by decide +kernel)
private theorem r55916 : OptReplay.Span certDb 55916 55917 :=
  OptReplay.advanceRup certDb 55916 [(42167,205), (1008,189), (54987,244), (7413,236), (5655,512)] (by decide +kernel)
private theorem r55917 : OptReplay.Span certDb 55917 55918 :=
  OptReplay.advanceRup certDb 55917 [(43544,157), (1237,30), (1148,79), (32550,63), (47012,213), (43577,247), (36486,239), (45690,223), (40418,175), (52054,255), (41292,142), (7425,214), (49959,151), (55912,221), (52466,245), (1264,118), (7424,252), (34619,87), (48405,55), (47637,39), (6477,111), (6500,103), (51494,512)] (by decide +kernel)
private theorem r55918 : OptReplay.Span certDb 55918 55919 :=
  OptReplay.advanceRup certDb 55918 [(47012,213), (43577,247), (36486,239), (55917,166), (6101,215), (51901,245), (1252,86), (1264,118), (34619,512)] (by decide +kernel)
private theorem r55919 : OptReplay.Span certDb 55919 55920 :=
  OptReplay.advanceRup certDb 55919 [(47012,213), (43577,247), (48324,199), (36486,239), (40418,175), (6101,215), (40422,254), (5948,231), (41285,150), (1252,86), (40538,7), (40516,30), (39454,39), (51652,245), (39539,118), (49642,63), (29251,55), (37949,103), (40486,111), (40532,165), (41100,237), (1261,512)] (by decide +kernel)
private theorem r55920 : OptReplay.Span certDb 55920 55921 :=
  OptReplay.advanceRup certDb 55920 [(40738,409), (1712,465), (1682,481), (1624,497), (7419,468), (7438,500), (26698,385), (41778,405), (55907,449), (14004,452), (38893,433), (36692,445), (14030,512)] (by decide +kernel)
private theorem r55921 : OptReplay.Span certDb 55921 55922 :=
  OptReplay.advanceRup certDb 55921 [(27384,467), (46540,512)] (by decide +kernel)
private theorem r55922 : OptReplay.Span certDb 55922 55923 :=
  OptReplay.advanceRup certDb 55922 [(40393,207), (49275,512)] (by decide +kernel)
private theorem r55923 : OptReplay.Span certDb 55923 55924 :=
  OptReplay.advanceRup certDb 55923 [(6623,99), (44219,512)] (by decide +kernel)
private theorem r55924 : OptReplay.Span certDb 55924 55925 :=
  OptReplay.advanceRup certDb 55924 [(6426,19), (44651,512)] (by decide +kernel)
private theorem r55925 : OptReplay.Span certDb 55925 55926 :=
  OptReplay.advanceRup certDb 55925 [(6359,115), (52235,512)] (by decide +kernel)
private theorem r55926 : OptReplay.Span certDb 55926 55927 :=
  OptReplay.advanceRup certDb 55926 [(6427,19), (44651,512)] (by decide +kernel)
private theorem r55927 : OptReplay.Span certDb 55927 55928 :=
  OptReplay.advanceRup certDb 55927 [(19685,90), (48414,512)] (by decide +kernel)
private theorem r55928 : OptReplay.Span certDb 55928 55929 :=
  OptReplay.advanceRup certDb 55928 [(20064,452), (31448,512)] (by decide +kernel)
private theorem r55929 : OptReplay.Span certDb 55929 55930 :=
  OptReplay.advanceRup certDb 55929 [(2357,491), (46308,512)] (by decide +kernel)
private theorem r55930 : OptReplay.Span certDb 55930 55931 :=
  OptReplay.advanceRup certDb 55930 [(19930,404), (41778,512)] (by decide +kernel)
private theorem r55931 : OptReplay.Span certDb 55931 55932 :=
  OptReplay.advanceRup certDb 55931 [(2016,403), (37179,512)] (by decide +kernel)
private theorem r55932 : OptReplay.Span certDb 55932 55933 :=
  OptReplay.advanceRup certDb 55932 [(23511,482), (32168,512)] (by decide +kernel)
private theorem r55933 : OptReplay.Span certDb 55933 55934 :=
  OptReplay.advanceRup certDb 55933 [(2338,483), (41460,512)] (by decide +kernel)
private theorem r55934 : OptReplay.Span certDb 55934 55935 :=
  OptReplay.advanceRup certDb 55934 [(4700,353), (37773,512)] (by decide +kernel)
private theorem r55935 : OptReplay.Span certDb 55935 55936 :=
  OptReplay.advanceRup certDb 55935 [(5833,229), (53812,512)] (by decide +kernel)
private theorem r55936 : OptReplay.Span certDb 55936 55937 :=
  OptReplay.advanceRup certDb 55936 [(5417,237), (51553,512)] (by decide +kernel)
private theorem r55937 : OptReplay.Span certDb 55937 55938 :=
  OptReplay.advanceRup certDb 55937 [(5337,167), (52054,512)] (by decide +kernel)
private theorem r55938 : OptReplay.Span certDb 55938 55939 :=
  OptReplay.advanceRup certDb 55938 [(6111,215), (48823,512)] (by decide +kernel)
private theorem r55939 : OptReplay.Span certDb 55939 55940 :=
  OptReplay.advanceRup certDb 55939 [(5953,151), (55897,512)] (by decide +kernel)
private theorem r55940 : OptReplay.Span certDb 55940 55941 :=
  OptReplay.advanceRup certDb 55940 [(6966,99), (44219,512)] (by decide +kernel)
private theorem r55941 : OptReplay.Span certDb 55941 55942 :=
  OptReplay.advanceRup certDb 55941 [(6325,63), (37983,512)] (by decide +kernel)
private theorem r55942 : OptReplay.Span certDb 55942 55943 :=
  OptReplay.advanceRup certDb 55942 [(7020,91), (42777,512)] (by decide +kernel)
private theorem r55943 : OptReplay.Span certDb 55943 55944 :=
  OptReplay.advanceRup certDb 55943 [(20166,38), (49464,512)] (by decide +kernel)
private theorem r55944 : OptReplay.Span certDb 55944 55945 :=
  OptReplay.advanceRup certDb 55944 [(2362,427), (27317,512)] (by decide +kernel)
private theorem r55945 : OptReplay.Span certDb 55945 55946 :=
  OptReplay.advanceRup certDb 55945 [(23571,90), (35316,512)] (by decide +kernel)
private theorem r55946 : OptReplay.Span certDb 55946 55947 :=
  OptReplay.advanceRup certDb 55946 [(3164,445), (46743,512)] (by decide +kernel)
private theorem r55947 : OptReplay.Span certDb 55947 55948 :=
  OptReplay.advanceRup certDb 55947 [(1927,501), (47352,512)] (by decide +kernel)
private theorem r55948 : OptReplay.Span certDb 55948 55949 :=
  OptReplay.advanceRup certDb 55948 [(18944,508), (49051,512)] (by decide +kernel)
private theorem r55949 : OptReplay.Span certDb 55949 55950 :=
  OptReplay.advanceRup certDb 55949 [(19517,402), (37351,512)] (by decide +kernel)
private theorem r55950 : OptReplay.Span certDb 55950 55951 :=
  OptReplay.advanceRup certDb 55950 [(21712,508), (31448,512)] (by decide +kernel)
private theorem r55951 : OptReplay.Span certDb 55951 55952 :=
  OptReplay.advanceRup certDb 55951 [(22088,102), (49480,512)] (by decide +kernel)
private theorem r55952 : OptReplay.Span certDb 55952 55953 :=
  OptReplay.advanceRup certDb 55952 [(22430,476), (55947,512)] (by decide +kernel)
private theorem r55953 : OptReplay.Span certDb 55953 55954 :=
  OptReplay.advanceRup certDb 55953 [(22364,427), (27317,512)] (by decide +kernel)
private theorem r55954 : OptReplay.Span certDb 55954 55955 :=
  OptReplay.advanceRup certDb 55954 [(23643,436), (53424,512)] (by decide +kernel)
private theorem r55955 : OptReplay.Span certDb 55955 55956 :=
  OptReplay.advanceRup certDb 55955 [(23356,74), (50041,512)] (by decide +kernel)
private theorem r55956 : OptReplay.Span certDb 55956 55957 :=
  OptReplay.advanceRup certDb 55956 [(24405,46), (1217,512)] (by decide +kernel)
private theorem r55957 : OptReplay.Span certDb 55957 55958 :=
  OptReplay.advanceRup certDb 55957 [(42776,468), (41778,512)] (by decide +kernel)
private theorem r55958 : OptReplay.Span certDb 55958 55959 :=
  OptReplay.advanceRup certDb 55958 [(24257,90), (46480,512)] (by decide +kernel)
private theorem r55959 : OptReplay.Span certDb 55959 55960 :=
  OptReplay.advanceRup certDb 55959 [(24249,90), (46480,512)] (by decide +kernel)
private theorem r55960 : OptReplay.Span certDb 55960 55961 :=
  OptReplay.advanceRup certDb 55960 [(24093,346), (480,512)] (by decide +kernel)
private theorem r55961 : OptReplay.Span certDb 55961 55962 :=
  OptReplay.advanceRup certDb 55961 [(24108,38), (55941,512)] (by decide +kernel)
private theorem r55962 : OptReplay.Span certDb 55962 55963 :=
  OptReplay.advanceRup certDb 55962 [(24320,388), (45711,512)] (by decide +kernel)
private theorem r55963 : OptReplay.Span certDb 55963 55964 :=
  OptReplay.advanceRup certDb 55963 [(26752,326), (505,512)] (by decide +kernel)
private theorem r55964 : OptReplay.Span certDb 55964 55965 :=
  OptReplay.advanceRup certDb 55964 [(31959,372), (462,512)] (by decide +kernel)
private theorem r55965 : OptReplay.Span certDb 55965 55966 :=
  OptReplay.advanceRup certDb 55965 [(26476,14), (46560,512)] (by decide +kernel)
private theorem r55966 : OptReplay.Span certDb 55966 55967 :=
  OptReplay.advanceRup certDb 55966 [(25963,506), (38362,512)] (by decide +kernel)
private theorem r55967 : OptReplay.Span certDb 55967 55968 :=
  OptReplay.advanceRup certDb 55967 [(25385,95), (55789,512)] (by decide +kernel)
private theorem r55968 : OptReplay.Span certDb 55968 55969 :=
  OptReplay.advanceRup certDb 55968 [(25903,476), (218,512)] (by decide +kernel)
private theorem r55969 : OptReplay.Span certDb 55969 55970 :=
  OptReplay.advanceRup certDb 55969 [(26203,122), (35071,512)] (by decide +kernel)
private theorem r55970 : OptReplay.Span certDb 55970 55971 :=
  OptReplay.advanceRup certDb 55970 [(25759,264), (35131,512)] (by decide +kernel)
private theorem r55971 : OptReplay.Span certDb 55971 55972 :=
  OptReplay.advanceRup certDb 55971 [(25378,376), (41975,512)] (by decide +kernel)
private theorem r55972 : OptReplay.Span certDb 55972 55973 :=
  OptReplay.advanceRup certDb 55972 [(25786,304), (31210,512)] (by decide +kernel)
private theorem r55973 : OptReplay.Span certDb 55973 55974 :=
  OptReplay.advanceRup certDb 55973 [(27576,508), (27583,512)] (by decide +kernel)
private theorem r55974 : OptReplay.Span certDb 55974 55975 :=
  OptReplay.advanceRup certDb 55974 [(26824,320), (32268,512)] (by decide +kernel)
private theorem r55975 : OptReplay.Span certDb 55975 55976 :=
  OptReplay.advanceRup certDb 55975 [(28465,468), (21,512)] (by decide +kernel)
private theorem r55976 : OptReplay.Span certDb 55976 55977 :=
  OptReplay.advanceRup certDb 55976 [(28355,372), (469,512)] (by decide +kernel)
private theorem r55977 : OptReplay.Span certDb 55977 55978 :=
  OptReplay.advanceRup certDb 55977 [(28726,502), (38479,512)] (by decide +kernel)
private theorem r55978 : OptReplay.Span certDb 55978 55979 :=
  OptReplay.advanceRup certDb 55978 [(27862,444), (321,512)] (by decide +kernel)
private theorem r55979 : OptReplay.Span certDb 55979 55980 :=
  OptReplay.advanceRup certDb 55979 [(28524,256), (42072,512)] (by decide +kernel)
private theorem r55980 : OptReplay.Span certDb 55980 55981 :=
  OptReplay.advanceRup certDb 55980 [(28567,262), (631,512)] (by decide +kernel)
private theorem r55981 : OptReplay.Span certDb 55981 55982 :=
  OptReplay.advanceRup certDb 55981 [(28458,74), (1192,512)] (by decide +kernel)
private theorem r55982 : OptReplay.Span certDb 55982 55983 :=
  OptReplay.advanceRup certDb 55982 [(29560,376), (30923,512)] (by decide +kernel)
private theorem r55983 : OptReplay.Span certDb 55983 55984 :=
  OptReplay.advanceRup certDb 55983 [(29511,328), (618,512)] (by decide +kernel)
private theorem r55984 : OptReplay.Span certDb 55984 55985 :=
  OptReplay.advanceRup certDb 55984 [(30317,70), (52779,512)] (by decide +kernel)
private theorem r55985 : OptReplay.Span certDb 55985 55986 :=
  OptReplay.advanceRup certDb 55985 [(31792,54), (42005,512)] (by decide +kernel)
private theorem r55986 : OptReplay.Span certDb 55986 55987 :=
  OptReplay.advanceRup certDb 55986 [(31957,276), (462,512)] (by decide +kernel)
private theorem r55987 : OptReplay.Span certDb 55987 55988 :=
  OptReplay.advanceRup certDb 55987 [(31613,58), (1070,512)] (by decide +kernel)
private theorem r55988 : OptReplay.Span certDb 55988 55989 :=
  OptReplay.advanceRup certDb 55988 [(32161,266), (751,512)] (by decide +kernel)
private theorem r55989 : OptReplay.Span certDb 55989 55990 :=
  OptReplay.advanceRup certDb 55989 [(32537,70), (26696,512)] (by decide +kernel)
private theorem r55990 : OptReplay.Span certDb 55990 55991 :=
  OptReplay.advanceRup certDb 55990 [(32266,30), (34831,512)] (by decide +kernel)
private theorem r55991 : OptReplay.Span certDb 55991 55992 :=
  OptReplay.advanceRup certDb 55991 [(32652,338), (31857,512)] (by decide +kernel)
private theorem r55992 : OptReplay.Span certDb 55992 55993 :=
  OptReplay.advanceRup certDb 55992 [(32596,258), (751,512)] (by decide +kernel)
private theorem r55993 : OptReplay.Span certDb 55993 55994 :=
  OptReplay.advanceRup certDb 55993 [(33532,30), (33537,512)] (by decide +kernel)
private theorem r55994 : OptReplay.Span certDb 55994 55995 :=
  OptReplay.advanceRup certDb 55994 [(32760,403), (37179,512)] (by decide +kernel)
private theorem r55995 : OptReplay.Span certDb 55995 55996 :=
  OptReplay.advanceRup certDb 55995 [(46570,508), (51966,512)] (by decide +kernel)
private theorem r55996 : OptReplay.Span certDb 55996 55997 :=
  OptReplay.advanceRup certDb 55996 [(32730,336), (616,512)] (by decide +kernel)
private theorem r55997 : OptReplay.Span certDb 55997 55998 :=
  OptReplay.advanceRup certDb 55997 [(33310,206), (43577,512)] (by decide +kernel)
private theorem r55998 : OptReplay.Span certDb 55998 55999 :=
  OptReplay.advanceRup certDb 55998 [(33377,62), (51604,512)] (by decide +kernel)
private theorem r55999 : OptReplay.Span certDb 55999 56000 :=
  OptReplay.advanceRup certDb 55999 [(34620,30), (34831,512)] (by decide +kernel)
private theorem r56000 : OptReplay.Span certDb 56000 56001 :=
  OptReplay.advanceRup certDb 56000 [(33357,206), (45880,512)] (by decide +kernel)
private theorem r56001 : OptReplay.Span certDb 56001 56002 :=
  OptReplay.advanceRup certDb 56001 [(33090,246), (43577,512)] (by decide +kernel)
private theorem r56002 : OptReplay.Span certDb 56002 56003 :=
  OptReplay.advanceRup certDb 56002 [(45690,246), (43577,512)] (by decide +kernel)
private theorem r56003 : OptReplay.Span certDb 56003 56004 :=
  OptReplay.advanceRup certDb 56003 [(34114,213), (52968,512)] (by decide +kernel)
private theorem r56004 : OptReplay.Span certDb 56004 56005 :=
  OptReplay.advanceRup certDb 56004 [(33863,190), (56002,512)] (by decide +kernel)
private theorem r56005 : OptReplay.Span certDb 56005 56006 :=
  OptReplay.advanceRup certDb 56005 [(33950,30), (34831,512)] (by decide +kernel)
private theorem r56006 : OptReplay.Span certDb 56006 56007 :=
  OptReplay.advanceRup certDb 56006 [(34122,30), (33951,512)] (by decide +kernel)
private theorem r56007 : OptReplay.Span certDb 56007 56008 :=
  OptReplay.advanceRup certDb 56007 [(34509,59), (48746,512)] (by decide +kernel)
private theorem r56008 : OptReplay.Span certDb 56008 56009 :=
  OptReplay.advanceRup certDb 56008 [(35789,26), (49107,512)] (by decide +kernel)
private theorem r56009 : OptReplay.Span certDb 56009 56010 :=
  OptReplay.advanceRup certDb 56009 [(34980,106), (19885,512)] (by decide +kernel)
private theorem r56010 : OptReplay.Span certDb 56010 56011 :=
  OptReplay.advanceRup certDb 56010 [(35067,90), (1099,512)] (by decide +kernel)
private theorem r56011 : OptReplay.Span certDb 56011 56012 :=
  OptReplay.advanceRup certDb 56011 [(39024,508), (24,512)] (by decide +kernel)
private theorem r56012 : OptReplay.Span certDb 56012 56013 :=
  OptReplay.advanceRup certDb 56012 [(36433,436), (37763,512)] (by decide +kernel)
private theorem r56013 : OptReplay.Span certDb 56013 56014 :=
  OptReplay.advanceRup certDb 56013 [(36018,500), (55995,512)] (by decide +kernel)
private theorem r56014 : OptReplay.Span certDb 56014 56015 :=
  OptReplay.advanceRup certDb 56014 [(37932,461), (55952,512)] (by decide +kernel)
private theorem r56015 : OptReplay.Span certDb 56015 56016 :=
  OptReplay.advanceRup certDb 56015 [(34712,500), (98,512)] (by decide +kernel)
private theorem r56016 : OptReplay.Span certDb 56016 56017 :=
  OptReplay.advanceRup certDb 56016 [(49762,500), (86,512)] (by decide +kernel)
private theorem r56017 : OptReplay.Span certDb 56017 56018 :=
  OptReplay.advanceRup certDb 56017 [(53811,229), (53812,512)] (by decide +kernel)
private theorem r56018 : OptReplay.Span certDb 56018 56019 :=
  OptReplay.advanceRup certDb 56018 [(36486,246), (43577,512)] (by decide +kernel)
private theorem r56019 : OptReplay.Span certDb 56019 56020 :=
  OptReplay.advanceRup certDb 56019 [(47832,262), (682,512)] (by decide +kernel)
private theorem r56020 : OptReplay.Span certDb 56020 56021 :=
  OptReplay.advanceRup certDb 56020 [(34722,118), (1045,512)] (by decide +kernel)
private theorem r56021 : OptReplay.Span certDb 56021 56022 :=
  OptReplay.advanceRup certDb 56021 [(35483,118), (37002,512)] (by decide +kernel)
private theorem r56022 : OptReplay.Span certDb 56022 56023 :=
  OptReplay.advanceRup certDb 56022 [(36034,95), (55789,512)] (by decide +kernel)
private theorem r56023 : OptReplay.Span certDb 56023 56024 :=
  OptReplay.advanceRup certDb 56023 [(35447,62), (1114,512)] (by decide +kernel)
private theorem r56024 : OptReplay.Span certDb 56024 56025 :=
  OptReplay.advanceRup certDb 56024 [(38034,54), (42093,512)] (by decide +kernel)
private theorem r56025 : OptReplay.Span certDb 56025 56026 :=
  OptReplay.advanceRup certDb 56025 [(34739,126), (1051,512)] (by decide +kernel)
private theorem r56026 : OptReplay.Span certDb 56026 56027 :=
  OptReplay.advanceRup certDb 56026 [(50415,314), (612,512)] (by decide +kernel)
private theorem r56027 : OptReplay.Span certDb 56027 56028 :=
  OptReplay.advanceRup certDb 56027 [(35060,404), (41778,512)] (by decide +kernel)
private theorem r56028 : OptReplay.Span certDb 56028 56029 :=
  OptReplay.advanceRup certDb 56028 [(38434,502), (71,512)] (by decide +kernel)
private theorem r56029 : OptReplay.Span certDb 56029 56030 :=
  OptReplay.advanceRup certDb 56029 [(38690,18), (48709,512)] (by decide +kernel)
private theorem r56030 : OptReplay.Span certDb 56030 56031 :=
  OptReplay.advanceRup certDb 56030 [(37792,6), (1135,512)] (by decide +kernel)
private theorem r56031 : OptReplay.Span certDb 56031 56032 :=
  OptReplay.advanceRup certDb 56031 [(37949,6), (1135,512)] (by decide +kernel)
private theorem r56032 : OptReplay.Span certDb 56032 56033 :=
  OptReplay.advanceRup certDb 56032 [(37782,14), (48146,512)] (by decide +kernel)
private theorem r56033 : OptReplay.Span certDb 56033 56034 :=
  OptReplay.advanceRup certDb 56033 [(38291,118), (47637,512)] (by decide +kernel)
private theorem r56034 : OptReplay.Span certDb 56034 56035 :=
  OptReplay.advanceRup certDb 56034 [(37521,256), (582,512)] (by decide +kernel)
private theorem r56035 : OptReplay.Span certDb 56035 56036 :=
  OptReplay.advanceRup certDb 56035 [(37433,230), (50006,512)] (by decide +kernel)
private theorem r56036 : OptReplay.Span certDb 56036 56037 :=
  OptReplay.advanceRup certDb 56036 [(38480,350), (384,512)] (by decide +kernel)
private theorem r56037 : OptReplay.Span certDb 56037 56038 :=
  OptReplay.advanceRup certDb 56037 [(37136,262), (383,512)] (by decide +kernel)
private theorem r56038 : OptReplay.Span certDb 56038 56039 :=
  OptReplay.advanceRup certDb 56038 [(37954,102), (20463,512)] (by decide +kernel)
private theorem r56039 : OptReplay.Span certDb 56039 56040 :=
  OptReplay.advanceRup certDb 56039 [(38509,119), (49955,512)] (by decide +kernel)
private theorem r56040 : OptReplay.Span certDb 56040 56041 :=
  OptReplay.advanceRup certDb 56040 [(37210,114), (1099,512)] (by decide +kernel)
private theorem r56041 : OptReplay.Span certDb 56041 56042 :=
  OptReplay.advanceRup certDb 56041 [(36984,22), (48139,512)] (by decide +kernel)
private theorem r56042 : OptReplay.Span certDb 56042 56043 :=
  OptReplay.advanceRup certDb 56042 [(37900,94), (46560,512)] (by decide +kernel)
private theorem r56043 : OptReplay.Span certDb 56043 56044 :=
  OptReplay.advanceRup certDb 56043 [(40162,420), (40157,512)] (by decide +kernel)
private theorem r56044 : OptReplay.Span certDb 56044 56045 :=
  OptReplay.advanceRup certDb 56044 [(39251,392), (169,512)] (by decide +kernel)
private theorem r56045 : OptReplay.Span certDb 56045 56046 :=
  OptReplay.advanceRup certDb 56045 [(45023,394), (38363,512)] (by decide +kernel)
private theorem r56046 : OptReplay.Span certDb 56046 56047 :=
  OptReplay.advanceRup certDb 56046 [(40298,328), (33575,512)] (by decide +kernel)
private theorem r56047 : OptReplay.Span certDb 56047 56048 :=
  OptReplay.advanceRup certDb 56047 [(40585,508), (49975,512)] (by decide +kernel)
private theorem r56048 : OptReplay.Span certDb 56048 56049 :=
  OptReplay.advanceRup certDb 56048 [(38629,18), (48709,512)] (by decide +kernel)
private theorem r56049 : OptReplay.Span certDb 56049 56050 :=
  OptReplay.advanceRup certDb 56049 [(38655,18), (48709,512)] (by decide +kernel)
private theorem r56050 : OptReplay.Span certDb 56050 56051 :=
  OptReplay.advanceRup certDb 56050 [(40161,428), (56012,512)] (by decide +kernel)
private theorem r56051 : OptReplay.Span certDb 56051 56052 :=
  OptReplay.advanceRup certDb 56051 [(39206,452), (49960,512)] (by decide +kernel)
private theorem r56052 : OptReplay.Span certDb 56052 56053 :=
  OptReplay.advanceRup certDb 56052 [(39248,206), (56002,512)] (by decide +kernel)
private theorem r56053 : OptReplay.Span certDb 56053 56054 :=
  OptReplay.advanceRup certDb 56053 [(40803,254), (54563,512)] (by decide +kernel)
private theorem r56054 : OptReplay.Span certDb 56054 56055 :=
  OptReplay.advanceRup certDb 56054 [(40420,254), (50224,512)] (by decide +kernel)
private theorem r56055 : OptReplay.Span certDb 56055 56056 :=
  OptReplay.advanceRup certDb 56055 [(40718,140), (876,512)] (by decide +kernel)
private theorem r56056 : OptReplay.Span certDb 56056 56057 :=
  OptReplay.advanceRup certDb 56056 [(42307,174), (49928,512)] (by decide +kernel)
private theorem r56057 : OptReplay.Span certDb 56057 56058 :=
  OptReplay.advanceRup certDb 56057 [(42333,254), (759,512)] (by decide +kernel)
private theorem r56058 : OptReplay.Span certDb 56058 56059 :=
  OptReplay.advanceRup certDb 56058 [(44430,111), (49400,512)] (by decide +kernel)
private theorem r56059 : OptReplay.Span certDb 56059 56060 :=
  OptReplay.advanceRup certDb 56059 [(43695,22), (38794,512)] (by decide +kernel)
private theorem r56060 : OptReplay.Span certDb 56060 56061 :=
  OptReplay.advanceRup certDb 56060 [(42014,110), (41954,512)] (by decide +kernel)
private theorem r56061 : OptReplay.Span certDb 56061 56062 :=
  OptReplay.advanceRup certDb 56061 [(44419,102), (20463,512)] (by decide +kernel)
private theorem r56062 : OptReplay.Span certDb 56062 56063 :=
  OptReplay.advanceRup certDb 56062 [(44598,14), (38791,512)] (by decide +kernel)
private theorem r56063 : OptReplay.Span certDb 56063 56064 :=
  OptReplay.advanceRup certDb 56063 [(42113,6), (45746,512)] (by decide +kernel)
private theorem r56064 : OptReplay.Span certDb 56064 56065 :=
  OptReplay.advanceRup certDb 56064 [(41463,82), (43126,512)] (by decide +kernel)
private theorem r56065 : OptReplay.Span certDb 56065 56066 :=
  OptReplay.advanceRup certDb 56065 [(42190,122), (41887,512)] (by decide +kernel)
private theorem r56066 : OptReplay.Span certDb 56066 56067 :=
  OptReplay.advanceRup certDb 56066 [(44591,98), (35862,512)] (by decide +kernel)
private theorem r56067 : OptReplay.Span certDb 56067 56068 :=
  OptReplay.advanceRup certDb 56067 [(43398,266), (55992,512)] (by decide +kernel)
private theorem r56068 : OptReplay.Span certDb 56068 56069 :=
  OptReplay.advanceRup certDb 56068 [(41592,412), (27583,512)] (by decide +kernel)
private theorem r56069 : OptReplay.Span certDb 56069 56070 :=
  OptReplay.advanceRup certDb 56069 [(44119,404), (342,512)] (by decide +kernel)
private theorem r56070 : OptReplay.Span certDb 56070 56071 :=
  OptReplay.advanceRup certDb 56070 [(41698,493), (52922,512)] (by decide +kernel)
private theorem r56071 : OptReplay.Span certDb 56071 56072 :=
  OptReplay.advanceRup certDb 56071 [(41882,492), (44719,512)] (by decide +kernel)
private theorem r56072 : OptReplay.Span certDb 56072 56073 :=
  OptReplay.advanceRup certDb 56072 [(44563,262), (383,512)] (by decide +kernel)
private theorem r56073 : OptReplay.Span certDb 56073 56074 :=
  OptReplay.advanceRup certDb 56073 [(44229,174), (48822,512)] (by decide +kernel)
private theorem r56074 : OptReplay.Span certDb 56074 56075 :=
  OptReplay.advanceRup certDb 56074 [(43962,376), (35131,512)] (by decide +kernel)
private theorem r56075 : OptReplay.Span certDb 56075 56076 :=
  OptReplay.advanceRup certDb 56075 [(42895,63), (42978,512)] (by decide +kernel)
private theorem r56076 : OptReplay.Span certDb 56076 56077 :=
  OptReplay.advanceRup certDb 56076 [(44369,98), (18505,512)] (by decide +kernel)
private theorem r56077 : OptReplay.Span certDb 56077 56078 :=
  OptReplay.advanceRup certDb 56077 [(41795,106), (26333,512)] (by decide +kernel)
private theorem r56078 : OptReplay.Span certDb 56078 56079 :=
  OptReplay.advanceRup certDb 56078 [(44278,98), (35862,512)] (by decide +kernel)
private theorem r56079 : OptReplay.Span certDb 56079 56080 :=
  OptReplay.advanceRup certDb 56079 [(45099,2), (23488,512)] (by decide +kernel)
private theorem r56080 : OptReplay.Span certDb 56080 56081 :=
  OptReplay.advanceRup certDb 56080 [(47052,476), (221,512)] (by decide +kernel)
private theorem r56081 : OptReplay.Span certDb 56081 56082 :=
  OptReplay.advanceRup certDb 56081 [(45589,30), (37698,512)] (by decide +kernel)
private theorem r56082 : OptReplay.Span certDb 56082 56083 :=
  OptReplay.advanceRup certDb 56082 [(45621,126), (47092,512)] (by decide +kernel)
private theorem r56083 : OptReplay.Span certDb 56083 56084 :=
  OptReplay.advanceRup certDb 56083 [(46553,6), (45746,512)] (by decide +kernel)
private theorem r56084 : OptReplay.Span certDb 56084 56085 :=
  OptReplay.advanceRup certDb 56084 [(46618,206), (46163,512)] (by decide +kernel)
private theorem r56085 : OptReplay.Span certDb 56085 56086 :=
  OptReplay.advanceRup certDb 56085 [(47441,492), (40406,512)] (by decide +kernel)
private theorem r56086 : OptReplay.Span certDb 56086 56087 :=
  OptReplay.advanceRup certDb 56086 [(45585,122), (45587,512)] (by decide +kernel)
private theorem r56087 : OptReplay.Span certDb 56087 56088 :=
  OptReplay.advanceRup certDb 56087 [(50369,252), (53580,512)] (by decide +kernel)
private theorem r56088 : OptReplay.Span certDb 56088 56089 :=
  OptReplay.advanceRup certDb 56088 [(44664,256), (582,512)] (by decide +kernel)
private theorem r56089 : OptReplay.Span certDb 56089 56090 :=
  OptReplay.advanceRup certDb 56089 [(51196,94), (56039,512)] (by decide +kernel)
private theorem r56090 : OptReplay.Span certDb 56090 56091 :=
  OptReplay.advanceRup certDb 56090 [(49003,484), (49031,512)] (by decide +kernel)
private theorem r56091 : OptReplay.Span certDb 56091 56092 :=
  OptReplay.advanceRup certDb 56091 [(49420,372), (471,512)] (by decide +kernel)
private theorem r56092 : OptReplay.Span certDb 56092 56093 :=
  OptReplay.advanceRup certDb 56092 [(49052,114), (1063,512)] (by decide +kernel)
private theorem r56093 : OptReplay.Span certDb 56093 56094 :=
  OptReplay.advanceRup certDb 56093 [(48710,18), (52198,512)] (by decide +kernel)
private theorem r56094 : OptReplay.Span certDb 56094 56095 :=
  OptReplay.advanceRup certDb 56094 [(49141,106), (38357,512)] (by decide +kernel)
private theorem r56095 : OptReplay.Span certDb 56095 56096 :=
  OptReplay.advanceRup certDb 56095 [(49153,122), (31433,512)] (by decide +kernel)
private theorem r56096 : OptReplay.Span certDb 56096 56097 :=
  OptReplay.advanceRup certDb 56096 [(48599,18), (48709,512)] (by decide +kernel)
private theorem r56097 : OptReplay.Span certDb 56097 56098 :=
  OptReplay.advanceRup certDb 56097 [(47627,474), (55929,512)] (by decide +kernel)
private theorem r56098 : OptReplay.Span certDb 56098 56099 :=
  OptReplay.advanceRup certDb 56098 [(49228,86), (38623,512)] (by decide +kernel)
private theorem r56099 : OptReplay.Span certDb 56099 56100 :=
  OptReplay.advanceRup certDb 56099 [(48411,110), (37347,512)] (by decide +kernel)
private theorem r56100 : OptReplay.Span certDb 56100 56101 :=
  OptReplay.advanceRup certDb 56100 [(49111,118), (40102,512)] (by decide +kernel)
private theorem r56101 : OptReplay.Span certDb 56101 56102 :=
  OptReplay.advanceRup certDb 56101 [(48959,282), (38042,512)] (by decide +kernel)
private theorem r56102 : OptReplay.Span certDb 56102 56103 :=
  OptReplay.advanceRup certDb 56102 [(48324,246), (43577,512)] (by decide +kernel)
private theorem r56103 : OptReplay.Span certDb 56103 56104 :=
  OptReplay.advanceRup certDb 56103 [(49940,213), (52968,512)] (by decide +kernel)
private theorem r56104 : OptReplay.Span certDb 56104 56105 :=
  OptReplay.advanceRup certDb 56104 [(49894,188), (45504,512)] (by decide +kernel)
private theorem r56105 : OptReplay.Span certDb 56105 56106 :=
  OptReplay.advanceRup certDb 56105 [(55906,156), (788,512)] (by decide +kernel)
private theorem r56106 : OptReplay.Span certDb 56106 56107 :=
  OptReplay.advanceRup certDb 56106 [(49876,196), (54922,512)] (by decide +kernel)
private theorem r56107 : OptReplay.Span certDb 56107 56108 :=
  OptReplay.advanceRup certDb 56107 [(49468,467), (34250,512)] (by decide +kernel)
private theorem r56108 : OptReplay.Span certDb 56108 56109 :=
  OptReplay.advanceRup certDb 56108 [(52023,396), (35687,512)] (by decide +kernel)
private theorem r56109 : OptReplay.Span certDb 56109 56110 :=
  OptReplay.advanceRup certDb 56109 [(50155,484), (49031,512)] (by decide +kernel)
private theorem r56110 : OptReplay.Span certDb 56110 56111 :=
  OptReplay.advanceRup certDb 56110 [(50317,106), (18505,512)] (by decide +kernel)
private theorem r56111 : OptReplay.Span certDb 56111 56112 :=
  OptReplay.advanceRup certDb 56111 [(52900,42), (1120,512)] (by decide +kernel)
private theorem r56112 : OptReplay.Span certDb 56112 56113 :=
  OptReplay.advanceRup certDb 56112 [(51570,266), (51597,512)] (by decide +kernel)
private theorem r56113 : OptReplay.Span certDb 56113 56114 :=
  OptReplay.advanceRup certDb 56113 [(51652,221), (40509,512)] (by decide +kernel)
private theorem r56114 : OptReplay.Span certDb 56114 56115 :=
  OptReplay.advanceRup certDb 56114 [(52893,86), (1048,512)] (by decide +kernel)
private theorem r56115 : OptReplay.Span certDb 56115 56116 :=
  OptReplay.advanceRup certDb 56115 [(50238,215), (48823,512)] (by decide +kernel)
private theorem r56116 : OptReplay.Span certDb 56116 56117 :=
  OptReplay.advanceRup certDb 56116 [(53461,400), (346,512)] (by decide +kernel)
private theorem r56117 : OptReplay.Span certDb 56117 56118 :=
  OptReplay.advanceRup certDb 56117 [(53083,156), (1039,512)] (by decide +kernel)
private theorem r56118 : OptReplay.Span certDb 56118 56119 :=
  OptReplay.advanceRup certDb 56118 [(50236,148), (1037,512)] (by decide +kernel)
private theorem r56119 : OptReplay.Span certDb 56119 56120 :=
  OptReplay.advanceRup certDb 56119 [(50030,388), (41723,512)] (by decide +kernel)
private theorem r56120 : OptReplay.Span certDb 56120 56121 :=
  OptReplay.advanceRup certDb 56120 [(53194,244), (779,512)] (by decide +kernel)
private theorem r56121 : OptReplay.Span certDb 56121 56122 :=
  OptReplay.advanceRup certDb 56121 [(51942,258), (427,512)] (by decide +kernel)
private theorem r56122 : OptReplay.Span certDb 56122 56123 :=
  OptReplay.advanceRup certDb 56122 [(52167,90), (43046,512)] (by decide +kernel)
private theorem r56123 : OptReplay.Span certDb 56123 56124 :=
  OptReplay.advanceRup certDb 56123 [(50502,110), (25742,512)] (by decide +kernel)
private theorem r56124 : OptReplay.Span certDb 56124 56125 :=
  OptReplay.advanceRup certDb 56124 [(53988,18), (48709,512)] (by decide +kernel)
private theorem r56125 : OptReplay.Span certDb 56125 56126 :=
  OptReplay.advanceRup certDb 56125 [(53999,238), (759,512)] (by decide +kernel)
private theorem r56126 : OptReplay.Span certDb 56126 56127 :=
  OptReplay.advanceRup certDb 56126 [(54063,296), (543,512)] (by decide +kernel)
private theorem r56127 : OptReplay.Span certDb 56127 56128 :=
  OptReplay.advanceRup certDb 56127 [(54397,246), (54337,512)] (by decide +kernel)
private theorem r56128 : OptReplay.Span certDb 56128 56129 :=
  OptReplay.advanceRup certDb 56128 [(54399,254), (52059,512)] (by decide +kernel)
private theorem r56129 : OptReplay.Span certDb 56129 56130 :=
  OptReplay.advanceRup certDb 56129 [(54414,83), (54436,512)] (by decide +kernel)
private theorem r56130 : OptReplay.Span certDb 56130 56131 :=
  OptReplay.advanceRup certDb 56130 [(54872,82), (53869,512)] (by decide +kernel)
private theorem r56131 : OptReplay.Span certDb 56131 56132 :=
  OptReplay.advanceRup certDb 56131 [(55091,457), (41711,512)] (by decide +kernel)
private theorem r56132 : OptReplay.Span certDb 56132 56133 :=
  OptReplay.advanceRup certDb 56132 [(55158,228), (867,512)] (by decide +kernel)
private theorem r56133 : OptReplay.Span certDb 56133 56134 :=
  OptReplay.advanceRup certDb 56133 [(55399,150), (988,512)] (by decide +kernel)
private theorem r56134 : OptReplay.Span certDb 56134 56135 :=
  OptReplay.advanceRup certDb 56134 [(55597,196), (43682,512)] (by decide +kernel)
private theorem r56135 : OptReplay.Span certDb 56135 56136 :=
  OptReplay.advanceRup certDb 56135 [(55824,228), (5965,512)] (by decide +kernel)
private theorem r56136 : OptReplay.Span certDb 56136 56137 :=
  OptReplay.advanceRup certDb 56136 [(55852,26), (1211,512)] (by decide +kernel)
private theorem r56137 : OptReplay.Span certDb 56137 56138 :=
  OptReplay.advanceRup certDb 56137 [(55857,214), (948,512)] (by decide +kernel)
private theorem r56138 : OptReplay.Span certDb 56138 56139 :=
  OptReplay.advanceRup certDb 56138 [(23678,75), (23437,512)] (by decide +kernel)
private theorem r56139 : OptReplay.Span certDb 56139 56140 :=
  OptReplay.advanceRup certDb 56139 [(23684,351), (24506,512)] (by decide +kernel)
private theorem r56140 : OptReplay.Span certDb 56140 56141 :=
  OptReplay.advanceRup certDb 56140 [(20273,404), (41778,512)] (by decide +kernel)
private theorem r56141 : OptReplay.Span certDb 56141 56142 :=
  OptReplay.advanceRup certDb 56141 [(23703,323), (27417,512)] (by decide +kernel)
private theorem r56142 : OptReplay.Span certDb 56142 56143 :=
  OptReplay.advanceRup certDb 56142 [(20110,402), (47022,512)] (by decide +kernel)
private theorem r56143 : OptReplay.Span certDb 56143 56144 :=
  OptReplay.advanceRup certDb 56143 [(23711,293), (32232,512)] (by decide +kernel)
private theorem r56144 : OptReplay.Span certDb 56144 56145 :=
  OptReplay.advanceRup certDb 56144 [(23716,399), (26214,512)] (by decide +kernel)
private theorem r56145 : OptReplay.Span certDb 56145 56146 :=
  OptReplay.advanceRup certDb 56145 [(23717,447), (22559,512)] (by decide +kernel)
private theorem r56146 : OptReplay.Span certDb 56146 56147 :=
  OptReplay.advanceRup certDb 56146 [(23719,423), (23603,512)] (by decide +kernel)
private theorem r56147 : OptReplay.Span certDb 56147 56148 :=
  OptReplay.advanceRup certDb 56147 [(23722,441), (19090,512)] (by decide +kernel)
private theorem r56148 : OptReplay.Span certDb 56148 56149 :=
  OptReplay.advanceRup certDb 56148 [(23725,505), (19457,512)] (by decide +kernel)
private theorem r56149 : OptReplay.Span certDb 56149 56150 :=
  OptReplay.advanceRup certDb 56149 [(23732,377), (30660,512)] (by decide +kernel)
private theorem r56150 : OptReplay.Span certDb 56150 56151 :=
  OptReplay.advanceRup certDb 56150 [(23733,313), (31098,512)] (by decide +kernel)
private theorem r56151 : OptReplay.Span certDb 56151 56152 :=
  OptReplay.advanceRup certDb 56151 [(23734,313), (36495,512)] (by decide +kernel)
private theorem r56152 : OptReplay.Span certDb 56152 56153 :=
  OptReplay.advanceRup certDb 56152 [(23741,457), (42327,512)] (by decide +kernel)
private theorem r56153 : OptReplay.Span certDb 56153 56154 :=
  OptReplay.advanceRup certDb 56153 [(23745,385), (41588,512)] (by decide +kernel)
private theorem r56154 : OptReplay.Span certDb 56154 56155 :=
  OptReplay.advanceRup certDb 56154 [(23746,433), (47499,512)] (by decide +kernel)
private theorem r56155 : OptReplay.Span certDb 56155 56156 :=
  OptReplay.advanceRup certDb 56155 [(23749,473), (45730,512)] (by decide +kernel)
private theorem r56156 : OptReplay.Span certDb 56156 56157 :=
  OptReplay.advanceRup certDb 56156 [(23752,497), (32096,512)] (by decide +kernel)
private theorem r56157 : OptReplay.Span certDb 56157 56158 :=
  OptReplay.advanceRup certDb 56157 [(40226,193), (39029,512)] (by decide +kernel)
private theorem r56158 : OptReplay.Span certDb 56158 56159 :=
  OptReplay.advanceRup certDb 56158 [(51474,181), (49282,512)] (by decide +kernel)
private theorem r56159 : OptReplay.Span certDb 56159 56160 :=
  OptReplay.advanceRup certDb 56159 [(23758,249), (51559,512)] (by decide +kernel)
private theorem r56160 : OptReplay.Span certDb 56160 56161 :=
  OptReplay.advanceRup certDb 56160 [(23759,177), (50133,512)] (by decide +kernel)
private theorem r56161 : OptReplay.Span certDb 56161 56162 :=
  OptReplay.advanceRup certDb 56161 [(23760,137), (51560,512)] (by decide +kernel)
private theorem r56162 : OptReplay.Span certDb 56162 56163 :=
  OptReplay.advanceRup certDb 56162 [(18292,54), (37698,512)] (by decide +kernel)
private theorem r56163 : OptReplay.Span certDb 56163 56164 :=
  OptReplay.advanceRup certDb 56163 [(23790,31), (48859,512)] (by decide +kernel)
private theorem r56164 : OptReplay.Span certDb 56164 56165 :=
  OptReplay.advanceRup certDb 56164 [(23795,95), (37850,512)] (by decide +kernel)
private theorem r56165 : OptReplay.Span certDb 56165 56166 :=
  OptReplay.advanceRup certDb 56165 [(23796,15), (24880,512)] (by decide +kernel)
private theorem r56166 : OptReplay.Span certDb 56166 56167 :=
  OptReplay.advanceRup certDb 56166 [(23797,79), (46341,512)] (by decide +kernel)
private theorem r56167 : OptReplay.Span certDb 56167 56168 :=
  OptReplay.advanceRup certDb 56167 [(23802,283), (23196,512)] (by decide +kernel)
private theorem r56168 : OptReplay.Span certDb 56168 56169 :=
  OptReplay.advanceRup certDb 56168 [(23803,371), (24082,512)] (by decide +kernel)
private theorem r56169 : OptReplay.Span certDb 56169 56170 :=
  OptReplay.advanceRup certDb 56169 [(23806,331), (50051,512)] (by decide +kernel)
private theorem r56170 : OptReplay.Span certDb 56170 56171 :=
  OptReplay.advanceRup certDb 56170 [(23810,79), (46341,512)] (by decide +kernel)
private theorem r56171 : OptReplay.Span certDb 56171 56172 :=
  OptReplay.advanceRup certDb 56171 [(23813,347), (52818,512)] (by decide +kernel)
private theorem r56172 : OptReplay.Span certDb 56172 56173 :=
  OptReplay.advanceRup certDb 56172 [(23814,347), (26803,512)] (by decide +kernel)
private theorem r56173 : OptReplay.Span certDb 56173 56174 :=
  OptReplay.advanceRup certDb 56173 [(23815,379), (54876,512)] (by decide +kernel)
private theorem r56174 : OptReplay.Span certDb 56174 56175 :=
  OptReplay.advanceRup certDb 56174 [(23816,339), (22839,512)] (by decide +kernel)
private theorem r56175 : OptReplay.Span certDb 56175 56176 :=
  OptReplay.advanceRup certDb 56175 [(20165,38), (49464,512)] (by decide +kernel)
private theorem r56176 : OptReplay.Span certDb 56176 56177 :=
  OptReplay.advanceRup certDb 56176 [(23825,419), (28597,512)] (by decide +kernel)
private theorem r56177 : OptReplay.Span certDb 56177 56178 :=
  OptReplay.advanceRup certDb 56177 [(23830,461), (23642,512)] (by decide +kernel)
private theorem r56178 : OptReplay.Span certDb 56178 56179 :=
  OptReplay.advanceRup certDb 56178 [(23835,471), (18229,512)] (by decide +kernel)
private theorem r56179 : OptReplay.Span certDb 56179 56180 :=
  OptReplay.advanceRup certDb 56179 [(23836,503), (23578,512)] (by decide +kernel)
private theorem r56180 : OptReplay.Span certDb 56180 56181 :=
  OptReplay.advanceRup certDb 56180 [(23837,439), (22499,512)] (by decide +kernel)
private theorem r56181 : OptReplay.Span certDb 56181 56182 :=
  OptReplay.advanceRup certDb 56181 [(23838,471), (18662,512)] (by decide +kernel)
private theorem r56182 : OptReplay.Span certDb 56182 56183 :=
  OptReplay.advanceRup certDb 56182 [(23839,423), (38420,512)] (by decide +kernel)
private theorem r56183 : OptReplay.Span certDb 56183 56184 :=
  OptReplay.advanceRup certDb 56183 [(23840,423), (23603,512)] (by decide +kernel)
private theorem r56184 : OptReplay.Span certDb 56184 56185 :=
  OptReplay.advanceRup certDb 56184 [(23842,423), (38420,512)] (by decide +kernel)
private theorem r56185 : OptReplay.Span certDb 56185 56186 :=
  OptReplay.advanceRup certDb 56185 [(23843,471), (28716,512)] (by decide +kernel)
private theorem r56186 : OptReplay.Span certDb 56186 56187 :=
  OptReplay.advanceRup certDb 56186 [(23845,447), (22559,512)] (by decide +kernel)
private theorem r56187 : OptReplay.Span certDb 56187 56188 :=
  OptReplay.advanceRup certDb 56187 [(23846,447), (22559,512)] (by decide +kernel)
private theorem r56188 : OptReplay.Span certDb 56188 56189 :=
  OptReplay.advanceRup certDb 56188 [(23847,447), (22559,512)] (by decide +kernel)
private theorem r56189 : OptReplay.Span certDb 56189 56190 :=
  OptReplay.advanceRup certDb 56189 [(23850,293), (34608,512)] (by decide +kernel)
private theorem r56190 : OptReplay.Span certDb 56190 56191 :=
  OptReplay.advanceRup certDb 56190 [(23851,471), (18662,512)] (by decide +kernel)
private theorem r56191 : OptReplay.Span certDb 56191 56192 :=
  OptReplay.advanceRup certDb 56191 [(23852,407), (25338,512)] (by decide +kernel)
private theorem r56192 : OptReplay.Span certDb 56192 56193 :=
  OptReplay.advanceRup certDb 56192 [(23853,423), (24645,512)] (by decide +kernel)
private theorem r56193 : OptReplay.Span certDb 56193 56194 :=
  OptReplay.advanceRup certDb 56193 [(23856,381), (25340,512)] (by decide +kernel)
private theorem r56194 : OptReplay.Span certDb 56194 56195 :=
  OptReplay.advanceRup certDb 56194 [(23857,423), (38420,512)] (by decide +kernel)
private theorem r56195 : OptReplay.Span certDb 56195 56196 :=
  OptReplay.advanceRup certDb 56195 [(23859,365), (24366,512)] (by decide +kernel)
private theorem r56196 : OptReplay.Span certDb 56196 56197 :=
  OptReplay.advanceRup certDb 56196 [(23868,80), (25647,512)] (by decide +kernel)
private theorem r56197 : OptReplay.Span certDb 56197 56198 :=
  OptReplay.advanceRup certDb 56197 [(23869,393), (31369,512)] (by decide +kernel)
private theorem r56198 : OptReplay.Span certDb 56198 56199 :=
  OptReplay.advanceRup certDb 56198 [(23876,369), (24277,512)] (by decide +kernel)
private theorem r56199 : OptReplay.Span certDb 56199 56200 :=
  OptReplay.advanceRup certDb 56199 [(23877,281), (23617,512)] (by decide +kernel)
private theorem r56200 : OptReplay.Span certDb 56200 56201 :=
  OptReplay.advanceRup certDb 56200 [(23885,369), (21893,512)] (by decide +kernel)
private theorem r56201 : OptReplay.Span certDb 56201 56202 :=
  OptReplay.advanceRup certDb 56201 [(23888,361), (38033,512)] (by decide +kernel)
private theorem r56202 : OptReplay.Span certDb 56202 56203 :=
  OptReplay.advanceRup certDb 56202 [(23890,313), (24052,512)] (by decide +kernel)
private theorem r56203 : OptReplay.Span certDb 56203 56204 :=
  OptReplay.advanceRup certDb 56203 [(23895,345), (24287,512)] (by decide +kernel)
private theorem r56204 : OptReplay.Span certDb 56204 56205 :=
  OptReplay.advanceRup certDb 56204 [(22385,70), (38791,512)] (by decide +kernel)
private theorem r56205 : OptReplay.Span certDb 56205 56206 :=
  OptReplay.advanceRup certDb 56205 [(22266,405), (43724,512)] (by decide +kernel)
private theorem r56206 : OptReplay.Span certDb 56206 56207 :=
  OptReplay.advanceRup certDb 56206 [(23246,18), (48719,512)] (by decide +kernel)
private theorem r56207 : OptReplay.Span certDb 56207 56208 :=
  OptReplay.advanceRup certDb 56207 [(25429,396), (98,512)] (by decide +kernel)
private theorem r56208 : OptReplay.Span certDb 56208 56209 :=
  OptReplay.advanceRup certDb 56208 [(24080,360), (538,512)] (by decide +kernel)
private theorem r56209 : OptReplay.Span certDb 56209 56210 :=
  OptReplay.advanceRup certDb 56209 [(23355,410), (34672,512)] (by decide +kernel)
private theorem r56210 : OptReplay.Span certDb 56210 56211 :=
  OptReplay.advanceRup certDb 56210 [(24057,258), (649,512)] (by decide +kernel)
private theorem r56211 : OptReplay.Span certDb 56211 56212 :=
  OptReplay.advanceRup certDb 56211 [(54047,440), (67,512)] (by decide +kernel)
private theorem r56212 : OptReplay.Span certDb 56212 56213 :=
  OptReplay.advanceRup certDb 56212 [(24258,298), (423,512)] (by decide +kernel)
private theorem r56213 : OptReplay.Span certDb 56213 56214 :=
  OptReplay.advanceRup certDb 56213 [(24141,346), (56112,512)] (by decide +kernel)
private theorem r56214 : OptReplay.Span certDb 56214 56215 :=
  OptReplay.advanceRup certDb 56214 [(24327,340), (405,512)] (by decide +kernel)
private theorem r56215 : OptReplay.Span certDb 56215 56216 :=
  OptReplay.advanceRup certDb 56215 [(24159,504), (23415,512)] (by decide +kernel)
private theorem r56216 : OptReplay.Span certDb 56216 56217 :=
  OptReplay.advanceRup certDb 56216 [(24408,462), (18683,512)] (by decide +kernel)
private theorem r56217 : OptReplay.Span certDb 56217 56218 :=
  OptReplay.advanceRup certDb 56217 [(24179,334), (547,512)] (by decide +kernel)
private theorem r56218 : OptReplay.Span certDb 56218 56219 :=
  OptReplay.advanceRup certDb 56218 [(24328,374), (377,512)] (by decide +kernel)
private theorem r56219 : OptReplay.Span certDb 56219 56220 :=
  OptReplay.advanceRup certDb 56219 [(24309,6), (27225,512)] (by decide +kernel)
private theorem r56220 : OptReplay.Span certDb 56220 56221 :=
  OptReplay.advanceRup certDb 56220 [(24812,460), (27298,512)] (by decide +kernel)
private theorem r56221 : OptReplay.Span certDb 56221 56222 :=
  OptReplay.advanceRup certDb 56221 [(24441,428), (22136,512)] (by decide +kernel)
private theorem r56222 : OptReplay.Span certDb 56222 56223 :=
  OptReplay.advanceRup certDb 56222 [(24339,476), (25132,512)] (by decide +kernel)
private theorem r56223 : OptReplay.Span certDb 56223 56224 :=
  OptReplay.advanceRup certDb 56223 [(24293,398), (38165,512)] (by decide +kernel)
private theorem r56224 : OptReplay.Span certDb 56224 56225 :=
  OptReplay.advanceRup certDb 56224 [(24164,388), (45711,512)] (by decide +kernel)
private theorem r56225 : OptReplay.Span certDb 56225 56226 :=
  OptReplay.advanceRup certDb 56225 [(24138,260), (564,512)] (by decide +kernel)
private theorem r56226 : OptReplay.Span certDb 56226 56227 :=
  OptReplay.advanceRup certDb 56226 [(24272,328), (33575,512)] (by decide +kernel)
private theorem r56227 : OptReplay.Span certDb 56227 56228 :=
  OptReplay.advanceRup certDb 56227 [(24285,496), (116,512)] (by decide +kernel)
private theorem r56228 : OptReplay.Span certDb 56228 56229 :=
  OptReplay.advanceRup certDb 56228 [(24119,346), (36314,512)] (by decide +kernel)
private theorem r56229 : OptReplay.Span certDb 56229 56230 :=
  OptReplay.advanceRup certDb 56229 [(24418,504), (24071,512)] (by decide +kernel)
private theorem r56230 : OptReplay.Span certDb 56230 56231 :=
  OptReplay.advanceRup certDb 56230 [(24139,284), (410,512)] (by decide +kernel)
private theorem r56231 : OptReplay.Span certDb 56231 56232 :=
  OptReplay.advanceRup certDb 56231 [(24307,6), (34721,512)] (by decide +kernel)
private theorem r56232 : OptReplay.Span certDb 56232 56233 :=
  OptReplay.advanceRup certDb 56232 [(24362,278), (743,512)] (by decide +kernel)
private theorem r56233 : OptReplay.Span certDb 56233 56234 :=
  OptReplay.advanceRup certDb 56233 [(24331,412), (224,512)] (by decide +kernel)
private theorem r56234 : OptReplay.Span certDb 56234 56235 :=
  OptReplay.advanceRup certDb 56234 [(24190,388), (45711,512)] (by decide +kernel)
private theorem r56235 : OptReplay.Span certDb 56235 56236 :=
  OptReplay.advanceRup certDb 56235 [(24434,508), (41578,512)] (by decide +kernel)
private theorem r56236 : OptReplay.Span certDb 56236 56237 :=
  OptReplay.advanceRup certDb 56236 [(24323,508), (24358,512)] (by decide +kernel)
private theorem r56237 : OptReplay.Span certDb 56237 56238 :=
  OptReplay.advanceRup certDb 56237 [(24365,508), (32,512)] (by decide +kernel)
private theorem r56238 : OptReplay.Span certDb 56238 56239 :=
  OptReplay.advanceRup certDb 56238 [(24192,388), (44148,512)] (by decide +kernel)
private theorem r56239 : OptReplay.Span certDb 56239 56240 :=
  OptReplay.advanceRup certDb 56239 [(25367,256), (55934,512)] (by decide +kernel)
private theorem r56240 : OptReplay.Span certDb 56240 56241 :=
  OptReplay.advanceRup certDb 56240 [(25166,364), (398,512)] (by decide +kernel)
private theorem r56241 : OptReplay.Span certDb 56241 56242 :=
  OptReplay.advanceRup certDb 56241 [(24842,256), (658,512)] (by decide +kernel)
private theorem r56242 : OptReplay.Span certDb 56242 56243 :=
  OptReplay.advanceRup certDb 56242 [(24542,260), (747,512)] (by decide +kernel)
private theorem r56243 : OptReplay.Span certDb 56243 56244 :=
  OptReplay.advanceRup certDb 56243 [(24730,364), (462,512)] (by decide +kernel)
private theorem r56244 : OptReplay.Span certDb 56244 56245 :=
  OptReplay.advanceRup certDb 56244 [(25212,376), (25226,512)] (by decide +kernel)
private theorem r56245 : OptReplay.Span certDb 56245 56246 :=
  OptReplay.advanceRup certDb 56245 [(25320,498), (25311,512)] (by decide +kernel)
private theorem r56246 : OptReplay.Span certDb 56246 56247 :=
  OptReplay.advanceRup certDb 56246 [(24885,410), (34672,512)] (by decide +kernel)
private theorem r56247 : OptReplay.Span certDb 56247 56248 :=
  OptReplay.advanceRup certDb 56247 [(25164,390), (174,512)] (by decide +kernel)
private theorem r56248 : OptReplay.Span certDb 56248 56249 :=
  OptReplay.advanceRup certDb 56248 [(25151,119), (39539,512)] (by decide +kernel)
private theorem r56249 : OptReplay.Span certDb 56249 56250 :=
  OptReplay.advanceRup certDb 56249 [(25097,6), (45746,512)] (by decide +kernel)
private theorem r56250 : OptReplay.Span certDb 56250 56251 :=
  OptReplay.advanceRup certDb 56250 [(24876,38), (49952,512)] (by decide +kernel)
private theorem r56251 : OptReplay.Span certDb 56251 56252 :=
  OptReplay.advanceRup certDb 56251 [(24826,394), (46540,512)] (by decide +kernel)
private theorem r56252 : OptReplay.Span certDb 56252 56253 :=
  OptReplay.advanceRup certDb 56252 [(24507,350), (32190,512)] (by decide +kernel)
private theorem r56253 : OptReplay.Span certDb 56253 56254 :=
  OptReplay.advanceRup certDb 56253 [(24597,508), (34305,512)] (by decide +kernel)
private theorem r56254 : OptReplay.Span certDb 56254 56255 :=
  OptReplay.advanceRup certDb 56254 [(25086,6), (49956,512)] (by decide +kernel)
private theorem r56255 : OptReplay.Span certDb 56255 56256 :=
  OptReplay.advanceRup certDb 56255 [(24985,372), (38349,512)] (by decide +kernel)
private theorem r56256 : OptReplay.Span certDb 56256 56257 :=
  OptReplay.advanceRup certDb 56256 [(25313,58), (25150,512)] (by decide +kernel)
private theorem r56257 : OptReplay.Span certDb 56257 56258 :=
  OptReplay.advanceRup certDb 56257 [(25345,384), (2641,512)] (by decide +kernel)
private theorem r56258 : OptReplay.Span certDb 56258 56259 :=
  OptReplay.advanceRup certDb 56258 [(24651,402), (49396,512)] (by decide +kernel)
private theorem r56259 : OptReplay.Span certDb 56259 56260 :=
  OptReplay.advanceRup certDb 56259 [(24639,292), (740,512)] (by decide +kernel)
private theorem r56260 : OptReplay.Span certDb 56260 56261 :=
  OptReplay.advanceRup certDb 56260 [(25328,472), (37920,512)] (by decide +kernel)
private theorem r56261 : OptReplay.Span certDb 56261 56262 :=
  OptReplay.advanceRup certDb 56261 [(25160,486), (1,512)] (by decide +kernel)
private theorem r56262 : OptReplay.Span certDb 56262 56263 :=
  OptReplay.advanceRup certDb 56262 [(25085,398), (84,512)] (by decide +kernel)
private theorem r56263 : OptReplay.Span certDb 56263 56264 :=
  OptReplay.advanceRup certDb 56263 [(24545,310), (552,512)] (by decide +kernel)
private theorem r56264 : OptReplay.Span certDb 56264 56265 :=
  OptReplay.advanceRup certDb 56264 [(25291,388), (352,512)] (by decide +kernel)
private theorem r56265 : OptReplay.Span certDb 56265 56266 :=
  OptReplay.advanceRup certDb 56265 [(25279,262), (555,512)] (by decide +kernel)
private theorem r56266 : OptReplay.Span certDb 56266 56267 :=
  OptReplay.advanceRup certDb 56266 [(32258,446), (134,512)] (by decide +kernel)
private theorem r56267 : OptReplay.Span certDb 56267 56268 :=
  OptReplay.advanceRup certDb 56267 [(24575,6), (1175,512)] (by decide +kernel)
private theorem r56268 : OptReplay.Span certDb 56268 56269 :=
  OptReplay.advanceRup certDb 56268 [(25192,510), (25159,512)] (by decide +kernel)
private theorem r56269 : OptReplay.Span certDb 56269 56270 :=
  OptReplay.advanceRup certDb 56269 [(25262,262), (635,512)] (by decide +kernel)
private theorem r56270 : OptReplay.Span certDb 56270 56271 :=
  OptReplay.advanceRup certDb 56270 [(25290,508), (24358,512)] (by decide +kernel)
private theorem r56271 : OptReplay.Span certDb 56271 56272 :=
  OptReplay.advanceRup certDb 56271 [(25653,420), (25424,512)] (by decide +kernel)
private theorem r56272 : OptReplay.Span certDb 56272 56273 :=
  OptReplay.advanceRup certDb 56272 [(26043,452), (55950,512)] (by decide +kernel)
private theorem r56273 : OptReplay.Span certDb 56273 56274 :=
  OptReplay.advanceRup certDb 56273 [(26429,493), (40345,512)] (by decide +kernel)
private theorem r56274 : OptReplay.Span certDb 56274 56275 :=
  OptReplay.advanceRup certDb 56274 [(26332,358), (31861,512)] (by decide +kernel)
private theorem r56275 : OptReplay.Span certDb 56275 56276 :=
  OptReplay.advanceRup certDb 56275 [(25905,484), (55948,512)] (by decide +kernel)
private theorem r56276 : OptReplay.Span certDb 56276 56277 :=
  OptReplay.advanceRup certDb 56276 [(26505,468), (27224,512)] (by decide +kernel)
private theorem r56277 : OptReplay.Span certDb 56277 56278 :=
  OptReplay.advanceRup certDb 56277 [(25834,460), (50020,512)] (by decide +kernel)
private theorem r56278 : OptReplay.Span certDb 56278 56279 :=
  OptReplay.advanceRup certDb 56278 [(44237,362), (475,512)] (by decide +kernel)
private theorem r56279 : OptReplay.Span certDb 56279 56280 :=
  OptReplay.advanceRup certDb 56279 [(26339,288), (742,512)] (by decide +kernel)
private theorem r56280 : OptReplay.Span certDb 56280 56281 :=
  OptReplay.advanceRup certDb 56280 [(26496,474), (2025,512)] (by decide +kernel)
private theorem r56281 : OptReplay.Span certDb 56281 56282 :=
  OptReplay.advanceRup certDb 56281 [(25651,446), (1328,512)] (by decide +kernel)
private theorem r56282 : OptReplay.Span certDb 56282 56283 :=
  OptReplay.advanceRup certDb 56282 [(26334,454), (252,512)] (by decide +kernel)
private theorem r56283 : OptReplay.Span certDb 56283 56284 :=
  OptReplay.advanceRup certDb 56283 [(25768,114), (55955,512)] (by decide +kernel)
private theorem r56284 : OptReplay.Span certDb 56284 56285 :=
  OptReplay.advanceRup certDb 56284 [(26495,450), (28486,512)] (by decide +kernel)
private theorem r56285 : OptReplay.Span certDb 56285 56286 :=
  OptReplay.advanceRup certDb 56285 [(26477,256), (34562,512)] (by decide +kernel)
private theorem r56286 : OptReplay.Span certDb 56286 56287 :=
  OptReplay.advanceRup certDb 56286 [(26302,316), (52044,512)] (by decide +kernel)
private theorem r56287 : OptReplay.Span certDb 56287 56288 :=
  OptReplay.advanceRup certDb 56287 [(25892,420), (31451,512)] (by decide +kernel)
private theorem r56288 : OptReplay.Span certDb 56288 56289 :=
  OptReplay.advanceRup certDb 56288 [(25859,468), (36330,512)] (by decide +kernel)
private theorem r56289 : OptReplay.Span certDb 56289 56290 :=
  OptReplay.advanceRup certDb 56289 [(25641,478), (209,512)] (by decide +kernel)
private theorem r56290 : OptReplay.Span certDb 56290 56291 :=
  OptReplay.advanceRup certDb 56290 [(42172,326), (48340,512)] (by decide +kernel)
private theorem r56291 : OptReplay.Span certDb 56291 56292 :=
  OptReplay.advanceRup certDb 56291 [(25657,356), (3412,512)] (by decide +kernel)
private theorem r56292 : OptReplay.Span certDb 56292 56293 :=
  OptReplay.advanceRup certDb 56292 [(26478,376), (34481,512)] (by decide +kernel)
private theorem r56293 : OptReplay.Span certDb 56293 56294 :=
  OptReplay.advanceRup certDb 56293 [(26021,402), (2622,512)] (by decide +kernel)
private theorem r56294 : OptReplay.Span certDb 56294 56295 :=
  OptReplay.advanceRup certDb 56294 [(25785,450), (28486,512)] (by decide +kernel)
private theorem r56295 : OptReplay.Span certDb 56295 56296 :=
  OptReplay.advanceRup certDb 56295 [(53980,402), (22942,512)] (by decide +kernel)
private theorem r56296 : OptReplay.Span certDb 56296 56297 :=
  OptReplay.advanceRup certDb 56296 [(25852,348), (24333,512)] (by decide +kernel)
private theorem r56297 : OptReplay.Span certDb 56297 56298 :=
  OptReplay.advanceRup certDb 56297 [(27652,452), (143,512)] (by decide +kernel)
private theorem r56298 : OptReplay.Span certDb 56298 56299 :=
  OptReplay.advanceRup certDb 56298 [(27528,436), (323,512)] (by decide +kernel)
private theorem r56299 : OptReplay.Span certDb 56299 56300 :=
  OptReplay.advanceRup certDb 56299 [(32761,476), (2735,512)] (by decide +kernel)
private theorem r56300 : OptReplay.Span certDb 56300 56301 :=
  OptReplay.advanceRup certDb 56300 [(26682,10), (25150,512)] (by decide +kernel)
private theorem r56301 : OptReplay.Span certDb 56301 56302 :=
  OptReplay.advanceRup certDb 56301 [(26671,270), (32522,512)] (by decide +kernel)
private theorem r56302 : OptReplay.Span certDb 56302 56303 :=
  OptReplay.advanceRup certDb 56302 [(27245,19), (44651,512)] (by decide +kernel)
private theorem r56303 : OptReplay.Span certDb 56303 56304 :=
  OptReplay.advanceRup certDb 56303 [(27290,426), (27415,512)] (by decide +kernel)
private theorem r56304 : OptReplay.Span certDb 56304 56305 :=
  OptReplay.advanceRup certDb 56304 [(27363,446), (2981,512)] (by decide +kernel)
private theorem r56305 : OptReplay.Span certDb 56305 56306 :=
  OptReplay.advanceRup certDb 56305 [(27548,406), (132,512)] (by decide +kernel)
private theorem r56306 : OptReplay.Span certDb 56306 56307 :=
  OptReplay.advanceRup certDb 56306 [(26804,344), (19162,512)] (by decide +kernel)
private theorem r56307 : OptReplay.Span certDb 56307 56308 :=
  OptReplay.advanceRup certDb 56307 [(27451,320), (32268,512)] (by decide +kernel)
private theorem r56308 : OptReplay.Span certDb 56308 56309 :=
  OptReplay.advanceRup certDb 56308 [(27308,290), (56169,512)] (by decide +kernel)
private theorem r56309 : OptReplay.Span certDb 56309 56310 :=
  OptReplay.advanceRup certDb 56309 [(26698,480), (32221,512)] (by decide +kernel)
private theorem r56310 : OptReplay.Span certDb 56310 56311 :=
  OptReplay.advanceRup certDb 56310 [(26789,496), (2126,512)] (by decide +kernel)
private theorem r56311 : OptReplay.Span certDb 56311 56312 :=
  OptReplay.advanceRup certDb 56311 [(27267,437), (56297,512)] (by decide +kernel)
private theorem r56312 : OptReplay.Span certDb 56312 56313 :=
  OptReplay.advanceRup certDb 56312 [(26562,114), (56077,512)] (by decide +kernel)
private theorem r56313 : OptReplay.Span certDb 56313 56314 :=
  OptReplay.advanceRup certDb 56313 [(26583,58), (1163,512)] (by decide +kernel)
private theorem r56314 : OptReplay.Span certDb 56314 56315 :=
  OptReplay.advanceRup certDb 56314 [(27461,326), (24431,512)] (by decide +kernel)
private theorem r56315 : OptReplay.Span certDb 56315 56316 :=
  OptReplay.advanceRup certDb 56315 [(26791,406), (27433,512)] (by decide +kernel)
private theorem r56316 : OptReplay.Span certDb 56316 56317 :=
  OptReplay.advanceRup certDb 56316 [(27370,364), (462,512)] (by decide +kernel)
private theorem r56317 : OptReplay.Span certDb 56317 56318 :=
  OptReplay.advanceRup certDb 56317 [(26729,502), (76,512)] (by decide +kernel)
private theorem r56318 : OptReplay.Span certDb 56318 56319 :=
  OptReplay.advanceRup certDb 56318 [(27479,378), (43511,512)] (by decide +kernel)
private theorem r56319 : OptReplay.Span certDb 56319 56320 :=
  OptReplay.advanceRup certDb 56319 [(26757,118), (41797,512)] (by decide +kernel)
private theorem r56320 : OptReplay.Span certDb 56320 56321 :=
  OptReplay.advanceRup certDb 56320 [(26690,264), (24653,512)] (by decide +kernel)
private theorem r56321 : OptReplay.Span certDb 56321 56322 :=
  OptReplay.advanceRup certDb 56321 [(27572,280), (4128,512)] (by decide +kernel)
private theorem r56322 : OptReplay.Span certDb 56322 56323 :=
  OptReplay.advanceRup certDb 56322 [(27309,416), (124,512)] (by decide +kernel)
private theorem r56323 : OptReplay.Span certDb 56323 56324 :=
  OptReplay.advanceRup certDb 56323 [(46271,258), (3529,512)] (by decide +kernel)
private theorem r56324 : OptReplay.Span certDb 56324 56325 :=
  OptReplay.advanceRup certDb 56324 [(29008,354), (44269,512)] (by decide +kernel)
private theorem r56325 : OptReplay.Span certDb 56325 56326 :=
  OptReplay.advanceRup certDb 56325 [(28651,274), (486,512)] (by decide +kernel)
private theorem r56326 : OptReplay.Span certDb 56326 56327 :=
  OptReplay.advanceRup certDb 56326 [(28974,58), (1163,512)] (by decide +kernel)
private theorem r56327 : OptReplay.Span certDb 56327 56328 :=
  OptReplay.advanceRup certDb 56327 [(28657,370), (56325,512)] (by decide +kernel)
private theorem r56328 : OptReplay.Span certDb 56328 56329 :=
  OptReplay.advanceRup certDb 56328 [(28816,114), (32485,512)] (by decide +kernel)
private theorem r56329 : OptReplay.Span certDb 56329 56330 :=
  OptReplay.advanceRup certDb 56329 [(28600,86), (1169,512)] (by decide +kernel)
private theorem r56330 : OptReplay.Span certDb 56330 56331 :=
  OptReplay.advanceRup certDb 56330 [(27855,103), (53900,512)] (by decide +kernel)
private theorem r56331 : OptReplay.Span certDb 56331 56332 :=
  OptReplay.advanceRup certDb 56331 [(28591,6), (38356,512)] (by decide +kernel)
private theorem r56332 : OptReplay.Span certDb 56332 56333 :=
  OptReplay.advanceRup certDb 56332 [(28945,31), (41848,512)] (by decide +kernel)
private theorem r56333 : OptReplay.Span certDb 56333 56334 :=
  OptReplay.advanceRup certDb 56333 [(29020,70), (45746,512)] (by decide +kernel)
private theorem r56334 : OptReplay.Span certDb 56334 56335 :=
  OptReplay.advanceRup certDb 56334 [(27726,444), (24358,512)] (by decide +kernel)
private theorem r56335 : OptReplay.Span certDb 56335 56336 :=
  OptReplay.advanceRup certDb 56335 [(28547,394), (38363,512)] (by decide +kernel)
private theorem r56336 : OptReplay.Span certDb 56336 56337 :=
  OptReplay.advanceRup certDb 56336 [(28048,446), (318,512)] (by decide +kernel)
private theorem r56337 : OptReplay.Span certDb 56337 56338 :=
  OptReplay.advanceRup certDb 56337 [(28550,458), (28551,512)] (by decide +kernel)
private theorem r56338 : OptReplay.Span certDb 56338 56339 :=
  OptReplay.advanceRup certDb 56338 [(27714,458), (23491,512)] (by decide +kernel)
private theorem r56339 : OptReplay.Span certDb 56339 56340 :=
  OptReplay.advanceRup certDb 56339 [(28559,450), (28486,512)] (by decide +kernel)
private theorem r56340 : OptReplay.Span certDb 56340 56341 :=
  OptReplay.advanceRup certDb 56340 [(28505,304), (39847,512)] (by decide +kernel)
private theorem r56341 : OptReplay.Span certDb 56341 56342 :=
  OptReplay.advanceRup certDb 56341 [(28237,262), (681,512)] (by decide +kernel)
private theorem r56342 : OptReplay.Span certDb 56342 56343 :=
  OptReplay.advanceRup certDb 56342 [(29171,378), (24480,512)] (by decide +kernel)
private theorem r56343 : OptReplay.Span certDb 56343 56344 :=
  OptReplay.advanceRup certDb 56343 [(28415,74), (1177,512)] (by decide +kernel)
private theorem r56344 : OptReplay.Span certDb 56344 56345 :=
  OptReplay.advanceRup certDb 56344 [(28768,362), (48593,512)] (by decide +kernel)
private theorem r56345 : OptReplay.Span certDb 56345 56346 :=
  OptReplay.advanceRup certDb 56345 [(28343,115), (28348,512)] (by decide +kernel)
private theorem r56346 : OptReplay.Span certDb 56346 56347 :=
  OptReplay.advanceRup certDb 56346 [(28958,86), (56031,512)] (by decide +kernel)
private theorem r56347 : OptReplay.Span certDb 56347 56348 :=
  OptReplay.advanceRup certDb 56347 [(28557,404), (41778,512)] (by decide +kernel)
private theorem r56348 : OptReplay.Span certDb 56348 56349 :=
  OptReplay.advanceRup certDb 56348 [(31255,334), (44865,512)] (by decide +kernel)
private theorem r56349 : OptReplay.Span certDb 56349 56350 :=
  OptReplay.advanceRup certDb 56349 [(29843,382), (3267,512)] (by decide +kernel)
private theorem r56350 : OptReplay.Span certDb 56350 56351 :=
  OptReplay.advanceRup certDb 56350 [(30186,110), (37795,512)] (by decide +kernel)
private theorem r56351 : OptReplay.Span certDb 56351 56352 :=
  OptReplay.advanceRup certDb 56351 [(31046,266), (5021,512)] (by decide +kernel)
private theorem r56352 : OptReplay.Span certDb 56352 56353 :=
  OptReplay.advanceRup certDb 56352 [(30136,306), (723,512)] (by decide +kernel)
private theorem r56353 : OptReplay.Span certDb 56353 56354 :=
  OptReplay.advanceRup certDb 56353 [(31260,262), (32175,512)] (by decide +kernel)
private theorem r56354 : OptReplay.Span certDb 56354 56355 :=
  OptReplay.advanceRup certDb 56354 [(31251,334), (44865,512)] (by decide +kernel)
private theorem r56355 : OptReplay.Span certDb 56355 56356 :=
  OptReplay.advanceRup certDb 56355 [(31208,422), (25289,512)] (by decide +kernel)
private theorem r56356 : OptReplay.Span certDb 56356 56357 :=
  OptReplay.advanceRup certDb 56356 [(31277,276), (3961,512)] (by decide +kernel)
private theorem r56357 : OptReplay.Span certDb 56357 56358 :=
  OptReplay.advanceRup certDb 56357 [(31070,348), (3426,512)] (by decide +kernel)
private theorem r56358 : OptReplay.Span certDb 56358 56359 :=
  OptReplay.advanceRup certDb 56358 [(31271,398), (372,512)] (by decide +kernel)
private theorem r56359 : OptReplay.Span certDb 56359 56360 :=
  OptReplay.advanceRup certDb 56359 [(31125,336), (616,512)] (by decide +kernel)
private theorem r56360 : OptReplay.Span certDb 56360 56361 :=
  OptReplay.advanceRup certDb 56360 [(29705,392), (119,512)] (by decide +kernel)
private theorem r56361 : OptReplay.Span certDb 56361 56362 :=
  OptReplay.advanceRup certDb 56361 [(31129,264), (40616,512)] (by decide +kernel)
private theorem r56362 : OptReplay.Span certDb 56362 56363 :=
  OptReplay.advanceRup certDb 56362 [(31225,344), (19162,512)] (by decide +kernel)
private theorem r56363 : OptReplay.Span certDb 56363 56364 :=
  OptReplay.advanceRup certDb 56363 [(31051,366), (510,512)] (by decide +kernel)
private theorem r56364 : OptReplay.Span certDb 56364 56365 :=
  OptReplay.advanceRup certDb 56364 [(31186,334), (583,512)] (by decide +kernel)
private theorem r56365 : OptReplay.Span certDb 56365 56366 :=
  OptReplay.advanceRup certDb 56365 [(30320,127), (46556,512)] (by decide +kernel)
private theorem r56366 : OptReplay.Span certDb 56366 56367 :=
  OptReplay.advanceRup certDb 56366 [(31118,336), (494,512)] (by decide +kernel)
private theorem r56367 : OptReplay.Span certDb 56367 56368 :=
  OptReplay.advanceRup certDb 56367 [(29773,328), (29729,512)] (by decide +kernel)
private theorem r56368 : OptReplay.Span certDb 56368 56369 :=
  OptReplay.advanceRup certDb 56368 [(32199,290), (48192,512)] (by decide +kernel)
private theorem r56369 : OptReplay.Span certDb 56369 56370 :=
  OptReplay.advanceRup certDb 56369 [(31687,258), (48378,512)] (by decide +kernel)
private theorem r56370 : OptReplay.Span certDb 56370 56371 :=
  OptReplay.advanceRup certDb 56370 [(31793,95), (48763,512)] (by decide +kernel)
private theorem r56371 : OptReplay.Span certDb 56371 56372 :=
  OptReplay.advanceRup certDb 56371 [(31839,362), (527,512)] (by decide +kernel)
private theorem r56372 : OptReplay.Span certDb 56372 56373 :=
  OptReplay.advanceRup certDb 56372 [(31919,300), (38442,512)] (by decide +kernel)
private theorem r56373 : OptReplay.Span certDb 56373 56374 :=
  OptReplay.advanceRup certDb 56373 [(31923,380), (404,512)] (by decide +kernel)
private theorem r56374 : OptReplay.Span certDb 56374 56375 :=
  OptReplay.advanceRup certDb 56374 [(31401,260), (4610,512)] (by decide +kernel)
private theorem r56375 : OptReplay.Span certDb 56375 56376 :=
  OptReplay.advanceRup certDb 56375 [(31888,406), (136,512)] (by decide +kernel)
private theorem r56376 : OptReplay.Span certDb 56376 56377 :=
  OptReplay.advanceRup certDb 56376 [(31360,430), (3185,512)] (by decide +kernel)
private theorem r56377 : OptReplay.Span certDb 56377 56378 :=
  OptReplay.advanceRup certDb 56377 [(31881,348), (31876,512)] (by decide +kernel)
private theorem r56378 : OptReplay.Span certDb 56378 56379 :=
  OptReplay.advanceRup certDb 56378 [(31898,277), (31876,512)] (by decide +kernel)
private theorem r56379 : OptReplay.Span certDb 56379 56380 :=
  OptReplay.advanceRup certDb 56379 [(31873,364), (397,512)] (by decide +kernel)
private theorem r56380 : OptReplay.Span certDb 56380 56381 :=
  OptReplay.advanceRup certDb 56380 [(31860,364), (56377,512)] (by decide +kernel)
private theorem r56381 : OptReplay.Span certDb 56381 56382 :=
  OptReplay.advanceRup certDb 56381 [(31709,284), (56189,512)] (by decide +kernel)
private theorem r56382 : OptReplay.Span certDb 56382 56383 :=
  OptReplay.advanceRup certDb 56382 [(31858,378), (34917,512)] (by decide +kernel)
private theorem r56383 : OptReplay.Span certDb 56383 56384 :=
  OptReplay.advanceRup certDb 56383 [(31789,290), (31812,512)] (by decide +kernel)
private theorem r56384 : OptReplay.Span certDb 56384 56385 :=
  OptReplay.advanceRup certDb 56384 [(31841,258), (573,512)] (by decide +kernel)
private theorem r56385 : OptReplay.Span certDb 56385 56386 :=
  OptReplay.advanceRup certDb 56385 [(31825,378), (416,512)] (by decide +kernel)
private theorem r56386 : OptReplay.Span certDb 56386 56387 :=
  OptReplay.advanceRup certDb 56386 [(31285,506), (22399,512)] (by decide +kernel)
private theorem r56387 : OptReplay.Span certDb 56387 56388 :=
  OptReplay.advanceRup certDb 56387 [(31436,509), (56108,512)] (by decide +kernel)
private theorem r56388 : OptReplay.Span certDb 56388 56389 :=
  OptReplay.advanceRup certDb 56388 [(31945,398), (209,512)] (by decide +kernel)
private theorem r56389 : OptReplay.Span certDb 56389 56390 :=
  OptReplay.advanceRup certDb 56389 [(31954,372), (3853,512)] (by decide +kernel)
private theorem r56390 : OptReplay.Span certDb 56390 56391 :=
  OptReplay.advanceRup certDb 56390 [(31826,368), (496,512)] (by decide +kernel)
private theorem r56391 : OptReplay.Span certDb 56391 56392 :=
  OptReplay.advanceRup certDb 56391 [(31765,376), (3708,512)] (by decide +kernel)
private theorem r56392 : OptReplay.Span certDb 56392 56393 :=
  OptReplay.advanceRup certDb 56392 [(32010,346), (614,512)] (by decide +kernel)
private theorem r56393 : OptReplay.Span certDb 56393 56394 :=
  OptReplay.advanceRup certDb 56393 [(32169,362), (535,512)] (by decide +kernel)
private theorem r56394 : OptReplay.Span certDb 56394 56395 :=
  OptReplay.advanceRup certDb 56394 [(32252,282), (674,512)] (by decide +kernel)
private theorem r56395 : OptReplay.Span certDb 56395 56396 :=
  OptReplay.advanceRup certDb 56395 [(32210,258), (22087,512)] (by decide +kernel)
private theorem r56396 : OptReplay.Span certDb 56396 56397 :=
  OptReplay.advanceRup certDb 56396 [(32130,126), (37950,512)] (by decide +kernel)
private theorem r56397 : OptReplay.Span certDb 56397 56398 :=
  OptReplay.advanceRup certDb 56397 [(32018,382), (3340,512)] (by decide +kernel)
private theorem r56398 : OptReplay.Span certDb 56398 56399 :=
  OptReplay.advanceRup certDb 56398 [(32100,372), (32087,512)] (by decide +kernel)
private theorem r56399 : OptReplay.Span certDb 56399 56400 :=
  OptReplay.advanceRup certDb 56399 [(32046,372), (55986,512)] (by decide +kernel)
private theorem r56400 : OptReplay.Span certDb 56400 56401 :=
  OptReplay.advanceRup certDb 56400 [(32149,372), (463,512)] (by decide +kernel)
private theorem r56401 : OptReplay.Span certDb 56401 56402 :=
  OptReplay.advanceRup certDb 56401 [(32070,364), (462,512)] (by decide +kernel)
private theorem r56402 : OptReplay.Span certDb 56402 56403 :=
  OptReplay.advanceRup certDb 56402 [(32241,368), (502,512)] (by decide +kernel)
private theorem r56403 : OptReplay.Span certDb 56403 56404 :=
  OptReplay.advanceRup certDb 56403 [(32122,508), (1467,512)] (by decide +kernel)
private theorem r56404 : OptReplay.Span certDb 56404 56405 :=
  OptReplay.advanceRup certDb 56404 [(32230,510), (7,512)] (by decide +kernel)
private theorem r56405 : OptReplay.Span certDb 56405 56406 :=
  OptReplay.advanceRup certDb 56405 [(31991,372), (3353,512)] (by decide +kernel)
private theorem r56406 : OptReplay.Span certDb 56406 56407 :=
  OptReplay.advanceRup certDb 56406 [(32061,372), (32087,512)] (by decide +kernel)
private theorem r56407 : OptReplay.Span certDb 56407 56408 :=
  OptReplay.advanceRup certDb 56407 [(32145,496), (2159,512)] (by decide +kernel)
private theorem r56408 : OptReplay.Span certDb 56408 56409 :=
  OptReplay.advanceRup certDb 56408 [(32339,286), (18506,512)] (by decide +kernel)
private theorem r56409 : OptReplay.Span certDb 56409 56410 :=
  OptReplay.advanceRup certDb 56409 [(32387,286), (18506,512)] (by decide +kernel)
private theorem r56410 : OptReplay.Span certDb 56410 56411 :=
  OptReplay.advanceRup certDb 56410 [(32477,286), (3839,512)] (by decide +kernel)
private theorem r56411 : OptReplay.Span certDb 56411 56412 :=
  OptReplay.advanceRup certDb 56411 [(32515,334), (507,512)] (by decide +kernel)
private theorem r56412 : OptReplay.Span certDb 56412 56413 :=
  OptReplay.advanceRup certDb 56412 [(32611,10), (55959,512)] (by decide +kernel)
private theorem r56413 : OptReplay.Span certDb 56413 56414 :=
  OptReplay.advanceRup certDb 56413 [(32436,346), (610,512)] (by decide +kernel)
private theorem r56414 : OptReplay.Span certDb 56414 56415 :=
  OptReplay.advanceRup certDb 56414 [(32342,286), (3850,512)] (by decide +kernel)
private theorem r56415 : OptReplay.Span certDb 56415 56416 :=
  OptReplay.advanceRup certDb 56415 [(32351,310), (47661,512)] (by decide +kernel)
private theorem r56416 : OptReplay.Span certDb 56416 56417 :=
  OptReplay.advanceRup certDb 56416 [(32325,262), (4963,512)] (by decide +kernel)
private theorem r56417 : OptReplay.Span certDb 56417 56418 :=
  OptReplay.advanceRup certDb 56417 [(32482,258), (751,512)] (by decide +kernel)
private theorem r56418 : OptReplay.Span certDb 56418 56419 :=
  OptReplay.advanceRup certDb 56418 [(32475,290), (50525,512)] (by decide +kernel)
private theorem r56419 : OptReplay.Span certDb 56419 56420 :=
  OptReplay.advanceRup certDb 56419 [(32510,94), (46560,512)] (by decide +kernel)
private theorem r56420 : OptReplay.Span certDb 56420 56421 :=
  OptReplay.advanceRup certDb 56420 [(32371,94), (28972,512)] (by decide +kernel)
private theorem r56421 : OptReplay.Span certDb 56421 56422 :=
  OptReplay.advanceRup certDb 56421 [(32517,334), (505,512)] (by decide +kernel)
private theorem r56422 : OptReplay.Span certDb 56422 56423 :=
  OptReplay.advanceRup certDb 56422 [(32406,262), (631,512)] (by decide +kernel)
private theorem r56423 : OptReplay.Span certDb 56423 56424 :=
  OptReplay.advanceRup certDb 56423 [(32629,450), (28486,512)] (by decide +kernel)
private theorem r56424 : OptReplay.Span certDb 56424 56425 :=
  OptReplay.advanceRup certDb 56424 [(32628,394), (46595,512)] (by decide +kernel)
private theorem r56425 : OptReplay.Span certDb 56425 56426 :=
  OptReplay.advanceRup certDb 56425 [(32630,336), (616,512)] (by decide +kernel)
private theorem r56426 : OptReplay.Span certDb 56426 56427 :=
  OptReplay.advanceRup certDb 56426 [(32591,336), (494,512)] (by decide +kernel)
private theorem r56427 : OptReplay.Span certDb 56427 56428 :=
  OptReplay.advanceRup certDb 56427 [(32292,344), (431,512)] (by decide +kernel)
private theorem r56428 : OptReplay.Span certDb 56428 56429 :=
  OptReplay.advanceRup certDb 56428 [(32374,334), (3822,512)] (by decide +kernel)
private theorem r56429 : OptReplay.Span certDb 56429 56430 :=
  OptReplay.advanceRup certDb 56429 [(32608,346), (51597,512)] (by decide +kernel)
private theorem r56430 : OptReplay.Span certDb 56430 56431 :=
  OptReplay.advanceRup certDb 56430 [(32531,258), (52772,512)] (by decide +kernel)
private theorem r56431 : OptReplay.Span certDb 56431 56432 :=
  OptReplay.advanceRup certDb 56431 [(32573,258), (25125,512)] (by decide +kernel)
private theorem r56432 : OptReplay.Span certDb 56432 56433 :=
  OptReplay.advanceRup certDb 56432 [(32364,266), (674,512)] (by decide +kernel)
private theorem r56433 : OptReplay.Span certDb 56433 56434 :=
  OptReplay.advanceRup certDb 56433 [(32498,79), (56058,512)] (by decide +kernel)
private theorem r56434 : OptReplay.Span certDb 56434 56435 :=
  OptReplay.advanceRup certDb 56434 [(32543,334), (505,512)] (by decide +kernel)
private theorem r56435 : OptReplay.Span certDb 56435 56436 :=
  OptReplay.advanceRup certDb 56435 [(32314,278), (635,512)] (by decide +kernel)
private theorem r56436 : OptReplay.Span certDb 56436 56437 :=
  OptReplay.advanceRup certDb 56436 [(32545,406), (364,512)] (by decide +kernel)
private theorem r56437 : OptReplay.Span certDb 56437 56438 :=
  OptReplay.advanceRup certDb 56437 [(32571,284), (31810,512)] (by decide +kernel)
private theorem r56438 : OptReplay.Span certDb 56438 56439 :=
  OptReplay.advanceRup certDb 56438 [(32496,276), (706,512)] (by decide +kernel)
private theorem r56439 : OptReplay.Span certDb 56439 56440 :=
  OptReplay.advanceRup certDb 56439 [(32606,284), (706,512)] (by decide +kernel)
private theorem r56440 : OptReplay.Span certDb 56440 56441 :=
  OptReplay.advanceRup certDb 56440 [(32581,496), (49935,512)] (by decide +kernel)
private theorem r56441 : OptReplay.Span certDb 56441 56442 :=
  OptReplay.advanceRup certDb 56441 [(32747,98), (55945,512)] (by decide +kernel)
private theorem r56442 : OptReplay.Span certDb 56442 56443 :=
  OptReplay.advanceRup certDb 56442 [(32697,26), (1211,512)] (by decide +kernel)
private theorem r56443 : OptReplay.Span certDb 56443 56444 :=
  OptReplay.advanceRup certDb 56443 [(33493,118), (56114,512)] (by decide +kernel)
private theorem r56444 : OptReplay.Span certDb 56444 56445 :=
  OptReplay.advanceRup certDb 56444 [(33469,118), (49951,512)] (by decide +kernel)
private theorem r56445 : OptReplay.Span certDb 56445 56446 :=
  OptReplay.advanceRup certDb 56445 [(33556,94), (56039,512)] (by decide +kernel)
private theorem r56446 : OptReplay.Span certDb 56446 56447 :=
  OptReplay.advanceRup certDb 56446 [(33595,310), (3311,512)] (by decide +kernel)
private theorem r56447 : OptReplay.Span certDb 56447 56448 :=
  OptReplay.advanceRup certDb 56447 [(33552,30), (33549,512)] (by decide +kernel)
private theorem r56448 : OptReplay.Span certDb 56448 56449 :=
  OptReplay.advanceRup certDb 56448 [(33425,22), (55998,512)] (by decide +kernel)
private theorem r56449 : OptReplay.Span certDb 56449 56450 :=
  OptReplay.advanceRup certDb 56449 [(33382,106), (38302,512)] (by decide +kernel)
private theorem r56450 : OptReplay.Span certDb 56450 56451 :=
  OptReplay.advanceRup certDb 56450 [(32742,444), (56016,512)] (by decide +kernel)
private theorem r56451 : OptReplay.Span certDb 56451 56452 :=
  OptReplay.advanceRup certDb 56451 [(32671,450), (45649,512)] (by decide +kernel)
private theorem r56452 : OptReplay.Span certDb 56452 56453 :=
  OptReplay.advanceRup certDb 56452 [(32736,364), (463,512)] (by decide +kernel)
private theorem r56453 : OptReplay.Span certDb 56453 56454 :=
  OptReplay.advanceRup certDb 56453 [(33857,144), (1015,512)] (by decide +kernel)
private theorem r56454 : OptReplay.Span certDb 56454 56455 :=
  OptReplay.advanceRup certDb 56454 [(32818,188), (5978,512)] (by decide +kernel)
private theorem r56455 : OptReplay.Span certDb 56455 56456 :=
  OptReplay.advanceRup certDb 56455 [(33076,148), (47012,512)] (by decide +kernel)
private theorem r56456 : OptReplay.Span certDb 56456 56457 :=
  OptReplay.advanceRup certDb 56456 [(32756,74), (50041,512)] (by decide +kernel)
private theorem r56457 : OptReplay.Span certDb 56457 56458 :=
  OptReplay.advanceRup certDb 56457 [(32783,107), (33436,512)] (by decide +kernel)
private theorem r56458 : OptReplay.Span certDb 56458 56459 :=
  OptReplay.advanceRup certDb 56458 [(32720,274), (47018,512)] (by decide +kernel)
private theorem r56459 : OptReplay.Span certDb 56459 56460 :=
  OptReplay.advanceRup certDb 56459 [(32780,34), (56077,512)] (by decide +kernel)
private theorem r56460 : OptReplay.Span certDb 56460 56461 :=
  OptReplay.advanceRup certDb 56460 [(33558,30), (1052,512)] (by decide +kernel)
private theorem r56461 : OptReplay.Span certDb 56461 56462 :=
  OptReplay.advanceRup certDb 56461 [(33605,86), (48800,512)] (by decide +kernel)
private theorem r56462 : OptReplay.Span certDb 56462 56463 :=
  OptReplay.advanceRup certDb 56462 [(33495,362), (44589,512)] (by decide +kernel)
private theorem r56463 : OptReplay.Span certDb 56463 56464 :=
  OptReplay.advanceRup certDb 56463 [(32698,298), (733,512)] (by decide +kernel)
private theorem r56464 : OptReplay.Span certDb 56464 56465 :=
  OptReplay.advanceRup certDb 56464 [(32799,362), (42197,512)] (by decide +kernel)
private theorem r56465 : OptReplay.Span certDb 56465 56466 :=
  OptReplay.advanceRup certDb 56465 [(32738,62), (6480,512)] (by decide +kernel)
private theorem r56466 : OptReplay.Span certDb 56466 56467 :=
  OptReplay.advanceRup certDb 56466 [(33449,404), (367,512)] (by decide +kernel)
private theorem r56467 : OptReplay.Span certDb 56467 56468 :=
  OptReplay.advanceRup certDb 56467 [(33563,392), (3087,512)] (by decide +kernel)
private theorem r56468 : OptReplay.Span certDb 56468 56469 :=
  OptReplay.advanceRup certDb 56468 [(33676,148), (47012,512)] (by decide +kernel)
private theorem r56469 : OptReplay.Span certDb 56469 56470 :=
  OptReplay.advanceRup certDb 56469 [(33812,220), (5638,512)] (by decide +kernel)
private theorem r56470 : OptReplay.Span certDb 56470 56471 :=
  OptReplay.advanceRup certDb 56470 [(34479,384), (19060,512)] (by decide +kernel)
private theorem r56471 : OptReplay.Span certDb 56471 56472 :=
  OptReplay.advanceRup certDb 56471 [(42596,368), (4092,512)] (by decide +kernel)
private theorem r56472 : OptReplay.Span certDb 56472 56473 :=
  OptReplay.advanceRup certDb 56472 [(37474,448), (1658,512)] (by decide +kernel)
private theorem r56473 : OptReplay.Span certDb 56473 56474 :=
  OptReplay.advanceRup certDb 56473 [(34663,334), (665,512)] (by decide +kernel)
private theorem r56474 : OptReplay.Span certDb 56474 56475 :=
  OptReplay.advanceRup certDb 56474 [(34499,294), (589,512)] (by decide +kernel)
private theorem r56475 : OptReplay.Span certDb 56475 56476 :=
  OptReplay.advanceRup certDb 56475 [(34470,42), (1124,512)] (by decide +kernel)
private theorem r56476 : OptReplay.Span certDb 56476 56477 :=
  OptReplay.advanceRup certDb 56476 [(34525,54), (37698,512)] (by decide +kernel)
private theorem r56477 : OptReplay.Span certDb 56477 56478 :=
  OptReplay.advanceRup certDb 56477 [(34462,429), (50231,512)] (by decide +kernel)
private theorem r56478 : OptReplay.Span certDb 56478 56479 :=
  OptReplay.advanceRup certDb 56478 [(33869,420), (184,512)] (by decide +kernel)
private theorem r56479 : OptReplay.Span certDb 56479 56480 :=
  OptReplay.advanceRup certDb 56479 [(34445,460), (24343,512)] (by decide +kernel)
private theorem r56480 : OptReplay.Span certDb 56480 56481 :=
  OptReplay.advanceRup certDb 56480 [(33867,190), (55997,512)] (by decide +kernel)
private theorem r56481 : OptReplay.Span certDb 56481 56482 :=
  OptReplay.advanceRup certDb 56481 [(34351,148), (47012,512)] (by decide +kernel)
private theorem r56482 : OptReplay.Span certDb 56482 56483 :=
  OptReplay.advanceRup certDb 56482 [(34053,204), (52073,512)] (by decide +kernel)
private theorem r56483 : OptReplay.Span certDb 56483 56484 :=
  OptReplay.advanceRup certDb 56483 [(34374,450), (45649,512)] (by decide +kernel)
private theorem r56484 : OptReplay.Span certDb 56484 56485 :=
  OptReplay.advanceRup certDb 56484 [(34475,450), (27317,512)] (by decide +kernel)
private theorem r56485 : OptReplay.Span certDb 56485 56486 :=
  OptReplay.advanceRup certDb 56485 [(33988,448), (2455,512)] (by decide +kernel)
private theorem r56486 : OptReplay.Span certDb 56486 56487 :=
  OptReplay.advanceRup certDb 56486 [(34461,448), (56154,512)] (by decide +kernel)
private theorem r56487 : OptReplay.Span certDb 56487 56488 :=
  OptReplay.advanceRup certDb 56487 [(34506,270), (32420,512)] (by decide +kernel)
private theorem r56488 : OptReplay.Span certDb 56488 56489 :=
  OptReplay.advanceRup certDb 56488 [(34618,374), (52114,512)] (by decide +kernel)
private theorem r56489 : OptReplay.Span certDb 56489 56490 :=
  OptReplay.advanceRup certDb 56489 [(34402,115), (22115,512)] (by decide +kernel)
private theorem r56490 : OptReplay.Span certDb 56490 56491 :=
  OptReplay.advanceRup certDb 56490 [(34311,118), (1080,512)] (by decide +kernel)
private theorem r56491 : OptReplay.Span certDb 56491 56492 :=
  OptReplay.advanceRup certDb 56491 [(33880,508), (1497,512)] (by decide +kernel)
private theorem r56492 : OptReplay.Span certDb 56492 56493 :=
  OptReplay.advanceRup certDb 56492 [(34622,372), (3922,512)] (by decide +kernel)
private theorem r56493 : OptReplay.Span certDb 56493 56494 :=
  OptReplay.advanceRup certDb 56493 [(36568,192), (878,512)] (by decide +kernel)
private theorem r56494 : OptReplay.Span certDb 56494 56495 :=
  OptReplay.advanceRup certDb 56494 [(36576,318), (49040,512)] (by decide +kernel)
private theorem r56495 : OptReplay.Span certDb 56495 56496 :=
  OptReplay.advanceRup certDb 56495 [(34920,318), (25949,512)] (by decide +kernel)
private theorem r56496 : OptReplay.Span certDb 56496 56497 :=
  OptReplay.advanceRup certDb 56496 [(34950,310), (628,512)] (by decide +kernel)
private theorem r56497 : OptReplay.Span certDb 56497 56498 :=
  OptReplay.advanceRup certDb 56497 [(35736,174), (56128,512)] (by decide +kernel)
private theorem r56498 : OptReplay.Span certDb 56498 56499 :=
  OptReplay.advanceRup certDb 56498 [(34793,310), (698,512)] (by decide +kernel)
private theorem r56499 : OptReplay.Span certDb 56499 56500 :=
  OptReplay.advanceRup certDb 56499 [(37259,320), (33575,512)] (by decide +kernel)
private theorem r56500 : OptReplay.Span certDb 56500 56501 :=
  OptReplay.advanceRup certDb 56500 [(36255,366), (510,512)] (by decide +kernel)
private theorem r56501 : OptReplay.Span certDb 56501 56502 :=
  OptReplay.advanceRup certDb 56501 [(36564,304), (676,512)] (by decide +kernel)
private theorem r56502 : OptReplay.Span certDb 56502 56503 :=
  OptReplay.advanceRup certDb 56502 [(35900,106), (18505,512)] (by decide +kernel)
private theorem r56503 : OptReplay.Span certDb 56503 56504 :=
  OptReplay.advanceRup certDb 56503 [(34975,78), (42189,512)] (by decide +kernel)
private theorem r56504 : OptReplay.Span certDb 56504 56505 :=
  OptReplay.advanceRup certDb 56504 [(36463,118), (22384,512)] (by decide +kernel)
private theorem r56505 : OptReplay.Span certDb 56505 56506 :=
  OptReplay.advanceRup certDb 56505 [(34680,86), (34627,512)] (by decide +kernel)
private theorem r56506 : OptReplay.Span certDb 56506 56507 :=
  OptReplay.advanceRup certDb 56506 [(34727,126), (55993,512)] (by decide +kernel)
private theorem r56507 : OptReplay.Span certDb 56507 56508 :=
  OptReplay.advanceRup certDb 56507 [(35850,2), (48709,512)] (by decide +kernel)
private theorem r56508 : OptReplay.Span certDb 56508 56509 :=
  OptReplay.advanceRup certDb 56508 [(34671,290), (568,512)] (by decide +kernel)
private theorem r56509 : OptReplay.Span certDb 56509 56510 :=
  OptReplay.advanceRup certDb 56509 [(36418,408), (2160,512)] (by decide +kernel)
private theorem r56510 : OptReplay.Span certDb 56510 56511 :=
  OptReplay.advanceRup certDb 56510 [(35094,464), (2971,512)] (by decide +kernel)
private theorem r56511 : OptReplay.Span certDb 56511 56512 :=
  OptReplay.advanceRup certDb 56511 [(35019,236), (47592,512)] (by decide +kernel)
private theorem r56512 : OptReplay.Span certDb 56512 56513 :=
  OptReplay.advanceRup certDb 56512 [(36565,408), (42328,512)] (by decide +kernel)
private theorem r56513 : OptReplay.Span certDb 56513 56514 :=
  OptReplay.advanceRup certDb 56513 [(36358,428), (28038,512)] (by decide +kernel)
private theorem r56514 : OptReplay.Span certDb 56514 56515 :=
  OptReplay.advanceRup certDb 56514 [(45487,404), (35665,512)] (by decide +kernel)
private theorem r56515 : OptReplay.Span certDb 56515 56516 :=
  OptReplay.advanceRup certDb 56515 [(35991,428), (34779,512)] (by decide +kernel)
private theorem r56516 : OptReplay.Span certDb 56516 56517 :=
  OptReplay.advanceRup certDb 56516 [(35703,400), (35702,512)] (by decide +kernel)
private theorem r56517 : OptReplay.Span certDb 56517 56518 :=
  OptReplay.advanceRup certDb 56517 [(36571,384), (40362,512)] (by decide +kernel)
private theorem r56518 : OptReplay.Span certDb 56518 56519 :=
  OptReplay.advanceRup certDb 56518 [(36431,404), (40120,512)] (by decide +kernel)
private theorem r56519 : OptReplay.Span certDb 56519 56520 :=
  OptReplay.advanceRup certDb 56519 [(36411,229), (53812,512)] (by decide +kernel)
private theorem r56520 : OptReplay.Span certDb 56520 56521 :=
  OptReplay.advanceRup certDb 56520 [(35119,220), (930,512)] (by decide +kernel)
private theorem r56521 : OptReplay.Span certDb 56521 56522 :=
  OptReplay.advanceRup certDb 56521 [(34666,332), (32737,512)] (by decide +kernel)
private theorem r56522 : OptReplay.Span certDb 56522 56523 :=
  OptReplay.advanceRup certDb 56522 [(35734,176), (967,512)] (by decide +kernel)
private theorem r56523 : OptReplay.Span certDb 56523 56524 :=
  OptReplay.advanceRup certDb 56523 [(35380,200), (983,512)] (by decide +kernel)
private theorem r56524 : OptReplay.Span certDb 56524 56525 :=
  OptReplay.advanceRup certDb 56524 [(47525,176), (911,512)] (by decide +kernel)
private theorem r56525 : OptReplay.Span certDb 56525 56526 :=
  OptReplay.advanceRup certDb 56525 [(36002,208), (5889,512)] (by decide +kernel)
private theorem r56526 : OptReplay.Span certDb 56526 56527 :=
  OptReplay.advanceRup certDb 56526 [(35371,217), (39210,512)] (by decide +kernel)
private theorem r56527 : OptReplay.Span certDb 56527 56528 :=
  OptReplay.advanceRup certDb 56527 [(36416,128), (1044,512)] (by decide +kernel)
private theorem r56528 : OptReplay.Span certDb 56528 56529 :=
  OptReplay.advanceRup certDb 56528 [(35378,342), (32340,512)] (by decide +kernel)
private theorem r56529 : OptReplay.Span certDb 56529 56530 :=
  OptReplay.advanceRup certDb 56529 [(36454,206), (43577,512)] (by decide +kernel)
private theorem r56530 : OptReplay.Span certDb 56530 56531 :=
  OptReplay.advanceRup certDb 56530 [(34684,366), (48340,512)] (by decide +kernel)
private theorem r56531 : OptReplay.Span certDb 56531 56532 :=
  OptReplay.advanceRup certDb 56531 [(35104,38), (37699,512)] (by decide +kernel)
private theorem r56532 : OptReplay.Span certDb 56532 56533 :=
  OptReplay.advanceRup certDb 56532 [(34827,6), (44438,512)] (by decide +kernel)
private theorem r56533 : OptReplay.Span certDb 56533 56534 :=
  OptReplay.advanceRup certDb 56533 [(34859,94), (46560,512)] (by decide +kernel)
private theorem r56534 : OptReplay.Span certDb 56534 56535 :=
  OptReplay.advanceRup certDb 56534 [(35318,378), (427,512)] (by decide +kernel)
private theorem r56535 : OptReplay.Span certDb 56535 56536 :=
  OptReplay.advanceRup certDb 56535 [(35325,10), (55924,512)] (by decide +kernel)
private theorem r56536 : OptReplay.Span certDb 56536 56537 :=
  OptReplay.advanceRup certDb 56536 [(36556,384), (370,512)] (by decide +kernel)
private theorem r56537 : OptReplay.Span certDb 56537 56538 :=
  OptReplay.advanceRup certDb 56537 [(35181,392), (371,512)] (by decide +kernel)
private theorem r56538 : OptReplay.Span certDb 56538 56539 :=
  OptReplay.advanceRup certDb 56538 [(34856,504), (68,512)] (by decide +kernel)
private theorem r56539 : OptReplay.Span certDb 56539 56540 :=
  OptReplay.advanceRup certDb 56539 [(36566,480), (204,512)] (by decide +kernel)
private theorem r56540 : OptReplay.Span certDb 56540 56541 :=
  OptReplay.advanceRup certDb 56540 [(36067,432), (123,512)] (by decide +kernel)
private theorem r56541 : OptReplay.Span certDb 56541 56542 :=
  OptReplay.advanceRup certDb 56541 [(36371,432), (275,512)] (by decide +kernel)
private theorem r56542 : OptReplay.Span certDb 56542 56543 :=
  OptReplay.advanceRup certDb 56542 [(36563,164), (17266,512)] (by decide +kernel)
private theorem r56543 : OptReplay.Span certDb 56543 56544 :=
  OptReplay.advanceRup certDb 56543 [(36562,228), (900,512)] (by decide +kernel)
private theorem r56544 : OptReplay.Span certDb 56544 56545 :=
  OptReplay.advanceRup certDb 56544 [(36560,424), (295,512)] (by decide +kernel)
private theorem r56545 : OptReplay.Span certDb 56545 56546 :=
  OptReplay.advanceRup certDb 56545 [(35179,396), (98,512)] (by decide +kernel)
private theorem r56546 : OptReplay.Span certDb 56546 56547 :=
  OptReplay.advanceRup certDb 56546 [(35182,428), (49345,512)] (by decide +kernel)
private theorem r56547 : OptReplay.Span certDb 56547 56548 :=
  OptReplay.advanceRup certDb 56547 [(34869,432), (36794,512)] (by decide +kernel)
private theorem r56548 : OptReplay.Span certDb 56548 56549 :=
  OptReplay.advanceRup certDb 56548 [(36503,392), (34930,512)] (by decide +kernel)
private theorem r56549 : OptReplay.Span certDb 56549 56550 :=
  OptReplay.advanceRup certDb 56549 [(50269,424), (168,512)] (by decide +kernel)
private theorem r56550 : OptReplay.Span certDb 56550 56551 :=
  OptReplay.advanceRup certDb 56550 [(34775,284), (562,512)] (by decide +kernel)
private theorem r56551 : OptReplay.Span certDb 56551 56552 :=
  OptReplay.advanceRup certDb 56551 [(34792,276), (722,512)] (by decide +kernel)
private theorem r56552 : OptReplay.Span certDb 56552 56553 :=
  OptReplay.advanceRup certDb 56552 [(38421,412), (290,512)] (by decide +kernel)
private theorem r56553 : OptReplay.Span certDb 56553 56554 :=
  OptReplay.advanceRup certDb 56553 [(36867,388), (45711,512)] (by decide +kernel)
private theorem r56554 : OptReplay.Span certDb 56554 56555 :=
  OptReplay.advanceRup certDb 56554 [(38045,476), (27,512)] (by decide +kernel)
private theorem r56555 : OptReplay.Span certDb 56555 56556 :=
  OptReplay.advanceRup certDb 56555 [(37994,366), (504,512)] (by decide +kernel)
private theorem r56556 : OptReplay.Span certDb 56556 56557 :=
  OptReplay.advanceRup certDb 56556 [(38433,500), (87,512)] (by decide +kernel)
private theorem r56557 : OptReplay.Span certDb 56557 56558 :=
  OptReplay.advanceRup certDb 56557 [(38503,420), (222,512)] (by decide +kernel)
private theorem r56558 : OptReplay.Span certDb 56558 56559 :=
  OptReplay.advanceRup certDb 56558 [(38376,390), (8,512)] (by decide +kernel)
private theorem r56559 : OptReplay.Span certDb 56559 56560 :=
  OptReplay.advanceRup certDb 56559 [(36869,388), (45711,512)] (by decide +kernel)
private theorem r56560 : OptReplay.Span certDb 56560 56561 :=
  OptReplay.advanceRup certDb 56560 [(37980,458), (19984,512)] (by decide +kernel)
private theorem r56561 : OptReplay.Span certDb 56561 56562 :=
  OptReplay.advanceRup certDb 56561 [(36916,444), (23601,512)] (by decide +kernel)
private theorem r56562 : OptReplay.Span certDb 56562 56563 :=
  OptReplay.advanceRup certDb 56562 [(36608,327), (25330,512)] (by decide +kernel)
private theorem r56563 : OptReplay.Span certDb 56563 56564 :=
  OptReplay.advanceRup certDb 56563 [(37455,420), (45711,512)] (by decide +kernel)
private theorem r56564 : OptReplay.Span certDb 56564 56565 :=
  OptReplay.advanceRup certDb 56564 [(38470,42), (1220,512)] (by decide +kernel)
private theorem r56565 : OptReplay.Span certDb 56565 56566 :=
  OptReplay.advanceRup certDb 56565 [(36790,98), (55945,512)] (by decide +kernel)
private theorem r56566 : OptReplay.Span certDb 56566 56567 :=
  OptReplay.advanceRup certDb 56566 [(37944,495), (23587,512)] (by decide +kernel)
private theorem r56567 : OptReplay.Span certDb 56567 56568 :=
  OptReplay.advanceRup certDb 56567 [(38213,478), (2688,512)] (by decide +kernel)
private theorem r56568 : OptReplay.Span certDb 56568 56569 :=
  OptReplay.advanceRup certDb 56568 [(38505,356), (4282,512)] (by decide +kernel)
private theorem r56569 : OptReplay.Span certDb 56569 56570 :=
  OptReplay.advanceRup certDb 56569 [(37830,381), (25340,512)] (by decide +kernel)
private theorem r56570 : OptReplay.Span certDb 56570 56571 :=
  OptReplay.advanceRup certDb 56570 [(37912,284), (706,512)] (by decide +kernel)
private theorem r56571 : OptReplay.Span certDb 56571 56572 :=
  OptReplay.advanceRup certDb 56571 [(37812,300), (732,512)] (by decide +kernel)
private theorem r56572 : OptReplay.Span certDb 56572 56573 :=
  OptReplay.advanceRup certDb 56572 [(37991,462), (56566,512)] (by decide +kernel)
private theorem r56573 : OptReplay.Span certDb 56573 56574 :=
  OptReplay.advanceRup certDb 56573 [(38457,276), (722,512)] (by decide +kernel)
private theorem r56574 : OptReplay.Span certDb 56574 56575 :=
  OptReplay.advanceRup certDb 56574 [(38489,282), (55992,512)] (by decide +kernel)
private theorem r56575 : OptReplay.Span certDb 56575 56576 :=
  OptReplay.advanceRup certDb 56575 [(38058,94), (46555,512)] (by decide +kernel)
private theorem r56576 : OptReplay.Span certDb 56576 56577 :=
  OptReplay.advanceRup certDb 56576 [(38424,82), (42666,512)] (by decide +kernel)
private theorem r56577 : OptReplay.Span certDb 56577 56578 :=
  OptReplay.advanceRup certDb 56577 [(36757,110), (6481,512)] (by decide +kernel)
private theorem r56578 : OptReplay.Span certDb 56578 56579 :=
  OptReplay.advanceRup certDb 56578 [(38389,258), (38506,512)] (by decide +kernel)
private theorem r56579 : OptReplay.Span certDb 56579 56580 :=
  OptReplay.advanceRup certDb 56579 [(36788,262), (755,512)] (by decide +kernel)
private theorem r56580 : OptReplay.Span certDb 56580 56581 :=
  OptReplay.advanceRup certDb 56580 [(36865,388), (37476,512)] (by decide +kernel)
private theorem r56581 : OptReplay.Span certDb 56581 56582 :=
  OptReplay.advanceRup certDb 56581 [(36609,360), (491,512)] (by decide +kernel)
private theorem r56582 : OptReplay.Span certDb 56582 56583 :=
  OptReplay.advanceRup certDb 56582 [(36812,392), (169,512)] (by decide +kernel)
private theorem r56583 : OptReplay.Span certDb 56583 56584 :=
  OptReplay.advanceRup certDb 56583 [(37065,488), (49398,512)] (by decide +kernel)
private theorem r56584 : OptReplay.Span certDb 56584 56585 :=
  OptReplay.advanceRup certDb 56584 [(37059,22), (40102,512)] (by decide +kernel)
private theorem r56585 : OptReplay.Span certDb 56585 56586 :=
  OptReplay.advanceRup certDb 56585 [(36931,188), (47538,512)] (by decide +kernel)
private theorem r56586 : OptReplay.Span certDb 56586 56587 :=
  OptReplay.advanceRup certDb 56586 [(36876,240), (843,512)] (by decide +kernel)
private theorem r56587 : OptReplay.Span certDb 56587 56588 :=
  OptReplay.advanceRup certDb 56587 [(36714,262), (555,512)] (by decide +kernel)
private theorem r56588 : OptReplay.Span certDb 56588 56589 :=
  OptReplay.advanceRup certDb 56588 [(37990,460), (40120,512)] (by decide +kernel)
private theorem r56589 : OptReplay.Span certDb 56589 56590 :=
  OptReplay.advanceRup certDb 56589 [(38350,508), (33,512)] (by decide +kernel)
private theorem r56590 : OptReplay.Span certDb 56590 56591 :=
  OptReplay.advanceRup certDb 56590 [(37937,310), (628,512)] (by decide +kernel)
private theorem r56591 : OptReplay.Span certDb 56591 56592 :=
  OptReplay.advanceRup certDb 56591 [(37472,286), (382,512)] (by decide +kernel)
private theorem r56592 : OptReplay.Span certDb 56592 56593 :=
  OptReplay.advanceRup certDb 56592 [(38222,310), (663,512)] (by decide +kernel)
private theorem r56593 : OptReplay.Span certDb 56593 56594 :=
  OptReplay.advanceRup certDb 56593 [(36816,500), (86,512)] (by decide +kernel)
private theorem r56594 : OptReplay.Span certDb 56594 56595 :=
  OptReplay.advanceRup certDb 56594 [(38407,370), (477,512)] (by decide +kernel)
private theorem r56595 : OptReplay.Span certDb 56595 56596 :=
  OptReplay.advanceRup certDb 56595 [(38462,316), (521,512)] (by decide +kernel)
private theorem r56596 : OptReplay.Span certDb 56596 56597 :=
  OptReplay.advanceRup certDb 56596 [(37883,90), (55926,512)] (by decide +kernel)
private theorem r56597 : OptReplay.Span certDb 56597 56598 :=
  OptReplay.advanceRup certDb 56597 [(38425,122), (1066,512)] (by decide +kernel)
private theorem r56598 : OptReplay.Span certDb 56598 56599 :=
  OptReplay.advanceRup certDb 56598 [(36793,98), (56093,512)] (by decide +kernel)
private theorem r56599 : OptReplay.Span certDb 56599 56600 :=
  OptReplay.advanceRup certDb 56599 [(36713,122), (1066,512)] (by decide +kernel)
private theorem r56600 : OptReplay.Span certDb 56600 56601 :=
  OptReplay.advanceRup certDb 56600 [(37481,356), (4595,512)] (by decide +kernel)
private theorem r56601 : OptReplay.Span certDb 56601 56602 :=
  OptReplay.advanceRup certDb 56601 [(38158,300), (641,512)] (by decide +kernel)
private theorem r56602 : OptReplay.Span certDb 56602 56603 :=
  OptReplay.advanceRup certDb 56602 [(38198,348), (24344,512)] (by decide +kernel)
private theorem r56603 : OptReplay.Span certDb 56603 56604 :=
  OptReplay.advanceRup certDb 56603 [(38367,364), (399,512)] (by decide +kernel)
private theorem r56604 : OptReplay.Span certDb 56604 56605 :=
  OptReplay.advanceRup certDb 56604 [(37946,284), (670,512)] (by decide +kernel)
private theorem r56605 : OptReplay.Span certDb 56605 56606 :=
  OptReplay.advanceRup certDb 56605 [(37453,292), (473,512)] (by decide +kernel)
private theorem r56606 : OptReplay.Span certDb 56606 56607 :=
  OptReplay.advanceRup certDb 56606 [(37196,38), (41374,512)] (by decide +kernel)
private theorem r56607 : OptReplay.Span certDb 56607 56608 :=
  OptReplay.advanceRup certDb 56607 [(38387,30), (37698,512)] (by decide +kernel)
private theorem r56608 : OptReplay.Span certDb 56608 56609 :=
  OptReplay.advanceRup certDb 56608 [(38306,282), (571,512)] (by decide +kernel)
private theorem r56609 : OptReplay.Span certDb 56609 56610 :=
  OptReplay.advanceRup certDb 56609 [(37962,338), (414,512)] (by decide +kernel)
private theorem r56610 : OptReplay.Span certDb 56610 56611 :=
  OptReplay.advanceRup certDb 56610 [(38395,22), (1089,512)] (by decide +kernel)
private theorem r56611 : OptReplay.Span certDb 56611 56612 :=
  OptReplay.advanceRup certDb 56611 [(36589,126), (56041,512)] (by decide +kernel)
private theorem r56612 : OptReplay.Span certDb 56612 56613 :=
  OptReplay.advanceRup certDb 56612 [(36585,376), (30923,512)] (by decide +kernel)
private theorem r56613 : OptReplay.Span certDb 56613 56614 :=
  OptReplay.advanceRup certDb 56613 [(37376,480), (2083,512)] (by decide +kernel)
private theorem r56614 : OptReplay.Span certDb 56614 56615 :=
  OptReplay.advanceRup certDb 56614 [(36854,384), (27696,512)] (by decide +kernel)
private theorem r56615 : OptReplay.Span certDb 56615 56616 :=
  OptReplay.advanceRup certDb 56615 [(36905,204), (6164,512)] (by decide +kernel)
private theorem r56616 : OptReplay.Span certDb 56616 56617 :=
  OptReplay.advanceRup certDb 56616 [(48784,200), (44824,512)] (by decide +kernel)
private theorem r56617 : OptReplay.Span certDb 56617 56618 :=
  OptReplay.advanceRup certDb 56617 [(40807,82), (55859,512)] (by decide +kernel)
private theorem r56618 : OptReplay.Span certDb 56618 56619 :=
  OptReplay.advanceRup certDb 56618 [(38860,122), (56459,512)] (by decide +kernel)
private theorem r56619 : OptReplay.Span certDb 56619 56620 :=
  OptReplay.advanceRup certDb 56619 [(39249,262), (4963,512)] (by decide +kernel)
private theorem r56620 : OptReplay.Span certDb 56620 56621 :=
  OptReplay.advanceRup certDb 56620 [(39787,34), (56064,512)] (by decide +kernel)
private theorem r56621 : OptReplay.Span certDb 56621 56622 :=
  OptReplay.advanceRup certDb 56621 [(40850,338), (45525,512)] (by decide +kernel)
private theorem r56622 : OptReplay.Span certDb 56622 56623 :=
  OptReplay.advanceRup certDb 56622 [(38631,22), (35810,512)] (by decide +kernel)
private theorem r56623 : OptReplay.Span certDb 56623 56624 :=
  OptReplay.advanceRup certDb 56623 [(38635,22), (35810,512)] (by decide +kernel)
private theorem r56624 : OptReplay.Span certDb 56624 56625 :=
  OptReplay.advanceRup certDb 56624 [(38957,338), (3969,512)] (by decide +kernel)
private theorem r56625 : OptReplay.Span certDb 56625 56626 :=
  OptReplay.advanceRup certDb 56625 [(40810,358), (36699,512)] (by decide +kernel)
private theorem r56626 : OptReplay.Span certDb 56626 56627 :=
  OptReplay.advanceRup certDb 56626 [(39510,38), (56060,512)] (by decide +kernel)
private theorem r56627 : OptReplay.Span certDb 56627 56628 :=
  OptReplay.advanceRup certDb 56627 [(40473,286), (5289,512)] (by decide +kernel)
private theorem r56628 : OptReplay.Span certDb 56628 56629 :=
  OptReplay.advanceRup certDb 56628 [(40843,334), (665,512)] (by decide +kernel)
private theorem r56629 : OptReplay.Span certDb 56629 56630 :=
  OptReplay.advanceRup certDb 56629 [(40384,374), (3761,512)] (by decide +kernel)
private theorem r56630 : OptReplay.Span certDb 56630 56631 :=
  OptReplay.advanceRup certDb 56630 [(39554,38), (56163,512)] (by decide +kernel)
private theorem r56631 : OptReplay.Span certDb 56631 56632 :=
  OptReplay.advanceRup certDb 56631 [(39253,86), (6876,512)] (by decide +kernel)
private theorem r56632 : OptReplay.Span certDb 56632 56633 :=
  OptReplay.advanceRup certDb 56632 [(38789,310), (698,512)] (by decide +kernel)
private theorem r56633 : OptReplay.Span certDb 56633 56634 :=
  OptReplay.advanceRup certDb 56633 [(38944,6), (29335,512)] (by decide +kernel)
private theorem r56634 : OptReplay.Span certDb 56634 56635 :=
  OptReplay.advanceRup certDb 56634 [(38521,508), (24358,512)] (by decide +kernel)
private theorem r56635 : OptReplay.Span certDb 56635 56636 :=
  OptReplay.advanceRup certDb 56635 [(40567,436), (46690,512)] (by decide +kernel)
private theorem r56636 : OptReplay.Span certDb 56636 56637 :=
  OptReplay.advanceRup certDb 56636 [(38609,500), (86,512)] (by decide +kernel)
private theorem r56637 : OptReplay.Span certDb 56637 56638 :=
  OptReplay.advanceRup certDb 56637 [(40559,508), (28000,512)] (by decide +kernel)
private theorem r56638 : OptReplay.Span certDb 56638 56639 :=
  OptReplay.advanceRup certDb 56638 [(38863,384), (28493,512)] (by decide +kernel)
private theorem r56639 : OptReplay.Span certDb 56639 56640 :=
  OptReplay.advanceRup certDb 56639 [(39917,376), (31122,512)] (by decide +kernel)
private theorem r56640 : OptReplay.Span certDb 56640 56641 :=
  OptReplay.advanceRup certDb 56640 [(40314,432), (279,512)] (by decide +kernel)
private theorem r56641 : OptReplay.Span certDb 56641 56642 :=
  OptReplay.advanceRup certDb 56641 [(40364,420), (45711,512)] (by decide +kernel)
private theorem r56642 : OptReplay.Span certDb 56642 56643 :=
  OptReplay.advanceRup certDb 56642 [(54005,192), (21815,512)] (by decide +kernel)
private theorem r56643 : OptReplay.Span certDb 56643 56644 :=
  OptReplay.advanceRup certDb 56643 [(39208,180), (1006,512)] (by decide +kernel)
private theorem r56644 : OptReplay.Span certDb 56644 56645 :=
  OptReplay.advanceRup certDb 56644 [(39804,188), (47538,512)] (by decide +kernel)
private theorem r56645 : OptReplay.Span certDb 56645 56646 :=
  OptReplay.advanceRup certDb 56645 [(40721,140), (53746,512)] (by decide +kernel)
private theorem r56646 : OptReplay.Span certDb 56646 56647 :=
  OptReplay.advanceRup certDb 56646 [(40686,426), (39800,512)] (by decide +kernel)
private theorem r56647 : OptReplay.Span certDb 56647 56648 :=
  OptReplay.advanceRup certDb 56647 [(38923,256), (753,512)] (by decide +kernel)
private theorem r56648 : OptReplay.Span certDb 56648 56649 :=
  OptReplay.advanceRup certDb 56648 [(38834,256), (5313,512)] (by decide +kernel)
private theorem r56649 : OptReplay.Span certDb 56649 56650 :=
  OptReplay.advanceRup certDb 56649 [(40623,404), (41778,512)] (by decide +kernel)
private theorem r56650 : OptReplay.Span certDb 56650 56651 :=
  OptReplay.advanceRup certDb 56650 [(39225,388), (38361,512)] (by decide +kernel)
private theorem r56651 : OptReplay.Span certDb 56651 56652 :=
  OptReplay.advanceRup certDb 56651 [(41593,428), (51646,512)] (by decide +kernel)
private theorem r56652 : OptReplay.Span certDb 56652 56653 :=
  OptReplay.advanceRup certDb 56652 [(40107,485), (56205,512)] (by decide +kernel)
private theorem r56653 : OptReplay.Span certDb 56653 56654 :=
  OptReplay.advanceRup certDb 56653 [(38748,296), (24052,512)] (by decide +kernel)
private theorem r56654 : OptReplay.Span certDb 56654 56655 :=
  OptReplay.advanceRup certDb 56654 [(39420,241), (54343,512)] (by decide +kernel)
private theorem r56655 : OptReplay.Span certDb 56655 56656 :=
  OptReplay.advanceRup certDb 56655 [(40731,192), (942,512)] (by decide +kernel)
private theorem r56656 : OptReplay.Span certDb 56656 56657 :=
  OptReplay.advanceRup certDb 56656 [(40336,207), (49275,512)] (by decide +kernel)
private theorem r56657 : OptReplay.Span certDb 56657 56658 :=
  OptReplay.advanceRup certDb 56657 [(40500,31), (40516,512)] (by decide +kernel)
private theorem r56658 : OptReplay.Span certDb 56658 56659 :=
  OptReplay.advanceRup certDb 56658 [(38558,214), (49928,512)] (by decide +kernel)
private theorem r56659 : OptReplay.Span certDb 56659 56660 :=
  OptReplay.advanceRup certDb 56659 [(40562,176), (911,512)] (by decide +kernel)
private theorem r56660 : OptReplay.Span certDb 56660 56661 :=
  OptReplay.advanceRup certDb 56660 [(38668,98), (19885,512)] (by decide +kernel)
private theorem r56661 : OptReplay.Span certDb 56661 56662 :=
  OptReplay.advanceRup certDb 56661 [(40849,342), (46590,512)] (by decide +kernel)
private theorem r56662 : OptReplay.Span certDb 56662 56663 :=
  OptReplay.advanceRup certDb 56662 [(40696,282), (55992,512)] (by decide +kernel)
private theorem r56663 : OptReplay.Span certDb 56663 56664 :=
  OptReplay.advanceRup certDb 56663 [(38691,314), (5136,512)] (by decide +kernel)
private theorem r56664 : OptReplay.Span certDb 56664 56665 :=
  OptReplay.advanceRup certDb 56664 [(40358,78), (34844,512)] (by decide +kernel)
private theorem r56665 : OptReplay.Span certDb 56665 56666 :=
  OptReplay.advanceRup certDb 56665 [(40359,78), (42031,512)] (by decide +kernel)
private theorem r56666 : OptReplay.Span certDb 56666 56667 :=
  OptReplay.advanceRup certDb 56666 [(38958,90), (50532,512)] (by decide +kernel)
private theorem r56667 : OptReplay.Span certDb 56667 56668 :=
  OptReplay.advanceRup certDb 56667 [(38693,346), (55992,512)] (by decide +kernel)
private theorem r56668 : OptReplay.Span certDb 56668 56669 :=
  OptReplay.advanceRup certDb 56668 [(39065,266), (32197,512)] (by decide +kernel)
private theorem r56669 : OptReplay.Span certDb 56669 56670 :=
  OptReplay.advanceRup certDb 56669 [(39279,383), (56341,512)] (by decide +kernel)
private theorem r56670 : OptReplay.Span certDb 56670 56671 :=
  OptReplay.advanceRup certDb 56670 [(40694,310), (34707,512)] (by decide +kernel)
private theorem r56671 : OptReplay.Span certDb 56671 56672 :=
  OptReplay.advanceRup certDb 56671 [(40379,420), (49975,512)] (by decide +kernel)
private theorem r56672 : OptReplay.Span certDb 56672 56673 :=
  OptReplay.advanceRup certDb 56672 [(40337,388), (45717,512)] (by decide +kernel)
private theorem r56673 : OptReplay.Span certDb 56673 56674 :=
  OptReplay.advanceRup certDb 56673 [(40109,436), (17098,512)] (by decide +kernel)
private theorem r56674 : OptReplay.Span certDb 56674 56675 :=
  OptReplay.advanceRup certDb 56674 [(40119,460), (40120,512)] (by decide +kernel)
private theorem r56675 : OptReplay.Span certDb 56675 56676 :=
  OptReplay.advanceRup certDb 56675 [(40277,464), (277,512)] (by decide +kernel)
private theorem r56676 : OptReplay.Span certDb 56676 56677 :=
  OptReplay.advanceRup certDb 56676 [(40588,440), (41934,512)] (by decide +kernel)
private theorem r56677 : OptReplay.Span certDb 56677 56678 :=
  OptReplay.advanceRup certDb 56677 [(40551,416), (44742,512)] (by decide +kernel)
private theorem r56678 : OptReplay.Span certDb 56678 56679 :=
  OptReplay.advanceRup certDb 56678 [(45073,296), (39996,512)] (by decide +kernel)
private theorem r56679 : OptReplay.Span certDb 56679 56680 :=
  OptReplay.advanceRup certDb 56679 [(40339,160), (6183,512)] (by decide +kernel)
private theorem r56680 : OptReplay.Span certDb 56680 56681 :=
  OptReplay.advanceRup certDb 56680 [(40665,304), (24055,512)] (by decide +kernel)
private theorem r56681 : OptReplay.Span certDb 56681 56682 :=
  OptReplay.advanceRup certDb 56681 [(39430,337), (25637,512)] (by decide +kernel)
private theorem r56682 : OptReplay.Span certDb 56682 56683 :=
  OptReplay.advanceRup certDb 56682 [(40343,204), (869,512)] (by decide +kernel)
private theorem r56683 : OptReplay.Span certDb 56683 56684 :=
  OptReplay.advanceRup certDb 56683 [(38836,215), (48823,512)] (by decide +kernel)
private theorem r56684 : OptReplay.Span certDb 56684 56685 :=
  OptReplay.advanceRup certDb 56684 [(39276,240), (843,512)] (by decide +kernel)
private theorem r56685 : OptReplay.Span certDb 56685 56686 :=
  OptReplay.advanceRup certDb 56685 [(39215,248), (808,512)] (by decide +kernel)
private theorem r56686 : OptReplay.Span certDb 56686 56687 :=
  OptReplay.advanceRup certDb 56686 [(40499,221), (40509,512)] (by decide +kernel)
private theorem r56687 : OptReplay.Span certDb 56687 56688 :=
  OptReplay.advanceRup certDb 56687 [(39809,240), (854,512)] (by decide +kernel)
private theorem r56688 : OptReplay.Span certDb 56688 56689 :=
  OptReplay.advanceRup certDb 56688 [(41589,144), (997,512)] (by decide +kernel)
private theorem r56689 : OptReplay.Span certDb 56689 56690 :=
  OptReplay.advanceRup certDb 56689 [(42028,278), (42027,512)] (by decide +kernel)
private theorem r56690 : OptReplay.Span certDb 56690 56691 :=
  OptReplay.advanceRup certDb 56690 [(41925,262), (34755,512)] (by decide +kernel)
private theorem r56691 : OptReplay.Span certDb 56691 56692 :=
  OptReplay.advanceRup certDb 56691 [(41459,304), (55982,512)] (by decide +kernel)
private theorem r56692 : OptReplay.Span certDb 56692 56693 :=
  OptReplay.advanceRup certDb 56692 [(44223,320), (5054,512)] (by decide +kernel)
private theorem r56693 : OptReplay.Span certDb 56693 56694 :=
  OptReplay.advanceRup certDb 56693 [(44228,215), (48823,512)] (by decide +kernel)
private theorem r56694 : OptReplay.Span certDb 56694 56695 :=
  OptReplay.advanceRup certDb 56694 [(43603,310), (4242,512)] (by decide +kernel)
private theorem r56695 : OptReplay.Span certDb 56695 56696 :=
  OptReplay.advanceRup certDb 56695 [(43674,376), (3680,512)] (by decide +kernel)
private theorem r56696 : OptReplay.Span certDb 56696 56697 :=
  OptReplay.advanceRup certDb 56696 [(41664,360), (56471,512)] (by decide +kernel)
private theorem r56697 : OptReplay.Span certDb 56697 56698 :=
  OptReplay.advanceRup certDb 56697 [(42150,38), (37983,512)] (by decide +kernel)
private theorem r56698 : OptReplay.Span certDb 56698 56699 :=
  OptReplay.advanceRup certDb 56698 [(42044,38), (49951,512)] (by decide +kernel)
private theorem r56699 : OptReplay.Span certDb 56699 56700 :=
  OptReplay.advanceRup certDb 56699 [(42018,54), (29251,512)] (by decide +kernel)
private theorem r56700 : OptReplay.Span certDb 56700 56701 :=
  OptReplay.advanceRup certDb 56700 [(42894,78), (44248,512)] (by decide +kernel)
private theorem r56701 : OptReplay.Span certDb 56701 56702 :=
  OptReplay.advanceRup certDb 56701 [(42045,220), (832,512)] (by decide +kernel)
private theorem r56702 : OptReplay.Span certDb 56702 56703 :=
  OptReplay.advanceRup certDb 56702 [(42570,30), (56114,512)] (by decide +kernel)
private theorem r56703 : OptReplay.Span certDb 56703 56704 :=
  OptReplay.advanceRup certDb 56703 [(41802,118), (54495,512)] (by decide +kernel)
private theorem r56704 : OptReplay.Span certDb 56704 56705 :=
  OptReplay.advanceRup certDb 56704 [(44169,258), (52772,512)] (by decide +kernel)
private theorem r56705 : OptReplay.Span certDb 56705 56706 :=
  OptReplay.advanceRup certDb 56705 [(41788,266), (614,512)] (by decide +kernel)
private theorem r56706 : OptReplay.Span certDb 56706 56707 :=
  OptReplay.advanceRup certDb 56706 [(49469,106), (41898,512)] (by decide +kernel)
private theorem r56707 : OptReplay.Span certDb 56707 56708 :=
  OptReplay.advanceRup certDb 56707 [(41473,82), (1072,512)] (by decide +kernel)
private theorem r56708 : OptReplay.Span certDb 56708 56709 :=
  OptReplay.advanceRup certDb 56708 [(43515,98), (1118,512)] (by decide +kernel)
private theorem r56709 : OptReplay.Span certDb 56709 56710 :=
  OptReplay.advanceRup certDb 56709 [(43514,10), (38415,512)] (by decide +kernel)
private theorem r56710 : OptReplay.Span certDb 56710 56711 :=
  OptReplay.advanceRup certDb 56710 [(41376,298), (51184,512)] (by decide +kernel)
private theorem r56711 : OptReplay.Span certDb 56711 56712 :=
  OptReplay.advanceRup certDb 56711 [(43109,370), (475,512)] (by decide +kernel)
private theorem r56712 : OptReplay.Span certDb 56712 56713 :=
  OptReplay.advanceRup certDb 56712 [(43605,298), (417,512)] (by decide +kernel)
private theorem r56713 : OptReplay.Span certDb 56713 56714 :=
  OptReplay.advanceRup certDb 56713 [(41455,114), (48330,512)] (by decide +kernel)
private theorem r56714 : OptReplay.Span certDb 56714 56715 :=
  OptReplay.advanceRup certDb 56714 [(44213,114), (1096,512)] (by decide +kernel)
private theorem r56715 : OptReplay.Span certDb 56715 56716 :=
  OptReplay.advanceRup certDb 56715 [(42719,492), (40785,512)] (by decide +kernel)
private theorem r56716 : OptReplay.Span certDb 56716 56717 :=
  OptReplay.advanceRup certDb 56716 [(43680,492), (47535,512)] (by decide +kernel)
private theorem r56717 : OptReplay.Span certDb 56717 56718 :=
  OptReplay.advanceRup certDb 56717 [(41757,508), (38608,512)] (by decide +kernel)
private theorem r56718 : OptReplay.Span certDb 56718 56719 :=
  OptReplay.advanceRup certDb 56718 [(46196,476), (53424,512)] (by decide +kernel)
private theorem r56719 : OptReplay.Span certDb 56719 56720 :=
  OptReplay.advanceRup certDb 56719 [(41465,366), (56579,512)] (by decide +kernel)
private theorem r56720 : OptReplay.Span certDb 56720 56721 :=
  OptReplay.advanceRup certDb 56720 [(42829,326), (55980,512)] (by decide +kernel)
private theorem r56721 : OptReplay.Span certDb 56721 56722 :=
  OptReplay.advanceRup certDb 56721 [(42425,310), (5093,512)] (by decide +kernel)
private theorem r56722 : OptReplay.Span certDb 56722 56723 :=
  OptReplay.advanceRup certDb 56722 [(43919,376), (30923,512)] (by decide +kernel)
private theorem r56723 : OptReplay.Span certDb 56723 56724 :=
  OptReplay.advanceRup certDb 56723 [(44242,174), (49928,512)] (by decide +kernel)
private theorem r56724 : OptReplay.Span certDb 56724 56725 :=
  OptReplay.advanceRup certDb 56724 [(41642,224), (914,512)] (by decide +kernel)
private theorem r56725 : OptReplay.Span certDb 56725 56726 :=
  OptReplay.advanceRup certDb 56725 [(43987,248), (801,512)] (by decide +kernel)
private theorem r56726 : OptReplay.Span certDb 56726 56727 :=
  OptReplay.advanceRup certDb 56726 [(41493,328), (36069,512)] (by decide +kernel)
private theorem r56727 : OptReplay.Span certDb 56727 56728 :=
  OptReplay.advanceRup certDb 56727 [(44167,360), (491,512)] (by decide +kernel)
private theorem r56728 : OptReplay.Span certDb 56728 56729 :=
  OptReplay.advanceRup certDb 56728 [(41590,240), (40155,512)] (by decide +kernel)
private theorem r56729 : OptReplay.Span certDb 56729 56730 :=
  OptReplay.advanceRup certDb 56729 [(41597,256), (4092,512)] (by decide +kernel)
private theorem r56730 : OptReplay.Span certDb 56730 56731 :=
  OptReplay.advanceRup certDb 56730 [(42126,14), (46560,512)] (by decide +kernel)
private theorem r56731 : OptReplay.Span certDb 56731 56732 :=
  OptReplay.advanceRup certDb 56731 [(41509,110), (46559,512)] (by decide +kernel)
private theorem r56732 : OptReplay.Span certDb 56732 56733 :=
  OptReplay.advanceRup certDb 56732 [(44163,213), (52968,512)] (by decide +kernel)
private theorem r56733 : OptReplay.Span certDb 56733 56734 :=
  OptReplay.advanceRup certDb 56733 [(44553,370), (43511,512)] (by decide +kernel)
private theorem r56734 : OptReplay.Span certDb 56734 56735 :=
  OptReplay.advanceRup certDb 56734 [(41411,106), (26333,512)] (by decide +kernel)
private theorem r56735 : OptReplay.Span certDb 56735 56736 :=
  OptReplay.advanceRup certDb 56735 [(42191,18), (56065,512)] (by decide +kernel)
private theorem r56736 : OptReplay.Span certDb 56736 56737 :=
  OptReplay.advanceRup certDb 56736 [(44170,258), (52772,512)] (by decide +kernel)
private theorem r56737 : OptReplay.Span certDb 56737 56738 :=
  OptReplay.advanceRup certDb 56737 [(41790,259), (53628,512)] (by decide +kernel)
private theorem r56738 : OptReplay.Span certDb 56738 56739 :=
  OptReplay.advanceRup certDb 56738 [(44218,370), (3994,512)] (by decide +kernel)
private theorem r56739 : OptReplay.Span certDb 56739 56740 :=
  OptReplay.advanceRup certDb 56739 [(41959,42), (44219,512)] (by decide +kernel)
private theorem r56740 : OptReplay.Span certDb 56740 56741 :=
  OptReplay.advanceRup certDb 56740 [(41452,114), (48330,512)] (by decide +kernel)
private theorem r56741 : OptReplay.Span certDb 56741 56742 :=
  OptReplay.advanceRup certDb 56741 [(42572,378), (3492,512)] (by decide +kernel)
private theorem r56742 : OptReplay.Span certDb 56742 56743 :=
  OptReplay.advanceRup certDb 56742 [(43655,508), (19,512)] (by decide +kernel)
private theorem r56743 : OptReplay.Span certDb 56743 56744 :=
  OptReplay.advanceRup certDb 56743 [(44159,504), (37386,512)] (by decide +kernel)
private theorem r56744 : OptReplay.Span certDb 56744 56745 :=
  OptReplay.advanceRup certDb 56744 [(41427,449), (48921,512)] (by decide +kernel)
private theorem r56745 : OptReplay.Span certDb 56745 56746 :=
  OptReplay.advanceRup certDb 56745 [(44644,90), (43423,512)] (by decide +kernel)
private theorem r56746 : OptReplay.Span certDb 56746 56747 :=
  OptReplay.advanceRup certDb 56746 [(47093,18), (43463,512)] (by decide +kernel)
private theorem r56747 : OptReplay.Span certDb 56747 56748 :=
  OptReplay.advanceRup certDb 56747 [(47561,18), (50041,512)] (by decide +kernel)
private theorem r56748 : OptReplay.Span certDb 56748 56749 :=
  OptReplay.advanceRup certDb 56748 [(47149,10), (1191,512)] (by decide +kernel)
private theorem r56749 : OptReplay.Span certDb 56749 56750 :=
  OptReplay.advanceRup certDb 56749 [(46566,66), (28439,512)] (by decide +kernel)
private theorem r56750 : OptReplay.Span certDb 56750 56751 :=
  OptReplay.advanceRup certDb 56750 [(47559,18), (48709,512)] (by decide +kernel)
private theorem r56751 : OptReplay.Span certDb 56751 56752 :=
  OptReplay.advanceRup certDb 56751 [(47571,492), (40784,512)] (by decide +kernel)
private theorem r56752 : OptReplay.Span certDb 56752 56753 :=
  OptReplay.advanceRup certDb 56752 [(45521,288), (45520,512)] (by decide +kernel)
private theorem r56753 : OptReplay.Span certDb 56753 56754 :=
  OptReplay.advanceRup certDb 56753 [(46261,298), (707,512)] (by decide +kernel)
private theorem r56754 : OptReplay.Span certDb 56754 56755 :=
  OptReplay.advanceRup certDb 56754 [(45751,338), (645,512)] (by decide +kernel)
private theorem r56755 : OptReplay.Span certDb 56755 56756 :=
  OptReplay.advanceRup certDb 56755 [(45688,384), (26702,512)] (by decide +kernel)
private theorem r56756 : OptReplay.Span certDb 56756 56757 :=
  OptReplay.advanceRup certDb 56756 [(52873,362), (4419,512)] (by decide +kernel)
private theorem r56757 : OptReplay.Span certDb 56757 56758 :=
  OptReplay.advanceRup certDb 56757 [(45799,448), (43646,512)] (by decide +kernel)
private theorem r56758 : OptReplay.Span certDb 56758 56759 :=
  OptReplay.advanceRup certDb 56758 [(45807,245), (48907,512)] (by decide +kernel)
private theorem r56759 : OptReplay.Span certDb 56759 56760 :=
  OptReplay.advanceRup certDb 56759 [(47070,148), (47069,512)] (by decide +kernel)
private theorem r56760 : OptReplay.Span certDb 56760 56761 :=
  OptReplay.advanceRup certDb 56760 [(47602,180), (980,512)] (by decide +kernel)
private theorem r56761 : OptReplay.Span certDb 56761 56762 :=
  OptReplay.advanceRup certDb 56761 [(46159,110), (46165,512)] (by decide +kernel)
private theorem r56762 : OptReplay.Span certDb 56762 56763 :=
  OptReplay.advanceRup certDb 56762 [(44851,366), (46848,512)] (by decide +kernel)
private theorem r56763 : OptReplay.Span certDb 56763 56764 :=
  OptReplay.advanceRup certDb 56763 [(45789,366), (505,512)] (by decide +kernel)
private theorem r56764 : OptReplay.Span certDb 56764 56765 :=
  OptReplay.advanceRup certDb 56764 [(47502,156), (43535,512)] (by decide +kernel)
private theorem r56765 : OptReplay.Span certDb 56765 56766 :=
  OptReplay.advanceRup certDb 56765 [(44871,237), (51553,512)] (by decide +kernel)
private theorem r56766 : OptReplay.Span certDb 56766 56767 :=
  OptReplay.advanceRup certDb 56766 [(45660,236), (48893,512)] (by decide +kernel)
private theorem r56767 : OptReplay.Span certDb 56767 56768 :=
  OptReplay.advanceRup certDb 56767 [(44708,192), (910,512)] (by decide +kernel)
private theorem r56768 : OptReplay.Span certDb 56768 56769 :=
  OptReplay.advanceRup certDb 56768 [(44680,232), (795,512)] (by decide +kernel)
private theorem r56769 : OptReplay.Span certDb 56769 56770 :=
  OptReplay.advanceRup certDb 56769 [(44702,233), (44681,512)] (by decide +kernel)
private theorem r56770 : OptReplay.Span certDb 56770 56771 :=
  OptReplay.advanceRup certDb 56770 [(45928,209), (44823,512)] (by decide +kernel)
private theorem r56771 : OptReplay.Span certDb 56771 56772 :=
  OptReplay.advanceRup certDb 56771 [(46920,177), (41921,512)] (by decide +kernel)
private theorem r56772 : OptReplay.Span certDb 56772 56773 :=
  OptReplay.advanceRup certDb 56772 [(47468,128), (47470,512)] (by decide +kernel)
private theorem r56773 : OptReplay.Span certDb 56773 56774 :=
  OptReplay.advanceRup certDb 56773 [(53569,216), (941,512)] (by decide +kernel)
private theorem r56774 : OptReplay.Span certDb 56774 56775 :=
  OptReplay.advanceRup certDb 56774 [(46925,168), (811,512)] (by decide +kernel)
private theorem r56775 : OptReplay.Span certDb 56775 56776 :=
  OptReplay.advanceRup certDb 56775 [(47568,236), (5650,512)] (by decide +kernel)
private theorem r56776 : OptReplay.Span certDb 56776 56777 :=
  OptReplay.advanceRup certDb 56776 [(44969,304), (659,512)] (by decide +kernel)
private theorem r56777 : OptReplay.Span certDb 56777 56778 :=
  OptReplay.advanceRup certDb 56777 [(44734,280), (715,512)] (by decide +kernel)
private theorem r56778 : OptReplay.Span certDb 56778 56779 :=
  OptReplay.advanceRup certDb 56778 [(45068,78), (44870,512)] (by decide +kernel)
private theorem r56779 : OptReplay.Span certDb 56779 56780 :=
  OptReplay.advanceRup certDb 56779 [(46171,207), (49275,512)] (by decide +kernel)
private theorem r56780 : OptReplay.Span certDb 56780 56781 :=
  OptReplay.advanceRup certDb 56780 [(47110,206), (890,512)] (by decide +kernel)
private theorem r56781 : OptReplay.Span certDb 56781 56782 :=
  OptReplay.advanceRup certDb 56781 [(45861,118), (34619,512)] (by decide +kernel)
private theorem r56782 : OptReplay.Span certDb 56782 56783 :=
  OptReplay.advanceRup certDb 56782 [(44852,168), (1028,512)] (by decide +kernel)
private theorem r56783 : OptReplay.Span certDb 56783 56784 :=
  OptReplay.advanceRup certDb 56783 [(47053,58), (56080,512)] (by decide +kernel)
private theorem r56784 : OptReplay.Span certDb 56784 56785 :=
  OptReplay.advanceRup certDb 56784 [(45032,74), (45049,512)] (by decide +kernel)
private theorem r56785 : OptReplay.Span certDb 56785 56786 :=
  OptReplay.advanceRup certDb 56785 [(45696,450), (23492,512)] (by decide +kernel)
private theorem r56786 : OptReplay.Span certDb 56786 56787 :=
  OptReplay.advanceRup certDb 56786 [(45551,290), (45633,512)] (by decide +kernel)
private theorem r56787 : OptReplay.Span certDb 56787 56788 :=
  OptReplay.advanceRup certDb 56787 [(45315,400), (27702,512)] (by decide +kernel)
private theorem r56788 : OptReplay.Span certDb 56788 56789 :=
  OptReplay.advanceRup certDb 56788 [(44822,408), (246,512)] (by decide +kernel)
private theorem r56789 : OptReplay.Span certDb 56789 56790 :=
  OptReplay.advanceRup certDb 56789 [(46789,336), (656,512)] (by decide +kernel)
private theorem r56790 : OptReplay.Span certDb 56790 56791 :=
  OptReplay.advanceRup certDb 56790 [(47610,314), (56121,512)] (by decide +kernel)
private theorem r56791 : OptReplay.Span certDb 56791 56792 :=
  OptReplay.advanceRup certDb 56791 [(45501,378), (51525,512)] (by decide +kernel)
private theorem r56792 : OptReplay.Span certDb 56792 56793 :=
  OptReplay.advanceRup certDb 56792 [(45757,266), (38506,512)] (by decide +kernel)
private theorem r56793 : OptReplay.Span certDb 56793 56794 :=
  OptReplay.advanceRup certDb 56793 [(45093,258), (52772,512)] (by decide +kernel)
private theorem r56794 : OptReplay.Span certDb 56794 56795 :=
  OptReplay.advanceRup certDb 56794 [(45426,338), (423,512)] (by decide +kernel)
private theorem r56795 : OptReplay.Span certDb 56795 56796 :=
  OptReplay.advanceRup certDb 56795 [(45531,258), (47018,512)] (by decide +kernel)
private theorem r56796 : OptReplay.Span certDb 56796 56797 :=
  OptReplay.advanceRup certDb 56796 [(47054,248), (796,512)] (by decide +kernel)
private theorem r56797 : OptReplay.Span certDb 56797 56798 :=
  OptReplay.advanceRup certDb 56797 [(44735,350), (588,512)] (by decide +kernel)
private theorem r56798 : OptReplay.Span certDb 56798 56799 :=
  OptReplay.advanceRup certDb 56798 [(45665,86), (38355,512)] (by decide +kernel)
private theorem r56799 : OptReplay.Span certDb 56799 56800 :=
  OptReplay.advanceRup certDb 56799 [(47516,212), (47012,512)] (by decide +kernel)
private theorem r56800 : OptReplay.Span certDb 56800 56801 :=
  OptReplay.advanceRup certDb 56800 [(47477,94), (37117,512)] (by decide +kernel)
private theorem r56801 : OptReplay.Span certDb 56801 56802 :=
  OptReplay.advanceRup certDb 56801 [(45963,212), (47012,512)] (by decide +kernel)
private theorem r56802 : OptReplay.Span certDb 56802 56803 :=
  OptReplay.advanceRup certDb 56802 [(47067,245), (53163,512)] (by decide +kernel)
private theorem r56803 : OptReplay.Span certDb 56803 56804 :=
  OptReplay.advanceRup certDb 56803 [(47565,132), (55775,512)] (by decide +kernel)
private theorem r56804 : OptReplay.Span certDb 56804 56805 :=
  OptReplay.advanceRup certDb 56804 [(47068,148), (5677,512)] (by decide +kernel)
private theorem r56805 : OptReplay.Span certDb 56805 56806 :=
  OptReplay.advanceRup certDb 56805 [(46221,220), (930,512)] (by decide +kernel)
private theorem r56806 : OptReplay.Span certDb 56806 56807 :=
  OptReplay.advanceRup certDb 56806 [(46183,213), (52968,512)] (by decide +kernel)
private theorem r56807 : OptReplay.Span certDb 56807 56808 :=
  OptReplay.advanceRup certDb 56807 [(44828,204), (957,512)] (by decide +kernel)
private theorem r56808 : OptReplay.Span certDb 56808 56809 :=
  OptReplay.advanceRup certDb 56808 [(46654,310), (5294,512)] (by decide +kernel)
private theorem r56809 : OptReplay.Span certDb 56809 56810 :=
  OptReplay.advanceRup certDb 56809 [(44956,248), (5544,512)] (by decide +kernel)
private theorem r56810 : OptReplay.Span certDb 56810 56811 :=
  OptReplay.advanceRup certDb 56810 [(45684,6), (34831,512)] (by decide +kernel)
private theorem r56811 : OptReplay.Span certDb 56811 56812 :=
  OptReplay.advanceRup certDb 56811 [(44695,94), (50119,512)] (by decide +kernel)
private theorem r56812 : OptReplay.Span certDb 56812 56813 :=
  OptReplay.advanceRup certDb 56812 [(49383,446), (210,512)] (by decide +kernel)
private theorem r56813 : OptReplay.Span certDb 56813 56814 :=
  OptReplay.advanceRup certDb 56813 [(49865,22), (1114,512)] (by decide +kernel)
private theorem r56814 : OptReplay.Span certDb 56814 56815 :=
  OptReplay.advanceRup certDb 56814 [(49347,440), (3183,512)] (by decide +kernel)
private theorem r56815 : OptReplay.Span certDb 56815 56816 :=
  OptReplay.advanceRup certDb 56815 [(47633,94), (47637,512)] (by decide +kernel)
private theorem r56816 : OptReplay.Span certDb 56816 56817 :=
  OptReplay.advanceRup certDb 56816 [(49014,280), (726,512)] (by decide +kernel)
private theorem r56817 : OptReplay.Span certDb 56817 56818 :=
  OptReplay.advanceRup certDb 56817 [(49044,376), (3738,512)] (by decide +kernel)
private theorem r56818 : OptReplay.Span certDb 56818 56819 :=
  OptReplay.advanceRup certDb 56818 [(48442,326), (509,512)] (by decide +kernel)
private theorem r56819 : OptReplay.Span certDb 56819 56820 :=
  OptReplay.advanceRup certDb 56819 [(48501,358), (4174,512)] (by decide +kernel)
private theorem r56820 : OptReplay.Span certDb 56820 56821 :=
  OptReplay.advanceRup certDb 56820 [(49388,412), (40348,512)] (by decide +kernel)
private theorem r56821 : OptReplay.Span certDb 56821 56822 :=
  OptReplay.advanceRup certDb 56821 [(48512,412), (38172,512)] (by decide +kernel)
private theorem r56822 : OptReplay.Span certDb 56822 56823 :=
  OptReplay.advanceRup certDb 56822 [(49968,284), (562,512)] (by decide +kernel)
private theorem r56823 : OptReplay.Span certDb 56823 56824 :=
  OptReplay.advanceRup certDb 56823 [(48701,376), (41515,512)] (by decide +kernel)
private theorem r56824 : OptReplay.Span certDb 56824 56825 :=
  OptReplay.advanceRup certDb 56824 [(48301,376), (435,512)] (by decide +kernel)
private theorem r56825 : OptReplay.Span certDb 56825 56826 :=
  OptReplay.advanceRup certDb 56825 [(49847,376), (3676,512)] (by decide +kernel)
private theorem r56826 : OptReplay.Span certDb 56826 56827 :=
  OptReplay.advanceRup certDb 56826 [(49132,424), (38346,512)] (by decide +kernel)
private theorem r56827 : OptReplay.Span certDb 56827 56828 :=
  OptReplay.advanceRup certDb 56827 [(47689,106), (1066,512)] (by decide +kernel)
private theorem r56828 : OptReplay.Span certDb 56828 56829 :=
  OptReplay.advanceRup certDb 56828 [(48402,144), (5751,512)] (by decide +kernel)
private theorem r56829 : OptReplay.Span certDb 56829 56830 :=
  OptReplay.advanceRup certDb 56829 [(49410,316), (23524,512)] (by decide +kernel)
private theorem r56830 : OptReplay.Span certDb 56830 56831 :=
  OptReplay.advanceRup certDb 56830 [(48923,91), (56097,512)] (by decide +kernel)
private theorem r56831 : OptReplay.Span certDb 56831 56832 :=
  OptReplay.advanceRup certDb 56831 [(48604,18), (6798,512)] (by decide +kernel)
private theorem r56832 : OptReplay.Span certDb 56832 56833 :=
  OptReplay.advanceRup certDb 56832 [(48885,58), (31686,512)] (by decide +kernel)
private theorem r56833 : OptReplay.Span certDb 56833 56834 :=
  OptReplay.advanceRup certDb 56833 [(49129,196), (43682,512)] (by decide +kernel)
private theorem r56834 : OptReplay.Span certDb 56834 56835 :=
  OptReplay.advanceRup certDb 56834 [(49338,160), (1028,512)] (by decide +kernel)
private theorem r56835 : OptReplay.Span certDb 56835 56836 :=
  OptReplay.advanceRup certDb 56835 [(48609,248), (47773,512)] (by decide +kernel)
private theorem r56836 : OptReplay.Span certDb 56836 56837 :=
  OptReplay.advanceRup certDb 56836 [(50210,228), (34016,512)] (by decide +kernel)
private theorem r56837 : OptReplay.Span certDb 56837 56838 :=
  OptReplay.advanceRup certDb 56837 [(48749,314), (426,512)] (by decide +kernel)
private theorem r56838 : OptReplay.Span certDb 56838 56839 :=
  OptReplay.advanceRup certDb 56838 [(48913,420), (40157,512)] (by decide +kernel)
private theorem r56839 : OptReplay.Span certDb 56839 56840 :=
  OptReplay.advanceRup certDb 56839 [(48854,346), (25298,512)] (by decide +kernel)
private theorem r56840 : OptReplay.Span certDb 56840 56841 :=
  OptReplay.advanceRup certDb 56840 [(49342,448), (1684,512)] (by decide +kernel)
private theorem r56841 : OptReplay.Span certDb 56841 56842 :=
  OptReplay.advanceRup certDb 56841 [(49458,70), (1167,512)] (by decide +kernel)
private theorem r56842 : OptReplay.Span certDb 56842 56843 :=
  OptReplay.advanceRup certDb 56842 [(48829,444), (326,512)] (by decide +kernel)
private theorem r56843 : OptReplay.Span certDb 56843 56844 :=
  OptReplay.advanceRup certDb 56843 [(49848,508), (40784,512)] (by decide +kernel)
private theorem r56844 : OptReplay.Span certDb 56844 56845 :=
  OptReplay.advanceRup certDb 56844 [(49571,500), (38364,512)] (by decide +kernel)
private theorem r56845 : OptReplay.Span certDb 56845 56846 :=
  OptReplay.advanceRup certDb 56845 [(48430,310), (663,512)] (by decide +kernel)
private theorem r56846 : OptReplay.Span certDb 56846 56847 :=
  OptReplay.advanceRup certDb 56846 [(48722,313), (26699,512)] (by decide +kernel)
private theorem r56847 : OptReplay.Span certDb 56847 56848 :=
  OptReplay.advanceRup certDb 56847 [(49251,358), (39423,512)] (by decide +kernel)
private theorem r56848 : OptReplay.Span certDb 56848 56849 :=
  OptReplay.advanceRup certDb 56848 [(48451,313), (31098,512)] (by decide +kernel)
private theorem r56849 : OptReplay.Span certDb 56849 56850 :=
  OptReplay.advanceRup certDb 56849 [(48246,290), (4853,512)] (by decide +kernel)
private theorem r56850 : OptReplay.Span certDb 56850 56851 :=
  OptReplay.advanceRup certDb 56850 [(49381,346), (51597,512)] (by decide +kernel)
private theorem r56851 : OptReplay.Span certDb 56851 56852 :=
  OptReplay.advanceRup certDb 56851 [(49249,346), (606,512)] (by decide +kernel)
private theorem r56852 : OptReplay.Span certDb 56852 56853 :=
  OptReplay.advanceRup certDb 56852 [(47659,306), (29321,512)] (by decide +kernel)
private theorem r56853 : OptReplay.Span certDb 56853 56854 :=
  OptReplay.advanceRup certDb 56853 [(48847,274), (690,512)] (by decide +kernel)
private theorem r56854 : OptReplay.Span certDb 56854 56855 :=
  OptReplay.advanceRup certDb 56854 [(49448,338), (48593,512)] (by decide +kernel)
private theorem r56855 : OptReplay.Span certDb 56855 56856 :=
  OptReplay.advanceRup certDb 56855 [(49856,207), (49275,512)] (by decide +kernel)
private theorem r56856 : OptReplay.Span certDb 56856 56857 :=
  OptReplay.advanceRup certDb 56856 [(49575,236), (869,512)] (by decide +kernel)
private theorem r56857 : OptReplay.Span certDb 56857 56858 :=
  OptReplay.advanceRup certDb 56857 [(49869,236), (871,512)] (by decide +kernel)
private theorem r56858 : OptReplay.Span certDb 56858 56859 :=
  OptReplay.advanceRup certDb 56858 [(49276,248), (803,512)] (by decide +kernel)
private theorem r56859 : OptReplay.Span certDb 56859 56860 :=
  OptReplay.advanceRup certDb 56859 [(48526,144), (5751,512)] (by decide +kernel)
private theorem r56860 : OptReplay.Span certDb 56860 56861 :=
  OptReplay.advanceRup certDb 56860 [(47617,90), (46480,512)] (by decide +kernel)
private theorem r56861 : OptReplay.Span certDb 56861 56862 :=
  OptReplay.advanceRup certDb 56861 [(47943,2), (55859,512)] (by decide +kernel)
private theorem r56862 : OptReplay.Span certDb 56862 56863 :=
  OptReplay.advanceRup certDb 56862 [(48556,177), (23537,512)] (by decide +kernel)
private theorem r56863 : OptReplay.Span certDb 56863 56864 :=
  OptReplay.advanceRup certDb 56863 [(48872,282), (56067,512)] (by decide +kernel)
private theorem r56864 : OptReplay.Span certDb 56864 56865 :=
  OptReplay.advanceRup certDb 56864 [(50406,504), (1726,512)] (by decide +kernel)
private theorem r56865 : OptReplay.Span certDb 56865 56866 :=
  OptReplay.advanceRup certDb 56865 [(52275,508), (28004,512)] (by decide +kernel)
private theorem r56866 : OptReplay.Span certDb 56866 56867 :=
  OptReplay.advanceRup certDb 56866 [(53361,172), (53612,512)] (by decide +kernel)
private theorem r56867 : OptReplay.Span certDb 56867 56868 :=
  OptReplay.advanceRup certDb 56867 [(52278,508), (40558,512)] (by decide +kernel)
private theorem r56868 : OptReplay.Span certDb 56868 56869 :=
  OptReplay.advanceRup certDb 56868 [(49994,404), (56108,512)] (by decide +kernel)
private theorem r56869 : OptReplay.Span certDb 56869 56870 :=
  OptReplay.advanceRup certDb 56869 [(55901,388), (1956,512)] (by decide +kernel)
private theorem r56870 : OptReplay.Span certDb 56870 56871 :=
  OptReplay.advanceRup certDb 56870 [(53396,232), (5507,512)] (by decide +kernel)
private theorem r56871 : OptReplay.Span certDb 56871 56872 :=
  OptReplay.advanceRup certDb 56871 [(50234,236), (828,512)] (by decide +kernel)
private theorem r56872 : OptReplay.Span certDb 56872 56873 :=
  OptReplay.advanceRup certDb 56872 [(52103,404), (48452,512)] (by decide +kernel)
private theorem r56873 : OptReplay.Span certDb 56873 56874 :=
  OptReplay.advanceRup certDb 56873 [(52203,82), (49862,512)] (by decide +kernel)
private theorem r56874 : OptReplay.Span certDb 56874 56875 :=
  OptReplay.advanceRup certDb 56874 [(50036,98), (56093,512)] (by decide +kernel)
private theorem r56875 : OptReplay.Span certDb 56875 56876 :=
  OptReplay.advanceRup certDb 56875 [(50073,266), (25125,512)] (by decide +kernel)
private theorem r56876 : OptReplay.Span certDb 56876 56877 :=
  OptReplay.advanceRup certDb 56876 [(52809,328), (678,512)] (by decide +kernel)
private theorem r56877 : OptReplay.Span certDb 56877 56878 :=
  OptReplay.advanceRup certDb 56877 [(52038,376), (443,512)] (by decide +kernel)
private theorem r56878 : OptReplay.Span certDb 56878 56879 :=
  OptReplay.advanceRup certDb 56878 [(52833,272), (25293,512)] (by decide +kernel)
private theorem r56879 : OptReplay.Span certDb 56879 56880 :=
  OptReplay.advanceRup certDb 56879 [(52777,299), (52778,512)] (by decide +kernel)
private theorem r56880 : OptReplay.Span certDb 56880 56881 :=
  OptReplay.advanceRup certDb 56880 [(50244,222), (50375,512)] (by decide +kernel)
private theorem r56881 : OptReplay.Span certDb 56881 56882 :=
  OptReplay.advanceRup certDb 56881 [(50832,14), (46560,512)] (by decide +kernel)
private theorem r56882 : OptReplay.Span certDb 56882 56883 :=
  OptReplay.advanceRup certDb 56882 [(52030,86), (37002,512)] (by decide +kernel)
private theorem r56883 : OptReplay.Span certDb 56883 56884 :=
  OptReplay.advanceRup certDb 56883 [(52716,102), (1046,512)] (by decide +kernel)
private theorem r56884 : OptReplay.Span certDb 56884 56885 :=
  OptReplay.advanceRup certDb 56884 [(50303,151), (45870,512)] (by decide +kernel)
private theorem r56885 : OptReplay.Span certDb 56885 56886 :=
  OptReplay.advanceRup certDb 56885 [(52871,70), (46556,512)] (by decide +kernel)
private theorem r56886 : OptReplay.Span certDb 56886 56887 :=
  OptReplay.advanceRup certDb 56886 [(52812,114), (1095,512)] (by decide +kernel)
private theorem r56887 : OptReplay.Span certDb 56887 56888 :=
  OptReplay.advanceRup certDb 56887 [(50248,466), (27421,512)] (by decide +kernel)
private theorem r56888 : OptReplay.Span certDb 56888 56889 :=
  OptReplay.advanceRup certDb 56888 [(52185,248), (56771,512)] (by decide +kernel)
private theorem r56889 : OptReplay.Span certDb 56889 56890 :=
  OptReplay.advanceRup certDb 56889 [(53550,216), (5496,512)] (by decide +kernel)
private theorem r56890 : OptReplay.Span certDb 56890 56891 :=
  OptReplay.advanceRup certDb 56890 [(53187,172), (793,512)] (by decide +kernel)
private theorem r56891 : OptReplay.Span certDb 56891 56892 :=
  OptReplay.advanceRup certDb 56891 [(50079,328), (33575,512)] (by decide +kernel)
private theorem r56892 : OptReplay.Span certDb 56892 56893 :=
  OptReplay.advanceRup certDb 56892 [(50182,346), (610,512)] (by decide +kernel)
private theorem r56893 : OptReplay.Span certDb 56893 56894 :=
  OptReplay.advanceRup certDb 56893 [(52928,376), (36555,512)] (by decide +kernel)
private theorem r56894 : OptReplay.Span certDb 56894 56895 :=
  OptReplay.advanceRup certDb 56894 [(52186,272), (37503,512)] (by decide +kernel)
private theorem r56895 : OptReplay.Span certDb 56895 56896 :=
  OptReplay.advanceRup certDb 56895 [(50513,106), (35800,512)] (by decide +kernel)
private theorem r56896 : OptReplay.Span certDb 56896 56897 :=
  OptReplay.advanceRup certDb 56896 [(51103,258), (3489,512)] (by decide +kernel)
private theorem r56897 : OptReplay.Span certDb 56897 56898 :=
  OptReplay.advanceRup certDb 56897 [(51244,151), (41285,512)] (by decide +kernel)
private theorem r56898 : OptReplay.Span certDb 56898 56899 :=
  OptReplay.advanceRup certDb 56898 [(51653,376), (49485,512)] (by decide +kernel)
private theorem r56899 : OptReplay.Span certDb 56899 56900 :=
  OptReplay.advanceRup certDb 56899 [(51351,110), (46165,512)] (by decide +kernel)
private theorem r56900 : OptReplay.Span certDb 56900 56901 :=
  OptReplay.advanceRup certDb 56900 [(52687,118), (40102,512)] (by decide +kernel)
private theorem r56901 : OptReplay.Span certDb 56901 56902 :=
  OptReplay.advanceRup certDb 56901 [(50066,38), (6216,512)] (by decide +kernel)
private theorem r56902 : OptReplay.Span certDb 56902 56903 :=
  OptReplay.advanceRup certDb 56902 [(50398,158), (55937,512)] (by decide +kernel)
private theorem r56903 : OptReplay.Span certDb 56903 56904 :=
  OptReplay.advanceRup certDb 56903 [(50400,158), (55937,512)] (by decide +kernel)
private theorem r56904 : OptReplay.Span certDb 56904 56905 :=
  OptReplay.advanceRup certDb 56904 [(51737,54), (56082,512)] (by decide +kernel)
private theorem r56905 : OptReplay.Span certDb 56905 56906 :=
  OptReplay.advanceRup certDb 56905 [(49991,486), (71,512)] (by decide +kernel)
private theorem r56906 : OptReplay.Span certDb 56906 56907 :=
  OptReplay.advanceRup certDb 56906 [(49992,414), (17,512)] (by decide +kernel)
private theorem r56907 : OptReplay.Span certDb 56907 56908 :=
  OptReplay.advanceRup certDb 56907 [(53559,252), (54983,512)] (by decide +kernel)
private theorem r56908 : OptReplay.Span certDb 56908 56909 :=
  OptReplay.advanceRup certDb 56908 [(53622,224), (56493,512)] (by decide +kernel)
private theorem r56909 : OptReplay.Span certDb 56909 56910 :=
  OptReplay.advanceRup certDb 56909 [(53643,384), (371,512)] (by decide +kernel)
private theorem r56910 : OptReplay.Span certDb 56910 56911 :=
  OptReplay.advanceRup certDb 56910 [(53708,148), (47012,512)] (by decide +kernel)
private theorem r56911 : OptReplay.Span certDb 56911 56912 :=
  OptReplay.advanceRup certDb 56911 [(53799,472), (248,512)] (by decide +kernel)
private theorem r56912 : OptReplay.Span certDb 56912 56913 :=
  OptReplay.advanceRup certDb 56912 [(53816,258), (37926,512)] (by decide +kernel)
private theorem r56913 : OptReplay.Span certDb 56913 56914 :=
  OptReplay.advanceRup certDb 56913 [(53818,258), (4871,512)] (by decide +kernel)
private theorem r56914 : OptReplay.Span certDb 56914 56915 :=
  OptReplay.advanceRup certDb 56914 [(53827,160), (6083,512)] (by decide +kernel)
private theorem r56915 : OptReplay.Span certDb 56915 56916 :=
  OptReplay.advanceRup certDb 56915 [(53852,114), (26022,512)] (by decide +kernel)
private theorem r56916 : OptReplay.Span certDb 56916 56917 :=
  OptReplay.advanceRup certDb 56916 [(53865,206), (35639,512)] (by decide +kernel)
private theorem r56917 : OptReplay.Span certDb 56917 56918 :=
  OptReplay.advanceRup certDb 56917 [(53930,54), (46573,512)] (by decide +kernel)
private theorem r56918 : OptReplay.Span certDb 56918 56919 :=
  OptReplay.advanceRup certDb 56918 [(53982,10), (1191,512)] (by decide +kernel)
private theorem r56919 : OptReplay.Span certDb 56919 56920 :=
  OptReplay.advanceRup certDb 56919 [(53983,78), (1147,512)] (by decide +kernel)
private theorem r56920 : OptReplay.Span certDb 56920 56921 :=
  OptReplay.advanceRup certDb 56920 [(53995,102), (56062,512)] (by decide +kernel)
private theorem r56921 : OptReplay.Span certDb 56921 56922 :=
  OptReplay.advanceRup certDb 56921 [(54001,119), (28972,512)] (by decide +kernel)
private theorem r56922 : OptReplay.Span certDb 56922 56923 :=
  OptReplay.advanceRup certDb 56922 [(54012,66), (6800,512)] (by decide +kernel)
private theorem r56923 : OptReplay.Span certDb 56923 56924 :=
  OptReplay.advanceRup certDb 56923 [(54016,70), (38791,512)] (by decide +kernel)
private theorem r56924 : OptReplay.Span certDb 56924 56925 :=
  OptReplay.advanceRup certDb 56924 [(54039,256), (4505,512)] (by decide +kernel)
private theorem r56925 : OptReplay.Span certDb 56925 56926 :=
  OptReplay.advanceRup certDb 56925 [(54055,360), (544,512)] (by decide +kernel)
private theorem r56926 : OptReplay.Span certDb 56926 56927 :=
  OptReplay.advanceRup certDb 56926 [(54082,118), (1048,512)] (by decide +kernel)
private theorem r56927 : OptReplay.Span certDb 56927 56928 :=
  OptReplay.advanceRup certDb 56927 [(54103,426), (55932,512)] (by decide +kernel)
private theorem r56928 : OptReplay.Span certDb 56928 56929 :=
  OptReplay.advanceRup certDb 56928 [(54286,160), (1028,512)] (by decide +kernel)
private theorem r56929 : OptReplay.Span certDb 56929 56930 :=
  OptReplay.advanceRup certDb 56929 [(54308,132), (904,512)] (by decide +kernel)
private theorem r56930 : OptReplay.Span certDb 56930 56931 :=
  OptReplay.advanceRup certDb 56930 [(54435,258), (24540,512)] (by decide +kernel)
private theorem r56931 : OptReplay.Span certDb 56931 56932 :=
  OptReplay.advanceRup certDb 56931 [(54605,184), (6177,512)] (by decide +kernel)
private theorem r56932 : OptReplay.Span certDb 56932 56933 :=
  OptReplay.advanceRup certDb 56932 [(54799,38), (42189,512)] (by decide +kernel)
private theorem r56933 : OptReplay.Span certDb 56933 56934 :=
  OptReplay.advanceRup certDb 56933 [(54802,254), (50224,512)] (by decide +kernel)
private theorem r56934 : OptReplay.Span certDb 56934 56935 :=
  OptReplay.advanceRup certDb 56934 [(54860,106), (45049,512)] (by decide +kernel)
private theorem r56935 : OptReplay.Span certDb 56935 56936 :=
  OptReplay.advanceRup certDb 56935 [(54894,412), (33,512)] (by decide +kernel)
private theorem r56936 : OptReplay.Span certDb 56936 56937 :=
  OptReplay.advanceRup certDb 56936 [(54959,256), (38747,512)] (by decide +kernel)
private theorem r56937 : OptReplay.Span certDb 56937 56938 :=
  OptReplay.advanceRup certDb 56937 [(55064,504), (60,512)] (by decide +kernel)
private theorem r56938 : OptReplay.Span certDb 56938 56939 :=
  OptReplay.advanceRup certDb 56938 [(55200,214), (50375,512)] (by decide +kernel)
private theorem r56939 : OptReplay.Span certDb 56939 56940 :=
  OptReplay.advanceRup certDb 56939 [(55696,248), (5557,512)] (by decide +kernel)
private theorem r56940 : OptReplay.Span certDb 56940 56941 :=
  OptReplay.advanceRup certDb 56940 [(23917,78), (44870,512)] (by decide +kernel)
private theorem r56941 : OptReplay.Span certDb 56941 56942 :=
  OptReplay.advanceRup certDb 56941 [(20259,18), (56130,512)] (by decide +kernel)
private theorem r56942 : OptReplay.Span certDb 56942 56943 :=
  OptReplay.advanceRup certDb 56942 [(23977,48), (56196,512)] (by decide +kernel)
private theorem r56943 : OptReplay.Span certDb 56943 56944 :=
  OptReplay.advanceRup certDb 56943 [(23978,48), (56196,512)] (by decide +kernel)
private theorem r56944 : OptReplay.Span certDb 56944 56945 :=
  OptReplay.advanceRup certDb 56944 [(23985,96), (20476,512)] (by decide +kernel)
private theorem r56945 : OptReplay.Span certDb 56945 56946 :=
  OptReplay.advanceRup certDb 56945 [(41099,254), (49275,512)] (by decide +kernel)
private theorem r56946 : OptReplay.Span certDb 56946 56947 :=
  OptReplay.advanceRup certDb 56946 [(8578,241), (54343,512)] (by decide +kernel)
private theorem r56947 : OptReplay.Span certDb 56947 56948 :=
  OptReplay.advanceRup certDb 56947 [(8588,241), (54343,512)] (by decide +kernel)
private theorem r56948 : OptReplay.Span certDb 56948 56949 :=
  OptReplay.advanceRup certDb 56948 [(8591,241), (38842,512)] (by decide +kernel)
private theorem r56949 : OptReplay.Span certDb 56949 56950 :=
  OptReplay.advanceRup certDb 56949 [(8527,165), (56836,512)] (by decide +kernel)
private theorem r56950 : OptReplay.Span certDb 56950 56951 :=
  OptReplay.advanceRup certDb 56950 [(8640,229), (53812,512)] (by decide +kernel)
private theorem r56951 : OptReplay.Span certDb 56951 56952 :=
  OptReplay.advanceRup certDb 56951 [(8534,201), (56774,512)] (by decide +kernel)
private theorem r56952 : OptReplay.Span certDb 56952 56953 :=
  OptReplay.advanceRup certDb 56952 [(8541,145), (56928,512)] (by decide +kernel)
private theorem r56953 : OptReplay.Span certDb 56953 56954 :=
  OptReplay.advanceRup certDb 56953 [(8542,249), (49821,512)] (by decide +kernel)
private theorem r56954 : OptReplay.Span certDb 56954 56955 :=
  OptReplay.advanceRup certDb 56954 [(8543,161), (48348,512)] (by decide +kernel)
private theorem r56955 : OptReplay.Span certDb 56955 56956 :=
  OptReplay.advanceRup certDb 56955 [(8545,249), (49821,512)] (by decide +kernel)
private theorem r56956 : OptReplay.Span certDb 56956 56957 :=
  OptReplay.advanceRup certDb 56956 [(8551,249), (49821,512)] (by decide +kernel)
private theorem r56957 : OptReplay.Span certDb 56957 56958 :=
  OptReplay.advanceRup certDb 56957 [(8648,145), (56928,512)] (by decide +kernel)
private theorem r56958 : OptReplay.Span certDb 56958 56959 :=
  OptReplay.advanceRup certDb 56958 [(8513,245), (53760,512)] (by decide +kernel)
private theorem r56959 : OptReplay.Span certDb 56959 56960 :=
  OptReplay.advanceRup certDb 56959 [(8568,189), (56805,512)] (by decide +kernel)
private theorem r56960 : OptReplay.Span certDb 56960 56961 :=
  OptReplay.advanceRup certDb 56960 [(20159,42), (44209,512)] (by decide +kernel)
private theorem r56961 : OptReplay.Span certDb 56961 56962 :=
  OptReplay.advanceRup certDb 56961 [(24008,40), (24298,512)] (by decide +kernel)
private theorem r56962 : OptReplay.Span certDb 56962 56963 :=
  OptReplay.advanceRup certDb 56962 [(31426,73), (56961,512)] (by decide +kernel)
private theorem r56963 : OptReplay.Span certDb 56963 56964 :=
  OptReplay.advanceRup certDb 56963 [(31472,33), (24371,512)] (by decide +kernel)
private theorem r56964 : OptReplay.Span certDb 56964 56965 :=
  OptReplay.advanceRup certDb 56964 [(31477,33), (24371,512)] (by decide +kernel)
private theorem r56965 : OptReplay.Span certDb 56965 56966 :=
  OptReplay.advanceRup certDb 56965 [(21946,74), (26022,512)] (by decide +kernel)
private theorem r56966 : OptReplay.Span certDb 56966 56967 :=
  OptReplay.advanceRup certDb 56966 [(22514,82), (40608,512)] (by decide +kernel)
private theorem r56967 : OptReplay.Span certDb 56967 56968 :=
  OptReplay.advanceRup certDb 56967 [(31509,350), (43837,512)] (by decide +kernel)
private theorem r56968 : OptReplay.Span certDb 56968 56969 :=
  OptReplay.advanceRup certDb 56968 [(23112,366), (41927,512)] (by decide +kernel)
private theorem r56969 : OptReplay.Span certDb 56969 56970 :=
  OptReplay.advanceRup certDb 56969 [(34573,106), (23651,512)] (by decide +kernel)
private theorem r56970 : OptReplay.Span certDb 56970 56971 :=
  OptReplay.advanceRup certDb 56970 [(23212,302), (56363,512)] (by decide +kernel)
private theorem r56971 : OptReplay.Span certDb 56971 56972 :=
  OptReplay.advanceRup certDb 56971 [(23461,370), (29138,512)] (by decide +kernel)
private theorem r56972 : OptReplay.Span certDb 56972 56973 :=
  OptReplay.advanceRup certDb 56972 [(23291,490), (56107,512)] (by decide +kernel)
private theorem r56973 : OptReplay.Span certDb 56973 56974 :=
  OptReplay.advanceRup certDb 56973 [(23967,82), (1063,512)] (by decide +kernel)
private theorem r56974 : OptReplay.Span certDb 56974 56975 :=
  OptReplay.advanceRup certDb 56974 [(31522,370), (4043,512)] (by decide +kernel)
private theorem r56975 : OptReplay.Span certDb 56975 56976 :=
  OptReplay.advanceRup certDb 56975 [(24259,298), (28490,512)] (by decide +kernel)
private theorem r56976 : OptReplay.Span certDb 56976 56977 :=
  OptReplay.advanceRup certDb 56976 [(24457,436), (32654,512)] (by decide +kernel)
private theorem r56977 : OptReplay.Span certDb 56977 56978 :=
  OptReplay.advanceRup certDb 56977 [(24096,436), (27357,512)] (by decide +kernel)
private theorem r56978 : OptReplay.Span certDb 56978 56979 :=
  OptReplay.advanceRup certDb 56978 [(24176,338), (48557,512)] (by decide +kernel)
private theorem r56979 : OptReplay.Span certDb 56979 56980 :=
  OptReplay.advanceRup certDb 56979 [(24299,360), (37730,512)] (by decide +kernel)
private theorem r56980 : OptReplay.Span certDb 56980 56981 :=
  OptReplay.advanceRup certDb 56980 [(24088,262), (40474,512)] (by decide +kernel)
private theorem r56981 : OptReplay.Span certDb 56981 56982 :=
  OptReplay.advanceRup certDb 56981 [(24369,430), (2874,512)] (by decide +kernel)
private theorem r56982 : OptReplay.Span certDb 56982 56983 :=
  OptReplay.advanceRup certDb 56982 [(24741,364), (38349,512)] (by decide +kernel)
private theorem r56983 : OptReplay.Span certDb 56983 56984 :=
  OptReplay.advanceRup certDb 56983 [(25115,324), (683,512)] (by decide +kernel)
private theorem r56984 : OptReplay.Span certDb 56984 56985 :=
  OptReplay.advanceRup certDb 56984 [(24547,372), (26835,512)] (by decide +kernel)
private theorem r56985 : OptReplay.Span certDb 56985 56986 :=
  OptReplay.advanceRup certDb 56985 [(24710,308), (561,512)] (by decide +kernel)
private theorem r56986 : OptReplay.Span certDb 56986 56987 :=
  OptReplay.advanceRup certDb 56986 [(24841,369), (45808,512)] (by decide +kernel)
private theorem r56987 : OptReplay.Span certDb 56987 56988 :=
  OptReplay.advanceRup certDb 56987 [(25134,316), (25118,512)] (by decide +kernel)
private theorem r56988 : OptReplay.Span certDb 56988 56989 :=
  OptReplay.advanceRup certDb 56988 [(24877,338), (651,512)] (by decide +kernel)
private theorem r56989 : OptReplay.Span certDb 56989 56990 :=
  OptReplay.advanceRup certDb 56989 [(24954,500), (45496,512)] (by decide +kernel)
private theorem r56990 : OptReplay.Span certDb 56990 56991 :=
  OptReplay.advanceRup certDb 56990 [(25154,452), (55948,512)] (by decide +kernel)
private theorem r56991 : OptReplay.Span certDb 56991 56992 :=
  OptReplay.advanceRup certDb 56991 [(24641,492), (24640,512)] (by decide +kernel)
private theorem r56992 : OptReplay.Span certDb 56992 56993 :=
  OptReplay.advanceRup certDb 56992 [(24494,477), (56070,512)] (by decide +kernel)
private theorem r56993 : OptReplay.Span certDb 56993 56994 :=
  OptReplay.advanceRup certDb 56993 [(25337,508), (33,512)] (by decide +kernel)
private theorem r56994 : OptReplay.Span certDb 56994 56995 :=
  OptReplay.advanceRup certDb 56994 [(24838,474), (56423,512)] (by decide +kernel)
private theorem r56995 : OptReplay.Span certDb 56995 56996 :=
  OptReplay.advanceRup certDb 56995 [(25161,486), (4,512)] (by decide +kernel)
private theorem r56996 : OptReplay.Span certDb 56996 56997 :=
  OptReplay.advanceRup certDb 56996 [(24901,444), (45496,512)] (by decide +kernel)
private theorem r56997 : OptReplay.Span certDb 56997 56998 :=
  OptReplay.advanceRup certDb 56997 [(24941,66), (56078,512)] (by decide +kernel)
private theorem r56998 : OptReplay.Span certDb 56998 56999 :=
  OptReplay.advanceRup certDb 56998 [(25775,492), (51915,512)] (by decide +kernel)
private theorem r56999 : OptReplay.Span certDb 56999 57000 :=
  OptReplay.advanceRup certDb 56999 [(26208,492), (86,512)] (by decide +kernel)
private theorem r57000 : OptReplay.Span certDb 57000 57001 :=
  OptReplay.advanceRup certDb 57000 [(25672,468), (35193,512)] (by decide +kernel)
private theorem r57001 : OptReplay.Span certDb 57001 57002 :=
  OptReplay.advanceRup certDb 57001 [(25650,492), (2253,512)] (by decide +kernel)
private theorem r57002 : OptReplay.Span certDb 57002 57003 :=
  OptReplay.advanceRup certDb 57002 [(26425,458), (23570,512)] (by decide +kernel)
private theorem r57003 : OptReplay.Span certDb 57003 57004 :=
  OptReplay.advanceRup certDb 57003 [(26048,402), (332,512)] (by decide +kernel)
private theorem r57004 : OptReplay.Span certDb 57004 57005 :=
  OptReplay.advanceRup certDb 57004 [(25782,504), (27843,512)] (by decide +kernel)
private theorem r57005 : OptReplay.Span certDb 57005 57006 :=
  OptReplay.advanceRup certDb 57005 [(25776,294), (4226,512)] (by decide +kernel)
private theorem r57006 : OptReplay.Span certDb 57006 57007 :=
  OptReplay.advanceRup certDb 57006 [(26202,468), (41778,512)] (by decide +kernel)
private theorem r57007 : OptReplay.Span certDb 57007 57008 :=
  OptReplay.advanceRup certDb 57007 [(26531,508), (21,512)] (by decide +kernel)
private theorem r57008 : OptReplay.Span certDb 57008 57009 :=
  OptReplay.advanceRup certDb 57008 [(25408,403), (37179,512)] (by decide +kernel)
private theorem r57009 : OptReplay.Span certDb 57009 57010 :=
  OptReplay.advanceRup certDb 57009 [(25625,94), (20164,512)] (by decide +kernel)
private theorem r57010 : OptReplay.Span certDb 57010 57011 :=
  OptReplay.advanceRup certDb 57010 [(26771,508), (28038,512)] (by decide +kernel)
private theorem r57011 : OptReplay.Span certDb 57011 57012 :=
  OptReplay.advanceRup certDb 57011 [(27568,59), (27222,512)] (by decide +kernel)
private theorem r57012 : OptReplay.Span certDb 57012 57013 :=
  OptReplay.advanceRup certDb 57012 [(26780,42), (1124,512)] (by decide +kernel)
private theorem r57013 : OptReplay.Span certDb 57013 57014 :=
  OptReplay.advanceRup certDb 57013 [(27544,482), (148,512)] (by decide +kernel)
private theorem r57014 : OptReplay.Span certDb 57014 57015 :=
  OptReplay.advanceRup certDb 57014 [(27449,352), (578,512)] (by decide +kernel)
private theorem r57015 : OptReplay.Span certDb 57015 57016 :=
  OptReplay.advanceRup certDb 57015 [(27563,444), (24358,512)] (by decide +kernel)
private theorem r57016 : OptReplay.Span certDb 57016 57017 :=
  OptReplay.advanceRup certDb 57016 [(27526,508), (27583,512)] (by decide +kernel)
private theorem r57017 : OptReplay.Span certDb 57017 57018 :=
  OptReplay.advanceRup certDb 57017 [(26761,412), (35907,512)] (by decide +kernel)
private theorem r57018 : OptReplay.Span certDb 57018 57019 :=
  OptReplay.advanceRup certDb 57018 [(27532,302), (512,512)] (by decide +kernel)
private theorem r57019 : OptReplay.Span certDb 57019 57020 :=
  OptReplay.advanceRup certDb 57019 [(27814,18), (31447,512)] (by decide +kernel)
private theorem r57020 : OptReplay.Span certDb 57020 57021 :=
  OptReplay.advanceRup certDb 57020 [(29174,370), (23445,512)] (by decide +kernel)
private theorem r57021 : OptReplay.Span certDb 57021 57022 :=
  OptReplay.advanceRup certDb 57021 [(28698,366), (46848,512)] (by decide +kernel)
private theorem r57022 : OptReplay.Span certDb 57022 57023 :=
  OptReplay.advanceRup certDb 57022 [(29184,58), (6796,512)] (by decide +kernel)
private theorem r57023 : OptReplay.Span certDb 57023 57024 :=
  OptReplay.advanceRup certDb 57023 [(28588,98), (55927,512)] (by decide +kernel)
private theorem r57024 : OptReplay.Span certDb 57024 57025 :=
  OptReplay.advanceRup certDb 57024 [(28433,468), (55930,512)] (by decide +kernel)
private theorem r57025 : OptReplay.Span certDb 57025 57026 :=
  OptReplay.advanceRup certDb 57025 [(27833,476), (23644,512)] (by decide +kernel)
private theorem r57026 : OptReplay.Span certDb 57026 57027 :=
  OptReplay.advanceRup certDb 57026 [(27824,122), (44633,512)] (by decide +kernel)
private theorem r57027 : OptReplay.Span certDb 57027 57028 :=
  OptReplay.advanceRup certDb 57027 [(27729,492), (34305,512)] (by decide +kernel)
private theorem r57028 : OptReplay.Span certDb 57028 57029 :=
  OptReplay.advanceRup certDb 57028 [(28560,508), (27583,512)] (by decide +kernel)
private theorem r57029 : OptReplay.Span certDb 57029 57030 :=
  OptReplay.advanceRup certDb 57029 [(27859,444), (23575,512)] (by decide +kernel)
private theorem r57030 : OptReplay.Span certDb 57030 57031 :=
  OptReplay.advanceRup certDb 57030 [(31038,58), (45403,512)] (by decide +kernel)
private theorem r57031 : OptReplay.Span certDb 57031 57032 :=
  OptReplay.advanceRup certDb 57031 [(30606,310), (628,512)] (by decide +kernel)
private theorem r57032 : OptReplay.Span certDb 57032 57033 :=
  OptReplay.advanceRup certDb 57032 [(31248,262), (42171,512)] (by decide +kernel)
private theorem r57033 : OptReplay.Span certDb 57033 57034 :=
  OptReplay.advanceRup certDb 57033 [(31191,294), (24430,512)] (by decide +kernel)
private theorem r57034 : OptReplay.Span certDb 57034 57035 :=
  OptReplay.advanceRup certDb 57034 [(30712,38), (56623,512)] (by decide +kernel)
private theorem r57035 : OptReplay.Span certDb 57035 57036 :=
  OptReplay.advanceRup certDb 57035 [(31259,394), (38363,512)] (by decide +kernel)
private theorem r57036 : OptReplay.Span certDb 57036 57037 :=
  OptReplay.advanceRup certDb 57036 [(31189,486), (2499,512)] (by decide +kernel)
private theorem r57037 : OptReplay.Span certDb 57037 57038 :=
  OptReplay.advanceRup certDb 57037 [(31062,508), (1417,512)] (by decide +kernel)
private theorem r57038 : OptReplay.Span certDb 57038 57039 :=
  OptReplay.advanceRup certDb 57038 [(31267,478), (31264,512)] (by decide +kernel)
private theorem r57039 : OptReplay.Span certDb 57039 57040 :=
  OptReplay.advanceRup certDb 57039 [(31068,340), (18598,512)] (by decide +kernel)
private theorem r57040 : OptReplay.Span certDb 57040 57041 :=
  OptReplay.advanceRup certDb 57040 [(47650,384), (27460,512)] (by decide +kernel)
private theorem r57041 : OptReplay.Span certDb 57041 57042 :=
  OptReplay.advanceRup certDb 57041 [(31230,56), (31209,512)] (by decide +kernel)
private theorem r57042 : OptReplay.Span certDb 57042 57043 :=
  OptReplay.advanceRup certDb 57042 [(30967,450), (27344,512)] (by decide +kernel)
private theorem r57043 : OptReplay.Span certDb 57043 57044 :=
  OptReplay.advanceRup certDb 57043 [(31092,376), (36555,512)] (by decide +kernel)
private theorem r57044 : OptReplay.Span certDb 57044 57045 :=
  OptReplay.advanceRup certDb 57044 [(31010,258), (56342,512)] (by decide +kernel)
private theorem r57045 : OptReplay.Span certDb 57045 57046 :=
  OptReplay.advanceRup certDb 57045 [(31130,337), (7511,512)] (by decide +kernel)
private theorem r57046 : OptReplay.Span certDb 57046 57047 :=
  OptReplay.advanceRup certDb 57046 [(31815,370), (23445,512)] (by decide +kernel)
private theorem r57047 : OptReplay.Span certDb 57047 57048 :=
  OptReplay.advanceRup certDb 57047 [(31871,270), (22428,512)] (by decide +kernel)
private theorem r57048 : OptReplay.Span certDb 57048 57049 :=
  OptReplay.advanceRup certDb 57048 [(31913,348), (395,512)] (by decide +kernel)
private theorem r57049 : OptReplay.Span certDb 57049 57050 :=
  OptReplay.advanceRup certDb 57049 [(31886,372), (32087,512)] (by decide +kernel)
private theorem r57050 : OptReplay.Span certDb 57050 57051 :=
  OptReplay.advanceRup certDb 57050 [(31400,486), (8,512)] (by decide +kernel)
private theorem r57051 : OptReplay.Span certDb 57051 57052 :=
  OptReplay.advanceRup certDb 57051 [(31865,106), (56076,512)] (by decide +kernel)
private theorem r57052 : OptReplay.Span certDb 57052 57053 :=
  OptReplay.advanceRup certDb 57052 [(31887,462), (24409,512)] (by decide +kernel)
private theorem r57053 : OptReplay.Span certDb 57053 57054 :=
  OptReplay.advanceRup certDb 57053 [(31948,380), (3364,512)] (by decide +kernel)
private theorem r57054 : OptReplay.Span certDb 57054 57055 :=
  OptReplay.advanceRup certDb 57054 [(31928,364), (23515,512)] (by decide +kernel)
private theorem r57055 : OptReplay.Span certDb 57055 57056 :=
  OptReplay.advanceRup certDb 57055 [(31893,455), (31905,512)] (by decide +kernel)
private theorem r57056 : OptReplay.Span certDb 57056 57057 :=
  OptReplay.advanceRup certDb 57056 [(31818,316), (4259,512)] (by decide +kernel)
private theorem r57057 : OptReplay.Span certDb 57057 57058 :=
  OptReplay.advanceRup certDb 57057 [(31397,304), (27347,512)] (by decide +kernel)
private theorem r57058 : OptReplay.Span certDb 57058 57059 :=
  OptReplay.advanceRup certDb 57058 [(32075,378), (25297,512)] (by decide +kernel)
private theorem r57059 : OptReplay.Span certDb 57059 57060 :=
  OptReplay.advanceRup certDb 57059 [(32116,114), (48330,512)] (by decide +kernel)
private theorem r57060 : OptReplay.Span certDb 57060 57061 :=
  OptReplay.advanceRup certDb 57060 [(32119,10), (41855,512)] (by decide +kernel)
private theorem r57061 : OptReplay.Span certDb 57061 57062 :=
  OptReplay.advanceRup certDb 57061 [(32184,94), (33498,512)] (by decide +kernel)
private theorem r57062 : OptReplay.Span certDb 57062 57063 :=
  OptReplay.advanceRup certDb 57062 [(31982,508), (19,512)] (by decide +kernel)
private theorem r57063 : OptReplay.Span certDb 57063 57064 :=
  OptReplay.advanceRup certDb 57063 [(32036,476), (43561,512)] (by decide +kernel)
private theorem r57064 : OptReplay.Span certDb 57064 57065 :=
  OptReplay.advanceRup certDb 57064 [(32034,428), (260,512)] (by decide +kernel)
private theorem r57065 : OptReplay.Span certDb 57065 57066 :=
  OptReplay.advanceRup certDb 57065 [(31983,403), (56451,512)] (by decide +kernel)
private theorem r57066 : OptReplay.Span certDb 57066 57067 :=
  OptReplay.advanceRup certDb 57066 [(32131,276), (31956,512)] (by decide +kernel)
private theorem r57067 : OptReplay.Span certDb 57067 57068 :=
  OptReplay.advanceRup certDb 57067 [(32000,372), (24114,512)] (by decide +kernel)
private theorem r57068 : OptReplay.Span certDb 57068 57069 :=
  OptReplay.advanceRup certDb 57068 [(32094,274), (486,512)] (by decide +kernel)
private theorem r57069 : OptReplay.Span certDb 57069 57070 :=
  OptReplay.advanceRup certDb 57069 [(32162,266), (751,512)] (by decide +kernel)
private theorem r57070 : OptReplay.Span certDb 57070 57071 :=
  OptReplay.advanceRup certDb 57070 [(32207,282), (32192,512)] (by decide +kernel)
private theorem r57071 : OptReplay.Span certDb 57071 57072 :=
  OptReplay.advanceRup certDb 57071 [(32115,91), (56709,512)] (by decide +kernel)
private theorem r57072 : OptReplay.Span certDb 57072 57073 :=
  OptReplay.advanceRup certDb 57072 [(32324,258), (56710,512)] (by decide +kernel)
private theorem r57073 : OptReplay.Span certDb 57073 57074 :=
  OptReplay.advanceRup certDb 57073 [(32323,282), (56213,512)] (by decide +kernel)
private theorem r57074 : OptReplay.Span certDb 57074 57075 :=
  OptReplay.advanceRup certDb 57074 [(32532,106), (38632,512)] (by decide +kernel)
private theorem r57075 : OptReplay.Span certDb 57075 57076 :=
  OptReplay.advanceRup certDb 57075 [(32521,366), (56694,512)] (by decide +kernel)
private theorem r57076 : OptReplay.Span certDb 57076 57077 :=
  OptReplay.advanceRup certDb 57076 [(32483,298), (711,512)] (by decide +kernel)
private theorem r57077 : OptReplay.Span certDb 57077 57078 :=
  OptReplay.advanceRup certDb 57077 [(32600,362), (42336,512)] (by decide +kernel)
private theorem r57078 : OptReplay.Span certDb 57078 57079 :=
  OptReplay.advanceRup certDb 57078 [(32419,87), (32408,512)] (by decide +kernel)
private theorem r57079 : OptReplay.Span certDb 57079 57080 :=
  OptReplay.advanceRup certDb 57079 [(32380,267), (7450,512)] (by decide +kernel)
private theorem r57080 : OptReplay.Span certDb 57080 57081 :=
  OptReplay.advanceRup certDb 57080 [(32352,258), (22087,512)] (by decide +kernel)
private theorem r57081 : OptReplay.Span certDb 57081 57082 :=
  OptReplay.advanceRup certDb 57081 [(32305,502), (76,512)] (by decide +kernel)
private theorem r57082 : OptReplay.Span certDb 57082 57083 :=
  OptReplay.advanceRup certDb 57082 [(32610,284), (706,512)] (by decide +kernel)
private theorem r57083 : OptReplay.Span certDb 57083 57084 :=
  OptReplay.advanceRup certDb 57083 [(32627,332), (4581,512)] (by decide +kernel)
private theorem r57084 : OptReplay.Span certDb 57084 57085 :=
  OptReplay.advanceRup certDb 57084 [(32283,380), (410,512)] (by decide +kernel)
private theorem r57085 : OptReplay.Span certDb 57085 57086 :=
  OptReplay.advanceRup certDb 57085 [(32470,376), (429,512)] (by decide +kernel)
private theorem r57086 : OptReplay.Span certDb 57086 57087 :=
  OptReplay.advanceRup certDb 57086 [(32296,104), (19295,512)] (by decide +kernel)
private theorem r57087 : OptReplay.Span certDb 57087 57088 :=
  OptReplay.advanceRup certDb 57087 [(32275,336), (24306,512)] (by decide +kernel)
private theorem r57088 : OptReplay.Span certDb 57088 57089 :=
  OptReplay.advanceRup certDb 57088 [(32558,34), (35316,512)] (by decide +kernel)
private theorem r57089 : OptReplay.Span certDb 57089 57090 :=
  OptReplay.advanceRup certDb 57089 [(32458,334), (547,512)] (by decide +kernel)
private theorem r57090 : OptReplay.Span certDb 57090 57091 :=
  OptReplay.advanceRup certDb 57090 [(32311,290), (612,512)] (by decide +kernel)
private theorem r57091 : OptReplay.Span certDb 57091 57092 :=
  OptReplay.advanceRup certDb 57091 [(32525,290), (33400,512)] (by decide +kernel)
private theorem r57092 : OptReplay.Span certDb 57092 57093 :=
  OptReplay.advanceRup certDb 57092 [(32437,258), (52772,512)] (by decide +kernel)
private theorem r57093 : OptReplay.Span certDb 57093 57094 :=
  OptReplay.advanceRup certDb 57093 [(32492,94), (46560,512)] (by decide +kernel)
private theorem r57094 : OptReplay.Span certDb 57094 57095 :=
  OptReplay.advanceRup certDb 57094 [(32422,262), (3751,512)] (by decide +kernel)
private theorem r57095 : OptReplay.Span certDb 57095 57096 :=
  OptReplay.advanceRup certDb 57095 [(32464,464), (33470,512)] (by decide +kernel)
private theorem r57096 : OptReplay.Span certDb 57096 57097 :=
  OptReplay.advanceRup certDb 57096 [(32288,336), (40663,512)] (by decide +kernel)
private theorem r57097 : OptReplay.Span certDb 57097 57098 :=
  OptReplay.advanceRup certDb 57097 [(32727,43), (37271,512)] (by decide +kernel)
private theorem r57098 : OptReplay.Span certDb 57098 57099 :=
  OptReplay.advanceRup certDb 57098 [(33397,43), (33436,512)] (by decide +kernel)
private theorem r57099 : OptReplay.Span certDb 57099 57100 :=
  OptReplay.advanceRup certDb 57099 [(33839,126), (56622,512)] (by decide +kernel)
private theorem r57100 : OptReplay.Span certDb 57100 57101 :=
  OptReplay.advanceRup certDb 57100 [(33399,362), (42336,512)] (by decide +kernel)
private theorem r57101 : OptReplay.Span certDb 57101 57102 :=
  OptReplay.advanceRup certDb 57101 [(33504,334), (665,512)] (by decide +kernel)
private theorem r57102 : OptReplay.Span certDb 57102 57103 :=
  OptReplay.advanceRup certDb 57102 [(33392,118), (37002,512)] (by decide +kernel)
private theorem r57103 : OptReplay.Span certDb 57103 57104 :=
  OptReplay.advanceRup certDb 57103 [(33391,23), (39655,512)] (by decide +kernel)
private theorem r57104 : OptReplay.Span certDb 57104 57105 :=
  OptReplay.advanceRup certDb 57104 [(33286,62), (1201,512)] (by decide +kernel)
private theorem r57105 : OptReplay.Span certDb 57105 57106 :=
  OptReplay.advanceRup certDb 57105 [(33398,118), (49951,512)] (by decide +kernel)
private theorem r57106 : OptReplay.Span certDb 57106 57107 :=
  OptReplay.advanceRup certDb 57106 [(33379,62), (1201,512)] (by decide +kernel)
private theorem r57107 : OptReplay.Span certDb 57107 57108 :=
  OptReplay.advanceRup certDb 57107 [(33201,384), (19060,512)] (by decide +kernel)
private theorem r57108 : OptReplay.Span certDb 57108 57109 :=
  OptReplay.advanceRup certDb 57108 [(33562,344), (56390,512)] (by decide +kernel)
private theorem r57109 : OptReplay.Span certDb 57109 57110 :=
  OptReplay.advanceRup certDb 57109 [(33345,148), (840,512)] (by decide +kernel)
private theorem r57110 : OptReplay.Span certDb 57110 57111 :=
  OptReplay.advanceRup certDb 57110 [(33749,148), (840,512)] (by decide +kernel)
private theorem r57111 : OptReplay.Span certDb 57111 57112 :=
  OptReplay.advanceRup certDb 57111 [(32721,82), (42777,512)] (by decide +kernel)
private theorem r57112 : OptReplay.Span certDb 57112 57113 :=
  OptReplay.advanceRup certDb 57112 [(33590,30), (56365,512)] (by decide +kernel)
private theorem r57113 : OptReplay.Span certDb 57113 57114 :=
  OptReplay.advanceRup certDb 57113 [(34253,54), (1132,512)] (by decide +kernel)
private theorem r57114 : OptReplay.Span certDb 57114 57115 :=
  OptReplay.advanceRup certDb 57114 [(33497,94), (46560,512)] (by decide +kernel)
private theorem r57115 : OptReplay.Span certDb 57115 57116 :=
  OptReplay.advanceRup certDb 57115 [(33381,31), (7288,512)] (by decide +kernel)
private theorem r57116 : OptReplay.Span certDb 57116 57117 :=
  OptReplay.advanceRup certDb 57116 [(32746,436), (44095,512)] (by decide +kernel)
private theorem r57117 : OptReplay.Span certDb 57117 57118 :=
  OptReplay.advanceRup certDb 57117 [(33540,448), (19274,512)] (by decide +kernel)
private theorem r57118 : OptReplay.Span certDb 57118 57119 :=
  OptReplay.advanceRup certDb 57118 [(32858,188), (5668,512)] (by decide +kernel)
private theorem r57119 : OptReplay.Span certDb 57119 57120 :=
  OptReplay.advanceRup certDb 57119 [(33417,148), (840,512)] (by decide +kernel)
private theorem r57120 : OptReplay.Span certDb 57120 57121 :=
  OptReplay.advanceRup certDb 57120 [(34257,320), (34562,512)] (by decide +kernel)
private theorem r57121 : OptReplay.Span certDb 57121 57122 :=
  OptReplay.advanceRup certDb 57121 [(34372,490), (28426,512)] (by decide +kernel)
private theorem r57122 : OptReplay.Span certDb 57122 57123 :=
  OptReplay.advanceRup certDb 57122 [(33952,366), (32375,512)] (by decide +kernel)
private theorem r57123 : OptReplay.Span certDb 57123 57124 :=
  OptReplay.advanceRup certDb 57123 [(34291,90), (23543,512)] (by decide +kernel)
private theorem r57124 : OptReplay.Span certDb 57124 57125 :=
  OptReplay.advanceRup certDb 57124 [(34654,348), (602,512)] (by decide +kernel)
private theorem r57125 : OptReplay.Span certDb 57125 57126 :=
  OptReplay.advanceRup certDb 57125 [(34526,54), (33951,512)] (by decide +kernel)
private theorem r57126 : OptReplay.Span certDb 57126 57127 :=
  OptReplay.advanceRup certDb 57126 [(34186,252), (56468,512)] (by decide +kernel)
private theorem r57127 : OptReplay.Span certDb 57127 57128 :=
  OptReplay.advanceRup certDb 57127 [(34625,368), (49851,512)] (by decide +kernel)
private theorem r57128 : OptReplay.Span certDb 57128 57129 :=
  OptReplay.advanceRup certDb 57128 [(34617,332), (55976,512)] (by decide +kernel)
private theorem r57129 : OptReplay.Span certDb 57129 57130 :=
  OptReplay.advanceRup certDb 57129 [(34583,144), (854,512)] (by decide +kernel)
private theorem r57130 : OptReplay.Span certDb 57130 57131 :=
  OptReplay.advanceRup certDb 57130 [(36581,184), (882,512)] (by decide +kernel)
private theorem r57131 : OptReplay.Span certDb 57131 57132 :=
  OptReplay.advanceRup certDb 57131 [(36580,200), (5717,512)] (by decide +kernel)
private theorem r57132 : OptReplay.Span certDb 57132 57133 :=
  OptReplay.advanceRup certDb 57132 [(35208,176), (36878,512)] (by decide +kernel)
private theorem r57133 : OptReplay.Span certDb 57133 57134 :=
  OptReplay.advanceRup certDb 57133 [(36291,350), (584,512)] (by decide +kernel)
private theorem r57134 : OptReplay.Span certDb 57134 57135 :=
  OptReplay.advanceRup certDb 57134 [(35986,318), (20197,512)] (by decide +kernel)
private theorem r57135 : OptReplay.Span certDb 57135 57136 :=
  OptReplay.advanceRup certDb 57135 [(35812,79), (35810,512)] (by decide +kernel)
private theorem r57136 : OptReplay.Span certDb 57136 57137 :=
  OptReplay.advanceRup certDb 57136 [(35068,118), (47637,512)] (by decide +kernel)
private theorem r57137 : OptReplay.Span certDb 57137 57138 :=
  OptReplay.advanceRup certDb 57137 [(34865,467), (52764,512)] (by decide +kernel)
private theorem r57138 : OptReplay.Span certDb 57138 57139 :=
  OptReplay.advanceRup certDb 57138 [(34981,314), (532,512)] (by decide +kernel)
private theorem r57139 : OptReplay.Span certDb 57139 57140 :=
  OptReplay.advanceRup certDb 57139 [(36333,212), (780,512)] (by decide +kernel)
private theorem r57140 : OptReplay.Span certDb 57140 57141 :=
  OptReplay.advanceRup certDb 57140 [(34716,384), (34717,512)] (by decide +kernel)
private theorem r57141 : OptReplay.Span certDb 57141 57142 :=
  OptReplay.advanceRup certDb 57141 [(35706,82), (55859,512)] (by decide +kernel)
private theorem r57142 : OptReplay.Span certDb 57142 57143 :=
  OptReplay.advanceRup certDb 57142 [(36554,490), (55933,512)] (by decide +kernel)
private theorem r57143 : OptReplay.Span certDb 57143 57144 :=
  OptReplay.advanceRup certDb 57143 [(35165,450), (55949,512)] (by decide +kernel)
private theorem r57144 : OptReplay.Span certDb 57144 57145 :=
  OptReplay.advanceRup certDb 57144 [(34668,348), (26805,512)] (by decide +kernel)
private theorem r57145 : OptReplay.Span certDb 57145 57146 :=
  OptReplay.advanceRup certDb 57145 [(36420,224), (5517,512)] (by decide +kernel)
private theorem r57146 : OptReplay.Span certDb 57146 57147 :=
  OptReplay.advanceRup certDb 57146 [(35072,286), (49930,512)] (by decide +kernel)
private theorem r57147 : OptReplay.Span certDb 57147 57148 :=
  OptReplay.advanceRup certDb 57147 [(35091,206), (45880,512)] (by decide +kernel)
private theorem r57148 : OptReplay.Span certDb 57148 57149 :=
  OptReplay.advanceRup certDb 57148 [(35638,78), (35813,512)] (by decide +kernel)
private theorem r57149 : OptReplay.Span certDb 57149 57150 :=
  OptReplay.advanceRup certDb 57149 [(35279,78), (49163,512)] (by decide +kernel)
private theorem r57150 : OptReplay.Span certDb 57150 57151 :=
  OptReplay.advanceRup certDb 57150 [(35073,122), (35076,512)] (by decide +kernel)
private theorem r57151 : OptReplay.Span certDb 57151 57152 :=
  OptReplay.advanceRup certDb 57151 [(35951,148), (49343,512)] (by decide +kernel)
private theorem r57152 : OptReplay.Span certDb 57152 57153 :=
  OptReplay.advanceRup certDb 57152 [(34808,466), (27415,512)] (by decide +kernel)
private theorem r57153 : OptReplay.Span certDb 57153 57154 :=
  OptReplay.advanceRup certDb 57153 [(35202,500), (27224,512)] (by decide +kernel)
private theorem r57154 : OptReplay.Span certDb 57154 57155 :=
  OptReplay.advanceRup certDb 57154 [(34882,504), (67,512)] (by decide +kernel)
private theorem r57155 : OptReplay.Span certDb 57155 57156 :=
  OptReplay.advanceRup certDb 57155 [(34777,380), (26599,512)] (by decide +kernel)
private theorem r57156 : OptReplay.Span certDb 57156 57157 :=
  OptReplay.advanceRup certDb 57156 [(38159,398), (215,512)] (by decide +kernel)
private theorem r57157 : OptReplay.Span certDb 57157 57158 :=
  OptReplay.advanceRup certDb 57157 [(38478,476), (53424,512)] (by decide +kernel)
private theorem r57158 : OptReplay.Span certDb 57158 57159 :=
  OptReplay.advanceRup certDb 57158 [(38512,398), (37989,512)] (by decide +kernel)
private theorem r57159 : OptReplay.Span certDb 57159 57160 :=
  OptReplay.advanceRup certDb 57159 [(38494,476), (43561,512)] (by decide +kernel)
private theorem r57160 : OptReplay.Span certDb 57160 57161 :=
  OptReplay.advanceRup certDb 57160 [(36706,122), (1066,512)] (by decide +kernel)
private theorem r57161 : OptReplay.Span certDb 57161 57162 :=
  OptReplay.advanceRup certDb 57161 [(38450,500), (20,512)] (by decide +kernel)
private theorem r57162 : OptReplay.Span certDb 57162 57163 :=
  OptReplay.advanceRup certDb 57162 [(37384,428), (1417,512)] (by decide +kernel)
private theorem r57163 : OptReplay.Span certDb 57163 57164 :=
  OptReplay.advanceRup certDb 57163 [(36860,476), (38608,512)] (by decide +kernel)
private theorem r57164 : OptReplay.Span certDb 57164 57165 :=
  OptReplay.advanceRup certDb 57164 [(36654,466), (27421,512)] (by decide +kernel)
private theorem r57165 : OptReplay.Span certDb 57165 57166 :=
  OptReplay.advanceRup certDb 57165 [(37984,98), (1139,512)] (by decide +kernel)
private theorem r57166 : OptReplay.Span certDb 57166 57167 :=
  OptReplay.advanceRup certDb 57166 [(38453,332), (31872,512)] (by decide +kernel)
private theorem r57167 : OptReplay.Span certDb 57167 57168 :=
  OptReplay.advanceRup certDb 57167 [(39266,42), (1220,512)] (by decide +kernel)
private theorem r57168 : OptReplay.Span certDb 57168 57169 :=
  OptReplay.advanceRup certDb 57168 [(37942,294), (552,512)] (by decide +kernel)
private theorem r57169 : OptReplay.Span certDb 57169 57170 :=
  OptReplay.advanceRup certDb 57169 [(37882,314), (5136,512)] (by decide +kernel)
private theorem r57170 : OptReplay.Span certDb 57170 57171 :=
  OptReplay.advanceRup certDb 57170 [(38488,30), (38487,512)] (by decide +kernel)
private theorem r57171 : OptReplay.Span certDb 57171 57172 :=
  OptReplay.advanceRup certDb 57171 [(37899,58), (1124,512)] (by decide +kernel)
private theorem r57172 : OptReplay.Span certDb 57172 57173 :=
  OptReplay.advanceRup certDb 57172 [(36927,204), (899,512)] (by decide +kernel)
private theorem r57173 : OptReplay.Span certDb 57173 57174 :=
  OptReplay.advanceRup certDb 57173 [(37095,204), (982,512)] (by decide +kernel)
private theorem r57174 : OptReplay.Span certDb 57174 57175 :=
  OptReplay.advanceRup certDb 57174 [(37004,452), (34711,512)] (by decide +kernel)
private theorem r57175 : OptReplay.Span certDb 57175 57176 :=
  OptReplay.advanceRup certDb 57175 [(38504,82), (26022,512)] (by decide +kernel)
private theorem r57176 : OptReplay.Span certDb 57176 57177 :=
  OptReplay.advanceRup certDb 57176 [(38060,266), (3510,512)] (by decide +kernel)
private theorem r57177 : OptReplay.Span certDb 57177 57178 :=
  OptReplay.advanceRup certDb 57177 [(37200,74), (52553,512)] (by decide +kernel)
private theorem r57178 : OptReplay.Span certDb 57178 57179 :=
  OptReplay.advanceRup certDb 57178 [(37965,22), (39872,512)] (by decide +kernel)
private theorem r57179 : OptReplay.Span certDb 57179 57180 :=
  OptReplay.advanceRup certDb 57179 [(37482,508), (16942,512)] (by decide +kernel)
private theorem r57180 : OptReplay.Span certDb 57180 57181 :=
  OptReplay.advanceRup certDb 57180 [(37350,106), (23669,512)] (by decide +kernel)
private theorem r57181 : OptReplay.Span certDb 57181 57182 :=
  OptReplay.advanceRup certDb 57181 [(37922,338), (649,512)] (by decide +kernel)
private theorem r57182 : OptReplay.Span certDb 57182 57183 :=
  OptReplay.advanceRup certDb 57182 [(36959,74), (1158,512)] (by decide +kernel)
private theorem r57183 : OptReplay.Span certDb 57183 57184 :=
  OptReplay.advanceRup certDb 57183 [(37018,70), (28772,512)] (by decide +kernel)
private theorem r57184 : OptReplay.Span certDb 57184 57185 :=
  OptReplay.advanceRup certDb 57184 [(37957,6), (34831,512)] (by decide +kernel)
private theorem r57185 : OptReplay.Span certDb 57185 57186 :=
  OptReplay.advanceRup certDb 57185 [(37460,6), (42552,512)] (by decide +kernel)
private theorem r57186 : OptReplay.Span certDb 57186 57187 :=
  OptReplay.advanceRup certDb 57186 [(37783,106), (56708,512)] (by decide +kernel)
private theorem r57187 : OptReplay.Span certDb 57187 57188 :=
  OptReplay.advanceRup certDb 57187 [(36857,192), (40625,512)] (by decide +kernel)
private theorem r57188 : OptReplay.Span certDb 57188 57189 :=
  OptReplay.advanceRup certDb 57188 [(36590,238), (45880,512)] (by decide +kernel)
private theorem r57189 : OptReplay.Span certDb 57189 57190 :=
  OptReplay.advanceRup certDb 57189 [(37380,240), (851,512)] (by decide +kernel)
private theorem r57190 : OptReplay.Span certDb 57190 57191 :=
  OptReplay.advanceRup certDb 57190 [(39188,346), (613,512)] (by decide +kernel)
private theorem r57191 : OptReplay.Span certDb 57191 57192 :=
  OptReplay.advanceRup certDb 57191 [(38959,50), (56666,512)] (by decide +kernel)
private theorem r57192 : OptReplay.Span certDb 57192 57193 :=
  OptReplay.advanceRup certDb 57192 [(40681,2), (48709,512)] (by decide +kernel)
private theorem r57193 : OptReplay.Span certDb 57193 57194 :=
  OptReplay.advanceRup certDb 57193 [(38861,90), (56326,512)] (by decide +kernel)
private theorem r57194 : OptReplay.Span certDb 57194 57195 :=
  OptReplay.advanceRup certDb 57194 [(40816,82), (55859,512)] (by decide +kernel)
private theorem r57195 : OptReplay.Span certDb 57195 57196 :=
  OptReplay.advanceRup certDb 57195 [(39236,282), (567,512)] (by decide +kernel)
private theorem r57196 : OptReplay.Span certDb 57196 57197 :=
  OptReplay.advanceRup certDb 57196 [(38972,334), (18956,512)] (by decide +kernel)
private theorem r57197 : OptReplay.Span certDb 57197 57198 :=
  OptReplay.advanceRup certDb 57197 [(38730,18), (55942,512)] (by decide +kernel)
private theorem r57198 : OptReplay.Span certDb 57198 57199 :=
  OptReplay.advanceRup certDb 57198 [(39450,238), (45880,512)] (by decide +kernel)
private theorem r57199 : OptReplay.Span certDb 57199 57200 :=
  OptReplay.advanceRup certDb 57199 [(39295,86), (37002,512)] (by decide +kernel)
private theorem r57200 : OptReplay.Span certDb 57200 57201 :=
  OptReplay.advanceRup certDb 57200 [(38578,62), (47013,512)] (by decide +kernel)
private theorem r57201 : OptReplay.Span certDb 57201 57202 :=
  OptReplay.advanceRup certDb 57201 [(39695,6), (45746,512)] (by decide +kernel)
private theorem r57202 : OptReplay.Span certDb 57202 57203 :=
  OptReplay.advanceRup certDb 57202 [(39747,118), (57184,512)] (by decide +kernel)
private theorem r57203 : OptReplay.Span certDb 57203 57204 :=
  OptReplay.advanceRup certDb 57203 [(40116,468), (41778,512)] (by decide +kernel)
private theorem r57204 : OptReplay.Span certDb 57204 57205 :=
  OptReplay.advanceRup certDb 57204 [(40038,492), (36550,512)] (by decide +kernel)
private theorem r57205 : OptReplay.Span certDb 57205 57206 :=
  OptReplay.advanceRup certDb 57205 [(40550,445), (20472,512)] (by decide +kernel)
private theorem r57206 : OptReplay.Span certDb 57206 57207 :=
  OptReplay.advanceRup certDb 57206 [(39339,118), (50000,512)] (by decide +kernel)
private theorem r57207 : OptReplay.Span certDb 57207 57208 :=
  OptReplay.advanceRup certDb 57207 [(40042,459), (21385,512)] (by decide +kernel)
private theorem r57208 : OptReplay.Span certDb 57208 57209 :=
  OptReplay.advanceRup certDb 57208 [(38835,288), (48256,512)] (by decide +kernel)
private theorem r57209 : OptReplay.Span certDb 57209 57210 :=
  OptReplay.advanceRup certDb 57209 [(40618,376), (27887,512)] (by decide +kernel)
private theorem r57210 : OptReplay.Span certDb 57210 57211 :=
  OptReplay.advanceRup certDb 57210 [(40624,404), (41778,512)] (by decide +kernel)
private theorem r57211 : OptReplay.Span certDb 57211 57212 :=
  OptReplay.advanceRup certDb 57211 [(40660,506), (23485,512)] (by decide +kernel)
private theorem r57212 : OptReplay.Span certDb 57212 57213 :=
  OptReplay.advanceRup certDb 57212 [(40145,404), (41778,512)] (by decide +kernel)
private theorem r57213 : OptReplay.Span certDb 57213 57214 :=
  OptReplay.advanceRup certDb 57213 [(39589,238), (56057,512)] (by decide +kernel)
private theorem r57214 : OptReplay.Span certDb 57214 57215 :=
  OptReplay.advanceRup certDb 57214 [(39458,86), (35813,512)] (by decide +kernel)
private theorem r57215 : OptReplay.Span certDb 57215 57216 :=
  OptReplay.advanceRup certDb 57215 [(40765,160), (1028,512)] (by decide +kernel)
private theorem r57216 : OptReplay.Span certDb 57216 57217 :=
  OptReplay.advanceRup certDb 57216 [(39860,236), (829,512)] (by decide +kernel)
private theorem r57217 : OptReplay.Span certDb 57217 57218 :=
  OptReplay.advanceRup certDb 57217 [(40052,222), (36751,512)] (by decide +kernel)
private theorem r57218 : OptReplay.Span certDb 57218 57219 :=
  OptReplay.advanceRup certDb 57218 [(40016,79), (43539,512)] (by decide +kernel)
private theorem r57219 : OptReplay.Span certDb 57219 57220 :=
  OptReplay.advanceRup certDb 57219 [(40739,245), (51567,512)] (by decide +kernel)
private theorem r57220 : OptReplay.Span certDb 57220 57221 :=
  OptReplay.advanceRup certDb 57220 [(38656,346), (614,512)] (by decide +kernel)
private theorem r57221 : OptReplay.Span certDb 57221 57222 :=
  OptReplay.advanceRup certDb 57221 [(39084,282), (571,512)] (by decide +kernel)
private theorem r57222 : OptReplay.Span certDb 57222 57223 :=
  OptReplay.advanceRup certDb 57222 [(39007,66), (53897,512)] (by decide +kernel)
private theorem r57223 : OptReplay.Span certDb 57223 57224 :=
  OptReplay.advanceRup certDb 57223 [(38787,318), (56632,512)] (by decide +kernel)
private theorem r57224 : OptReplay.Span certDb 57224 57225 :=
  OptReplay.advanceRup certDb 57224 [(38621,102), (44587,512)] (by decide +kernel)
private theorem r57225 : OptReplay.Span certDb 57225 57226 :=
  OptReplay.advanceRup certDb 57225 [(40288,450), (28486,512)] (by decide +kernel)
private theorem r57226 : OptReplay.Span certDb 57226 57227 :=
  OptReplay.advanceRup certDb 57226 [(40549,445), (20472,512)] (by decide +kernel)
private theorem r57227 : OptReplay.Span certDb 57227 57228 :=
  OptReplay.advanceRup certDb 57227 [(40544,445), (20472,512)] (by decide +kernel)
private theorem r57228 : OptReplay.Span certDb 57228 57229 :=
  OptReplay.advanceRup certDb 57228 [(40522,444), (3163,512)] (by decide +kernel)
private theorem r57229 : OptReplay.Span certDb 57229 57230 :=
  OptReplay.advanceRup certDb 57229 [(39205,404), (36060,512)] (by decide +kernel)
private theorem r57230 : OptReplay.Span certDb 57230 57231 :=
  OptReplay.advanceRup certDb 57230 [(40767,22), (50480,512)] (by decide +kernel)
private theorem r57231 : OptReplay.Span certDb 57231 57232 :=
  OptReplay.advanceRup certDb 57231 [(40712,22), (1087,512)] (by decide +kernel)
private theorem r57232 : OptReplay.Span certDb 57232 57233 :=
  OptReplay.advanceRup certDb 57232 [(39763,344), (41975,512)] (by decide +kernel)
private theorem r57233 : OptReplay.Span certDb 57233 57234 :=
  OptReplay.advanceRup certDb 57233 [(39048,256), (48788,512)] (by decide +kernel)
private theorem r57234 : OptReplay.Span certDb 57234 57235 :=
  OptReplay.advanceRup certDb 57234 [(38554,206), (36048,512)] (by decide +kernel)
private theorem r57235 : OptReplay.Span certDb 57235 57236 :=
  OptReplay.advanceRup certDb 57235 [(44221,344), (41975,512)] (by decide +kernel)
private theorem r57236 : OptReplay.Span certDb 57236 57237 :=
  OptReplay.advanceRup certDb 57236 [(44998,30), (6477,512)] (by decide +kernel)
private theorem r57237 : OptReplay.Span certDb 57237 57238 :=
  OptReplay.advanceRup certDb 57237 [(42034,310), (56629,512)] (by decide +kernel)
private theorem r57238 : OptReplay.Span certDb 57238 57239 :=
  OptReplay.advanceRup certDb 57238 [(44620,206), (36048,512)] (by decide +kernel)
private theorem r57239 : OptReplay.Span certDb 57239 57240 :=
  OptReplay.advanceRup certDb 57239 [(44230,174), (48822,512)] (by decide +kernel)
private theorem r57240 : OptReplay.Span certDb 57240 57241 :=
  OptReplay.advanceRup certDb 57240 [(41933,336), (30660,512)] (by decide +kernel)
private theorem r57241 : OptReplay.Span certDb 57241 57242 :=
  OptReplay.advanceRup certDb 57241 [(42013,87), (20440,512)] (by decide +kernel)
private theorem r57242 : OptReplay.Span certDb 57242 57243 :=
  OptReplay.advanceRup certDb 57242 [(44162,30), (1148,512)] (by decide +kernel)
private theorem r57243 : OptReplay.Span certDb 57243 57244 :=
  OptReplay.advanceRup certDb 57243 [(44231,118), (41797,512)] (by decide +kernel)
private theorem r57244 : OptReplay.Span certDb 57244 57245 :=
  OptReplay.advanceRup certDb 57244 [(42652,6), (44438,512)] (by decide +kernel)
private theorem r57245 : OptReplay.Span certDb 57245 57246 :=
  OptReplay.advanceRup certDb 57245 [(43559,236), (828,512)] (by decide +kernel)
private theorem r57246 : OptReplay.Span certDb 57246 57247 :=
  OptReplay.advanceRup certDb 57246 [(50025,204), (930,512)] (by decide +kernel)
private theorem r57247 : OptReplay.Span certDb 57247 57248 :=
  OptReplay.advanceRup certDb 57247 [(43597,38), (1217,512)] (by decide +kernel)
private theorem r57248 : OptReplay.Span certDb 57248 57249 :=
  OptReplay.advanceRup certDb 57248 [(44240,78), (44248,512)] (by decide +kernel)
private theorem r57249 : OptReplay.Span certDb 57249 57250 :=
  OptReplay.advanceRup certDb 57249 [(42643,30), (56162,512)] (by decide +kernel)
private theorem r57250 : OptReplay.Span certDb 57250 57251 :=
  OptReplay.advanceRup certDb 57250 [(42064,38), (49951,512)] (by decide +kernel)
private theorem r57251 : OptReplay.Span certDb 57251 57252 :=
  OptReplay.advanceRup certDb 57251 [(41377,86), (1169,512)] (by decide +kernel)
private theorem r57252 : OptReplay.Span certDb 57252 57253 :=
  OptReplay.advanceRup certDb 57252 [(43495,126), (37950,512)] (by decide +kernel)
private theorem r57253 : OptReplay.Span certDb 57253 57254 :=
  OptReplay.advanceRup certDb 57253 [(42046,118), (41797,512)] (by decide +kernel)
private theorem r57254 : OptReplay.Span certDb 57254 57255 :=
  OptReplay.advanceRup certDb 57254 [(42186,378), (3555,512)] (by decide +kernel)
private theorem r57255 : OptReplay.Span certDb 57255 57256 :=
  OptReplay.advanceRup certDb 57255 [(44168,258), (52772,512)] (by decide +kernel)
private theorem r57256 : OptReplay.Span certDb 57256 57257 :=
  OptReplay.advanceRup certDb 57256 [(43056,18), (38686,512)] (by decide +kernel)
private theorem r57257 : OptReplay.Span certDb 57257 57258 :=
  OptReplay.advanceRup certDb 57257 [(42779,66), (31686,512)] (by decide +kernel)
private theorem r57258 : OptReplay.Span certDb 57258 57259 :=
  OptReplay.advanceRup certDb 57258 [(42335,10), (43194,512)] (by decide +kernel)
private theorem r57259 : OptReplay.Span certDb 57259 57260 :=
  OptReplay.advanceRup certDb 57259 [(41472,106), (1120,512)] (by decide +kernel)
private theorem r57260 : OptReplay.Span certDb 57260 57261 :=
  OptReplay.advanceRup certDb 57260 [(42097,122), (49862,512)] (by decide +kernel)
private theorem r57261 : OptReplay.Span certDb 57261 57262 :=
  OptReplay.advanceRup certDb 57261 [(44592,58), (6840,512)] (by decide +kernel)
private theorem r57262 : OptReplay.Span certDb 57262 57263 :=
  OptReplay.advanceRup certDb 57262 [(41941,346), (480,512)] (by decide +kernel)
private theorem r57263 : OptReplay.Span certDb 57263 57264 :=
  OptReplay.advanceRup certDb 57263 [(44182,338), (23137,512)] (by decide +kernel)
private theorem r57264 : OptReplay.Span certDb 57264 57265 :=
  OptReplay.advanceRup certDb 57264 [(44109,452), (47524,512)] (by decide +kernel)
private theorem r57265 : OptReplay.Span certDb 57265 57266 :=
  OptReplay.advanceRup certDb 57265 [(43651,412), (1909,512)] (by decide +kernel)
private theorem r57266 : OptReplay.Span certDb 57266 57267 :=
  OptReplay.advanceRup certDb 57266 [(44164,238), (36328,512)] (by decide +kernel)
private theorem r57267 : OptReplay.Span certDb 57267 57268 :=
  OptReplay.advanceRup certDb 57267 [(41752,232), (841,512)] (by decide +kernel)
private theorem r57268 : OptReplay.Span certDb 57268 57269 :=
  OptReplay.advanceRup certDb 57268 [(43683,160), (44681,512)] (by decide +kernel)
private theorem r57269 : OptReplay.Span certDb 57269 57270 :=
  OptReplay.advanceRup certDb 57269 [(42334,272), (753,512)] (by decide +kernel)
private theorem r57270 : OptReplay.Span certDb 57270 57271 :=
  OptReplay.advanceRup certDb 57270 [(41636,232), (800,512)] (by decide +kernel)
private theorem r57271 : OptReplay.Span certDb 57271 57272 :=
  OptReplay.advanceRup certDb 57271 [(43549,110), (57183,512)] (by decide +kernel)
private theorem r57272 : OptReplay.Span certDb 57272 57273 :=
  OptReplay.advanceRup certDb 57272 [(44577,30), (1135,512)] (by decide +kernel)
private theorem r57273 : OptReplay.Span certDb 57273 57274 :=
  OptReplay.advanceRup certDb 57273 [(42043,228), (5846,512)] (by decide +kernel)
private theorem r57274 : OptReplay.Span certDb 57274 57275 :=
  OptReplay.advanceRup certDb 57274 [(43600,94), (46560,512)] (by decide +kernel)
private theorem r57275 : OptReplay.Span certDb 57275 57276 :=
  OptReplay.advanceRup certDb 57275 [(42094,338), (55960,512)] (by decide +kernel)
private theorem r57276 : OptReplay.Span certDb 57276 57277 :=
  OptReplay.advanceRup certDb 57276 [(42341,330), (4044,512)] (by decide +kernel)
private theorem r57277 : OptReplay.Span certDb 57277 57278 :=
  OptReplay.advanceRup certDb 57277 [(42161,122), (55924,512)] (by decide +kernel)
private theorem r57278 : OptReplay.Span certDb 57278 57279 :=
  OptReplay.advanceRup certDb 57278 [(41995,82), (26022,512)] (by decide +kernel)
private theorem r57279 : OptReplay.Span certDb 57279 57280 :=
  OptReplay.advanceRup certDb 57279 [(46238,90), (46480,512)] (by decide +kernel)
private theorem r57280 : OptReplay.Span certDb 57280 57281 :=
  OptReplay.advanceRup certDb 57280 [(44774,90), (6805,512)] (by decide +kernel)
private theorem r57281 : OptReplay.Span certDb 57281 57282 :=
  OptReplay.advanceRup certDb 57281 [(45623,82), (53867,512)] (by decide +kernel)
private theorem r57282 : OptReplay.Span certDb 57282 57283 :=
  OptReplay.advanceRup certDb 57282 [(46599,18), (56076,512)] (by decide +kernel)
private theorem r57283 : OptReplay.Span certDb 57283 57284 :=
  OptReplay.advanceRup certDb 57283 [(45720,468), (45717,512)] (by decide +kernel)
private theorem r57284 : OptReplay.Span certDb 57284 57285 :=
  OptReplay.advanceRup certDb 57284 [(47046,476), (221,512)] (by decide +kernel)
private theorem r57285 : OptReplay.Span certDb 57285 57286 :=
  OptReplay.advanceRup certDb 57285 [(47480,506), (38362,512)] (by decide +kernel)
private theorem r57286 : OptReplay.Span certDb 57286 57287 :=
  OptReplay.advanceRup certDb 57286 [(46596,467), (46540,512)] (by decide +kernel)
private theorem r57287 : OptReplay.Span certDb 57287 57288 :=
  OptReplay.advanceRup certDb 57287 [(45712,474), (55944,512)] (by decide +kernel)
private theorem r57288 : OptReplay.Span certDb 57288 57289 :=
  OptReplay.advanceRup certDb 57288 [(45252,266), (51184,512)] (by decide +kernel)
private theorem r57289 : OptReplay.Span certDb 57289 57290 :=
  OptReplay.advanceRup certDb 57289 [(45523,440), (56148,512)] (by decide +kernel)
private theorem r57290 : OptReplay.Span certDb 57290 57291 :=
  OptReplay.advanceRup certDb 57290 [(44820,148), (48908,512)] (by decide +kernel)
private theorem r57291 : OptReplay.Span certDb 57291 57292 :=
  OptReplay.advanceRup certDb 57291 [(44810,156), (5647,512)] (by decide +kernel)
private theorem r57292 : OptReplay.Span certDb 57292 57293 :=
  OptReplay.advanceRup certDb 57292 [(45084,366), (19460,512)] (by decide +kernel)
private theorem r57293 : OptReplay.Span certDb 57293 57294 :=
  OptReplay.advanceRup certDb 57293 [(44872,237), (51553,512)] (by decide +kernel)
private theorem r57294 : OptReplay.Span certDb 57294 57295 :=
  OptReplay.advanceRup certDb 57294 [(46799,152), (812,512)] (by decide +kernel)
private theorem r57295 : OptReplay.Span certDb 57295 57296 :=
  OptReplay.advanceRup certDb 57295 [(46816,376), (49485,512)] (by decide +kernel)
private theorem r57296 : OptReplay.Span certDb 57296 57297 :=
  OptReplay.advanceRup certDb 57296 [(47521,246), (41334,512)] (by decide +kernel)
private theorem r57297 : OptReplay.Span certDb 57297 57298 :=
  OptReplay.advanceRup certDb 57297 [(47463,86), (24611,512)] (by decide +kernel)
private theorem r57298 : OptReplay.Span certDb 57298 57299 :=
  OptReplay.advanceRup certDb 57298 [(46498,30), (6477,512)] (by decide +kernel)
private theorem r57299 : OptReplay.Span certDb 57299 57300 :=
  OptReplay.advanceRup certDb 57299 [(45961,236), (866,512)] (by decide +kernel)
private theorem r57300 : OptReplay.Span certDb 57300 57301 :=
  OptReplay.advanceRup certDb 57300 [(46175,158), (5625,512)] (by decide +kernel)
private theorem r57301 : OptReplay.Span certDb 57301 57302 :=
  OptReplay.advanceRup certDb 57301 [(47105,190), (55383,512)] (by decide +kernel)
private theorem r57302 : OptReplay.Span certDb 57302 57303 :=
  OptReplay.advanceRup certDb 57302 [(45646,78), (49163,512)] (by decide +kernel)
private theorem r57303 : OptReplay.Span certDb 57303 57304 :=
  OptReplay.advanceRup certDb 57303 [(47381,207), (47291,512)] (by decide +kernel)
private theorem r57304 : OptReplay.Span certDb 57304 57305 :=
  OptReplay.advanceRup certDb 57304 [(45750,42), (1181,512)] (by decide +kernel)
private theorem r57305 : OptReplay.Span certDb 57305 57306 :=
  OptReplay.advanceRup certDb 57305 [(45653,426), (27415,512)] (by decide +kernel)
private theorem r57306 : OptReplay.Span certDb 57306 57307 :=
  OptReplay.advanceRup certDb 57306 [(45700,282), (712,512)] (by decide +kernel)
private theorem r57307 : OptReplay.Span certDb 57307 57308 :=
  OptReplay.advanceRup certDb 57307 [(45658,322), (526,512)] (by decide +kernel)
private theorem r57308 : OptReplay.Span certDb 57308 57309 :=
  OptReplay.advanceRup certDb 57308 [(44654,54), (6727,512)] (by decide +kernel)
private theorem r57309 : OptReplay.Span certDb 57309 57310 :=
  OptReplay.advanceRup certDb 57309 [(46674,244), (46912,512)] (by decide +kernel)
private theorem r57310 : OptReplay.Span certDb 57310 57311 :=
  OptReplay.advanceRup certDb 57310 [(47567,204), (958,512)] (by decide +kernel)
private theorem r57311 : OptReplay.Span certDb 57311 57312 :=
  OptReplay.advanceRup certDb 57311 [(45748,22), (1079,512)] (by decide +kernel)
private theorem r57312 : OptReplay.Span certDb 57312 57313 :=
  OptReplay.advanceRup certDb 57312 [(45678,204), (868,512)] (by decide +kernel)
private theorem r57313 : OptReplay.Span certDb 57313 57314 :=
  OptReplay.advanceRup certDb 57313 [(46229,111), (34974,512)] (by decide +kernel)
private theorem r57314 : OptReplay.Span certDb 57314 57315 :=
  OptReplay.advanceRup certDb 57314 [(46758,252), (778,512)] (by decide +kernel)
private theorem r57315 : OptReplay.Span certDb 57315 57316 :=
  OptReplay.advanceRup certDb 57315 [(46162,110), (46165,512)] (by decide +kernel)
private theorem r57316 : OptReplay.Span certDb 57316 57317 :=
  OptReplay.advanceRup certDb 57316 [(49386,390), (31266,512)] (by decide +kernel)
private theorem r57317 : OptReplay.Span certDb 57317 57318 :=
  OptReplay.advanceRup certDb 57317 [(48315,376), (26665,512)] (by decide +kernel)
private theorem r57318 : OptReplay.Span certDb 57318 57319 :=
  OptReplay.advanceRup certDb 57318 [(49402,326), (509,512)] (by decide +kernel)
private theorem r57319 : OptReplay.Span certDb 57319 57320 :=
  OptReplay.advanceRup certDb 57319 [(48915,368), (4169,512)] (by decide +kernel)
private theorem r57320 : OptReplay.Span certDb 57320 57321 :=
  OptReplay.advanceRup certDb 57320 [(48661,342), (36020,512)] (by decide +kernel)
private theorem r57321 : OptReplay.Span certDb 57321 57322 :=
  OptReplay.advanceRup certDb 57321 [(48890,256), (34915,512)] (by decide +kernel)
private theorem r57322 : OptReplay.Span certDb 57322 57323 :=
  OptReplay.advanceRup certDb 57322 [(49394,412), (56109,512)] (by decide +kernel)
private theorem r57323 : OptReplay.Span certDb 57323 57324 :=
  OptReplay.advanceRup certDb 57323 [(49130,444), (25396,512)] (by decide +kernel)
private theorem r57324 : OptReplay.Span certDb 57324 57325 :=
  OptReplay.advanceRup certDb 57324 [(48906,18), (52198,512)] (by decide +kernel)
private theorem r57325 : OptReplay.Span certDb 57325 57326 :=
  OptReplay.advanceRup certDb 57325 [(48876,206), (42061,512)] (by decide +kernel)
private theorem r57326 : OptReplay.Span certDb 57326 57327 :=
  OptReplay.advanceRup certDb 57326 [(49843,47), (54796,512)] (by decide +kernel)
private theorem r57327 : OptReplay.Span certDb 57327 57328 :=
  OptReplay.advanceRup certDb 57327 [(49067,78), (55943,512)] (by decide +kernel)
private theorem r57328 : OptReplay.Span certDb 57328 57329 :=
  OptReplay.advanceRup certDb 57328 [(48744,206), (5820,512)] (by decide +kernel)
private theorem r57329 : OptReplay.Span certDb 57329 57330 :=
  OptReplay.advanceRup certDb 57329 [(48388,436), (45804,512)] (by decide +kernel)
private theorem r57330 : OptReplay.Span certDb 57330 57331 :=
  OptReplay.advanceRup certDb 57330 [(48758,476), (2735,512)] (by decide +kernel)
private theorem r57331 : OptReplay.Span certDb 57331 57332 :=
  OptReplay.advanceRup certDb 57331 [(49151,450), (45649,512)] (by decide +kernel)
private theorem r57332 : OptReplay.Span certDb 57332 57333 :=
  OptReplay.advanceRup certDb 57332 [(48804,402), (156,512)] (by decide +kernel)
private theorem r57333 : OptReplay.Span certDb 57333 57334 :=
  OptReplay.advanceRup certDb 57333 [(48826,232), (56772,512)] (by decide +kernel)
private theorem r57334 : OptReplay.Span certDb 57334 57335 :=
  OptReplay.advanceRup certDb 57334 [(47722,419), (27416,512)] (by decide +kernel)
private theorem r57335 : OptReplay.Span certDb 57335 57336 :=
  OptReplay.advanceRup certDb 57335 [(47630,474), (55929,512)] (by decide +kernel)
private theorem r57336 : OptReplay.Span certDb 57336 57337 :=
  OptReplay.advanceRup certDb 57336 [(48108,50), (1141,512)] (by decide +kernel)
private theorem r57337 : OptReplay.Span certDb 57337 57338 :=
  OptReplay.advanceRup certDb 57337 [(48911,420), (40157,512)] (by decide +kernel)
private theorem r57338 : OptReplay.Span certDb 57338 57339 :=
  OptReplay.advanceRup certDb 57338 [(47728,354), (573,512)] (by decide +kernel)
private theorem r57339 : OptReplay.Span certDb 57339 57340 :=
  OptReplay.advanceRup certDb 57339 [(48881,98), (49157,512)] (by decide +kernel)
private theorem r57340 : OptReplay.Span certDb 57340 57341 :=
  OptReplay.advanceRup certDb 57340 [(48942,408), (1634,512)] (by decide +kernel)
private theorem r57341 : OptReplay.Span certDb 57341 57342 :=
  OptReplay.advanceRup certDb 57341 [(49035,79), (43539,512)] (by decide +kernel)
private theorem r57342 : OptReplay.Span certDb 57342 57343 :=
  OptReplay.advanceRup certDb 57342 [(49224,158), (56916,512)] (by decide +kernel)
private theorem r57343 : OptReplay.Span certDb 57343 57344 :=
  OptReplay.advanceRup certDb 57343 [(49811,102), (49838,512)] (by decide +kernel)
private theorem r57344 : OptReplay.Span certDb 57344 57345 :=
  OptReplay.advanceRup certDb 57344 [(48918,156), (794,512)] (by decide +kernel)
private theorem r57345 : OptReplay.Span certDb 57345 57346 :=
  OptReplay.advanceRup certDb 57345 [(48888,410), (34672,512)] (by decide +kernel)
private theorem r57346 : OptReplay.Span certDb 57346 57347 :=
  OptReplay.advanceRup certDb 57346 [(50152,418), (34957,512)] (by decide +kernel)
private theorem r57347 : OptReplay.Span certDb 57347 57348 :=
  OptReplay.advanceRup certDb 57347 [(52283,400), (40381,512)] (by decide +kernel)
private theorem r57348 : OptReplay.Span certDb 57348 57349 :=
  OptReplay.advanceRup certDb 57348 [(50183,74), (50041,512)] (by decide +kernel)
private theorem r57349 : OptReplay.Span certDb 57349 57350 :=
  OptReplay.advanceRup certDb 57349 [(52382,508), (52269,512)] (by decide +kernel)
private theorem r57350 : OptReplay.Span certDb 57350 57351 :=
  OptReplay.advanceRup certDb 57350 [(50035,396), (350,512)] (by decide +kernel)
private theorem r57351 : OptReplay.Span certDb 57351 57352 :=
  OptReplay.advanceRup certDb 57351 [(50448,404), (35687,512)] (by decide +kernel)
private theorem r57352 : OptReplay.Span certDb 57352 57353 :=
  OptReplay.advanceRup certDb 57352 [(52011,468), (27,512)] (by decide +kernel)
private theorem r57353 : OptReplay.Span certDb 57353 57354 :=
  OptReplay.advanceRup certDb 57353 [(53051,148), (828,512)] (by decide +kernel)
private theorem r57354 : OptReplay.Span certDb 57354 57355 :=
  OptReplay.advanceRup certDb 57354 [(51519,213), (43666,512)] (by decide +kernel)
private theorem r57355 : OptReplay.Span certDb 57355 57356 :=
  OptReplay.advanceRup certDb 57355 [(51565,228), (904,512)] (by decide +kernel)
private theorem r57356 : OptReplay.Span certDb 57356 57357 :=
  OptReplay.advanceRup certDb 57356 [(50032,140), (53604,512)] (by decide +kernel)
private theorem r57357 : OptReplay.Span certDb 57357 57358 :=
  OptReplay.advanceRup certDb 57357 [(51558,452), (53456,512)] (by decide +kernel)
private theorem r57358 : OptReplay.Span certDb 57358 57359 :=
  OptReplay.advanceRup certDb 57358 [(50561,458), (37179,512)] (by decide +kernel)
private theorem r57359 : OptReplay.Span certDb 57359 57360 :=
  OptReplay.advanceRup certDb 57359 [(52830,256), (662,512)] (by decide +kernel)
private theorem r57360 : OptReplay.Span certDb 57360 57361 :=
  OptReplay.advanceRup certDb 57360 [(50475,354), (26677,512)] (by decide +kernel)
private theorem r57361 : OptReplay.Span certDb 57361 57362 :=
  OptReplay.advanceRup certDb 57361 [(51805,228), (5658,512)] (by decide +kernel)
private theorem r57362 : OptReplay.Span certDb 57362 57363 :=
  OptReplay.advanceRup certDb 57362 [(52100,245), (48907,512)] (by decide +kernel)
private theorem r57363 : OptReplay.Span certDb 57363 57364 :=
  OptReplay.advanceRup certDb 57363 [(50325,62), (56700,512)] (by decide +kernel)
private theorem r57364 : OptReplay.Span certDb 57364 57365 :=
  OptReplay.advanceRup certDb 57364 [(52749,314), (709,512)] (by decide +kernel)
private theorem r57365 : OptReplay.Span certDb 57365 57366 :=
  OptReplay.advanceRup certDb 57365 [(50426,376), (34481,512)] (by decide +kernel)
private theorem r57366 : OptReplay.Span certDb 57366 57367 :=
  OptReplay.advanceRup certDb 57366 [(50203,376), (441,512)] (by decide +kernel)
private theorem r57367 : OptReplay.Span certDb 57367 57368 :=
  OptReplay.advanceRup certDb 57367 [(52151,86), (1087,512)] (by decide +kernel)
private theorem r57368 : OptReplay.Span certDb 57368 57369 :=
  OptReplay.advanceRup certDb 57368 [(53541,150), (5621,512)] (by decide +kernel)
private theorem r57369 : OptReplay.Span certDb 57369 57370 :=
  OptReplay.advanceRup certDb 57369 [(50309,118), (56166,512)] (by decide +kernel)
private theorem r57370 : OptReplay.Span certDb 57370 57371 :=
  OptReplay.advanceRup certDb 57370 [(50008,221), (53046,512)] (by decide +kernel)
private theorem r57371 : OptReplay.Span certDb 57371 57372 :=
  OptReplay.advanceRup certDb 57371 [(51411,254), (45001,512)] (by decide +kernel)
private theorem r57372 : OptReplay.Span certDb 57372 57373 :=
  OptReplay.advanceRup certDb 57372 [(52057,380), (396,512)] (by decide +kernel)
private theorem r57373 : OptReplay.Span certDb 57373 57374 :=
  OptReplay.advanceRup certDb 57373 [(52062,470), (2490,512)] (by decide +kernel)
private theorem r57374 : OptReplay.Span certDb 57374 57375 :=
  OptReplay.advanceRup certDb 57374 [(53544,180), (52973,512)] (by decide +kernel)
private theorem r57375 : OptReplay.Span certDb 57375 57376 :=
  OptReplay.advanceRup certDb 57375 [(53093,156), (5848,512)] (by decide +kernel)
private theorem r57376 : OptReplay.Span certDb 57376 57377 :=
  OptReplay.advanceRup certDb 57376 [(50235,148), (1009,512)] (by decide +kernel)
private theorem r57377 : OptReplay.Span certDb 57377 57378 :=
  OptReplay.advanceRup certDb 57377 [(53348,248), (56774,512)] (by decide +kernel)
private theorem r57378 : OptReplay.Span certDb 57378 57379 :=
  OptReplay.advanceRup certDb 57378 [(50374,212), (5642,512)] (by decide +kernel)
private theorem r57379 : OptReplay.Span certDb 57379 57380 :=
  OptReplay.advanceRup certDb 57379 [(51909,204), (982,512)] (by decide +kernel)
private theorem r57380 : OptReplay.Span certDb 57380 57381 :=
  OptReplay.advanceRup certDb 57380 [(52158,212), (51553,512)] (by decide +kernel)
private theorem r57381 : OptReplay.Span certDb 57381 57382 :=
  OptReplay.advanceRup certDb 57381 [(51562,140), (56017,512)] (by decide +kernel)
private theorem r57382 : OptReplay.Span certDb 57382 57383 :=
  OptReplay.advanceRup certDb 57382 [(50767,2), (6450,512)] (by decide +kernel)
private theorem r57383 : OptReplay.Span certDb 57383 57384 :=
  OptReplay.advanceRup certDb 57383 [(53408,245), (36947,512)] (by decide +kernel)
private theorem r57384 : OptReplay.Span certDb 57384 57385 :=
  OptReplay.advanceRup certDb 57384 [(50925,207), (49275,512)] (by decide +kernel)
private theorem r57385 : OptReplay.Span certDb 57385 57386 :=
  OptReplay.advanceRup certDb 57385 [(51498,206), (56004,512)] (by decide +kernel)
private theorem r57386 : OptReplay.Span certDb 57386 57387 :=
  OptReplay.advanceRup certDb 57386 [(51479,126), (42663,512)] (by decide +kernel)
private theorem r57387 : OptReplay.Span certDb 57387 57388 :=
  OptReplay.advanceRup certDb 57387 [(51482,126), (42663,512)] (by decide +kernel)
private theorem r57388 : OptReplay.Span certDb 57388 57389 :=
  OptReplay.advanceRup certDb 57388 [(51449,126), (40008,512)] (by decide +kernel)
private theorem r57389 : OptReplay.Span certDb 57389 57390 :=
  OptReplay.advanceRup certDb 57389 [(52331,118), (6477,512)] (by decide +kernel)
private theorem r57390 : OptReplay.Span certDb 57390 57391 :=
  OptReplay.advanceRup certDb 57390 [(52248,70), (46555,512)] (by decide +kernel)
private theorem r57391 : OptReplay.Span certDb 57391 57392 :=
  OptReplay.advanceRup certDb 57391 [(52124,214), (50375,512)] (by decide +kernel)
private theorem r57392 : OptReplay.Span certDb 57392 57393 :=
  OptReplay.advanceRup certDb 57392 [(53578,74), (50041,512)] (by decide +kernel)
private theorem r57393 : OptReplay.Span certDb 57393 57394 :=
  OptReplay.advanceRup certDb 57393 [(53588,172), (53612,512)] (by decide +kernel)
private theorem r57394 : OptReplay.Span certDb 57394 57395 :=
  OptReplay.advanceRup certDb 57394 [(53595,204), (5982,512)] (by decide +kernel)
private theorem r57395 : OptReplay.Span certDb 57395 57396 :=
  OptReplay.advanceRup certDb 57395 [(53634,314), (56753,512)] (by decide +kernel)
private theorem r57396 : OptReplay.Span certDb 57396 57397 :=
  OptReplay.advanceRup certDb 57396 [(53684,132), (53604,512)] (by decide +kernel)
private theorem r57397 : OptReplay.Span certDb 57397 57398 :=
  OptReplay.advanceRup certDb 57397 [(53815,426), (55966,512)] (by decide +kernel)
private theorem r57398 : OptReplay.Span certDb 57398 57399 :=
  OptReplay.advanceRup certDb 57398 [(53848,506), (56176,512)] (by decide +kernel)
private theorem r57399 : OptReplay.Span certDb 57399 57400 :=
  OptReplay.advanceRup certDb 57399 [(54336,318), (23554,512)] (by decide +kernel)
private theorem r57400 : OptReplay.Span certDb 57400 57401 :=
  OptReplay.advanceRup certDb 57400 [(54406,230), (5776,512)] (by decide +kernel)
private theorem r57401 : OptReplay.Span certDb 57401 57402 :=
  OptReplay.advanceRup certDb 57401 [(54417,220), (928,512)] (by decide +kernel)
private theorem r57402 : OptReplay.Span certDb 57402 57403 :=
  OptReplay.advanceRup certDb 57402 [(54511,86), (56061,512)] (by decide +kernel)
private theorem r57403 : OptReplay.Span certDb 57403 57404 :=
  OptReplay.advanceRup certDb 57403 [(54820,254), (49275,512)] (by decide +kernel)
private theorem r57404 : OptReplay.Span certDb 57404 57405 :=
  OptReplay.advanceRup certDb 57404 [(54985,244), (780,512)] (by decide +kernel)
private theorem r57405 : OptReplay.Span certDb 57405 57406 :=
  OptReplay.advanceRup certDb 57405 [(55281,188), (871,512)] (by decide +kernel)
private theorem r57406 : OptReplay.Span certDb 57406 57407 :=
  OptReplay.advanceRup certDb 57406 [(55361,22), (40102,512)] (by decide +kernel)
private theorem r57407 : OptReplay.Span certDb 57407 57408 :=
  OptReplay.advanceRup certDb 57407 [(55408,136), (56834,512)] (by decide +kernel)
private theorem r57408 : OptReplay.Span certDb 57408 57409 :=
  OptReplay.advanceRup certDb 57408 [(55666,180), (838,512)] (by decide +kernel)
private theorem r57409 : OptReplay.Span certDb 57409 57410 :=
  OptReplay.advanceRup certDb 57409 [(8931,121), (34700,512)] (by decide +kernel)
private theorem r57410 : OptReplay.Span certDb 57410 57411 :=
  OptReplay.advanceRup certDb 57410 [(10449,9), (31508,512)] (by decide +kernel)
private theorem r57411 : OptReplay.Span certDb 57411 57412 :=
  OptReplay.advanceRup certDb 57411 [(20419,72), (31925,512)] (by decide +kernel)
private theorem r57412 : OptReplay.Span certDb 57412 57413 :=
  OptReplay.advanceRup certDb 57412 [(8929,121), (34700,512)] (by decide +kernel)
private theorem r57413 : OptReplay.Span certDb 57413 57414 :=
  OptReplay.advanceRup certDb 57413 [(10136,9), (25968,512)] (by decide +kernel)
private theorem r57414 : OptReplay.Span certDb 57414 57415 :=
  OptReplay.advanceRup certDb 57414 [(31533,16), (20235,512)] (by decide +kernel)
private theorem r57415 : OptReplay.Span certDb 57415 57416 :=
  OptReplay.advanceRup certDb 57415 [(20243,96), (57414,512)] (by decide +kernel)
private theorem r57416 : OptReplay.Span certDb 57416 57417 :=
  OptReplay.advanceRup certDb 57416 [(10134,9), (25968,512)] (by decide +kernel)
private theorem r57417 : OptReplay.Span certDb 57417 57418 :=
  OptReplay.advanceRup certDb 57417 [(19462,72), (31162,512)] (by decide +kernel)
private theorem r57418 : OptReplay.Span certDb 57418 57419 :=
  OptReplay.advanceRup certDb 57418 [(11981,113), (57411,512)] (by decide +kernel)
private theorem r57419 : OptReplay.Span certDb 57419 57420 :=
  OptReplay.advanceRup certDb 57419 [(11163,65), (26915,512)] (by decide +kernel)
private theorem r57420 : OptReplay.Span certDb 57420 57421 :=
  OptReplay.advanceRup certDb 57420 [(9200,41), (57417,512)] (by decide +kernel)
private theorem r57421 : OptReplay.Span certDb 57421 57422 :=
  OptReplay.advanceRup certDb 57421 [(13449,41), (28598,512)] (by decide +kernel)
private theorem r57422 : OptReplay.Span certDb 57422 57423 :=
  OptReplay.advanceRup certDb 57422 [(13450,41), (28598,512)] (by decide +kernel)
private theorem r57423 : OptReplay.Span certDb 57423 57424 :=
  OptReplay.advanceRup certDb 57423 [(13408,41), (28598,512)] (by decide +kernel)
private theorem r57424 : OptReplay.Span certDb 57424 57425 :=
  OptReplay.advanceRup certDb 57424 [(9232,9), (31508,512)] (by decide +kernel)
private theorem r57425 : OptReplay.Span certDb 57425 57426 :=
  OptReplay.advanceRup certDb 57425 [(9805,9), (31508,512)] (by decide +kernel)
private theorem r57426 : OptReplay.Span certDb 57426 57427 :=
  OptReplay.advanceRup certDb 57426 [(12408,97), (32743,512)] (by decide +kernel)
private theorem r57427 : OptReplay.Span certDb 57427 57428 :=
  OptReplay.advanceRup certDb 57427 [(31536,112), (9041,512)] (by decide +kernel)
private theorem r57428 : OptReplay.Span certDb 57428 57429 :=
  OptReplay.advanceRup certDb 57428 [(31539,40), (24987,512)] (by decide +kernel)
private theorem r57429 : OptReplay.Span certDb 57429 57430 :=
  OptReplay.advanceRup certDb 57429 [(19118,0), (31415,512)] (by decide +kernel)
private theorem r57430 : OptReplay.Span certDb 57430 57431 :=
  OptReplay.advanceRup certDb 57430 [(19321,40), (24988,512)] (by decide +kernel)
private theorem r57431 : OptReplay.Span certDb 57431 57432 :=
  OptReplay.advanceRup certDb 57431 [(31544,72), (23924,512)] (by decide +kernel)
private theorem r57432 : OptReplay.Span certDb 57432 57433 :=
  OptReplay.advanceRup certDb 57432 [(17516,167), (52054,512)] (by decide +kernel)
private theorem r57433 : OptReplay.Span certDb 57433 57434 :=
  OptReplay.advanceRup certDb 57433 [(17520,165), (56134,512)] (by decide +kernel)
private theorem r57434 : OptReplay.Span certDb 57434 57435 :=
  OptReplay.advanceRup certDb 57434 [(18102,18), (49126,512)] (by decide +kernel)
private theorem r57435 : OptReplay.Span certDb 57435 57436 :=
  OptReplay.advanceRup certDb 57435 [(31548,468), (51561,512)] (by decide +kernel)
private theorem r57436 : OptReplay.Span certDb 57436 57437 :=
  OptReplay.advanceRup certDb 57436 [(17075,27), (56095,512)] (by decide +kernel)
private theorem r57437 : OptReplay.Span certDb 57437 57438 :=
  OptReplay.advanceRup certDb 57437 [(17763,91), (42777,512)] (by decide +kernel)
private theorem r57438 : OptReplay.Span certDb 57438 57439 :=
  OptReplay.advanceRup certDb 57438 [(17152,429), (51915,512)] (by decide +kernel)
private theorem r57439 : OptReplay.Span certDb 57439 57440 :=
  OptReplay.advanceRup certDb 57439 [(18082,75), (56636,512)] (by decide +kernel)
private theorem r57440 : OptReplay.Span certDb 57440 57441 :=
  OptReplay.advanceRup certDb 57440 [(9414,121), (38518,512)] (by decide +kernel)
private theorem r57441 : OptReplay.Span certDb 57441 57442 :=
  OptReplay.advanceRup certDb 57441 [(9148,33), (31543,512)] (by decide +kernel)
private theorem r57442 : OptReplay.Span certDb 57442 57443 :=
  OptReplay.advanceRup certDb 57442 [(9436,121), (38518,512)] (by decide +kernel)
private theorem r57443 : OptReplay.Span certDb 57443 57444 :=
  OptReplay.advanceRup certDb 57443 [(9663,33), (24414,512)] (by decide +kernel)
private theorem r57444 : OptReplay.Span certDb 57444 57445 :=
  OptReplay.advanceRup certDb 57444 [(9623,33), (24414,512)] (by decide +kernel)
private theorem r57445 : OptReplay.Span certDb 57445 57446 :=
  OptReplay.advanceRup certDb 57445 [(9086,1), (27848,512)] (by decide +kernel)
private theorem r57446 : OptReplay.Span certDb 57446 57447 :=
  OptReplay.advanceRup certDb 57446 [(9059,1), (27848,512)] (by decide +kernel)
private theorem r57447 : OptReplay.Span certDb 57447 57448 :=
  OptReplay.advanceRup certDb 57447 [(8914,1), (27848,512)] (by decide +kernel)
private theorem r57448 : OptReplay.Span certDb 57448 57449 :=
  OptReplay.advanceRup certDb 57448 [(9224,41), (57417,512)] (by decide +kernel)
private theorem r57449 : OptReplay.Span certDb 57449 57450 :=
  OptReplay.advanceRup certDb 57449 [(9223,41), (57417,512)] (by decide +kernel)
private theorem r57450 : OptReplay.Span certDb 57450 57451 :=
  OptReplay.advanceRup certDb 57450 [(12122,73), (56942,512)] (by decide +kernel)
private theorem r57451 : OptReplay.Span certDb 57451 57452 :=
  OptReplay.advanceRup certDb 57451 [(9137,105), (32386,512)] (by decide +kernel)
private theorem r57452 : OptReplay.Span certDb 57452 57453 :=
  OptReplay.advanceRup certDb 57452 [(12478,105), (24015,512)] (by decide +kernel)
private theorem r57453 : OptReplay.Span certDb 57453 57454 :=
  OptReplay.advanceRup certDb 57453 [(12740,25), (27163,512)] (by decide +kernel)
private theorem r57454 : OptReplay.Span certDb 57454 57455 :=
  OptReplay.advanceRup certDb 57454 [(12852,105), (31468,512)] (by decide +kernel)
private theorem r57455 : OptReplay.Span certDb 57455 57456 :=
  OptReplay.advanceRup certDb 57455 [(12958,89), (31531,512)] (by decide +kernel)
private theorem r57456 : OptReplay.Span certDb 57456 57457 :=
  OptReplay.advanceRup certDb 57456 [(9675,33), (24414,512)] (by decide +kernel)
private theorem r57457 : OptReplay.Span certDb 57457 57458 :=
  OptReplay.advanceRup certDb 57457 [(20242,96), (57414,512)] (by decide +kernel)
private theorem r57458 : OptReplay.Span certDb 57458 57459 :=
  OptReplay.advanceRup certDb 57458 [(13741,17), (57415,512)] (by decide +kernel)
private theorem r57459 : OptReplay.Span certDb 57459 57460 :=
  OptReplay.advanceRup certDb 57459 [(13750,73), (56942,512)] (by decide +kernel)
private theorem r57460 : OptReplay.Span certDb 57460 57461 :=
  OptReplay.advanceRup certDb 57460 [(31554,72), (18585,512)] (by decide +kernel)
private theorem r57461 : OptReplay.Span certDb 57461 57462 :=
  OptReplay.advanceRup certDb 57461 [(31556,96), (18288,512)] (by decide +kernel)
private theorem r57462 : OptReplay.Span certDb 57462 57463 :=
  OptReplay.advanceRup certDb 57462 [(31557,72), (24986,512)] (by decide +kernel)
private theorem r57463 : OptReplay.Span certDb 57463 57464 :=
  OptReplay.advanceRup certDb 57463 [(31558,96), (23279,512)] (by decide +kernel)
private theorem r57464 : OptReplay.Span certDb 57464 57465 :=
  OptReplay.advanceRup certDb 57464 [(31559,56), (31411,512)] (by decide +kernel)
private theorem r57465 : OptReplay.Span certDb 57465 57466 :=
  OptReplay.advanceRup certDb 57465 [(19201,56), (31412,512)] (by decide +kernel)
private theorem r57466 : OptReplay.Span certDb 57466 57467 :=
  OptReplay.advanceRup certDb 57466 [(31560,16), (27437,512)] (by decide +kernel)
private theorem r57467 : OptReplay.Span certDb 57467 57468 :=
  OptReplay.advanceRup certDb 57467 [(31562,88), (25346,512)] (by decide +kernel)
private theorem r57468 : OptReplay.Span certDb 57468 57469 :=
  OptReplay.advanceRup certDb 57468 [(9970,1), (57430,512)] (by decide +kernel)
private theorem r57469 : OptReplay.Span certDb 57469 57470 :=
  OptReplay.advanceRup certDb 57469 [(10140,9), (25968,512)] (by decide +kernel)
private theorem r57470 : OptReplay.Span certDb 57470 57471 :=
  OptReplay.advanceRup certDb 57470 [(11382,33), (34701,512)] (by decide +kernel)
private theorem r57471 : OptReplay.Span certDb 57471 57472 :=
  OptReplay.advanceRup certDb 57471 [(13154,25), (32270,512)] (by decide +kernel)
private theorem r57472 : OptReplay.Span certDb 57472 57473 :=
  OptReplay.advanceRup certDb 57472 [(10693,49), (31537,512)] (by decide +kernel)
private theorem r57473 : OptReplay.Span certDb 57473 57474 :=
  OptReplay.advanceRup certDb 57473 [(12847,1), (57430,512)] (by decide +kernel)
private theorem r57474 : OptReplay.Span certDb 57474 57475 :=
  OptReplay.advanceRup certDb 57474 [(12863,1), (57430,512)] (by decide +kernel)
private theorem r57475 : OptReplay.Span certDb 57475 57476 :=
  OptReplay.advanceRup certDb 57475 [(10326,41), (57464,512)] (by decide +kernel)
private theorem r57476 : OptReplay.Span certDb 57476 57477 :=
  OptReplay.advanceRup certDb 57476 [(11657,89), (31561,512)] (by decide +kernel)
private theorem r57477 : OptReplay.Span certDb 57477 57478 :=
  OptReplay.advanceRup certDb 57477 [(13250,41), (57464,512)] (by decide +kernel)
private theorem r57478 : OptReplay.Span certDb 57478 57479 :=
  OptReplay.advanceRup certDb 57478 [(6070,173), (934,189), (788,253), (7397,236), (936,141), (55714,165), (7353,132), (47592,512)] (by decide +kernel)
private theorem r57479 : OptReplay.Span certDb 57479 57480 :=
  OptReplay.advanceRup certDb 57479 [(48709,3), (35076,123), (56076,27), (7270,98), (6781,512)] (by decide +kernel)
private theorem r57480 : OptReplay.Span certDb 57480 57481 :=
  OptReplay.advanceRup certDb 57480 [(35385,429), (86,501), (47352,389), (45804,397), (7532,420), (2326,512)] (by decide +kernel)
private theorem r57481 : OptReplay.Span certDb 57481 57482 :=
  OptReplay.advanceRup certDb 57481 [(323,413), (47524,453), (56491,421), (93,501), (321,429), (24436,477), (56844,493), (1494,509), (46239,459), (1242,426), (44095,461), (1248,74), (1260,490), (48375,411), (1236,26), (38362,507), (27415,467), (23230,419), (1239,34), (27828,499), (1263,114), (6666,512)] (by decide +kernel)
private theorem r57482 : OptReplay.Span certDb 57482 57483 :=
  OptReplay.advanceRup certDb 57482 [(873,189), (1246,190), (22854,220), (7330,126), (51036,71), (39018,512)] (by decide +kernel)
private theorem r57483 : OptReplay.Span certDb 57483 57484 :=
  OptReplay.advanceRup certDb 57483 [(56009,512)] (by decide +kernel)
private theorem r57484 : OptReplay.Span certDb 57484 57485 :=
  OptReplay.advanceRup certDb 57484 [(1126,107), (44209,67), (44219,98), (46260,35), (55959,19), (49098,82), (1181,51), (55923,115), (57074,91), (42091,491), (1260,492), (55940,27), (46268,468), (45727,389), (38742,445), (1191,75), (54410,397), (24325,512)] (by decide +kernel)
private theorem r57485 : OptReplay.Span certDb 57485 57486 :=
  OptReplay.advanceRup certDb 57485 [(22329,436), (24221,421), (56177,445), (24503,429), (27224,469), (31258,461), (85,485), (45549,459), (22764,512)] (by decide +kernel)
private theorem r57486 : OptReplay.Span certDb 57486 57487 :=
  OptReplay.advanceRup certDb 57486 [(23576,492), (57485,512)] (by decide +kernel)
private theorem r57487 : OptReplay.Span certDb 57487 57488 :=
  OptReplay.advanceRup certDb 57487 [(40140,492), (36408,508), (44147,512)] (by decide +kernel)
private theorem r57488 : OptReplay.Span certDb 57488 57489 :=
  OptReplay.advanceRup certDb 57488 [(31686,67), (42993,51), (1075,27), (1065,107), (55942,19), (32681,35), (1063,115), (53867,75), (1070,91), (1074,43), (37619,512)] (by decide +kernel)
private theorem r57489 : OptReplay.Span certDb 57489 57490 :=
  OptReplay.advanceRup certDb 57489 [(37983,512)] (by decide +kernel)
private theorem r57490 : OptReplay.Span certDb 57490 57491 :=
  OptReplay.advanceRup certDb 57490 [(55945,43), (19885,107), (48762,389), (46127,501), (17708,453), (23575,493), (20104,477), (1096,115), (1263,498), (24375,512)] (by decide +kernel)
private theorem r57491 : OptReplay.Span certDb 57491 57492 :=
  OptReplay.advanceRup certDb 57491 [(12843,105), (31468,512)] (by decide +kernel)
private theorem r57492 : OptReplay.Span certDb 57492 57493 :=
  OptReplay.advanceRup certDb 57492 [(12858,105), (34735,512)] (by decide +kernel)
private theorem r57493 : OptReplay.Span certDb 57493 57494 :=
  OptReplay.advanceRup certDb 57493 [(10444,9), (31508,512)] (by decide +kernel)
private theorem r57494 : OptReplay.Span certDb 57494 57495 :=
  OptReplay.advanceRup certDb 57494 [(8993,1), (31553,512)] (by decide +kernel)
private theorem r57495 : OptReplay.Span certDb 57495 57496 :=
  OptReplay.advanceRup certDb 57495 [(13307,41), (57464,512)] (by decide +kernel)
private theorem r57496 : OptReplay.Span certDb 57496 57497 :=
  OptReplay.advanceRup certDb 57496 [(13309,41), (57464,512)] (by decide +kernel)
private theorem r57497 : OptReplay.Span certDb 57497 57498 :=
  OptReplay.advanceRup certDb 57497 [(31563,16), (57477,512)] (by decide +kernel)
private theorem r57498 : OptReplay.Span certDb 57498 57499 :=
  OptReplay.advanceRup certDb 57498 [(19371,496), (34903,512)] (by decide +kernel)
private theorem r57499 : OptReplay.Span certDb 57499 57500 :=
  OptReplay.advanceRup certDb 57499 [(12853,105), (31468,512)] (by decide +kernel)
private theorem r57500 : OptReplay.Span certDb 57500 57501 :=
  OptReplay.advanceRup certDb 57500 [(9450,121), (38518,512)] (by decide +kernel)
private theorem r57501 : OptReplay.Span certDb 57501 57502 :=
  OptReplay.advanceRup certDb 57501 [(8937,113), (31532,512)] (by decide +kernel)
private theorem r57502 : OptReplay.Span certDb 57502 57503 :=
  OptReplay.advanceRup certDb 57502 [(9018,33), (34701,512)] (by decide +kernel)
private theorem r57503 : OptReplay.Span certDb 57503 57504 :=
  OptReplay.advanceRup certDb 57503 [(12670,73), (31555,512)] (by decide +kernel)
private theorem r57504 : OptReplay.Span certDb 57504 57505 :=
  OptReplay.advanceRup certDb 57504 [(13170,25), (32270,512)] (by decide +kernel)
private theorem r57505 : OptReplay.Span certDb 57505 57506 :=
  OptReplay.advanceRup certDb 57505 [(10448,9), (31508,512)] (by decide +kernel)
private theorem r57506 : OptReplay.Span certDb 57506 57507 :=
  OptReplay.advanceRup certDb 57506 [(9953,105), (34735,512)] (by decide +kernel)
private theorem r57507 : OptReplay.Span certDb 57507 57508 :=
  OptReplay.advanceRup certDb 57507 [(12403,97), (32743,512)] (by decide +kernel)
private theorem r57508 : OptReplay.Span certDb 57508 57509 :=
  OptReplay.advanceRup certDb 57508 [(17674,88), (31498,512)] (by decide +kernel)
private theorem r57509 : OptReplay.Span certDb 57509 57510 :=
  OptReplay.advanceRup certDb 57509 [(31564,112), (34602,512)] (by decide +kernel)
private theorem r57510 : OptReplay.Span certDb 57510 57511 :=
  OptReplay.advanceRup certDb 57510 [(13118,25), (32270,512)] (by decide +kernel)
private theorem r57511 : OptReplay.Span certDb 57511 57512 :=
  OptReplay.advanceRup certDb 57511 [(31565,32), (18299,512)] (by decide +kernel)
private theorem r57512 : OptReplay.Span certDb 57512 57513 :=
  OptReplay.advanceRup certDb 57512 [(31566,96), (25346,512)] (by decide +kernel)
private theorem r57513 : OptReplay.Span certDb 57513 57514 :=
  OptReplay.advanceRup certDb 57513 [(13524,97), (31567,512)] (by decide +kernel)
private theorem r57514 : OptReplay.Span certDb 57514 57515 :=
  OptReplay.advanceRup certDb 57514 [(31572,8), (56196,512)] (by decide +kernel)
private theorem r57515 : OptReplay.Span certDb 57515 57516 :=
  OptReplay.advanceRup certDb 57515 [(22204,436), (40378,512)] (by decide +kernel)
private theorem r57516 : OptReplay.Span certDb 57516 57517 :=
  OptReplay.advanceRup certDb 57516 [(25943,58), (50469,512)] (by decide +kernel)
private theorem r57517 : OptReplay.Span certDb 57517 57518 :=
  OptReplay.advanceRup certDb 57517 [(22504,427), (40608,512)] (by decide +kernel)
private theorem r57518 : OptReplay.Span certDb 57518 57519 :=
  OptReplay.advanceRup certDb 57518 [(22903,112), (31513,512)] (by decide +kernel)
private theorem r57519 : OptReplay.Span certDb 57519 57520 :=
  OptReplay.advanceRup certDb 57519 [(22904,40), (31513,512)] (by decide +kernel)
private theorem r57520 : OptReplay.Span certDb 57520 57521 :=
  OptReplay.advanceRup certDb 57520 [(31583,58), (1211,512)] (by decide +kernel)
private theorem r57521 : OptReplay.Span certDb 57521 57522 :=
  OptReplay.advanceRup certDb 57521 [(23221,70), (45746,512)] (by decide +kernel)
private theorem r57522 : OptReplay.Span certDb 57522 57523 :=
  OptReplay.advanceRup certDb 57522 [(23402,18), (50041,512)] (by decide +kernel)
private theorem r57523 : OptReplay.Span certDb 57523 57524 :=
  OptReplay.advanceRup certDb 57523 [(23406,436), (23455,512)] (by decide +kernel)
private theorem r57524 : OptReplay.Span certDb 57524 57525 :=
  OptReplay.advanceRup certDb 57524 [(24180,330), (57070,512)] (by decide +kernel)
private theorem r57525 : OptReplay.Span certDb 57525 57526 :=
  OptReplay.advanceRup certDb 57525 [(24470,56), (32303,512)] (by decide +kernel)
private theorem r57526 : OptReplay.Span certDb 57526 57527 :=
  OptReplay.advanceRup certDb 57526 [(24373,32), (23414,512)] (by decide +kernel)
private theorem r57527 : OptReplay.Span certDb 57527 57528 :=
  OptReplay.advanceRup certDb 57527 [(24355,292), (25284,512)] (by decide +kernel)
private theorem r57528 : OptReplay.Span certDb 57528 57529 :=
  OptReplay.advanceRup certDb 57528 [(24158,38), (50068,512)] (by decide +kernel)
private theorem r57529 : OptReplay.Span certDb 57529 57530 :=
  OptReplay.advanceRup certDb 57529 [(24334,420), (45711,512)] (by decide +kernel)
private theorem r57530 : OptReplay.Span certDb 57530 57531 :=
  OptReplay.advanceRup certDb 57530 [(24260,54), (33941,512)] (by decide +kernel)
private theorem r57531 : OptReplay.Span certDb 57531 57532 :=
  OptReplay.advanceRup certDb 57531 [(24417,72), (24337,512)] (by decide +kernel)
private theorem r57532 : OptReplay.Span certDb 57532 57533 :=
  OptReplay.advanceRup certDb 57532 [(24090,506), (21868,512)] (by decide +kernel)
private theorem r57533 : OptReplay.Span certDb 57533 57534 :=
  OptReplay.advanceRup certDb 57533 [(24087,485), (56820,512)] (by decide +kernel)
private theorem r57534 : OptReplay.Span certDb 57534 57535 :=
  OptReplay.advanceRup certDb 57534 [(25088,445), (46743,512)] (by decide +kernel)
private theorem r57535 : OptReplay.Span certDb 57535 57536 :=
  OptReplay.advanceRup certDb 57535 [(25281,340), (25669,512)] (by decide +kernel)
private theorem r57536 : OptReplay.Span certDb 57536 57537 :=
  OptReplay.advanceRup certDb 57536 [(24837,404), (41778,512)] (by decide +kernel)
private theorem r57537 : OptReplay.Span certDb 57537 57538 :=
  OptReplay.advanceRup certDb 57537 [(24556,58), (1211,512)] (by decide +kernel)
private theorem r57538 : OptReplay.Span certDb 57538 57539 :=
  OptReplay.advanceRup certDb 57538 [(24894,444), (45496,512)] (by decide +kernel)
private theorem r57539 : OptReplay.Span certDb 57539 57540 :=
  OptReplay.advanceRup certDb 57539 [(24614,483), (1257,512)] (by decide +kernel)
private theorem r57540 : OptReplay.Span certDb 57540 57541 :=
  OptReplay.advanceRup certDb 57540 [(24553,58), (56110,512)] (by decide +kernel)
private theorem r57541 : OptReplay.Span certDb 57541 57542 :=
  OptReplay.advanceRup certDb 57541 [(25153,412), (35907,512)] (by decide +kernel)
private theorem r57542 : OptReplay.Span certDb 57542 57543 :=
  OptReplay.advanceRup certDb 57542 [(24534,436), (43724,512)] (by decide +kernel)
private theorem r57543 : OptReplay.Span certDb 57543 57544 :=
  OptReplay.advanceRup certDb 57543 [(26226,18), (49126,512)] (by decide +kernel)
private theorem r57544 : OptReplay.Span certDb 57544 57545 :=
  OptReplay.advanceRup certDb 57544 [(26186,122), (27817,512)] (by decide +kernel)
private theorem r57545 : OptReplay.Span certDb 57545 57546 :=
  OptReplay.advanceRup certDb 57545 [(26042,476), (218,512)] (by decide +kernel)
private theorem r57546 : OptReplay.Span certDb 57546 57547 :=
  OptReplay.advanceRup certDb 57546 [(25702,291), (7450,512)] (by decide +kernel)
private theorem r57547 : OptReplay.Span certDb 57547 57548 :=
  OptReplay.advanceRup certDb 57547 [(26445,80), (26034,512)] (by decide +kernel)
private theorem r57548 : OptReplay.Span certDb 57548 57549 :=
  OptReplay.advanceRup certDb 57548 [(26447,80), (19295,512)] (by decide +kernel)
private theorem r57549 : OptReplay.Span certDb 57549 57550 :=
  OptReplay.advanceRup certDb 57549 [(25643,88), (13418,512)] (by decide +kernel)
private theorem r57550 : OptReplay.Span certDb 57550 57551 :=
  OptReplay.advanceRup certDb 57550 [(26489,352), (19876,512)] (by decide +kernel)
private theorem r57551 : OptReplay.Span certDb 57551 57552 :=
  OptReplay.advanceRup certDb 57551 [(26092,404), (41778,512)] (by decide +kernel)
private theorem r57552 : OptReplay.Span certDb 57552 57553 :=
  OptReplay.advanceRup certDb 57552 [(26432,506), (22399,512)] (by decide +kernel)
private theorem r57553 : OptReplay.Span certDb 57553 57554 :=
  OptReplay.advanceRup certDb 57553 [(25411,90), (56129,512)] (by decide +kernel)
private theorem r57554 : OptReplay.Span certDb 57554 57555 :=
  OptReplay.advanceRup certDb 57554 [(26387,24), (34609,512)] (by decide +kernel)
private theorem r57555 : OptReplay.Span certDb 57555 57556 :=
  OptReplay.advanceRup certDb 57555 [(25958,72), (32217,512)] (by decide +kernel)
private theorem r57556 : OptReplay.Span certDb 57556 57557 :=
  OptReplay.advanceRup certDb 57556 [(25984,120), (26793,512)] (by decide +kernel)
private theorem r57557 : OptReplay.Span certDb 57557 57558 :=
  OptReplay.advanceRup certDb 57557 [(27539,420), (40157,512)] (by decide +kernel)
private theorem r57558 : OptReplay.Span certDb 57558 57559 :=
  OptReplay.advanceRup certDb 57558 [(26566,2), (48709,512)] (by decide +kernel)
private theorem r57559 : OptReplay.Span certDb 57559 57560 :=
  OptReplay.advanceRup certDb 57559 [(26661,56), (22537,512)] (by decide +kernel)
private theorem r57560 : OptReplay.Span certDb 57560 57561 :=
  OptReplay.advanceRup certDb 57560 [(31233,96), (31505,512)] (by decide +kernel)
private theorem r57561 : OptReplay.Span certDb 57561 57562 :=
  OptReplay.advanceRup certDb 57561 [(27346,338), (57058,512)] (by decide +kernel)
private theorem r57562 : OptReplay.Span certDb 57562 57563 :=
  OptReplay.advanceRup certDb 57562 [(26904,304), (55979,512)] (by decide +kernel)
private theorem r57563 : OptReplay.Span certDb 57563 57564 :=
  OptReplay.advanceRup certDb 57563 [(27809,122), (20467,512)] (by decide +kernel)
private theorem r57564 : OptReplay.Span certDb 57564 57565 :=
  OptReplay.advanceRup certDb 57564 [(28080,420), (31663,512)] (by decide +kernel)
private theorem r57565 : OptReplay.Span certDb 57565 57566 :=
  OptReplay.advanceRup certDb 57565 [(27816,90), (27811,512)] (by decide +kernel)
private theorem r57566 : OptReplay.Span certDb 57566 57567 :=
  OptReplay.advanceRup certDb 57566 [(27703,16), (32045,512)] (by decide +kernel)
private theorem r57567 : OptReplay.Span certDb 57567 57568 :=
  OptReplay.advanceRup certDb 57567 [(28626,490), (26607,512)] (by decide +kernel)
private theorem r57568 : OptReplay.Span certDb 57568 57569 :=
  OptReplay.advanceRup certDb 57568 [(27697,16), (24212,512)] (by decide +kernel)
private theorem r57569 : OptReplay.Span certDb 57569 57570 :=
  OptReplay.advanceRup certDb 57569 [(27706,96), (27695,512)] (by decide +kernel)
private theorem r57570 : OptReplay.Span certDb 57570 57571 :=
  OptReplay.advanceRup certDb 57570 [(31141,104), (32384,512)] (by decide +kernel)
private theorem r57571 : OptReplay.Span certDb 57571 57572 :=
  OptReplay.advanceRup certDb 57571 [(31137,80), (22877,512)] (by decide +kernel)
private theorem r57572 : OptReplay.Span certDb 57572 57573 :=
  OptReplay.advanceRup certDb 57572 [(31231,56), (31228,512)] (by decide +kernel)
private theorem r57573 : OptReplay.Span certDb 57573 57574 :=
  OptReplay.advanceRup certDb 57573 [(31120,368), (18171,512)] (by decide +kernel)
private theorem r57574 : OptReplay.Span certDb 57574 57575 :=
  OptReplay.advanceRup certDb 57574 [(31105,336), (497,512)] (by decide +kernel)
private theorem r57575 : OptReplay.Span certDb 57575 57576 :=
  OptReplay.advanceRup certDb 57575 [(30002,298), (652,512)] (by decide +kernel)
private theorem r57576 : OptReplay.Span certDb 57576 57577 :=
  OptReplay.advanceRup certDb 57576 [(29923,258), (56342,512)] (by decide +kernel)
private theorem r57577 : OptReplay.Span certDb 57577 57578 :=
  OptReplay.advanceRup certDb 57577 [(31133,80), (31123,512)] (by decide +kernel)
private theorem r57578 : OptReplay.Span certDb 57578 57579 :=
  OptReplay.advanceRup certDb 57578 [(31331,99), (23602,512)] (by decide +kernel)
private theorem r57579 : OptReplay.Span certDb 57579 57580 :=
  OptReplay.advanceRup certDb 57579 [(31442,90), (44255,512)] (by decide +kernel)
private theorem r57580 : OptReplay.Span certDb 57580 57581 :=
  OptReplay.advanceRup certDb 57580 [(31443,90), (44255,512)] (by decide +kernel)
private theorem r57581 : OptReplay.Span certDb 57581 57582 :=
  OptReplay.advanceRup certDb 57581 [(31917,348), (31921,512)] (by decide +kernel)
private theorem r57582 : OptReplay.Span certDb 57582 57583 :=
  OptReplay.advanceRup certDb 57582 [(31974,394), (46595,512)] (by decide +kernel)
private theorem r57583 : OptReplay.Span certDb 57583 57584 :=
  OptReplay.advanceRup certDb 57583 [(31302,58), (1211,512)] (by decide +kernel)
private theorem r57584 : OptReplay.Span certDb 57584 57585 :=
  OptReplay.advanceRup certDb 57584 [(31395,406), (32506,512)] (by decide +kernel)
private theorem r57585 : OptReplay.Span certDb 57585 57586 :=
  OptReplay.advanceRup certDb 57585 [(31935,104), (31938,512)] (by decide +kernel)
private theorem r57586 : OptReplay.Span certDb 57586 57587 :=
  OptReplay.advanceRup certDb 57586 [(31936,88), (31938,512)] (by decide +kernel)
private theorem r57587 : OptReplay.Span certDb 57587 57588 :=
  OptReplay.advanceRup certDb 57587 [(31908,368), (18171,512)] (by decide +kernel)
private theorem r57588 : OptReplay.Span certDb 57588 57589 :=
  OptReplay.advanceRup certDb 57588 [(32078,267), (7464,512)] (by decide +kernel)
private theorem r57589 : OptReplay.Span certDb 57589 57590 :=
  OptReplay.advanceRup certDb 57589 [(32069,274), (57561,512)] (by decide +kernel)
private theorem r57590 : OptReplay.Span certDb 57590 57591 :=
  OptReplay.advanceRup certDb 57590 [(32098,266), (23113,512)] (by decide +kernel)
private theorem r57591 : OptReplay.Span certDb 57591 57592 :=
  OptReplay.advanceRup certDb 57591 [(32253,347), (7464,512)] (by decide +kernel)
private theorem r57592 : OptReplay.Span certDb 57592 57593 :=
  OptReplay.advanceRup certDb 57592 [(32079,110), (41949,512)] (by decide +kernel)
private theorem r57593 : OptReplay.Span certDb 57593 57594 :=
  OptReplay.advanceRup certDb 57593 [(32233,408), (56676,512)] (by decide +kernel)
private theorem r57594 : OptReplay.Span certDb 57594 57595 :=
  OptReplay.advanceRup certDb 57594 [(32245,8), (32240,512)] (by decide +kernel)
private theorem r57595 : OptReplay.Span certDb 57595 57596 :=
  OptReplay.advanceRup certDb 57595 [(32237,16), (56964,512)] (by decide +kernel)
private theorem r57596 : OptReplay.Span certDb 57596 57597 :=
  OptReplay.advanceRup certDb 57596 [(32234,16), (56964,512)] (by decide +kernel)
private theorem r57597 : OptReplay.Span certDb 57597 57598 :=
  OptReplay.advanceRup certDb 57597 [(32315,346), (51597,512)] (by decide +kernel)
private theorem r57598 : OptReplay.Span certDb 57598 57599 :=
  OptReplay.advanceRup certDb 57598 [(32348,262), (739,512)] (by decide +kernel)
private theorem r57599 : OptReplay.Span certDb 57599 57600 :=
  OptReplay.advanceRup certDb 57599 [(32373,492), (36408,512)] (by decide +kernel)
private theorem r57600 : OptReplay.Span certDb 57600 57601 :=
  OptReplay.advanceRup certDb 57600 [(32580,498), (24647,512)] (by decide +kernel)
private theorem r57601 : OptReplay.Span certDb 57601 57602 :=
  OptReplay.advanceRup certDb 57601 [(32574,498), (24647,512)] (by decide +kernel)
private theorem r57602 : OptReplay.Span certDb 57602 57603 :=
  OptReplay.advanceRup certDb 57602 [(32508,80), (56964,512)] (by decide +kernel)
private theorem r57603 : OptReplay.Span certDb 57603 57604 :=
  OptReplay.advanceRup certDb 57603 [(32590,120), (23096,512)] (by decide +kernel)
private theorem r57604 : OptReplay.Span certDb 57604 57605 :=
  OptReplay.advanceRup certDb 57604 [(33386,498), (23491,512)] (by decide +kernel)
private theorem r57605 : OptReplay.Span certDb 57605 57606 :=
  OptReplay.advanceRup certDb 57605 [(32267,80), (32217,512)] (by decide +kernel)
private theorem r57606 : OptReplay.Span certDb 57606 57607 :=
  OptReplay.advanceRup certDb 57606 [(32505,80), (57470,512)] (by decide +kernel)
private theorem r57607 : OptReplay.Span certDb 57607 57608 :=
  OptReplay.advanceRup certDb 57607 [(33056,38), (32985,512)] (by decide +kernel)
private theorem r57608 : OptReplay.Span certDb 57608 57609 :=
  OptReplay.advanceRup certDb 57608 [(33736,220), (930,512)] (by decide +kernel)
private theorem r57609 : OptReplay.Span certDb 57609 57610 :=
  OptReplay.advanceRup certDb 57609 [(33735,220), (930,512)] (by decide +kernel)
private theorem r57610 : OptReplay.Span certDb 57610 57611 :=
  OptReplay.advanceRup certDb 57610 [(32968,206), (40725,512)] (by decide +kernel)
private theorem r57611 : OptReplay.Span certDb 57611 57612 :=
  OptReplay.advanceRup certDb 57611 [(33178,246), (56004,512)] (by decide +kernel)
private theorem r57612 : OptReplay.Span certDb 57612 57613 :=
  OptReplay.advanceRup certDb 57612 [(32959,244), (39858,512)] (by decide +kernel)
private theorem r57613 : OptReplay.Span certDb 57613 57614 :=
  OptReplay.advanceRup certDb 57613 [(33460,258), (56458,512)] (by decide +kernel)
private theorem r57614 : OptReplay.Span certDb 57614 57615 :=
  OptReplay.advanceRup certDb 57614 [(33272,38), (57103,512)] (by decide +kernel)
private theorem r57615 : OptReplay.Span certDb 57615 57616 :=
  OptReplay.advanceRup certDb 57615 [(33256,118), (32667,512)] (by decide +kernel)
private theorem r57616 : OptReplay.Span certDb 57616 57617 :=
  OptReplay.advanceRup certDb 57616 [(33184,247), (1264,512)] (by decide +kernel)
private theorem r57617 : OptReplay.Span certDb 57617 57618 :=
  OptReplay.advanceRup certDb 57617 [(33289,102), (46911,512)] (by decide +kernel)
private theorem r57618 : OptReplay.Span certDb 57618 57619 :=
  OptReplay.advanceRup certDb 57618 [(34298,400), (27380,512)] (by decide +kernel)
private theorem r57619 : OptReplay.Span certDb 57619 57620 :=
  OptReplay.advanceRup certDb 57619 [(34657,504), (41573,512)] (by decide +kernel)
private theorem r57620 : OptReplay.Span certDb 57620 57621 :=
  OptReplay.advanceRup certDb 57620 [(34590,72), (23929,512)] (by decide +kernel)
private theorem r57621 : OptReplay.Span certDb 57621 57622 :=
  OptReplay.advanceRup certDb 57621 [(34646,499), (1263,512)] (by decide +kernel)
private theorem r57622 : OptReplay.Span certDb 57622 57623 :=
  OptReplay.advanceRup certDb 57622 [(33947,460), (56011,512)] (by decide +kernel)
private theorem r57623 : OptReplay.Span certDb 57623 57624 :=
  OptReplay.advanceRup certDb 57623 [(34156,215), (1252,512)] (by decide +kernel)
private theorem r57624 : OptReplay.Span certDb 57624 57625 :=
  OptReplay.advanceRup certDb 57624 [(34207,215), (1252,512)] (by decide +kernel)
private theorem r57625 : OptReplay.Span certDb 57625 57626 :=
  OptReplay.advanceRup certDb 57625 [(34151,151), (52157,512)] (by decide +kernel)
private theorem r57626 : OptReplay.Span certDb 57626 57627 :=
  OptReplay.advanceRup certDb 57626 [(34574,90), (27345,512)] (by decide +kernel)
private theorem r57627 : OptReplay.Span certDb 57627 57628 :=
  OptReplay.advanceRup certDb 57627 [(34278,310), (56416,512)] (by decide +kernel)
private theorem r57628 : OptReplay.Span certDb 57628 57629 :=
  OptReplay.advanceRup certDb 57628 [(33967,246), (34017,512)] (by decide +kernel)
private theorem r57629 : OptReplay.Span certDb 57629 57630 :=
  OptReplay.advanceRup certDb 57629 [(36577,192), (56688,512)] (by decide +kernel)
private theorem r57630 : OptReplay.Span certDb 57630 57631 :=
  OptReplay.advanceRup certDb 57630 [(35916,238), (45880,512)] (by decide +kernel)
private theorem r57631 : OptReplay.Span certDb 57631 57632 :=
  OptReplay.advanceRup certDb 57631 [(38783,206), (858,512)] (by decide +kernel)
private theorem r57632 : OptReplay.Span certDb 57632 57633 :=
  OptReplay.advanceRup certDb 57632 [(41335,190), (862,512)] (by decide +kernel)
private theorem r57633 : OptReplay.Span certDb 57633 57634 :=
  OptReplay.advanceRup certDb 57633 [(35077,58), (1124,512)] (by decide +kernel)
private theorem r57634 : OptReplay.Span certDb 57634 57635 :=
  OptReplay.advanceRup certDb 57634 [(35966,14), (1224,512)] (by decide +kernel)
private theorem r57635 : OptReplay.Span certDb 57635 57636 :=
  OptReplay.advanceRup certDb 57635 [(35806,10), (21536,512)] (by decide +kernel)
private theorem r57636 : OptReplay.Span certDb 57636 57637 :=
  OptReplay.advanceRup certDb 57636 [(35098,498), (25628,512)] (by decide +kernel)
private theorem r57637 : OptReplay.Span certDb 57637 57638 :=
  OptReplay.advanceRup certDb 57637 [(34960,459), (1248,512)] (by decide +kernel)
private theorem r57638 : OptReplay.Span certDb 57638 57639 :=
  OptReplay.advanceRup certDb 57638 [(35020,204), (42775,512)] (by decide +kernel)
private theorem r57639 : OptReplay.Span certDb 57639 57640 :=
  OptReplay.advanceRup certDb 57639 [(35004,140), (56118,512)] (by decide +kernel)
private theorem r57640 : OptReplay.Span certDb 57640 57641 :=
  OptReplay.advanceRup certDb 57640 [(36403,460), (56011,512)] (by decide +kernel)
private theorem r57641 : OptReplay.Span certDb 57641 57642 :=
  OptReplay.advanceRup certDb 57641 [(36392,396), (35383,512)] (by decide +kernel)
private theorem r57642 : OptReplay.Span certDb 57642 57643 :=
  OptReplay.advanceRup certDb 57642 [(35387,172), (56118,512)] (by decide +kernel)
private theorem r57643 : OptReplay.Span certDb 57643 57644 :=
  OptReplay.advanceRup certDb 57643 [(35220,245), (53760,512)] (by decide +kernel)
private theorem r57644 : OptReplay.Span certDb 57644 57645 :=
  OptReplay.advanceRup certDb 57644 [(34697,40), (34698,512)] (by decide +kernel)
private theorem r57645 : OptReplay.Span certDb 57645 57646 :=
  OptReplay.advanceRup certDb 57645 [(36441,47), (54796,512)] (by decide +kernel)
private theorem r57646 : OptReplay.Span certDb 57646 57647 :=
  OptReplay.advanceRup certDb 57646 [(35410,102), (44587,512)] (by decide +kernel)
private theorem r57647 : OptReplay.Span certDb 57647 57648 :=
  OptReplay.advanceRup certDb 57647 [(35896,238), (814,512)] (by decide +kernel)
private theorem r57648 : OptReplay.Span certDb 57648 57649 :=
  OptReplay.advanceRup certDb 57648 [(35034,38), (41374,512)] (by decide +kernel)
private theorem r57649 : OptReplay.Span certDb 57649 57650 :=
  OptReplay.advanceRup certDb 57649 [(36435,159), (49050,512)] (by decide +kernel)
private theorem r57650 : OptReplay.Span certDb 57650 57651 :=
  OptReplay.advanceRup certDb 57650 [(35442,212), (47012,512)] (by decide +kernel)
private theorem r57651 : OptReplay.Span certDb 57651 57652 :=
  OptReplay.advanceRup certDb 57651 [(34734,72), (31408,512)] (by decide +kernel)
private theorem r57652 : OptReplay.Span certDb 57652 57653 :=
  OptReplay.advanceRup certDb 57652 [(36789,286), (38459,512)] (by decide +kernel)
private theorem r57653 : OptReplay.Span certDb 57653 57654 :=
  OptReplay.advanceRup certDb 57653 [(37886,90), (1070,512)] (by decide +kernel)
private theorem r57654 : OptReplay.Span certDb 57654 57655 :=
  OptReplay.advanceRup certDb 57654 [(36723,58), (1124,512)] (by decide +kernel)
private theorem r57655 : OptReplay.Span certDb 57655 57656 :=
  OptReplay.advanceRup certDb 57655 [(36820,99), (1257,512)] (by decide +kernel)
private theorem r57656 : OptReplay.Span certDb 57656 57657 :=
  OptReplay.advanceRup certDb 57656 [(38251,62), (23560,512)] (by decide +kernel)
private theorem r57657 : OptReplay.Span certDb 57657 57658 :=
  OptReplay.advanceRup certDb 57657 [(37911,304), (56894,512)] (by decide +kernel)
private theorem r57658 : OptReplay.Span certDb 57658 57659 :=
  OptReplay.advanceRup certDb 57658 [(37499,24), (49967,512)] (by decide +kernel)
private theorem r57659 : OptReplay.Span certDb 57659 57660 :=
  OptReplay.advanceRup certDb 57659 [(36986,22), (36784,512)] (by decide +kernel)
private theorem r57660 : OptReplay.Span certDb 57660 57661 :=
  OptReplay.advanceRup certDb 57660 [(37079,188), (934,512)] (by decide +kernel)
private theorem r57661 : OptReplay.Span certDb 57661 57662 :=
  OptReplay.advanceRup certDb 57661 [(37867,114), (48330,512)] (by decide +kernel)
private theorem r57662 : OptReplay.Span certDb 57662 57663 :=
  OptReplay.advanceRup certDb 57662 [(37304,396), (49975,512)] (by decide +kernel)
private theorem r57663 : OptReplay.Span certDb 57663 57664 :=
  OptReplay.advanceRup certDb 57663 [(37485,404), (57487,512)] (by decide +kernel)
private theorem r57664 : OptReplay.Span certDb 57664 57665 :=
  OptReplay.advanceRup certDb 57664 [(36787,403), (22399,512)] (by decide +kernel)
private theorem r57665 : OptReplay.Span certDb 57665 57666 :=
  OptReplay.advanceRup certDb 57665 [(37201,459), (22389,512)] (by decide +kernel)
private theorem r57666 : OptReplay.Span certDb 57666 57667 :=
  OptReplay.advanceRup certDb 57666 [(37513,8), (31425,512)] (by decide +kernel)
private theorem r57667 : OptReplay.Span certDb 57667 57668 :=
  OptReplay.advanceRup certDb 57667 [(37916,56), (32303,512)] (by decide +kernel)
private theorem r57668 : OptReplay.Span certDb 57668 57669 :=
  OptReplay.advanceRup certDb 57668 [(37000,22), (1087,512)] (by decide +kernel)
private theorem r57669 : OptReplay.Span certDb 57669 57670 :=
  OptReplay.advanceRup certDb 57669 [(37402,238), (37408,512)] (by decide +kernel)
private theorem r57670 : OptReplay.Span certDb 57670 57671 :=
  OptReplay.advanceRup certDb 57670 [(40806,346), (39262,512)] (by decide +kernel)
private theorem r57671 : OptReplay.Span certDb 57671 57672 :=
  OptReplay.advanceRup certDb 57671 [(39182,298), (21313,512)] (by decide +kernel)
private theorem r57672 : OptReplay.Span certDb 57672 57673 :=
  OptReplay.advanceRup certDb 57672 [(39268,362), (49418,512)] (by decide +kernel)
private theorem r57673 : OptReplay.Span certDb 57673 57674 :=
  OptReplay.advanceRup certDb 57673 [(38624,22), (55967,512)] (by decide +kernel)
private theorem r57674 : OptReplay.Span certDb 57674 57675 :=
  OptReplay.advanceRup certDb 57674 [(40637,59), (36966,512)] (by decide +kernel)
private theorem r57675 : OptReplay.Span certDb 57675 57676 :=
  OptReplay.advanceRup certDb 57675 [(40553,90), (27345,512)] (by decide +kernel)
private theorem r57676 : OptReplay.Span certDb 57676 57677 :=
  OptReplay.advanceRup certDb 57676 [(38685,38), (41374,512)] (by decide +kernel)
private theorem r57677 : OptReplay.Span certDb 57677 57678 :=
  OptReplay.advanceRup certDb 57677 [(40639,444), (56649,512)] (by decide +kernel)
private theorem r57678 : OptReplay.Span certDb 57678 57679 :=
  OptReplay.advanceRup certDb 57678 [(40012,404), (41778,512)] (by decide +kernel)
private theorem r57679 : OptReplay.Span certDb 57679 57680 :=
  OptReplay.advanceRup certDb 57679 [(40629,476), (55962,512)] (by decide +kernel)
private theorem r57680 : OptReplay.Span certDb 57680 57681 :=
  OptReplay.advanceRup certDb 57680 [(40847,389), (23455,512)] (by decide +kernel)
private theorem r57681 : OptReplay.Span certDb 57681 57682 :=
  OptReplay.advanceRup certDb 57681 [(40764,214), (40725,512)] (by decide +kernel)
private theorem r57682 : OptReplay.Span certDb 57682 57683 :=
  OptReplay.advanceRup certDb 57682 [(40464,174), (5624,512)] (by decide +kernel)
private theorem r57683 : OptReplay.Span certDb 57683 57684 :=
  OptReplay.advanceRup certDb 57683 [(40818,142), (859,512)] (by decide +kernel)
private theorem r57684 : OptReplay.Span certDb 57684 57685 :=
  OptReplay.advanceRup certDb 57684 [(39134,346), (56067,512)] (by decide +kernel)
private theorem r57685 : OptReplay.Span certDb 57685 57686 :=
  OptReplay.advanceRup certDb 57685 [(38956,444), (56298,512)] (by decide +kernel)
private theorem r57686 : OptReplay.Span certDb 57686 57687 :=
  OptReplay.advanceRup certDb 57686 [(39034,476), (55954,512)] (by decide +kernel)
private theorem r57687 : OptReplay.Span certDb 57687 57688 :=
  OptReplay.advanceRup certDb 57687 [(43670,160), (40368,512)] (by decide +kernel)
private theorem r57688 : OptReplay.Span certDb 57688 57689 :=
  OptReplay.advanceRup certDb 57688 [(51631,22), (56023,512)] (by decide +kernel)
private theorem r57689 : OptReplay.Span certDb 57689 57690 :=
  OptReplay.advanceRup certDb 57689 [(44138,38), (47637,512)] (by decide +kernel)
private theorem r57690 : OptReplay.Span certDb 57690 57691 :=
  OptReplay.advanceRup certDb 57690 [(43491,126), (49950,512)] (by decide +kernel)
private theorem r57691 : OptReplay.Span certDb 57691 57692 :=
  OptReplay.advanceRup certDb 57691 [(42017,206), (45880,512)] (by decide +kernel)
private theorem r57692 : OptReplay.Span certDb 57692 57693 :=
  OptReplay.advanceRup certDb 57692 [(41477,78), (40102,512)] (by decide +kernel)
private theorem r57693 : OptReplay.Span certDb 57693 57694 :=
  OptReplay.advanceRup certDb 57693 [(41785,86), (35813,512)] (by decide +kernel)
private theorem r57694 : OptReplay.Span certDb 57694 57695 :=
  OptReplay.advanceRup certDb 57694 [(44185,58), (55955,512)] (by decide +kernel)
private theorem r57695 : OptReplay.Span certDb 57695 57696 :=
  OptReplay.advanceRup certDb 57695 [(41918,90), (1070,512)] (by decide +kernel)
private theorem r57696 : OptReplay.Span certDb 57696 57697 :=
  OptReplay.advanceRup certDb 57696 [(41432,419), (27328,512)] (by decide +kernel)
private theorem r57697 : OptReplay.Span certDb 57697 57698 :=
  OptReplay.advanceRup certDb 57697 [(41444,443), (1245,512)] (by decide +kernel)
private theorem r57698 : OptReplay.Span certDb 57698 57699 :=
  OptReplay.advanceRup certDb 57698 [(41448,476), (49289,512)] (by decide +kernel)
private theorem r57699 : OptReplay.Span certDb 57699 57700 :=
  OptReplay.advanceRup certDb 57699 [(41963,122), (39795,512)] (by decide +kernel)
private theorem r57700 : OptReplay.Span certDb 57700 57701 :=
  OptReplay.advanceRup certDb 57700 [(41748,224), (914,512)] (by decide +kernel)
private theorem r57701 : OptReplay.Span certDb 57701 57702 :=
  OptReplay.advanceRup certDb 57701 [(43606,246), (56000,512)] (by decide +kernel)
private theorem r57702 : OptReplay.Span certDb 57702 57703 :=
  OptReplay.advanceRup certDb 57702 [(43972,248), (47773,512)] (by decide +kernel)
private theorem r57703 : OptReplay.Span certDb 57703 57704 :=
  OptReplay.advanceRup certDb 57703 [(43547,228), (56799,512)] (by decide +kernel)
private theorem r57704 : OptReplay.Span certDb 57704 57705 :=
  OptReplay.advanceRup certDb 57704 [(41875,466), (25946,512)] (by decide +kernel)
private theorem r57705 : OptReplay.Span certDb 57705 57706 :=
  OptReplay.advanceRup certDb 57705 [(47036,450), (37351,512)] (by decide +kernel)
private theorem r57706 : OptReplay.Span certDb 57706 57707 :=
  OptReplay.advanceRup certDb 57706 [(45515,90), (46480,512)] (by decide +kernel)
private theorem r57707 : OptReplay.Span certDb 57707 57708 :=
  OptReplay.advanceRup certDb 57707 [(44849,90), (1158,512)] (by decide +kernel)
private theorem r57708 : OptReplay.Span certDb 57708 57709 :=
  OptReplay.advanceRup certDb 57708 [(45513,404), (55995,512)] (by decide +kernel)
private theorem r57709 : OptReplay.Span certDb 57709 57710 :=
  OptReplay.advanceRup certDb 57709 [(45024,426), (38362,512)] (by decide +kernel)
private theorem r57710 : OptReplay.Span certDb 57710 57711 :=
  OptReplay.advanceRup certDb 57710 [(45707,388), (45711,512)] (by decide +kernel)
private theorem r57711 : OptReplay.Span certDb 57711 57712 :=
  OptReplay.advanceRup certDb 57711 [(45567,492), (24,512)] (by decide +kernel)
private theorem r57712 : OptReplay.Span certDb 57712 57713 :=
  OptReplay.advanceRup certDb 57712 [(47541,484), (55968,512)] (by decide +kernel)
private theorem r57713 : OptReplay.Span certDb 57713 57714 :=
  OptReplay.advanceRup certDb 57713 [(45225,220), (933,512)] (by decide +kernel)
private theorem r57714 : OptReplay.Span certDb 57714 57715 :=
  OptReplay.advanceRup certDb 57714 [(46600,212), (832,512)] (by decide +kernel)
private theorem r57715 : OptReplay.Span certDb 57715 57716 :=
  OptReplay.advanceRup certDb 57715 [(46212,188), (5699,512)] (by decide +kernel)
private theorem r57716 : OptReplay.Span certDb 57716 57717 :=
  OptReplay.advanceRup certDb 57716 [(44991,30), (1148,512)] (by decide +kernel)
private theorem r57717 : OptReplay.Span certDb 57717 57718 :=
  OptReplay.advanceRup certDb 57717 [(46180,220), (935,512)] (by decide +kernel)
private theorem r57718 : OptReplay.Span certDb 57718 57719 :=
  OptReplay.advanceRup certDb 57718 [(46539,360), (56501,512)] (by decide +kernel)
private theorem r57719 : OptReplay.Span certDb 57719 57720 :=
  OptReplay.advanceRup certDb 57719 [(47035,404), (57487,512)] (by decide +kernel)
private theorem r57720 : OptReplay.Span certDb 57720 57721 :=
  OptReplay.advanceRup certDb 57720 [(45569,492), (40784,512)] (by decide +kernel)
private theorem r57721 : OptReplay.Span certDb 57721 57722 :=
  OptReplay.advanceRup certDb 57721 [(46268,26), (55940,512)] (by decide +kernel)
private theorem r57722 : OptReplay.Span certDb 57722 57723 :=
  OptReplay.advanceRup certDb 57722 [(47103,50), (1190,512)] (by decide +kernel)
private theorem r57723 : OptReplay.Span certDb 57723 57724 :=
  OptReplay.advanceRup certDb 57723 [(46287,18), (49005,512)] (by decide +kernel)
private theorem r57724 : OptReplay.Span certDb 57724 57725 :=
  OptReplay.advanceRup certDb 57724 [(45491,476), (27,512)] (by decide +kernel)
private theorem r57725 : OptReplay.Span certDb 57725 57726 :=
  OptReplay.advanceRup certDb 57725 [(45411,190), (774,512)] (by decide +kernel)
private theorem r57726 : OptReplay.Span certDb 57726 57727 :=
  OptReplay.advanceRup certDb 57726 [(45502,151), (55137,512)] (by decide +kernel)
private theorem r57727 : OptReplay.Span certDb 57727 57728 :=
  OptReplay.advanceRup certDb 57727 [(46971,244), (32948,512)] (by decide +kernel)
private theorem r57728 : OptReplay.Span certDb 57728 57729 :=
  OptReplay.advanceRup certDb 57728 [(44759,148), (47012,512)] (by decide +kernel)
private theorem r57729 : OptReplay.Span certDb 57729 57730 :=
  OptReplay.advanceRup certDb 57729 [(46617,247), (47181,512)] (by decide +kernel)
private theorem r57730 : OptReplay.Span certDb 57730 57731 :=
  OptReplay.advanceRup certDb 57730 [(44693,118), (41631,512)] (by decide +kernel)
private theorem r57731 : OptReplay.Span certDb 57731 57732 :=
  OptReplay.advanceRup certDb 57731 [(47475,190), (56052,512)] (by decide +kernel)
private theorem r57732 : OptReplay.Span certDb 57732 57733 :=
  OptReplay.advanceRup certDb 57732 [(49191,206), (918,512)] (by decide +kernel)
private theorem r57733 : OptReplay.Span certDb 57733 57734 :=
  OptReplay.advanceRup certDb 57733 [(49877,256), (23662,512)] (by decide +kernel)
private theorem r57734 : OptReplay.Span certDb 57734 57735 :=
  OptReplay.advanceRup certDb 57734 [(48577,492), (142,512)] (by decide +kernel)
private theorem r57735 : OptReplay.Span certDb 57735 57736 :=
  OptReplay.advanceRup certDb 57735 [(49124,2), (37808,512)] (by decide +kernel)
private theorem r57736 : OptReplay.Span certDb 57736 57737 :=
  OptReplay.advanceRup certDb 57736 [(49115,27), (7270,512)] (by decide +kernel)
private theorem r57737 : OptReplay.Span certDb 57737 57738 :=
  OptReplay.advanceRup certDb 57737 [(48314,267), (56975,512)] (by decide +kernel)
private theorem r57738 : OptReplay.Span certDb 57738 57739 :=
  OptReplay.advanceRup certDb 57738 [(49034,166), (825,512)] (by decide +kernel)
private theorem r57739 : OptReplay.Span certDb 57739 57740 :=
  OptReplay.advanceRup certDb 57739 [(55384,118), (44557,512)] (by decide +kernel)
private theorem r57740 : OptReplay.Span certDb 57740 57741 :=
  OptReplay.advanceRup certDb 57740 [(48769,206), (56004,512)] (by decide +kernel)
private theorem r57741 : OptReplay.Span certDb 57741 57742 :=
  OptReplay.advanceRup certDb 57741 [(48371,492), (35383,512)] (by decide +kernel)
private theorem r57742 : OptReplay.Span certDb 57742 57743 :=
  OptReplay.advanceRup certDb 57742 [(47983,420), (56140,512)] (by decide +kernel)
private theorem r57743 : OptReplay.Span certDb 57743 57744 :=
  OptReplay.advanceRup certDb 57743 [(49259,74), (53869,512)] (by decide +kernel)
private theorem r57744 : OptReplay.Span certDb 57744 57745 :=
  OptReplay.advanceRup certDb 57744 [(49934,228), (866,512)] (by decide +kernel)
private theorem r57745 : OptReplay.Span certDb 57745 57746 :=
  OptReplay.advanceRup certDb 57745 [(48360,86), (24611,512)] (by decide +kernel)
private theorem r57746 : OptReplay.Span certDb 57746 57747 :=
  OptReplay.advanceRup certDb 57746 [(48312,18), (49126,512)] (by decide +kernel)
private theorem r57747 : OptReplay.Span certDb 57747 57748 :=
  OptReplay.advanceRup certDb 57747 [(48298,347), (7482,512)] (by decide +kernel)
private theorem r57748 : OptReplay.Span certDb 57748 57749 :=
  OptReplay.advanceRup certDb 57748 [(48494,78), (1148,512)] (by decide +kernel)
private theorem r57749 : OptReplay.Span certDb 57749 57750 :=
  OptReplay.advanceRup certDb 57749 [(48813,14), (45066,512)] (by decide +kernel)
private theorem r57750 : OptReplay.Span certDb 57750 57751 :=
  OptReplay.advanceRup certDb 57750 [(48405,62), (34111,512)] (by decide +kernel)
private theorem r57751 : OptReplay.Span certDb 57751 57752 :=
  OptReplay.advanceRup certDb 57751 [(49032,62), (39588,512)] (by decide +kernel)
private theorem r57752 : OptReplay.Span certDb 57752 57753 :=
  OptReplay.advanceRup certDb 57752 [(48903,18), (55955,512)] (by decide +kernel)
private theorem r57753 : OptReplay.Span certDb 57753 57754 :=
  OptReplay.advanceRup certDb 57753 [(49470,498), (56295,512)] (by decide +kernel)
private theorem r57754 : OptReplay.Span certDb 57754 57755 :=
  OptReplay.advanceRup certDb 57754 [(52096,236), (829,512)] (by decide +kernel)
private theorem r57755 : OptReplay.Span certDb 57755 57756 :=
  OptReplay.advanceRup certDb 57755 [(52294,26), (28625,512)] (by decide +kernel)
private theorem r57756 : OptReplay.Span certDb 57756 57757 :=
  OptReplay.advanceRup certDb 57756 [(53189,245), (53195,512)] (by decide +kernel)
private theorem r57757 : OptReplay.Span certDb 57757 57758 :=
  OptReplay.advanceRup certDb 57757 [(50110,237), (51553,512)] (by decide +kernel)
private theorem r57758 : OptReplay.Span certDb 57758 57759 :=
  OptReplay.advanceRup certDb 57758 [(53439,206), (43577,512)] (by decide +kernel)
private theorem r57759 : OptReplay.Span certDb 57759 57760 :=
  OptReplay.advanceRup certDb 57759 [(52032,22), (40102,512)] (by decide +kernel)
private theorem r57760 : OptReplay.Span certDb 57760 57761 :=
  OptReplay.advanceRup certDb 57760 [(53405,228), (827,512)] (by decide +kernel)
private theorem r57761 : OptReplay.Span certDb 57761 57762 :=
  OptReplay.advanceRup certDb 57761 [(51740,246), (34017,512)] (by decide +kernel)
private theorem r57762 : OptReplay.Span certDb 57762 57763 :=
  OptReplay.advanceRup certDb 57762 [(52083,212), (786,512)] (by decide +kernel)
private theorem r57763 : OptReplay.Span certDb 57763 57764 :=
  OptReplay.advanceRup certDb 57763 [(52557,206), (948,512)] (by decide +kernel)
private theorem r57764 : OptReplay.Span certDb 57764 57765 :=
  OptReplay.advanceRup certDb 57764 [(52218,215), (1252,512)] (by decide +kernel)
private theorem r57765 : OptReplay.Span certDb 57765 57766 :=
  OptReplay.advanceRup certDb 57765 [(51733,206), (5820,512)] (by decide +kernel)
private theorem r57766 : OptReplay.Span certDb 57766 57767 :=
  OptReplay.advanceRup certDb 57766 [(50352,87), (1252,512)] (by decide +kernel)
private theorem r57767 : OptReplay.Span certDb 57767 57768 :=
  OptReplay.advanceRup certDb 57767 [(52811,82), (1072,512)] (by decide +kernel)
private theorem r57768 : OptReplay.Span certDb 57768 57769 :=
  OptReplay.advanceRup certDb 57768 [(50428,185), (7393,512)] (by decide +kernel)
private theorem r57769 : OptReplay.Span certDb 57769 57770 :=
  OptReplay.advanceRup certDb 57769 [(53391,484), (2253,512)] (by decide +kernel)
private theorem r57770 : OptReplay.Span certDb 57770 57771 :=
  OptReplay.advanceRup certDb 57770 [(52915,508), (37934,512)] (by decide +kernel)
private theorem r57771 : OptReplay.Span certDb 57771 57772 :=
  OptReplay.advanceRup certDb 57771 [(50354,87), (1252,512)] (by decide +kernel)
private theorem r57772 : OptReplay.Span certDb 57772 57773 :=
  OptReplay.advanceRup certDb 57772 [(51735,228), (5658,512)] (by decide +kernel)
private theorem r57773 : OptReplay.Span certDb 57773 57774 :=
  OptReplay.advanceRup certDb 57773 [(52590,220), (928,512)] (by decide +kernel)
private theorem r57774 : OptReplay.Span certDb 57774 57775 :=
  OptReplay.advanceRup certDb 57774 [(53610,58), (1074,512)] (by decide +kernel)
private theorem r57775 : OptReplay.Span certDb 57775 57776 :=
  OptReplay.advanceRup certDb 57775 [(53635,258), (4871,512)] (by decide +kernel)
private theorem r57776 : OptReplay.Span certDb 57776 57777 :=
  OptReplay.advanceRup certDb 57776 [(53716,468), (47445,512)] (by decide +kernel)
private theorem r57777 : OptReplay.Span certDb 57777 57778 :=
  OptReplay.advanceRup certDb 57777 [(54201,426), (53806,512)] (by decide +kernel)
private theorem r57778 : OptReplay.Span certDb 57778 57779 :=
  OptReplay.advanceRup certDb 57778 [(54416,22), (56100,512)] (by decide +kernel)
private theorem r57779 : OptReplay.Span certDb 57779 57780 :=
  OptReplay.advanceRup certDb 57779 [(54447,95), (36206,512)] (by decide +kernel)
private theorem r57780 : OptReplay.Span certDb 57780 57781 :=
  OptReplay.advanceRup certDb 57780 [(54454,118), (40102,512)] (by decide +kernel)
private theorem r57781 : OptReplay.Span certDb 57781 57782 :=
  OptReplay.advanceRup certDb 57781 [(54463,118), (52883,512)] (by decide +kernel)
private theorem r57782 : OptReplay.Span certDb 57782 57783 :=
  OptReplay.advanceRup certDb 57782 [(55448,140), (56118,512)] (by decide +kernel)
private theorem r57783 : OptReplay.Span certDb 57783 57784 :=
  OptReplay.advanceRup certDb 57783 [(31584,468), (260,512)] (by decide +kernel)
private theorem r57784 : OptReplay.Span certDb 57784 57785 :=
  OptReplay.advanceRup certDb 57784 [(17945,450), (45649,512)] (by decide +kernel)
private theorem r57785 : OptReplay.Span certDb 57785 57786 :=
  OptReplay.advanceRup certDb 57785 [(20127,18), (49101,512)] (by decide +kernel)
private theorem r57786 : OptReplay.Span certDb 57786 57787 :=
  OptReplay.advanceRup certDb 57786 [(31588,506), (22399,512)] (by decide +kernel)
private theorem r57787 : OptReplay.Span certDb 57787 57788 :=
  OptReplay.advanceRup certDb 57787 [(31589,482), (56251,512)] (by decide +kernel)
private theorem r57788 : OptReplay.Span certDb 57788 57789 :=
  OptReplay.advanceRup certDb 57788 [(31591,394), (54513,512)] (by decide +kernel)
private theorem r57789 : OptReplay.Span certDb 57789 57790 :=
  OptReplay.advanceRup certDb 57789 [(19130,16), (34648,512)] (by decide +kernel)
private theorem r57790 : OptReplay.Span certDb 57790 57791 :=
  OptReplay.advanceRup certDb 57790 [(31594,88), (23979,512)] (by decide +kernel)
private theorem r57791 : OptReplay.Span certDb 57791 57792 :=
  OptReplay.advanceRup certDb 57791 [(19142,0), (57472,512)] (by decide +kernel)
private theorem r57792 : OptReplay.Span certDb 57792 57793 :=
  OptReplay.advanceRup certDb 57792 [(17523,238), (34017,512)] (by decide +kernel)
private theorem r57793 : OptReplay.Span certDb 57793 57794 :=
  OptReplay.advanceRup certDb 57793 [(19901,466), (45655,512)] (by decide +kernel)
private theorem r57794 : OptReplay.Span certDb 57794 57795 :=
  OptReplay.advanceRup certDb 57794 [(18540,19), (44651,512)] (by decide +kernel)
private theorem r57795 : OptReplay.Span certDb 57795 57796 :=
  OptReplay.advanceRup certDb 57795 [(20107,122), (56459,512)] (by decide +kernel)
private theorem r57796 : OptReplay.Span certDb 57796 57797 :=
  OptReplay.advanceRup certDb 57796 [(17155,492), (56011,512)] (by decide +kernel)
private theorem r57797 : OptReplay.Span certDb 57797 57798 :=
  OptReplay.advanceRup certDb 57797 [(17183,18), (49126,512)] (by decide +kernel)
private theorem r57798 : OptReplay.Span certDb 57798 57799 :=
  OptReplay.advanceRup certDb 57798 [(17894,421), (40784,512)] (by decide +kernel)
private theorem r57799 : OptReplay.Span certDb 57799 57800 :=
  OptReplay.advanceRup certDb 57799 [(37524,418), (38359,512)] (by decide +kernel)
private theorem r57800 : OptReplay.Span certDb 57800 57801 :=
  OptReplay.advanceRup certDb 57800 [(18243,26), (48864,512)] (by decide +kernel)
private theorem r57801 : OptReplay.Span certDb 57801 57802 :=
  OptReplay.advanceRup certDb 57801 [(21535,18), (49126,512)] (by decide +kernel)
private theorem r57802 : OptReplay.Span certDb 57802 57803 :=
  OptReplay.advanceRup certDb 57802 [(21682,508), (33929,512)] (by decide +kernel)
private theorem r57803 : OptReplay.Span certDb 57803 57804 :=
  OptReplay.advanceRup certDb 57803 [(37535,420), (31661,512)] (by decide +kernel)
private theorem r57804 : OptReplay.Span certDb 57804 57805 :=
  OptReplay.advanceRup certDb 57804 [(22470,506), (46094,512)] (by decide +kernel)
private theorem r57805 : OptReplay.Span certDb 57805 57806 :=
  OptReplay.advanceRup certDb 57805 [(37536,468), (40344,512)] (by decide +kernel)
private theorem r57806 : OptReplay.Span certDb 57806 57807 :=
  OptReplay.advanceRup certDb 57806 [(22907,24), (31682,512)] (by decide +kernel)
private theorem r57807 : OptReplay.Span certDb 57807 57808 :=
  OptReplay.advanceRup certDb 57807 [(23089,90), (57483,512)] (by decide +kernel)
private theorem r57808 : OptReplay.Span certDb 57808 57809 :=
  OptReplay.advanceRup certDb 57808 [(24046,34), (45500,512)] (by decide +kernel)
private theorem r57809 : OptReplay.Span certDb 57809 57810 :=
  OptReplay.advanceRup certDb 57809 [(24081,90), (1070,512)] (by decide +kernel)
private theorem r57810 : OptReplay.Span certDb 57810 57811 :=
  OptReplay.advanceRup certDb 57810 [(24278,501), (46094,512)] (by decide +kernel)
private theorem r57811 : OptReplay.Span certDb 57811 57812 :=
  OptReplay.advanceRup certDb 57811 [(24194,461), (7562,512)] (by decide +kernel)
private theorem r57812 : OptReplay.Span certDb 57812 57813 :=
  OptReplay.advanceRup certDb 57812 [(24232,420), (40787,512)] (by decide +kernel)
private theorem r57813 : OptReplay.Span certDb 57813 57814 :=
  OptReplay.advanceRup certDb 57813 [(24728,112), (11952,512)] (by decide +kernel)
private theorem r57814 : OptReplay.Span certDb 57814 57815 :=
  OptReplay.advanceRup certDb 57814 [(24490,34), (25633,512)] (by decide +kernel)
private theorem r57815 : OptReplay.Span certDb 57815 57816 :=
  OptReplay.advanceRup certDb 57815 [(24781,88), (23330,512)] (by decide +kernel)
private theorem r57816 : OptReplay.Span certDb 57816 57817 :=
  OptReplay.advanceRup certDb 57816 [(25107,42), (1178,512)] (by decide +kernel)
private theorem r57817 : OptReplay.Span certDb 57817 57818 :=
  OptReplay.advanceRup certDb 57817 [(25409,99), (23602,512)] (by decide +kernel)
private theorem r57818 : OptReplay.Span certDb 57818 57819 :=
  OptReplay.advanceRup certDb 57818 [(25259,500), (38364,512)] (by decide +kernel)
private theorem r57819 : OptReplay.Span certDb 57819 57820 :=
  OptReplay.advanceRup certDb 57819 [(26006,421), (40784,512)] (by decide +kernel)
private theorem r57820 : OptReplay.Span certDb 57820 57821 :=
  OptReplay.advanceRup certDb 57820 [(25445,403), (23570,512)] (by decide +kernel)
private theorem r57821 : OptReplay.Span certDb 57821 57822 :=
  OptReplay.advanceRup certDb 57821 [(26246,428), (55978,512)] (by decide +kernel)
private theorem r57822 : OptReplay.Span certDb 57822 57823 :=
  OptReplay.advanceRup certDb 57822 [(26248,18), (49126,512)] (by decide +kernel)
private theorem r57823 : OptReplay.Span certDb 57823 57824 :=
  OptReplay.advanceRup certDb 57823 [(25972,10), (1099,512)] (by decide +kernel)
private theorem r57824 : OptReplay.Span certDb 57824 57825 :=
  OptReplay.advanceRup certDb 57824 [(25987,80), (57409,512)] (by decide +kernel)
private theorem r57825 : OptReplay.Span certDb 57825 57826 :=
  OptReplay.advanceRup certDb 57825 [(25710,498), (21284,512)] (by decide +kernel)
private theorem r57826 : OptReplay.Span certDb 57826 57827 :=
  OptReplay.advanceRup certDb 57826 [(26517,394), (41460,512)] (by decide +kernel)
private theorem r57827 : OptReplay.Span certDb 57827 57828 :=
  OptReplay.advanceRup certDb 57827 [(26165,469), (7572,512)] (by decide +kernel)
private theorem r57828 : OptReplay.Span certDb 57828 57829 :=
  OptReplay.advanceRup certDb 57828 [(25449,26), (27307,512)] (by decide +kernel)
private theorem r57829 : OptReplay.Span certDb 57829 57830 :=
  OptReplay.advanceRup certDb 57829 [(25771,114), (56138,512)] (by decide +kernel)
private theorem r57830 : OptReplay.Span certDb 57830 57831 :=
  OptReplay.advanceRup certDb 57830 [(27272,500), (22595,512)] (by decide +kernel)
private theorem r57831 : OptReplay.Span certDb 57831 57832 :=
  OptReplay.advanceRup certDb 57831 [(26843,24), (12313,512)] (by decide +kernel)
private theorem r57832 : OptReplay.Span certDb 57832 57833 :=
  OptReplay.advanceRup certDb 57832 [(27836,42), (55945,512)] (by decide +kernel)
private theorem r57833 : OptReplay.Span certDb 57833 57834 :=
  OptReplay.advanceRup certDb 57833 [(27838,498), (34564,512)] (by decide +kernel)
private theorem r57834 : OptReplay.Span certDb 57834 57835 :=
  OptReplay.advanceRup certDb 57834 [(27821,122), (1068,512)] (by decide +kernel)
private theorem r57835 : OptReplay.Span certDb 57835 57836 :=
  OptReplay.advanceRup certDb 57835 [(28614,508), (41578,512)] (by decide +kernel)
private theorem r57836 : OptReplay.Span certDb 57836 57837 :=
  OptReplay.advanceRup certDb 57836 [(27668,508), (16942,512)] (by decide +kernel)
private theorem r57837 : OptReplay.Span certDb 57837 57838 :=
  OptReplay.advanceRup certDb 57837 [(37163,3), (23550,512)] (by decide +kernel)
private theorem r57838 : OptReplay.Span certDb 57838 57839 :=
  OptReplay.advanceRup certDb 57838 [(29637,320), (574,512)] (by decide +kernel)
private theorem r57839 : OptReplay.Span certDb 57839 57840 :=
  OptReplay.advanceRup certDb 57839 [(31079,500), (43642,512)] (by decide +kernel)
private theorem r57840 : OptReplay.Span certDb 57840 57841 :=
  OptReplay.advanceRup certDb 57840 [(31039,450), (27344,512)] (by decide +kernel)
private theorem r57841 : OptReplay.Span certDb 57841 57842 :=
  OptReplay.advanceRup certDb 57841 [(30496,244), (828,512)] (by decide +kernel)
private theorem r57842 : OptReplay.Span certDb 57842 57843 :=
  OptReplay.advanceRup certDb 57842 [(30853,220), (926,512)] (by decide +kernel)
private theorem r57843 : OptReplay.Span certDb 57843 57844 :=
  OptReplay.advanceRup certDb 57843 [(31138,80), (22881,512)] (by decide +kernel)
private theorem r57844 : OptReplay.Span certDb 57844 57845 :=
  OptReplay.advanceRup certDb 57844 [(31053,238), (42061,512)] (by decide +kernel)
private theorem r57845 : OptReplay.Span certDb 57845 57846 :=
  OptReplay.advanceRup certDb 57845 [(31878,294), (32038,512)] (by decide +kernel)
private theorem r57846 : OptReplay.Span certDb 57846 57847 :=
  OptReplay.advanceRup certDb 57846 [(31303,508), (27583,512)] (by decide +kernel)
private theorem r57847 : OptReplay.Span certDb 57847 57848 :=
  OptReplay.advanceRup certDb 57847 [(32533,106), (26675,512)] (by decide +kernel)
private theorem r57848 : OptReplay.Span certDb 57848 57849 :=
  OptReplay.advanceRup certDb 57848 [(32487,58), (56110,512)] (by decide +kernel)
private theorem r57849 : OptReplay.Span certDb 57849 57850 :=
  OptReplay.advanceRup certDb 57849 [(32713,458), (23570,512)] (by decide +kernel)
private theorem r57850 : OptReplay.Span certDb 57850 57851 :=
  OptReplay.advanceRup certDb 57850 [(41313,344), (621,512)] (by decide +kernel)
private theorem r57851 : OptReplay.Span certDb 57851 57852 :=
  OptReplay.advanceRup certDb 57851 [(33624,223), (34070,512)] (by decide +kernel)
private theorem r57852 : OptReplay.Span certDb 57852 57853 :=
  OptReplay.advanceRup certDb 57852 [(33798,214), (818,512)] (by decide +kernel)
private theorem r57853 : OptReplay.Span certDb 57853 57854 :=
  OptReplay.advanceRup certDb 57853 [(32797,220), (36480,512)] (by decide +kernel)
private theorem r57854 : OptReplay.Span certDb 57854 57855 :=
  OptReplay.advanceRup certDb 57854 [(33078,157), (56455,512)] (by decide +kernel)
private theorem r57855 : OptReplay.Span certDb 57855 57856 :=
  OptReplay.advanceRup certDb 57855 [(33486,148), (48908,512)] (by decide +kernel)
private theorem r57856 : OptReplay.Span certDb 57856 57857 :=
  OptReplay.advanceRup certDb 57856 [(33282,205), (56775,512)] (by decide +kernel)
private theorem r57857 : OptReplay.Span certDb 57857 57858 :=
  OptReplay.advanceRup certDb 57857 [(34582,264), (28492,512)] (by decide +kernel)
private theorem r57858 : OptReplay.Span certDb 57858 57859 :=
  OptReplay.advanceRup certDb 57858 [(34067,498), (25311,512)] (by decide +kernel)
private theorem r57859 : OptReplay.Span certDb 57859 57860 :=
  OptReplay.advanceRup certDb 57859 [(33931,418), (28426,512)] (by decide +kernel)
private theorem r57860 : OptReplay.Span certDb 57860 57861 :=
  OptReplay.advanceRup certDb 57860 [(34650,56), (31504,512)] (by decide +kernel)
private theorem r57861 : OptReplay.Span certDb 57861 57862 :=
  OptReplay.advanceRup certDb 57861 [(34640,373), (32134,512)] (by decide +kernel)
private theorem r57862 : OptReplay.Span certDb 57862 57863 :=
  OptReplay.advanceRup certDb 57862 [(34131,442), (23491,512)] (by decide +kernel)
private theorem r57863 : OptReplay.Span certDb 57863 57864 :=
  OptReplay.advanceRup certDb 57863 [(34471,444), (321,512)] (by decide +kernel)
private theorem r57864 : OptReplay.Span certDb 57864 57865 :=
  OptReplay.advanceRup certDb 57864 [(34304,42), (25944,512)] (by decide +kernel)
private theorem r57865 : OptReplay.Span certDb 57865 57866 :=
  OptReplay.advanceRup certDb 57865 [(34577,90), (27345,512)] (by decide +kernel)
private theorem r57866 : OptReplay.Span certDb 57866 57867 :=
  OptReplay.advanceRup certDb 57866 [(34540,501), (17708,512)] (by decide +kernel)
private theorem r57867 : OptReplay.Span certDb 57867 57868 :=
  OptReplay.advanceRup certDb 57867 [(34261,222), (5602,512)] (by decide +kernel)
private theorem r57868 : OptReplay.Span certDb 57868 57869 :=
  OptReplay.advanceRup certDb 57868 [(34393,207), (1249,512)] (by decide +kernel)
private theorem r57869 : OptReplay.Span certDb 57869 57870 :=
  OptReplay.advanceRup certDb 57869 [(34164,239), (44934,512)] (by decide +kernel)
private theorem r57870 : OptReplay.Span certDb 57870 57871 :=
  OptReplay.advanceRup certDb 57870 [(34018,256), (29419,512)] (by decide +kernel)
private theorem r57871 : OptReplay.Span certDb 57871 57872 :=
  OptReplay.advanceRup certDb 57871 [(34003,256), (29419,512)] (by decide +kernel)
private theorem r57872 : OptReplay.Span certDb 57872 57873 :=
  OptReplay.advanceRup certDb 57872 [(34325,90), (37905,512)] (by decide +kernel)
private theorem r57873 : OptReplay.Span certDb 57873 57874 :=
  OptReplay.advanceRup certDb 57873 [(34578,99), (57626,512)] (by decide +kernel)
private theorem r57874 : OptReplay.Span certDb 57874 57875 :=
  OptReplay.advanceRup certDb 57874 [(34568,90), (48414,512)] (by decide +kernel)
private theorem r57875 : OptReplay.Span certDb 57875 57876 :=
  OptReplay.advanceRup certDb 57875 [(34313,114), (31447,512)] (by decide +kernel)
private theorem r57876 : OptReplay.Span certDb 57876 57877 :=
  OptReplay.advanceRup certDb 57876 [(33948,460), (56011,512)] (by decide +kernel)
private theorem r57877 : OptReplay.Span certDb 57877 57878 :=
  OptReplay.advanceRup certDb 57877 [(34350,102), (1106,512)] (by decide +kernel)
private theorem r57878 : OptReplay.Span certDb 57878 57879 :=
  OptReplay.advanceRup certDb 57878 [(35128,172), (869,512)] (by decide +kernel)
private theorem r57879 : OptReplay.Span certDb 57879 57880 :=
  OptReplay.advanceRup certDb 57879 [(35178,26), (46254,512)] (by decide +kernel)
private theorem r57880 : OptReplay.Span certDb 57880 57881 :=
  OptReplay.advanceRup certDb 57880 [(35363,30), (55989,512)] (by decide +kernel)
private theorem r57881 : OptReplay.Span certDb 57881 57882 :=
  OptReplay.advanceRup certDb 57881 [(35717,228), (827,512)] (by decide +kernel)
private theorem r57882 : OptReplay.Span certDb 57882 57883 :=
  OptReplay.advanceRup certDb 57882 [(34965,499), (1263,512)] (by decide +kernel)
private theorem r57883 : OptReplay.Span certDb 57883 57884 :=
  OptReplay.advanceRup certDb 57883 [(35998,498), (24647,512)] (by decide +kernel)
private theorem r57884 : OptReplay.Span certDb 57884 57885 :=
  OptReplay.advanceRup certDb 57884 [(35479,78), (40102,512)] (by decide +kernel)
private theorem r57885 : OptReplay.Span certDb 57885 57886 :=
  OptReplay.advanceRup certDb 57885 [(35814,118), (40102,512)] (by decide +kernel)
private theorem r57886 : OptReplay.Span certDb 57886 57887 :=
  OptReplay.advanceRup certDb 57886 [(36347,238), (35876,512)] (by decide +kernel)
private theorem r57887 : OptReplay.Span certDb 57887 57888 :=
  OptReplay.advanceRup certDb 57887 [(35784,460), (50020,512)] (by decide +kernel)
private theorem r57888 : OptReplay.Span certDb 57888 57889 :=
  OptReplay.advanceRup certDb 57888 [(35196,500), (22665,512)] (by decide +kernel)
private theorem r57889 : OptReplay.Span certDb 57889 57890 :=
  OptReplay.advanceRup certDb 57889 [(36019,450), (27344,512)] (by decide +kernel)
private theorem r57890 : OptReplay.Span certDb 57890 57891 :=
  OptReplay.advanceRup certDb 57890 [(35910,78), (1106,512)] (by decide +kernel)
private theorem r57891 : OptReplay.Span certDb 57891 57892 :=
  OptReplay.advanceRup certDb 57891 [(35996,492), (40784,512)] (by decide +kernel)
private theorem r57892 : OptReplay.Span certDb 57892 57893 :=
  OptReplay.advanceRup certDb 57892 [(38048,452), (49552,512)] (by decide +kernel)
private theorem r57893 : OptReplay.Span certDb 57893 57894 :=
  OptReplay.advanceRup certDb 57893 [(37268,490), (37270,512)] (by decide +kernel)
private theorem r57894 : OptReplay.Span certDb 57894 57895 :=
  OptReplay.advanceRup certDb 57894 [(37907,260), (38383,512)] (by decide +kernel)
private theorem r57895 : OptReplay.Span certDb 57895 57896 :=
  OptReplay.advanceRup certDb 57895 [(37739,443), (54513,512)] (by decide +kernel)
private theorem r57896 : OptReplay.Span certDb 57896 57897 :=
  OptReplay.advanceRup certDb 57896 [(37819,10), (44219,512)] (by decide +kernel)
private theorem r57897 : OptReplay.Span certDb 57897 57898 :=
  OptReplay.advanceRup certDb 57897 [(37094,22), (56023,512)] (by decide +kernel)
private theorem r57898 : OptReplay.Span certDb 57898 57899 :=
  OptReplay.advanceRup certDb 57898 [(37048,188), (5866,512)] (by decide +kernel)
private theorem r57899 : OptReplay.Span certDb 57899 57900 :=
  OptReplay.advanceRup certDb 57899 [(36783,79), (44451,512)] (by decide +kernel)
private theorem r57900 : OptReplay.Span certDb 57900 57901 :=
  OptReplay.advanceRup certDb 57900 [(37112,157), (43580,512)] (by decide +kernel)
private theorem r57901 : OptReplay.Span certDb 57901 57902 :=
  OptReplay.advanceRup certDb 57901 [(37440,86), (37002,512)] (by decide +kernel)
private theorem r57902 : OptReplay.Span certDb 57902 57903 :=
  OptReplay.advanceRup certDb 57902 [(37162,404), (46489,512)] (by decide +kernel)
private theorem r57903 : OptReplay.Span certDb 57903 57904 :=
  OptReplay.advanceRup certDb 57903 [(36819,500), (36060,512)] (by decide +kernel)
private theorem r57904 : OptReplay.Span certDb 57904 57905 :=
  OptReplay.advanceRup certDb 57904 [(36779,459), (22389,512)] (by decide +kernel)
private theorem r57905 : OptReplay.Span certDb 57905 57906 :=
  OptReplay.advanceRup certDb 57905 [(37320,47), (55967,512)] (by decide +kernel)
private theorem r57906 : OptReplay.Span certDb 57906 57907 :=
  OptReplay.advanceRup certDb 57906 [(37124,148), (43544,512)] (by decide +kernel)
private theorem r57907 : OptReplay.Span certDb 57907 57908 :=
  OptReplay.advanceRup certDb 57907 [(40780,10), (44219,512)] (by decide +kernel)
private theorem r57908 : OptReplay.Span certDb 57908 57909 :=
  OptReplay.advanceRup certDb 57908 [(39681,23), (50068,512)] (by decide +kernel)
private theorem r57909 : OptReplay.Span certDb 57909 57910 :=
  OptReplay.advanceRup certDb 57909 [(39566,30), (56024,512)] (by decide +kernel)
private theorem r57910 : OptReplay.Span certDb 57910 57911 :=
  OptReplay.advanceRup certDb 57910 [(53597,420), (1885,512)] (by decide +kernel)
private theorem r57911 : OptReplay.Span certDb 57911 57912 :=
  OptReplay.advanceRup certDb 57911 [(40812,418), (25311,512)] (by decide +kernel)
private theorem r57912 : OptReplay.Span certDb 57912 57913 :=
  OptReplay.advanceRup certDb 57912 [(39336,94), (33498,512)] (by decide +kernel)
private theorem r57913 : OptReplay.Span certDb 57913 57914 :=
  OptReplay.advanceRup certDb 57913 [(38661,86), (38794,512)] (by decide +kernel)
private theorem r57914 : OptReplay.Span certDb 57914 57915 :=
  OptReplay.advanceRup certDb 57914 [(40076,172), (40086,512)] (by decide +kernel)
private theorem r57915 : OptReplay.Span certDb 57915 57916 :=
  OptReplay.advanceRup certDb 57915 [(38779,206), (56002,512)] (by decide +kernel)
private theorem r57916 : OptReplay.Span certDb 57916 57917 :=
  OptReplay.advanceRup certDb 57916 [(40750,86), (56022,512)] (by decide +kernel)
private theorem r57917 : OptReplay.Span certDb 57917 57918 :=
  OptReplay.advanceRup certDb 57917 [(39198,78), (40102,512)] (by decide +kernel)
private theorem r57918 : OptReplay.Span certDb 57918 57919 :=
  OptReplay.advanceRup certDb 57918 [(39506,246), (56022,512)] (by decide +kernel)
private theorem r57919 : OptReplay.Span certDb 57919 57920 :=
  OptReplay.advanceRup certDb 57919 [(40374,206), (57224,512)] (by decide +kernel)
private theorem r57920 : OptReplay.Span certDb 57920 57921 :=
  OptReplay.advanceRup certDb 57920 [(38575,206), (56073,512)] (by decide +kernel)
private theorem r57921 : OptReplay.Span certDb 57921 57922 :=
  OptReplay.advanceRup certDb 57921 [(40657,82), (38485,512)] (by decide +kernel)
private theorem r57922 : OptReplay.Span certDb 57922 57923 :=
  OptReplay.advanceRup certDb 57922 [(40748,110), (56815,512)] (by decide +kernel)
private theorem r57923 : OptReplay.Span certDb 57923 57924 :=
  OptReplay.advanceRup certDb 57923 [(40579,396), (31450,512)] (by decide +kernel)
private theorem r57924 : OptReplay.Span certDb 57924 57925 :=
  OptReplay.advanceRup certDb 57924 [(39820,94), (46560,512)] (by decide +kernel)
private theorem r57925 : OptReplay.Span certDb 57925 57926 :=
  OptReplay.advanceRup certDb 57925 [(38797,238), (36328,512)] (by decide +kernel)
private theorem r57926 : OptReplay.Span certDb 57926 57927 :=
  OptReplay.advanceRup certDb 57926 [(39623,166), (5631,512)] (by decide +kernel)
private theorem r57927 : OptReplay.Span certDb 57927 57928 :=
  OptReplay.advanceRup certDb 57927 [(43728,224), (56796,512)] (by decide +kernel)
private theorem r57928 : OptReplay.Span certDb 57928 57929 :=
  OptReplay.advanceRup certDb 57928 [(41484,246), (46163,512)] (by decide +kernel)
private theorem r57929 : OptReplay.Span certDb 57929 57930 :=
  OptReplay.advanceRup certDb 57929 [(43696,118), (37002,512)] (by decide +kernel)
private theorem r57930 : OptReplay.Span certDb 57930 57931 :=
  OptReplay.advanceRup certDb 57930 [(44140,254), (56075,512)] (by decide +kernel)
private theorem r57931 : OptReplay.Span certDb 57931 57932 :=
  OptReplay.advanceRup certDb 57931 [(44047,404), (56593,512)] (by decide +kernel)
private theorem r57932 : OptReplay.Span certDb 57932 57933 :=
  OptReplay.advanceRup certDb 57932 [(41446,498), (23491,512)] (by decide +kernel)
private theorem r57933 : OptReplay.Span certDb 57933 57934 :=
  OptReplay.advanceRup certDb 57933 [(42092,106), (38415,512)] (by decide +kernel)
private theorem r57934 : OptReplay.Span certDb 57934 57935 :=
  OptReplay.advanceRup certDb 57934 [(43700,10), (56079,512)] (by decide +kernel)
private theorem r57935 : OptReplay.Span certDb 57935 57936 :=
  OptReplay.advanceRup certDb 57935 [(41457,82), (40608,512)] (by decide +kernel)
private theorem r57936 : OptReplay.Span certDb 57936 57937 :=
  OptReplay.advanceRup certDb 57936 [(44191,86), (46436,512)] (by decide +kernel)
private theorem r57937 : OptReplay.Span certDb 57937 57938 :=
  OptReplay.advanceRup certDb 57937 [(44243,246), (34017,512)] (by decide +kernel)
private theorem r57938 : OptReplay.Span certDb 57938 57939 :=
  OptReplay.advanceRup certDb 57938 [(41860,90), (54436,512)] (by decide +kernel)
private theorem r57939 : OptReplay.Span certDb 57939 57940 :=
  OptReplay.advanceRup certDb 57939 [(41767,468), (47528,512)] (by decide +kernel)
private theorem r57940 : OptReplay.Span certDb 57940 57941 :=
  OptReplay.advanceRup certDb 57940 [(41422,34), (50455,512)] (by decide +kernel)
private theorem r57941 : OptReplay.Span certDb 57941 57942 :=
  OptReplay.advanceRup certDb 57941 [(44727,58), (26569,512)] (by decide +kernel)
private theorem r57942 : OptReplay.Span certDb 57942 57943 :=
  OptReplay.advanceRup certDb 57942 [(45295,98), (56007,512)] (by decide +kernel)
private theorem r57943 : OptReplay.Span certDb 57943 57944 :=
  OptReplay.advanceRup certDb 57943 [(45448,18), (48709,512)] (by decide +kernel)
private theorem r57944 : OptReplay.Span certDb 57944 57945 :=
  OptReplay.advanceRup certDb 57944 [(47482,418), (53806,512)] (by decide +kernel)
private theorem r57945 : OptReplay.Span certDb 57945 57946 :=
  OptReplay.advanceRup certDb 57945 [(44716,75), (21564,512)] (by decide +kernel)
private theorem r57946 : OptReplay.Span certDb 57946 57947 :=
  OptReplay.advanceRup certDb 57946 [(44843,156), (905,512)] (by decide +kernel)
private theorem r57947 : OptReplay.Span certDb 57947 57948 :=
  OptReplay.advanceRup certDb 57947 [(47077,221), (7387,512)] (by decide +kernel)
private theorem r57948 : OptReplay.Span certDb 57948 57949 :=
  OptReplay.advanceRup certDb 57948 [(44677,148), (5702,512)] (by decide +kernel)
private theorem r57949 : OptReplay.Span certDb 57949 57950 :=
  OptReplay.advanceRup certDb 57949 [(45970,204), (926,512)] (by decide +kernel)
private theorem r57950 : OptReplay.Span certDb 57950 57951 :=
  OptReplay.advanceRup certDb 57950 [(44658,34), (50455,512)] (by decide +kernel)
private theorem r57951 : OptReplay.Span certDb 57951 57952 :=
  OptReplay.advanceRup certDb 57951 [(46594,450), (28486,512)] (by decide +kernel)
private theorem r57952 : OptReplay.Span certDb 57952 57953 :=
  OptReplay.advanceRup certDb 57952 [(45787,491), (23090,512)] (by decide +kernel)
private theorem r57953 : OptReplay.Span certDb 57953 57954 :=
  OptReplay.advanceRup certDb 57953 [(45553,450), (45649,512)] (by decide +kernel)
private theorem r57954 : OptReplay.Span certDb 57954 57955 :=
  OptReplay.advanceRup certDb 57954 [(47090,221), (33008,512)] (by decide +kernel)
private theorem r57955 : OptReplay.Span certDb 57955 57956 :=
  OptReplay.advanceRup certDb 57955 [(46233,206), (56004,512)] (by decide +kernel)
private theorem r57956 : OptReplay.Span certDb 57956 57957 :=
  OptReplay.advanceRup certDb 57956 [(46207,188), (991,512)] (by decide +kernel)
private theorem r57957 : OptReplay.Span certDb 57957 57958 :=
  OptReplay.advanceRup certDb 57957 [(44971,174), (57238,512)] (by decide +kernel)
private theorem r57958 : OptReplay.Span certDb 57958 57959 :=
  OptReplay.advanceRup certDb 57958 [(49985,40), (31228,512)] (by decide +kernel)
private theorem r57959 : OptReplay.Span certDb 57959 57960 :=
  OptReplay.advanceRup certDb 57959 [(48857,376), (35131,512)] (by decide +kernel)
private theorem r57960 : OptReplay.Span certDb 57960 57961 :=
  OptReplay.advanceRup certDb 57960 [(48499,254), (49275,512)] (by decide +kernel)
private theorem r57961 : OptReplay.Span certDb 57961 57962 :=
  OptReplay.advanceRup certDb 57961 [(49038,148), (828,512)] (by decide +kernel)
private theorem r57962 : OptReplay.Span certDb 57962 57963 :=
  OptReplay.advanceRup certDb 57962 [(47715,102), (56030,512)] (by decide +kernel)
private theorem r57963 : OptReplay.Span certDb 57963 57964 :=
  OptReplay.advanceRup certDb 57963 [(48407,78), (56030,512)] (by decide +kernel)
private theorem r57964 : OptReplay.Span certDb 57964 57965 :=
  OptReplay.advanceRup certDb 57964 [(48548,174), (49928,512)] (by decide +kernel)
private theorem r57965 : OptReplay.Span certDb 57965 57966 :=
  OptReplay.advanceRup certDb 57965 [(49231,254), (759,512)] (by decide +kernel)
private theorem r57966 : OptReplay.Span certDb 57966 57967 :=
  OptReplay.advanceRup certDb 57966 [(48323,246), (56000,512)] (by decide +kernel)
private theorem r57967 : OptReplay.Span certDb 57967 57968 :=
  OptReplay.advanceRup certDb 57967 [(48791,86), (48800,512)] (by decide +kernel)
private theorem r57968 : OptReplay.Span certDb 57968 57969 :=
  OptReplay.advanceRup certDb 57968 [(48725,126), (56041,512)] (by decide +kernel)
private theorem r57969 : OptReplay.Span certDb 57969 57970 :=
  OptReplay.advanceRup certDb 57969 [(49230,246), (40725,512)] (by decide +kernel)
private theorem r57970 : OptReplay.Span certDb 57970 57971 :=
  OptReplay.advanceRup certDb 57970 [(48322,148), (874,512)] (by decide +kernel)
private theorem r57971 : OptReplay.Span certDb 57971 57972 :=
  OptReplay.advanceRup certDb 57971 [(49036,118), (40102,512)] (by decide +kernel)
private theorem r57972 : OptReplay.Span certDb 57972 57973 :=
  OptReplay.advanceRup certDb 57972 [(48779,142), (49959,512)] (by decide +kernel)
private theorem r57973 : OptReplay.Span certDb 57973 57974 :=
  OptReplay.advanceRup certDb 57973 [(48038,38), (56060,512)] (by decide +kernel)
private theorem r57974 : OptReplay.Span certDb 57974 57975 :=
  OptReplay.advanceRup certDb 57974 [(47618,3), (34476,512)] (by decide +kernel)
private theorem r57975 : OptReplay.Span certDb 57975 57976 :=
  OptReplay.advanceRup certDb 57975 [(47699,103), (7321,512)] (by decide +kernel)
private theorem r57976 : OptReplay.Span certDb 57976 57977 :=
  OptReplay.advanceRup certDb 57976 [(47724,450), (45649,512)] (by decide +kernel)
private theorem r57977 : OptReplay.Span certDb 57977 57978 :=
  OptReplay.advanceRup certDb 57977 [(49425,436), (25178,512)] (by decide +kernel)
private theorem r57978 : OptReplay.Span certDb 57978 57979 :=
  OptReplay.advanceRup certDb 57978 [(49316,394), (54513,512)] (by decide +kernel)
private theorem r57979 : OptReplay.Span certDb 57979 57980 :=
  OptReplay.advanceRup certDb 57979 [(48481,50), (49159,512)] (by decide +kernel)
private theorem r57980 : OptReplay.Span certDb 57980 57981 :=
  OptReplay.advanceRup certDb 57980 [(48902,18), (6774,512)] (by decide +kernel)
private theorem r57981 : OptReplay.Span certDb 57981 57982 :=
  OptReplay.advanceRup certDb 57981 [(48768,82), (26022,512)] (by decide +kernel)
private theorem r57982 : OptReplay.Span certDb 57982 57983 :=
  OptReplay.advanceRup certDb 57982 [(48910,394), (41460,512)] (by decide +kernel)
private theorem r57983 : OptReplay.Span certDb 57983 57984 :=
  OptReplay.advanceRup certDb 57983 [(48935,468), (57062,512)] (by decide +kernel)
private theorem r57984 : OptReplay.Span certDb 57984 57985 :=
  OptReplay.advanceRup certDb 57984 [(47644,476), (221,512)] (by decide +kernel)
private theorem r57985 : OptReplay.Span certDb 57985 57986 :=
  OptReplay.advanceRup certDb 57985 [(47752,214), (40725,512)] (by decide +kernel)
private theorem r57986 : OptReplay.Span certDb 57986 57987 :=
  OptReplay.advanceRup certDb 57986 [(48559,236), (56132,512)] (by decide +kernel)
private theorem r57987 : OptReplay.Span certDb 57987 57988 :=
  OptReplay.advanceRup certDb 57987 [(49927,200), (48511,512)] (by decide +kernel)
private theorem r57988 : OptReplay.Span certDb 57988 57989 :=
  OptReplay.advanceRup certDb 57988 [(47940,122), (1070,512)] (by decide +kernel)
private theorem r57989 : OptReplay.Span certDb 57989 57990 :=
  OptReplay.advanceRup certDb 57989 [(48904,498), (99,512)] (by decide +kernel)
private theorem r57990 : OptReplay.Span certDb 57990 57991 :=
  OptReplay.advanceRup certDb 57990 [(49473,410), (27421,512)] (by decide +kernel)
private theorem r57991 : OptReplay.Span certDb 57991 57992 :=
  OptReplay.advanceRup certDb 57991 [(53552,506), (28597,512)] (by decide +kernel)
private theorem r57992 : OptReplay.Span certDb 57992 57993 :=
  OptReplay.advanceRup certDb 57992 [(51647,404), (57487,512)] (by decide +kernel)
private theorem r57993 : OptReplay.Span certDb 57993 57994 :=
  OptReplay.advanceRup certDb 57993 [(51638,468), (41778,512)] (by decide +kernel)
private theorem r57994 : OptReplay.Span certDb 57994 57995 :=
  OptReplay.advanceRup certDb 57994 [(51536,156), (49343,512)] (by decide +kernel)
private theorem r57995 : OptReplay.Span certDb 57995 57996 :=
  OptReplay.advanceRup certDb 57995 [(51615,34), (1165,512)] (by decide +kernel)
private theorem r57996 : OptReplay.Span certDb 57996 57997 :=
  OptReplay.advanceRup certDb 57996 [(52377,508), (31434,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 54477 57997 :=
  (OptReplay.join certDb 54477 56237 57997 (OptReplay.join certDb 54477 55357 56237 (OptReplay.join certDb 54477 54917 55357 (OptReplay.join certDb 54477 54697 54917 (OptReplay.join certDb 54477 54587 54697 (OptReplay.join certDb 54477 54532 54587 (OptReplay.join certDb 54477 54504 54532 (OptReplay.join certDb 54477 54490 54504 (OptReplay.join certDb 54477 54483 54490 (OptReplay.join certDb 54477 54480 54483 (OptReplay.join certDb 54477 54478 54480 r54477 (OptReplay.join certDb 54478 54479 54480 r54478 r54479)) (OptReplay.join certDb 54480 54481 54483 r54480 (OptReplay.join certDb 54481 54482 54483 r54481 r54482))) (OptReplay.join certDb 54483 54486 54490 (OptReplay.join certDb 54483 54484 54486 r54483 (OptReplay.join certDb 54484 54485 54486 r54484 r54485)) (OptReplay.join certDb 54486 54488 54490 (OptReplay.join certDb 54486 54487 54488 r54486 r54487) (OptReplay.join certDb 54488 54489 54490 r54488 r54489)))) (OptReplay.join certDb 54490 54497 54504 (OptReplay.join certDb 54490 54493 54497 (OptReplay.join certDb 54490 54491 54493 r54490 (OptReplay.join certDb 54491 54492 54493 r54491 r54492)) (OptReplay.join certDb 54493 54495 54497 (OptReplay.join certDb 54493 54494 54495 r54493 r54494) (OptReplay.join certDb 54495 54496 54497 r54495 r54496))) (OptReplay.join certDb 54497 54500 54504 (OptReplay.join certDb 54497 54498 54500 r54497 (OptReplay.join certDb 54498 54499 54500 r54498 r54499)) (OptReplay.join certDb 54500 54502 54504 (OptReplay.join certDb 54500 54501 54502 r54500 r54501) (OptReplay.join certDb 54502 54503 54504 r54502 r54503))))) (OptReplay.join certDb 54504 54518 54532 (OptReplay.join certDb 54504 54511 54518 (OptReplay.join certDb 54504 54507 54511 (OptReplay.join certDb 54504 54505 54507 r54504 (OptReplay.join certDb 54505 54506 54507 r54505 r54506)) (OptReplay.join certDb 54507 54509 54511 (OptReplay.join certDb 54507 54508 54509 r54507 r54508) (OptReplay.join certDb 54509 54510 54511 r54509 r54510))) (OptReplay.join certDb 54511 54514 54518 (OptReplay.join certDb 54511 54512 54514 r54511 (OptReplay.join certDb 54512 54513 54514 r54512 r54513)) (OptReplay.join certDb 54514 54516 54518 (OptReplay.join certDb 54514 54515 54516 r54514 r54515) (OptReplay.join certDb 54516 54517 54518 r54516 r54517)))) (OptReplay.join certDb 54518 54525 54532 (OptReplay.join certDb 54518 54521 54525 (OptReplay.join certDb 54518 54519 54521 r54518 (OptReplay.join certDb 54519 54520 54521 r54519 r54520)) (OptReplay.join certDb 54521 54523 54525 (OptReplay.join certDb 54521 54522 54523 r54521 r54522) (OptReplay.join certDb 54523 54524 54525 r54523 r54524))) (OptReplay.join certDb 54525 54528 54532 (OptReplay.join certDb 54525 54526 54528 r54525 (OptReplay.join certDb 54526 54527 54528 r54526 r54527)) (OptReplay.join certDb 54528 54530 54532 (OptReplay.join certDb 54528 54529 54530 r54528 r54529) (OptReplay.join certDb 54530 54531 54532 r54530 r54531)))))) (OptReplay.join certDb 54532 54559 54587 (OptReplay.join certDb 54532 54545 54559 (OptReplay.join certDb 54532 54538 54545 (OptReplay.join certDb 54532 54535 54538 (OptReplay.join certDb 54532 54533 54535 r54532 (OptReplay.join certDb 54533 54534 54535 r54533 r54534)) (OptReplay.join certDb 54535 54536 54538 r54535 (OptReplay.join certDb 54536 54537 54538 r54536 r54537))) (OptReplay.join certDb 54538 54541 54545 (OptReplay.join certDb 54538 54539 54541 r54538 (OptReplay.join certDb 54539 54540 54541 r54539 r54540)) (OptReplay.join certDb 54541 54543 54545 (OptReplay.join certDb 54541 54542 54543 r54541 r54542) (OptReplay.join certDb 54543 54544 54545 r54543 r54544)))) (OptReplay.join certDb 54545 54552 54559 (OptReplay.join certDb 54545 54548 54552 (OptReplay.join certDb 54545 54546 54548 r54545 (OptReplay.join certDb 54546 54547 54548 r54546 r54547)) (OptReplay.join certDb 54548 54550 54552 (OptReplay.join certDb 54548 54549 54550 r54548 r54549) (OptReplay.join certDb 54550 54551 54552 r54550 r54551))) (OptReplay.join certDb 54552 54555 54559 (OptReplay.join certDb 54552 54553 54555 r54552 (OptReplay.join certDb 54553 54554 54555 r54553 r54554)) (OptReplay.join certDb 54555 54557 54559 (OptReplay.join certDb 54555 54556 54557 r54555 r54556) (OptReplay.join certDb 54557 54558 54559 r54557 r54558))))) (OptReplay.join certDb 54559 54573 54587 (OptReplay.join certDb 54559 54566 54573 (OptReplay.join certDb 54559 54562 54566 (OptReplay.join certDb 54559 54560 54562 r54559 (OptReplay.join certDb 54560 54561 54562 r54560 r54561)) (OptReplay.join certDb 54562 54564 54566 (OptReplay.join certDb 54562 54563 54564 r54562 r54563) (OptReplay.join certDb 54564 54565 54566 r54564 r54565))) (OptReplay.join certDb 54566 54569 54573 (OptReplay.join certDb 54566 54567 54569 r54566 (OptReplay.join certDb 54567 54568 54569 r54567 r54568)) (OptReplay.join certDb 54569 54571 54573 (OptReplay.join certDb 54569 54570 54571 r54569 r54570) (OptReplay.join certDb 54571 54572 54573 r54571 r54572)))) (OptReplay.join certDb 54573 54580 54587 (OptReplay.join certDb 54573 54576 54580 (OptReplay.join certDb 54573 54574 54576 r54573 (OptReplay.join certDb 54574 54575 54576 r54574 r54575)) (OptReplay.join certDb 54576 54578 54580 (OptReplay.join certDb 54576 54577 54578 r54576 r54577) (OptReplay.join certDb 54578 54579 54580 r54578 r54579))) (OptReplay.join certDb 54580 54583 54587 (OptReplay.join certDb 54580 54581 54583 r54580 (OptReplay.join certDb 54581 54582 54583 r54581 r54582)) (OptReplay.join certDb 54583 54585 54587 (OptReplay.join certDb 54583 54584 54585 r54583 r54584) (OptReplay.join certDb 54585 54586 54587 r54585 r54586))))))) (OptReplay.join certDb 54587 54642 54697 (OptReplay.join certDb 54587 54614 54642 (OptReplay.join certDb 54587 54600 54614 (OptReplay.join certDb 54587 54593 54600 (OptReplay.join certDb 54587 54590 54593 (OptReplay.join certDb 54587 54588 54590 r54587 (OptReplay.join certDb 54588 54589 54590 r54588 r54589)) (OptReplay.join certDb 54590 54591 54593 r54590 (OptReplay.join certDb 54591 54592 54593 r54591 r54592))) (OptReplay.join certDb 54593 54596 54600 (OptReplay.join certDb 54593 54594 54596 r54593 (OptReplay.join certDb 54594 54595 54596 r54594 r54595)) (OptReplay.join certDb 54596 54598 54600 (OptReplay.join certDb 54596 54597 54598 r54596 r54597) (OptReplay.join certDb 54598 54599 54600 r54598 r54599)))) (OptReplay.join certDb 54600 54607 54614 (OptReplay.join certDb 54600 54603 54607 (OptReplay.join certDb 54600 54601 54603 r54600 (OptReplay.join certDb 54601 54602 54603 r54601 r54602)) (OptReplay.join certDb 54603 54605 54607 (OptReplay.join certDb 54603 54604 54605 r54603 r54604) (OptReplay.join certDb 54605 54606 54607 r54605 r54606))) (OptReplay.join certDb 54607 54610 54614 (OptReplay.join certDb 54607 54608 54610 r54607 (OptReplay.join certDb 54608 54609 54610 r54608 r54609)) (OptReplay.join certDb 54610 54612 54614 (OptReplay.join certDb 54610 54611 54612 r54610 r54611) (OptReplay.join certDb 54612 54613 54614 r54612 r54613))))) (OptReplay.join certDb 54614 54628 54642 (OptReplay.join certDb 54614 54621 54628 (OptReplay.join certDb 54614 54617 54621 (OptReplay.join certDb 54614 54615 54617 r54614 (OptReplay.join certDb 54615 54616 54617 r54615 r54616)) (OptReplay.join certDb 54617 54619 54621 (OptReplay.join certDb 54617 54618 54619 r54617 r54618) (OptReplay.join certDb 54619 54620 54621 r54619 r54620))) (OptReplay.join certDb 54621 54624 54628 (OptReplay.join certDb 54621 54622 54624 r54621 (OptReplay.join certDb 54622 54623 54624 r54622 r54623)) (OptReplay.join certDb 54624 54626 54628 (OptReplay.join certDb 54624 54625 54626 r54624 r54625) (OptReplay.join certDb 54626 54627 54628 r54626 r54627)))) (OptReplay.join certDb 54628 54635 54642 (OptReplay.join certDb 54628 54631 54635 (OptReplay.join certDb 54628 54629 54631 r54628 (OptReplay.join certDb 54629 54630 54631 r54629 r54630)) (OptReplay.join certDb 54631 54633 54635 (OptReplay.join certDb 54631 54632 54633 r54631 r54632) (OptReplay.join certDb 54633 54634 54635 r54633 r54634))) (OptReplay.join certDb 54635 54638 54642 (OptReplay.join certDb 54635 54636 54638 r54635 (OptReplay.join certDb 54636 54637 54638 r54636 r54637)) (OptReplay.join certDb 54638 54640 54642 (OptReplay.join certDb 54638 54639 54640 r54638 r54639) (OptReplay.join certDb 54640 54641 54642 r54640 r54641)))))) (OptReplay.join certDb 54642 54669 54697 (OptReplay.join certDb 54642 54655 54669 (OptReplay.join certDb 54642 54648 54655 (OptReplay.join certDb 54642 54645 54648 (OptReplay.join certDb 54642 54643 54645 r54642 (OptReplay.join certDb 54643 54644 54645 r54643 r54644)) (OptReplay.join certDb 54645 54646 54648 r54645 (OptReplay.join certDb 54646 54647 54648 r54646 r54647))) (OptReplay.join certDb 54648 54651 54655 (OptReplay.join certDb 54648 54649 54651 r54648 (OptReplay.join certDb 54649 54650 54651 r54649 r54650)) (OptReplay.join certDb 54651 54653 54655 (OptReplay.join certDb 54651 54652 54653 r54651 r54652) (OptReplay.join certDb 54653 54654 54655 r54653 r54654)))) (OptReplay.join certDb 54655 54662 54669 (OptReplay.join certDb 54655 54658 54662 (OptReplay.join certDb 54655 54656 54658 r54655 (OptReplay.join certDb 54656 54657 54658 r54656 r54657)) (OptReplay.join certDb 54658 54660 54662 (OptReplay.join certDb 54658 54659 54660 r54658 r54659) (OptReplay.join certDb 54660 54661 54662 r54660 r54661))) (OptReplay.join certDb 54662 54665 54669 (OptReplay.join certDb 54662 54663 54665 r54662 (OptReplay.join certDb 54663 54664 54665 r54663 r54664)) (OptReplay.join certDb 54665 54667 54669 (OptReplay.join certDb 54665 54666 54667 r54665 r54666) (OptReplay.join certDb 54667 54668 54669 r54667 r54668))))) (OptReplay.join certDb 54669 54683 54697 (OptReplay.join certDb 54669 54676 54683 (OptReplay.join certDb 54669 54672 54676 (OptReplay.join certDb 54669 54670 54672 r54669 (OptReplay.join certDb 54670 54671 54672 r54670 r54671)) (OptReplay.join certDb 54672 54674 54676 (OptReplay.join certDb 54672 54673 54674 r54672 r54673) (OptReplay.join certDb 54674 54675 54676 r54674 r54675))) (OptReplay.join certDb 54676 54679 54683 (OptReplay.join certDb 54676 54677 54679 r54676 (OptReplay.join certDb 54677 54678 54679 r54677 r54678)) (OptReplay.join certDb 54679 54681 54683 (OptReplay.join certDb 54679 54680 54681 r54679 r54680) (OptReplay.join certDb 54681 54682 54683 r54681 r54682)))) (OptReplay.join certDb 54683 54690 54697 (OptReplay.join certDb 54683 54686 54690 (OptReplay.join certDb 54683 54684 54686 r54683 (OptReplay.join certDb 54684 54685 54686 r54684 r54685)) (OptReplay.join certDb 54686 54688 54690 (OptReplay.join certDb 54686 54687 54688 r54686 r54687) (OptReplay.join certDb 54688 54689 54690 r54688 r54689))) (OptReplay.join certDb 54690 54693 54697 (OptReplay.join certDb 54690 54691 54693 r54690 (OptReplay.join certDb 54691 54692 54693 r54691 r54692)) (OptReplay.join certDb 54693 54695 54697 (OptReplay.join certDb 54693 54694 54695 r54693 r54694) (OptReplay.join certDb 54695 54696 54697 r54695 r54696)))))))) (OptReplay.join certDb 54697 54807 54917 (OptReplay.join certDb 54697 54752 54807 (OptReplay.join certDb 54697 54724 54752 (OptReplay.join certDb 54697 54710 54724 (OptReplay.join certDb 54697 54703 54710 (OptReplay.join certDb 54697 54700 54703 (OptReplay.join certDb 54697 54698 54700 r54697 (OptReplay.join certDb 54698 54699 54700 r54698 r54699)) (OptReplay.join certDb 54700 54701 54703 r54700 (OptReplay.join certDb 54701 54702 54703 r54701 r54702))) (OptReplay.join certDb 54703 54706 54710 (OptReplay.join certDb 54703 54704 54706 r54703 (OptReplay.join certDb 54704 54705 54706 r54704 r54705)) (OptReplay.join certDb 54706 54708 54710 (OptReplay.join certDb 54706 54707 54708 r54706 r54707) (OptReplay.join certDb 54708 54709 54710 r54708 r54709)))) (OptReplay.join certDb 54710 54717 54724 (OptReplay.join certDb 54710 54713 54717 (OptReplay.join certDb 54710 54711 54713 r54710 (OptReplay.join certDb 54711 54712 54713 r54711 r54712)) (OptReplay.join certDb 54713 54715 54717 (OptReplay.join certDb 54713 54714 54715 r54713 r54714) (OptReplay.join certDb 54715 54716 54717 r54715 r54716))) (OptReplay.join certDb 54717 54720 54724 (OptReplay.join certDb 54717 54718 54720 r54717 (OptReplay.join certDb 54718 54719 54720 r54718 r54719)) (OptReplay.join certDb 54720 54722 54724 (OptReplay.join certDb 54720 54721 54722 r54720 r54721) (OptReplay.join certDb 54722 54723 54724 r54722 r54723))))) (OptReplay.join certDb 54724 54738 54752 (OptReplay.join certDb 54724 54731 54738 (OptReplay.join certDb 54724 54727 54731 (OptReplay.join certDb 54724 54725 54727 r54724 (OptReplay.join certDb 54725 54726 54727 r54725 r54726)) (OptReplay.join certDb 54727 54729 54731 (OptReplay.join certDb 54727 54728 54729 r54727 r54728) (OptReplay.join certDb 54729 54730 54731 r54729 r54730))) (OptReplay.join certDb 54731 54734 54738 (OptReplay.join certDb 54731 54732 54734 r54731 (OptReplay.join certDb 54732 54733 54734 r54732 r54733)) (OptReplay.join certDb 54734 54736 54738 (OptReplay.join certDb 54734 54735 54736 r54734 r54735) (OptReplay.join certDb 54736 54737 54738 r54736 r54737)))) (OptReplay.join certDb 54738 54745 54752 (OptReplay.join certDb 54738 54741 54745 (OptReplay.join certDb 54738 54739 54741 r54738 (OptReplay.join certDb 54739 54740 54741 r54739 r54740)) (OptReplay.join certDb 54741 54743 54745 (OptReplay.join certDb 54741 54742 54743 r54741 r54742) (OptReplay.join certDb 54743 54744 54745 r54743 r54744))) (OptReplay.join certDb 54745 54748 54752 (OptReplay.join certDb 54745 54746 54748 r54745 (OptReplay.join certDb 54746 54747 54748 r54746 r54747)) (OptReplay.join certDb 54748 54750 54752 (OptReplay.join certDb 54748 54749 54750 r54748 r54749) (OptReplay.join certDb 54750 54751 54752 r54750 r54751)))))) (OptReplay.join certDb 54752 54779 54807 (OptReplay.join certDb 54752 54765 54779 (OptReplay.join certDb 54752 54758 54765 (OptReplay.join certDb 54752 54755 54758 (OptReplay.join certDb 54752 54753 54755 r54752 (OptReplay.join certDb 54753 54754 54755 r54753 r54754)) (OptReplay.join certDb 54755 54756 54758 r54755 (OptReplay.join certDb 54756 54757 54758 r54756 r54757))) (OptReplay.join certDb 54758 54761 54765 (OptReplay.join certDb 54758 54759 54761 r54758 (OptReplay.join certDb 54759 54760 54761 r54759 r54760)) (OptReplay.join certDb 54761 54763 54765 (OptReplay.join certDb 54761 54762 54763 r54761 r54762) (OptReplay.join certDb 54763 54764 54765 r54763 r54764)))) (OptReplay.join certDb 54765 54772 54779 (OptReplay.join certDb 54765 54768 54772 (OptReplay.join certDb 54765 54766 54768 r54765 (OptReplay.join certDb 54766 54767 54768 r54766 r54767)) (OptReplay.join certDb 54768 54770 54772 (OptReplay.join certDb 54768 54769 54770 r54768 r54769) (OptReplay.join certDb 54770 54771 54772 r54770 r54771))) (OptReplay.join certDb 54772 54775 54779 (OptReplay.join certDb 54772 54773 54775 r54772 (OptReplay.join certDb 54773 54774 54775 r54773 r54774)) (OptReplay.join certDb 54775 54777 54779 (OptReplay.join certDb 54775 54776 54777 r54775 r54776) (OptReplay.join certDb 54777 54778 54779 r54777 r54778))))) (OptReplay.join certDb 54779 54793 54807 (OptReplay.join certDb 54779 54786 54793 (OptReplay.join certDb 54779 54782 54786 (OptReplay.join certDb 54779 54780 54782 r54779 (OptReplay.join certDb 54780 54781 54782 r54780 r54781)) (OptReplay.join certDb 54782 54784 54786 (OptReplay.join certDb 54782 54783 54784 r54782 r54783) (OptReplay.join certDb 54784 54785 54786 r54784 r54785))) (OptReplay.join certDb 54786 54789 54793 (OptReplay.join certDb 54786 54787 54789 r54786 (OptReplay.join certDb 54787 54788 54789 r54787 r54788)) (OptReplay.join certDb 54789 54791 54793 (OptReplay.join certDb 54789 54790 54791 r54789 r54790) (OptReplay.join certDb 54791 54792 54793 r54791 r54792)))) (OptReplay.join certDb 54793 54800 54807 (OptReplay.join certDb 54793 54796 54800 (OptReplay.join certDb 54793 54794 54796 r54793 (OptReplay.join certDb 54794 54795 54796 r54794 r54795)) (OptReplay.join certDb 54796 54798 54800 (OptReplay.join certDb 54796 54797 54798 r54796 r54797) (OptReplay.join certDb 54798 54799 54800 r54798 r54799))) (OptReplay.join certDb 54800 54803 54807 (OptReplay.join certDb 54800 54801 54803 r54800 (OptReplay.join certDb 54801 54802 54803 r54801 r54802)) (OptReplay.join certDb 54803 54805 54807 (OptReplay.join certDb 54803 54804 54805 r54803 r54804) (OptReplay.join certDb 54805 54806 54807 r54805 r54806))))))) (OptReplay.join certDb 54807 54862 54917 (OptReplay.join certDb 54807 54834 54862 (OptReplay.join certDb 54807 54820 54834 (OptReplay.join certDb 54807 54813 54820 (OptReplay.join certDb 54807 54810 54813 (OptReplay.join certDb 54807 54808 54810 r54807 (OptReplay.join certDb 54808 54809 54810 r54808 r54809)) (OptReplay.join certDb 54810 54811 54813 r54810 (OptReplay.join certDb 54811 54812 54813 r54811 r54812))) (OptReplay.join certDb 54813 54816 54820 (OptReplay.join certDb 54813 54814 54816 r54813 (OptReplay.join certDb 54814 54815 54816 r54814 r54815)) (OptReplay.join certDb 54816 54818 54820 (OptReplay.join certDb 54816 54817 54818 r54816 r54817) (OptReplay.join certDb 54818 54819 54820 r54818 r54819)))) (OptReplay.join certDb 54820 54827 54834 (OptReplay.join certDb 54820 54823 54827 (OptReplay.join certDb 54820 54821 54823 r54820 (OptReplay.join certDb 54821 54822 54823 r54821 r54822)) (OptReplay.join certDb 54823 54825 54827 (OptReplay.join certDb 54823 54824 54825 r54823 r54824) (OptReplay.join certDb 54825 54826 54827 r54825 r54826))) (OptReplay.join certDb 54827 54830 54834 (OptReplay.join certDb 54827 54828 54830 r54827 (OptReplay.join certDb 54828 54829 54830 r54828 r54829)) (OptReplay.join certDb 54830 54832 54834 (OptReplay.join certDb 54830 54831 54832 r54830 r54831) (OptReplay.join certDb 54832 54833 54834 r54832 r54833))))) (OptReplay.join certDb 54834 54848 54862 (OptReplay.join certDb 54834 54841 54848 (OptReplay.join certDb 54834 54837 54841 (OptReplay.join certDb 54834 54835 54837 r54834 (OptReplay.join certDb 54835 54836 54837 r54835 r54836)) (OptReplay.join certDb 54837 54839 54841 (OptReplay.join certDb 54837 54838 54839 r54837 r54838) (OptReplay.join certDb 54839 54840 54841 r54839 r54840))) (OptReplay.join certDb 54841 54844 54848 (OptReplay.join certDb 54841 54842 54844 r54841 (OptReplay.join certDb 54842 54843 54844 r54842 r54843)) (OptReplay.join certDb 54844 54846 54848 (OptReplay.join certDb 54844 54845 54846 r54844 r54845) (OptReplay.join certDb 54846 54847 54848 r54846 r54847)))) (OptReplay.join certDb 54848 54855 54862 (OptReplay.join certDb 54848 54851 54855 (OptReplay.join certDb 54848 54849 54851 r54848 (OptReplay.join certDb 54849 54850 54851 r54849 r54850)) (OptReplay.join certDb 54851 54853 54855 (OptReplay.join certDb 54851 54852 54853 r54851 r54852) (OptReplay.join certDb 54853 54854 54855 r54853 r54854))) (OptReplay.join certDb 54855 54858 54862 (OptReplay.join certDb 54855 54856 54858 r54855 (OptReplay.join certDb 54856 54857 54858 r54856 r54857)) (OptReplay.join certDb 54858 54860 54862 (OptReplay.join certDb 54858 54859 54860 r54858 r54859) (OptReplay.join certDb 54860 54861 54862 r54860 r54861)))))) (OptReplay.join certDb 54862 54889 54917 (OptReplay.join certDb 54862 54875 54889 (OptReplay.join certDb 54862 54868 54875 (OptReplay.join certDb 54862 54865 54868 (OptReplay.join certDb 54862 54863 54865 r54862 (OptReplay.join certDb 54863 54864 54865 r54863 r54864)) (OptReplay.join certDb 54865 54866 54868 r54865 (OptReplay.join certDb 54866 54867 54868 r54866 r54867))) (OptReplay.join certDb 54868 54871 54875 (OptReplay.join certDb 54868 54869 54871 r54868 (OptReplay.join certDb 54869 54870 54871 r54869 r54870)) (OptReplay.join certDb 54871 54873 54875 (OptReplay.join certDb 54871 54872 54873 r54871 r54872) (OptReplay.join certDb 54873 54874 54875 r54873 r54874)))) (OptReplay.join certDb 54875 54882 54889 (OptReplay.join certDb 54875 54878 54882 (OptReplay.join certDb 54875 54876 54878 r54875 (OptReplay.join certDb 54876 54877 54878 r54876 r54877)) (OptReplay.join certDb 54878 54880 54882 (OptReplay.join certDb 54878 54879 54880 r54878 r54879) (OptReplay.join certDb 54880 54881 54882 r54880 r54881))) (OptReplay.join certDb 54882 54885 54889 (OptReplay.join certDb 54882 54883 54885 r54882 (OptReplay.join certDb 54883 54884 54885 r54883 r54884)) (OptReplay.join certDb 54885 54887 54889 (OptReplay.join certDb 54885 54886 54887 r54885 r54886) (OptReplay.join certDb 54887 54888 54889 r54887 r54888))))) (OptReplay.join certDb 54889 54903 54917 (OptReplay.join certDb 54889 54896 54903 (OptReplay.join certDb 54889 54892 54896 (OptReplay.join certDb 54889 54890 54892 r54889 (OptReplay.join certDb 54890 54891 54892 r54890 r54891)) (OptReplay.join certDb 54892 54894 54896 (OptReplay.join certDb 54892 54893 54894 r54892 r54893) (OptReplay.join certDb 54894 54895 54896 r54894 r54895))) (OptReplay.join certDb 54896 54899 54903 (OptReplay.join certDb 54896 54897 54899 r54896 (OptReplay.join certDb 54897 54898 54899 r54897 r54898)) (OptReplay.join certDb 54899 54901 54903 (OptReplay.join certDb 54899 54900 54901 r54899 r54900) (OptReplay.join certDb 54901 54902 54903 r54901 r54902)))) (OptReplay.join certDb 54903 54910 54917 (OptReplay.join certDb 54903 54906 54910 (OptReplay.join certDb 54903 54904 54906 r54903 (OptReplay.join certDb 54904 54905 54906 r54904 r54905)) (OptReplay.join certDb 54906 54908 54910 (OptReplay.join certDb 54906 54907 54908 r54906 r54907) (OptReplay.join certDb 54908 54909 54910 r54908 r54909))) (OptReplay.join certDb 54910 54913 54917 (OptReplay.join certDb 54910 54911 54913 r54910 (OptReplay.join certDb 54911 54912 54913 r54911 r54912)) (OptReplay.join certDb 54913 54915 54917 (OptReplay.join certDb 54913 54914 54915 r54913 r54914) (OptReplay.join certDb 54915 54916 54917 r54915 r54916))))))))) (OptReplay.join certDb 54917 55137 55357 (OptReplay.join certDb 54917 55027 55137 (OptReplay.join certDb 54917 54972 55027 (OptReplay.join certDb 54917 54944 54972 (OptReplay.join certDb 54917 54930 54944 (OptReplay.join certDb 54917 54923 54930 (OptReplay.join certDb 54917 54920 54923 (OptReplay.join certDb 54917 54918 54920 r54917 (OptReplay.join certDb 54918 54919 54920 r54918 r54919)) (OptReplay.join certDb 54920 54921 54923 r54920 (OptReplay.join certDb 54921 54922 54923 r54921 r54922))) (OptReplay.join certDb 54923 54926 54930 (OptReplay.join certDb 54923 54924 54926 r54923 (OptReplay.join certDb 54924 54925 54926 r54924 r54925)) (OptReplay.join certDb 54926 54928 54930 (OptReplay.join certDb 54926 54927 54928 r54926 r54927) (OptReplay.join certDb 54928 54929 54930 r54928 r54929)))) (OptReplay.join certDb 54930 54937 54944 (OptReplay.join certDb 54930 54933 54937 (OptReplay.join certDb 54930 54931 54933 r54930 (OptReplay.join certDb 54931 54932 54933 r54931 r54932)) (OptReplay.join certDb 54933 54935 54937 (OptReplay.join certDb 54933 54934 54935 r54933 r54934) (OptReplay.join certDb 54935 54936 54937 r54935 r54936))) (OptReplay.join certDb 54937 54940 54944 (OptReplay.join certDb 54937 54938 54940 r54937 (OptReplay.join certDb 54938 54939 54940 r54938 r54939)) (OptReplay.join certDb 54940 54942 54944 (OptReplay.join certDb 54940 54941 54942 r54940 r54941) (OptReplay.join certDb 54942 54943 54944 r54942 r54943))))) (OptReplay.join certDb 54944 54958 54972 (OptReplay.join certDb 54944 54951 54958 (OptReplay.join certDb 54944 54947 54951 (OptReplay.join certDb 54944 54945 54947 r54944 (OptReplay.join certDb 54945 54946 54947 r54945 r54946)) (OptReplay.join certDb 54947 54949 54951 (OptReplay.join certDb 54947 54948 54949 r54947 r54948) (OptReplay.join certDb 54949 54950 54951 r54949 r54950))) (OptReplay.join certDb 54951 54954 54958 (OptReplay.join certDb 54951 54952 54954 r54951 (OptReplay.join certDb 54952 54953 54954 r54952 r54953)) (OptReplay.join certDb 54954 54956 54958 (OptReplay.join certDb 54954 54955 54956 r54954 r54955) (OptReplay.join certDb 54956 54957 54958 r54956 r54957)))) (OptReplay.join certDb 54958 54965 54972 (OptReplay.join certDb 54958 54961 54965 (OptReplay.join certDb 54958 54959 54961 r54958 (OptReplay.join certDb 54959 54960 54961 r54959 r54960)) (OptReplay.join certDb 54961 54963 54965 (OptReplay.join certDb 54961 54962 54963 r54961 r54962) (OptReplay.join certDb 54963 54964 54965 r54963 r54964))) (OptReplay.join certDb 54965 54968 54972 (OptReplay.join certDb 54965 54966 54968 r54965 (OptReplay.join certDb 54966 54967 54968 r54966 r54967)) (OptReplay.join certDb 54968 54970 54972 (OptReplay.join certDb 54968 54969 54970 r54968 r54969) (OptReplay.join certDb 54970 54971 54972 r54970 r54971)))))) (OptReplay.join certDb 54972 54999 55027 (OptReplay.join certDb 54972 54985 54999 (OptReplay.join certDb 54972 54978 54985 (OptReplay.join certDb 54972 54975 54978 (OptReplay.join certDb 54972 54973 54975 r54972 (OptReplay.join certDb 54973 54974 54975 r54973 r54974)) (OptReplay.join certDb 54975 54976 54978 r54975 (OptReplay.join certDb 54976 54977 54978 r54976 r54977))) (OptReplay.join certDb 54978 54981 54985 (OptReplay.join certDb 54978 54979 54981 r54978 (OptReplay.join certDb 54979 54980 54981 r54979 r54980)) (OptReplay.join certDb 54981 54983 54985 (OptReplay.join certDb 54981 54982 54983 r54981 r54982) (OptReplay.join certDb 54983 54984 54985 r54983 r54984)))) (OptReplay.join certDb 54985 54992 54999 (OptReplay.join certDb 54985 54988 54992 (OptReplay.join certDb 54985 54986 54988 r54985 (OptReplay.join certDb 54986 54987 54988 r54986 r54987)) (OptReplay.join certDb 54988 54990 54992 (OptReplay.join certDb 54988 54989 54990 r54988 r54989) (OptReplay.join certDb 54990 54991 54992 r54990 r54991))) (OptReplay.join certDb 54992 54995 54999 (OptReplay.join certDb 54992 54993 54995 r54992 (OptReplay.join certDb 54993 54994 54995 r54993 r54994)) (OptReplay.join certDb 54995 54997 54999 (OptReplay.join certDb 54995 54996 54997 r54995 r54996) (OptReplay.join certDb 54997 54998 54999 r54997 r54998))))) (OptReplay.join certDb 54999 55013 55027 (OptReplay.join certDb 54999 55006 55013 (OptReplay.join certDb 54999 55002 55006 (OptReplay.join certDb 54999 55000 55002 r54999 (OptReplay.join certDb 55000 55001 55002 r55000 r55001)) (OptReplay.join certDb 55002 55004 55006 (OptReplay.join certDb 55002 55003 55004 r55002 r55003) (OptReplay.join certDb 55004 55005 55006 r55004 r55005))) (OptReplay.join certDb 55006 55009 55013 (OptReplay.join certDb 55006 55007 55009 r55006 (OptReplay.join certDb 55007 55008 55009 r55007 r55008)) (OptReplay.join certDb 55009 55011 55013 (OptReplay.join certDb 55009 55010 55011 r55009 r55010) (OptReplay.join certDb 55011 55012 55013 r55011 r55012)))) (OptReplay.join certDb 55013 55020 55027 (OptReplay.join certDb 55013 55016 55020 (OptReplay.join certDb 55013 55014 55016 r55013 (OptReplay.join certDb 55014 55015 55016 r55014 r55015)) (OptReplay.join certDb 55016 55018 55020 (OptReplay.join certDb 55016 55017 55018 r55016 r55017) (OptReplay.join certDb 55018 55019 55020 r55018 r55019))) (OptReplay.join certDb 55020 55023 55027 (OptReplay.join certDb 55020 55021 55023 r55020 (OptReplay.join certDb 55021 55022 55023 r55021 r55022)) (OptReplay.join certDb 55023 55025 55027 (OptReplay.join certDb 55023 55024 55025 r55023 r55024) (OptReplay.join certDb 55025 55026 55027 r55025 r55026))))))) (OptReplay.join certDb 55027 55082 55137 (OptReplay.join certDb 55027 55054 55082 (OptReplay.join certDb 55027 55040 55054 (OptReplay.join certDb 55027 55033 55040 (OptReplay.join certDb 55027 55030 55033 (OptReplay.join certDb 55027 55028 55030 r55027 (OptReplay.join certDb 55028 55029 55030 r55028 r55029)) (OptReplay.join certDb 55030 55031 55033 r55030 (OptReplay.join certDb 55031 55032 55033 r55031 r55032))) (OptReplay.join certDb 55033 55036 55040 (OptReplay.join certDb 55033 55034 55036 r55033 (OptReplay.join certDb 55034 55035 55036 r55034 r55035)) (OptReplay.join certDb 55036 55038 55040 (OptReplay.join certDb 55036 55037 55038 r55036 r55037) (OptReplay.join certDb 55038 55039 55040 r55038 r55039)))) (OptReplay.join certDb 55040 55047 55054 (OptReplay.join certDb 55040 55043 55047 (OptReplay.join certDb 55040 55041 55043 r55040 (OptReplay.join certDb 55041 55042 55043 r55041 r55042)) (OptReplay.join certDb 55043 55045 55047 (OptReplay.join certDb 55043 55044 55045 r55043 r55044) (OptReplay.join certDb 55045 55046 55047 r55045 r55046))) (OptReplay.join certDb 55047 55050 55054 (OptReplay.join certDb 55047 55048 55050 r55047 (OptReplay.join certDb 55048 55049 55050 r55048 r55049)) (OptReplay.join certDb 55050 55052 55054 (OptReplay.join certDb 55050 55051 55052 r55050 r55051) (OptReplay.join certDb 55052 55053 55054 r55052 r55053))))) (OptReplay.join certDb 55054 55068 55082 (OptReplay.join certDb 55054 55061 55068 (OptReplay.join certDb 55054 55057 55061 (OptReplay.join certDb 55054 55055 55057 r55054 (OptReplay.join certDb 55055 55056 55057 r55055 r55056)) (OptReplay.join certDb 55057 55059 55061 (OptReplay.join certDb 55057 55058 55059 r55057 r55058) (OptReplay.join certDb 55059 55060 55061 r55059 r55060))) (OptReplay.join certDb 55061 55064 55068 (OptReplay.join certDb 55061 55062 55064 r55061 (OptReplay.join certDb 55062 55063 55064 r55062 r55063)) (OptReplay.join certDb 55064 55066 55068 (OptReplay.join certDb 55064 55065 55066 r55064 r55065) (OptReplay.join certDb 55066 55067 55068 r55066 r55067)))) (OptReplay.join certDb 55068 55075 55082 (OptReplay.join certDb 55068 55071 55075 (OptReplay.join certDb 55068 55069 55071 r55068 (OptReplay.join certDb 55069 55070 55071 r55069 r55070)) (OptReplay.join certDb 55071 55073 55075 (OptReplay.join certDb 55071 55072 55073 r55071 r55072) (OptReplay.join certDb 55073 55074 55075 r55073 r55074))) (OptReplay.join certDb 55075 55078 55082 (OptReplay.join certDb 55075 55076 55078 r55075 (OptReplay.join certDb 55076 55077 55078 r55076 r55077)) (OptReplay.join certDb 55078 55080 55082 (OptReplay.join certDb 55078 55079 55080 r55078 r55079) (OptReplay.join certDb 55080 55081 55082 r55080 r55081)))))) (OptReplay.join certDb 55082 55109 55137 (OptReplay.join certDb 55082 55095 55109 (OptReplay.join certDb 55082 55088 55095 (OptReplay.join certDb 55082 55085 55088 (OptReplay.join certDb 55082 55083 55085 r55082 (OptReplay.join certDb 55083 55084 55085 r55083 r55084)) (OptReplay.join certDb 55085 55086 55088 r55085 (OptReplay.join certDb 55086 55087 55088 r55086 r55087))) (OptReplay.join certDb 55088 55091 55095 (OptReplay.join certDb 55088 55089 55091 r55088 (OptReplay.join certDb 55089 55090 55091 r55089 r55090)) (OptReplay.join certDb 55091 55093 55095 (OptReplay.join certDb 55091 55092 55093 r55091 r55092) (OptReplay.join certDb 55093 55094 55095 r55093 r55094)))) (OptReplay.join certDb 55095 55102 55109 (OptReplay.join certDb 55095 55098 55102 (OptReplay.join certDb 55095 55096 55098 r55095 (OptReplay.join certDb 55096 55097 55098 r55096 r55097)) (OptReplay.join certDb 55098 55100 55102 (OptReplay.join certDb 55098 55099 55100 r55098 r55099) (OptReplay.join certDb 55100 55101 55102 r55100 r55101))) (OptReplay.join certDb 55102 55105 55109 (OptReplay.join certDb 55102 55103 55105 r55102 (OptReplay.join certDb 55103 55104 55105 r55103 r55104)) (OptReplay.join certDb 55105 55107 55109 (OptReplay.join certDb 55105 55106 55107 r55105 r55106) (OptReplay.join certDb 55107 55108 55109 r55107 r55108))))) (OptReplay.join certDb 55109 55123 55137 (OptReplay.join certDb 55109 55116 55123 (OptReplay.join certDb 55109 55112 55116 (OptReplay.join certDb 55109 55110 55112 r55109 (OptReplay.join certDb 55110 55111 55112 r55110 r55111)) (OptReplay.join certDb 55112 55114 55116 (OptReplay.join certDb 55112 55113 55114 r55112 r55113) (OptReplay.join certDb 55114 55115 55116 r55114 r55115))) (OptReplay.join certDb 55116 55119 55123 (OptReplay.join certDb 55116 55117 55119 r55116 (OptReplay.join certDb 55117 55118 55119 r55117 r55118)) (OptReplay.join certDb 55119 55121 55123 (OptReplay.join certDb 55119 55120 55121 r55119 r55120) (OptReplay.join certDb 55121 55122 55123 r55121 r55122)))) (OptReplay.join certDb 55123 55130 55137 (OptReplay.join certDb 55123 55126 55130 (OptReplay.join certDb 55123 55124 55126 r55123 (OptReplay.join certDb 55124 55125 55126 r55124 r55125)) (OptReplay.join certDb 55126 55128 55130 (OptReplay.join certDb 55126 55127 55128 r55126 r55127) (OptReplay.join certDb 55128 55129 55130 r55128 r55129))) (OptReplay.join certDb 55130 55133 55137 (OptReplay.join certDb 55130 55131 55133 r55130 (OptReplay.join certDb 55131 55132 55133 r55131 r55132)) (OptReplay.join certDb 55133 55135 55137 (OptReplay.join certDb 55133 55134 55135 r55133 r55134) (OptReplay.join certDb 55135 55136 55137 r55135 r55136)))))))) (OptReplay.join certDb 55137 55247 55357 (OptReplay.join certDb 55137 55192 55247 (OptReplay.join certDb 55137 55164 55192 (OptReplay.join certDb 55137 55150 55164 (OptReplay.join certDb 55137 55143 55150 (OptReplay.join certDb 55137 55140 55143 (OptReplay.join certDb 55137 55138 55140 r55137 (OptReplay.join certDb 55138 55139 55140 r55138 r55139)) (OptReplay.join certDb 55140 55141 55143 r55140 (OptReplay.join certDb 55141 55142 55143 r55141 r55142))) (OptReplay.join certDb 55143 55146 55150 (OptReplay.join certDb 55143 55144 55146 r55143 (OptReplay.join certDb 55144 55145 55146 r55144 r55145)) (OptReplay.join certDb 55146 55148 55150 (OptReplay.join certDb 55146 55147 55148 r55146 r55147) (OptReplay.join certDb 55148 55149 55150 r55148 r55149)))) (OptReplay.join certDb 55150 55157 55164 (OptReplay.join certDb 55150 55153 55157 (OptReplay.join certDb 55150 55151 55153 r55150 (OptReplay.join certDb 55151 55152 55153 r55151 r55152)) (OptReplay.join certDb 55153 55155 55157 (OptReplay.join certDb 55153 55154 55155 r55153 r55154) (OptReplay.join certDb 55155 55156 55157 r55155 r55156))) (OptReplay.join certDb 55157 55160 55164 (OptReplay.join certDb 55157 55158 55160 r55157 (OptReplay.join certDb 55158 55159 55160 r55158 r55159)) (OptReplay.join certDb 55160 55162 55164 (OptReplay.join certDb 55160 55161 55162 r55160 r55161) (OptReplay.join certDb 55162 55163 55164 r55162 r55163))))) (OptReplay.join certDb 55164 55178 55192 (OptReplay.join certDb 55164 55171 55178 (OptReplay.join certDb 55164 55167 55171 (OptReplay.join certDb 55164 55165 55167 r55164 (OptReplay.join certDb 55165 55166 55167 r55165 r55166)) (OptReplay.join certDb 55167 55169 55171 (OptReplay.join certDb 55167 55168 55169 r55167 r55168) (OptReplay.join certDb 55169 55170 55171 r55169 r55170))) (OptReplay.join certDb 55171 55174 55178 (OptReplay.join certDb 55171 55172 55174 r55171 (OptReplay.join certDb 55172 55173 55174 r55172 r55173)) (OptReplay.join certDb 55174 55176 55178 (OptReplay.join certDb 55174 55175 55176 r55174 r55175) (OptReplay.join certDb 55176 55177 55178 r55176 r55177)))) (OptReplay.join certDb 55178 55185 55192 (OptReplay.join certDb 55178 55181 55185 (OptReplay.join certDb 55178 55179 55181 r55178 (OptReplay.join certDb 55179 55180 55181 r55179 r55180)) (OptReplay.join certDb 55181 55183 55185 (OptReplay.join certDb 55181 55182 55183 r55181 r55182) (OptReplay.join certDb 55183 55184 55185 r55183 r55184))) (OptReplay.join certDb 55185 55188 55192 (OptReplay.join certDb 55185 55186 55188 r55185 (OptReplay.join certDb 55186 55187 55188 r55186 r55187)) (OptReplay.join certDb 55188 55190 55192 (OptReplay.join certDb 55188 55189 55190 r55188 r55189) (OptReplay.join certDb 55190 55191 55192 r55190 r55191)))))) (OptReplay.join certDb 55192 55219 55247 (OptReplay.join certDb 55192 55205 55219 (OptReplay.join certDb 55192 55198 55205 (OptReplay.join certDb 55192 55195 55198 (OptReplay.join certDb 55192 55193 55195 r55192 (OptReplay.join certDb 55193 55194 55195 r55193 r55194)) (OptReplay.join certDb 55195 55196 55198 r55195 (OptReplay.join certDb 55196 55197 55198 r55196 r55197))) (OptReplay.join certDb 55198 55201 55205 (OptReplay.join certDb 55198 55199 55201 r55198 (OptReplay.join certDb 55199 55200 55201 r55199 r55200)) (OptReplay.join certDb 55201 55203 55205 (OptReplay.join certDb 55201 55202 55203 r55201 r55202) (OptReplay.join certDb 55203 55204 55205 r55203 r55204)))) (OptReplay.join certDb 55205 55212 55219 (OptReplay.join certDb 55205 55208 55212 (OptReplay.join certDb 55205 55206 55208 r55205 (OptReplay.join certDb 55206 55207 55208 r55206 r55207)) (OptReplay.join certDb 55208 55210 55212 (OptReplay.join certDb 55208 55209 55210 r55208 r55209) (OptReplay.join certDb 55210 55211 55212 r55210 r55211))) (OptReplay.join certDb 55212 55215 55219 (OptReplay.join certDb 55212 55213 55215 r55212 (OptReplay.join certDb 55213 55214 55215 r55213 r55214)) (OptReplay.join certDb 55215 55217 55219 (OptReplay.join certDb 55215 55216 55217 r55215 r55216) (OptReplay.join certDb 55217 55218 55219 r55217 r55218))))) (OptReplay.join certDb 55219 55233 55247 (OptReplay.join certDb 55219 55226 55233 (OptReplay.join certDb 55219 55222 55226 (OptReplay.join certDb 55219 55220 55222 r55219 (OptReplay.join certDb 55220 55221 55222 r55220 r55221)) (OptReplay.join certDb 55222 55224 55226 (OptReplay.join certDb 55222 55223 55224 r55222 r55223) (OptReplay.join certDb 55224 55225 55226 r55224 r55225))) (OptReplay.join certDb 55226 55229 55233 (OptReplay.join certDb 55226 55227 55229 r55226 (OptReplay.join certDb 55227 55228 55229 r55227 r55228)) (OptReplay.join certDb 55229 55231 55233 (OptReplay.join certDb 55229 55230 55231 r55229 r55230) (OptReplay.join certDb 55231 55232 55233 r55231 r55232)))) (OptReplay.join certDb 55233 55240 55247 (OptReplay.join certDb 55233 55236 55240 (OptReplay.join certDb 55233 55234 55236 r55233 (OptReplay.join certDb 55234 55235 55236 r55234 r55235)) (OptReplay.join certDb 55236 55238 55240 (OptReplay.join certDb 55236 55237 55238 r55236 r55237) (OptReplay.join certDb 55238 55239 55240 r55238 r55239))) (OptReplay.join certDb 55240 55243 55247 (OptReplay.join certDb 55240 55241 55243 r55240 (OptReplay.join certDb 55241 55242 55243 r55241 r55242)) (OptReplay.join certDb 55243 55245 55247 (OptReplay.join certDb 55243 55244 55245 r55243 r55244) (OptReplay.join certDb 55245 55246 55247 r55245 r55246))))))) (OptReplay.join certDb 55247 55302 55357 (OptReplay.join certDb 55247 55274 55302 (OptReplay.join certDb 55247 55260 55274 (OptReplay.join certDb 55247 55253 55260 (OptReplay.join certDb 55247 55250 55253 (OptReplay.join certDb 55247 55248 55250 r55247 (OptReplay.join certDb 55248 55249 55250 r55248 r55249)) (OptReplay.join certDb 55250 55251 55253 r55250 (OptReplay.join certDb 55251 55252 55253 r55251 r55252))) (OptReplay.join certDb 55253 55256 55260 (OptReplay.join certDb 55253 55254 55256 r55253 (OptReplay.join certDb 55254 55255 55256 r55254 r55255)) (OptReplay.join certDb 55256 55258 55260 (OptReplay.join certDb 55256 55257 55258 r55256 r55257) (OptReplay.join certDb 55258 55259 55260 r55258 r55259)))) (OptReplay.join certDb 55260 55267 55274 (OptReplay.join certDb 55260 55263 55267 (OptReplay.join certDb 55260 55261 55263 r55260 (OptReplay.join certDb 55261 55262 55263 r55261 r55262)) (OptReplay.join certDb 55263 55265 55267 (OptReplay.join certDb 55263 55264 55265 r55263 r55264) (OptReplay.join certDb 55265 55266 55267 r55265 r55266))) (OptReplay.join certDb 55267 55270 55274 (OptReplay.join certDb 55267 55268 55270 r55267 (OptReplay.join certDb 55268 55269 55270 r55268 r55269)) (OptReplay.join certDb 55270 55272 55274 (OptReplay.join certDb 55270 55271 55272 r55270 r55271) (OptReplay.join certDb 55272 55273 55274 r55272 r55273))))) (OptReplay.join certDb 55274 55288 55302 (OptReplay.join certDb 55274 55281 55288 (OptReplay.join certDb 55274 55277 55281 (OptReplay.join certDb 55274 55275 55277 r55274 (OptReplay.join certDb 55275 55276 55277 r55275 r55276)) (OptReplay.join certDb 55277 55279 55281 (OptReplay.join certDb 55277 55278 55279 r55277 r55278) (OptReplay.join certDb 55279 55280 55281 r55279 r55280))) (OptReplay.join certDb 55281 55284 55288 (OptReplay.join certDb 55281 55282 55284 r55281 (OptReplay.join certDb 55282 55283 55284 r55282 r55283)) (OptReplay.join certDb 55284 55286 55288 (OptReplay.join certDb 55284 55285 55286 r55284 r55285) (OptReplay.join certDb 55286 55287 55288 r55286 r55287)))) (OptReplay.join certDb 55288 55295 55302 (OptReplay.join certDb 55288 55291 55295 (OptReplay.join certDb 55288 55289 55291 r55288 (OptReplay.join certDb 55289 55290 55291 r55289 r55290)) (OptReplay.join certDb 55291 55293 55295 (OptReplay.join certDb 55291 55292 55293 r55291 r55292) (OptReplay.join certDb 55293 55294 55295 r55293 r55294))) (OptReplay.join certDb 55295 55298 55302 (OptReplay.join certDb 55295 55296 55298 r55295 (OptReplay.join certDb 55296 55297 55298 r55296 r55297)) (OptReplay.join certDb 55298 55300 55302 (OptReplay.join certDb 55298 55299 55300 r55298 r55299) (OptReplay.join certDb 55300 55301 55302 r55300 r55301)))))) (OptReplay.join certDb 55302 55329 55357 (OptReplay.join certDb 55302 55315 55329 (OptReplay.join certDb 55302 55308 55315 (OptReplay.join certDb 55302 55305 55308 (OptReplay.join certDb 55302 55303 55305 r55302 (OptReplay.join certDb 55303 55304 55305 r55303 r55304)) (OptReplay.join certDb 55305 55306 55308 r55305 (OptReplay.join certDb 55306 55307 55308 r55306 r55307))) (OptReplay.join certDb 55308 55311 55315 (OptReplay.join certDb 55308 55309 55311 r55308 (OptReplay.join certDb 55309 55310 55311 r55309 r55310)) (OptReplay.join certDb 55311 55313 55315 (OptReplay.join certDb 55311 55312 55313 r55311 r55312) (OptReplay.join certDb 55313 55314 55315 r55313 r55314)))) (OptReplay.join certDb 55315 55322 55329 (OptReplay.join certDb 55315 55318 55322 (OptReplay.join certDb 55315 55316 55318 r55315 (OptReplay.join certDb 55316 55317 55318 r55316 r55317)) (OptReplay.join certDb 55318 55320 55322 (OptReplay.join certDb 55318 55319 55320 r55318 r55319) (OptReplay.join certDb 55320 55321 55322 r55320 r55321))) (OptReplay.join certDb 55322 55325 55329 (OptReplay.join certDb 55322 55323 55325 r55322 (OptReplay.join certDb 55323 55324 55325 r55323 r55324)) (OptReplay.join certDb 55325 55327 55329 (OptReplay.join certDb 55325 55326 55327 r55325 r55326) (OptReplay.join certDb 55327 55328 55329 r55327 r55328))))) (OptReplay.join certDb 55329 55343 55357 (OptReplay.join certDb 55329 55336 55343 (OptReplay.join certDb 55329 55332 55336 (OptReplay.join certDb 55329 55330 55332 r55329 (OptReplay.join certDb 55330 55331 55332 r55330 r55331)) (OptReplay.join certDb 55332 55334 55336 (OptReplay.join certDb 55332 55333 55334 r55332 r55333) (OptReplay.join certDb 55334 55335 55336 r55334 r55335))) (OptReplay.join certDb 55336 55339 55343 (OptReplay.join certDb 55336 55337 55339 r55336 (OptReplay.join certDb 55337 55338 55339 r55337 r55338)) (OptReplay.join certDb 55339 55341 55343 (OptReplay.join certDb 55339 55340 55341 r55339 r55340) (OptReplay.join certDb 55341 55342 55343 r55341 r55342)))) (OptReplay.join certDb 55343 55350 55357 (OptReplay.join certDb 55343 55346 55350 (OptReplay.join certDb 55343 55344 55346 r55343 (OptReplay.join certDb 55344 55345 55346 r55344 r55345)) (OptReplay.join certDb 55346 55348 55350 (OptReplay.join certDb 55346 55347 55348 r55346 r55347) (OptReplay.join certDb 55348 55349 55350 r55348 r55349))) (OptReplay.join certDb 55350 55353 55357 (OptReplay.join certDb 55350 55351 55353 r55350 (OptReplay.join certDb 55351 55352 55353 r55351 r55352)) (OptReplay.join certDb 55353 55355 55357 (OptReplay.join certDb 55353 55354 55355 r55353 r55354) (OptReplay.join certDb 55355 55356 55357 r55355 r55356)))))))))) (OptReplay.join certDb 55357 55797 56237 (OptReplay.join certDb 55357 55577 55797 (OptReplay.join certDb 55357 55467 55577 (OptReplay.join certDb 55357 55412 55467 (OptReplay.join certDb 55357 55384 55412 (OptReplay.join certDb 55357 55370 55384 (OptReplay.join certDb 55357 55363 55370 (OptReplay.join certDb 55357 55360 55363 (OptReplay.join certDb 55357 55358 55360 r55357 (OptReplay.join certDb 55358 55359 55360 r55358 r55359)) (OptReplay.join certDb 55360 55361 55363 r55360 (OptReplay.join certDb 55361 55362 55363 r55361 r55362))) (OptReplay.join certDb 55363 55366 55370 (OptReplay.join certDb 55363 55364 55366 r55363 (OptReplay.join certDb 55364 55365 55366 r55364 r55365)) (OptReplay.join certDb 55366 55368 55370 (OptReplay.join certDb 55366 55367 55368 r55366 r55367) (OptReplay.join certDb 55368 55369 55370 r55368 r55369)))) (OptReplay.join certDb 55370 55377 55384 (OptReplay.join certDb 55370 55373 55377 (OptReplay.join certDb 55370 55371 55373 r55370 (OptReplay.join certDb 55371 55372 55373 r55371 r55372)) (OptReplay.join certDb 55373 55375 55377 (OptReplay.join certDb 55373 55374 55375 r55373 r55374) (OptReplay.join certDb 55375 55376 55377 r55375 r55376))) (OptReplay.join certDb 55377 55380 55384 (OptReplay.join certDb 55377 55378 55380 r55377 (OptReplay.join certDb 55378 55379 55380 r55378 r55379)) (OptReplay.join certDb 55380 55382 55384 (OptReplay.join certDb 55380 55381 55382 r55380 r55381) (OptReplay.join certDb 55382 55383 55384 r55382 r55383))))) (OptReplay.join certDb 55384 55398 55412 (OptReplay.join certDb 55384 55391 55398 (OptReplay.join certDb 55384 55387 55391 (OptReplay.join certDb 55384 55385 55387 r55384 (OptReplay.join certDb 55385 55386 55387 r55385 r55386)) (OptReplay.join certDb 55387 55389 55391 (OptReplay.join certDb 55387 55388 55389 r55387 r55388) (OptReplay.join certDb 55389 55390 55391 r55389 r55390))) (OptReplay.join certDb 55391 55394 55398 (OptReplay.join certDb 55391 55392 55394 r55391 (OptReplay.join certDb 55392 55393 55394 r55392 r55393)) (OptReplay.join certDb 55394 55396 55398 (OptReplay.join certDb 55394 55395 55396 r55394 r55395) (OptReplay.join certDb 55396 55397 55398 r55396 r55397)))) (OptReplay.join certDb 55398 55405 55412 (OptReplay.join certDb 55398 55401 55405 (OptReplay.join certDb 55398 55399 55401 r55398 (OptReplay.join certDb 55399 55400 55401 r55399 r55400)) (OptReplay.join certDb 55401 55403 55405 (OptReplay.join certDb 55401 55402 55403 r55401 r55402) (OptReplay.join certDb 55403 55404 55405 r55403 r55404))) (OptReplay.join certDb 55405 55408 55412 (OptReplay.join certDb 55405 55406 55408 r55405 (OptReplay.join certDb 55406 55407 55408 r55406 r55407)) (OptReplay.join certDb 55408 55410 55412 (OptReplay.join certDb 55408 55409 55410 r55408 r55409) (OptReplay.join certDb 55410 55411 55412 r55410 r55411)))))) (OptReplay.join certDb 55412 55439 55467 (OptReplay.join certDb 55412 55425 55439 (OptReplay.join certDb 55412 55418 55425 (OptReplay.join certDb 55412 55415 55418 (OptReplay.join certDb 55412 55413 55415 r55412 (OptReplay.join certDb 55413 55414 55415 r55413 r55414)) (OptReplay.join certDb 55415 55416 55418 r55415 (OptReplay.join certDb 55416 55417 55418 r55416 r55417))) (OptReplay.join certDb 55418 55421 55425 (OptReplay.join certDb 55418 55419 55421 r55418 (OptReplay.join certDb 55419 55420 55421 r55419 r55420)) (OptReplay.join certDb 55421 55423 55425 (OptReplay.join certDb 55421 55422 55423 r55421 r55422) (OptReplay.join certDb 55423 55424 55425 r55423 r55424)))) (OptReplay.join certDb 55425 55432 55439 (OptReplay.join certDb 55425 55428 55432 (OptReplay.join certDb 55425 55426 55428 r55425 (OptReplay.join certDb 55426 55427 55428 r55426 r55427)) (OptReplay.join certDb 55428 55430 55432 (OptReplay.join certDb 55428 55429 55430 r55428 r55429) (OptReplay.join certDb 55430 55431 55432 r55430 r55431))) (OptReplay.join certDb 55432 55435 55439 (OptReplay.join certDb 55432 55433 55435 r55432 (OptReplay.join certDb 55433 55434 55435 r55433 r55434)) (OptReplay.join certDb 55435 55437 55439 (OptReplay.join certDb 55435 55436 55437 r55435 r55436) (OptReplay.join certDb 55437 55438 55439 r55437 r55438))))) (OptReplay.join certDb 55439 55453 55467 (OptReplay.join certDb 55439 55446 55453 (OptReplay.join certDb 55439 55442 55446 (OptReplay.join certDb 55439 55440 55442 r55439 (OptReplay.join certDb 55440 55441 55442 r55440 r55441)) (OptReplay.join certDb 55442 55444 55446 (OptReplay.join certDb 55442 55443 55444 r55442 r55443) (OptReplay.join certDb 55444 55445 55446 r55444 r55445))) (OptReplay.join certDb 55446 55449 55453 (OptReplay.join certDb 55446 55447 55449 r55446 (OptReplay.join certDb 55447 55448 55449 r55447 r55448)) (OptReplay.join certDb 55449 55451 55453 (OptReplay.join certDb 55449 55450 55451 r55449 r55450) (OptReplay.join certDb 55451 55452 55453 r55451 r55452)))) (OptReplay.join certDb 55453 55460 55467 (OptReplay.join certDb 55453 55456 55460 (OptReplay.join certDb 55453 55454 55456 r55453 (OptReplay.join certDb 55454 55455 55456 r55454 r55455)) (OptReplay.join certDb 55456 55458 55460 (OptReplay.join certDb 55456 55457 55458 r55456 r55457) (OptReplay.join certDb 55458 55459 55460 r55458 r55459))) (OptReplay.join certDb 55460 55463 55467 (OptReplay.join certDb 55460 55461 55463 r55460 (OptReplay.join certDb 55461 55462 55463 r55461 r55462)) (OptReplay.join certDb 55463 55465 55467 (OptReplay.join certDb 55463 55464 55465 r55463 r55464) (OptReplay.join certDb 55465 55466 55467 r55465 r55466))))))) (OptReplay.join certDb 55467 55522 55577 (OptReplay.join certDb 55467 55494 55522 (OptReplay.join certDb 55467 55480 55494 (OptReplay.join certDb 55467 55473 55480 (OptReplay.join certDb 55467 55470 55473 (OptReplay.join certDb 55467 55468 55470 r55467 (OptReplay.join certDb 55468 55469 55470 r55468 r55469)) (OptReplay.join certDb 55470 55471 55473 r55470 (OptReplay.join certDb 55471 55472 55473 r55471 r55472))) (OptReplay.join certDb 55473 55476 55480 (OptReplay.join certDb 55473 55474 55476 r55473 (OptReplay.join certDb 55474 55475 55476 r55474 r55475)) (OptReplay.join certDb 55476 55478 55480 (OptReplay.join certDb 55476 55477 55478 r55476 r55477) (OptReplay.join certDb 55478 55479 55480 r55478 r55479)))) (OptReplay.join certDb 55480 55487 55494 (OptReplay.join certDb 55480 55483 55487 (OptReplay.join certDb 55480 55481 55483 r55480 (OptReplay.join certDb 55481 55482 55483 r55481 r55482)) (OptReplay.join certDb 55483 55485 55487 (OptReplay.join certDb 55483 55484 55485 r55483 r55484) (OptReplay.join certDb 55485 55486 55487 r55485 r55486))) (OptReplay.join certDb 55487 55490 55494 (OptReplay.join certDb 55487 55488 55490 r55487 (OptReplay.join certDb 55488 55489 55490 r55488 r55489)) (OptReplay.join certDb 55490 55492 55494 (OptReplay.join certDb 55490 55491 55492 r55490 r55491) (OptReplay.join certDb 55492 55493 55494 r55492 r55493))))) (OptReplay.join certDb 55494 55508 55522 (OptReplay.join certDb 55494 55501 55508 (OptReplay.join certDb 55494 55497 55501 (OptReplay.join certDb 55494 55495 55497 r55494 (OptReplay.join certDb 55495 55496 55497 r55495 r55496)) (OptReplay.join certDb 55497 55499 55501 (OptReplay.join certDb 55497 55498 55499 r55497 r55498) (OptReplay.join certDb 55499 55500 55501 r55499 r55500))) (OptReplay.join certDb 55501 55504 55508 (OptReplay.join certDb 55501 55502 55504 r55501 (OptReplay.join certDb 55502 55503 55504 r55502 r55503)) (OptReplay.join certDb 55504 55506 55508 (OptReplay.join certDb 55504 55505 55506 r55504 r55505) (OptReplay.join certDb 55506 55507 55508 r55506 r55507)))) (OptReplay.join certDb 55508 55515 55522 (OptReplay.join certDb 55508 55511 55515 (OptReplay.join certDb 55508 55509 55511 r55508 (OptReplay.join certDb 55509 55510 55511 r55509 r55510)) (OptReplay.join certDb 55511 55513 55515 (OptReplay.join certDb 55511 55512 55513 r55511 r55512) (OptReplay.join certDb 55513 55514 55515 r55513 r55514))) (OptReplay.join certDb 55515 55518 55522 (OptReplay.join certDb 55515 55516 55518 r55515 (OptReplay.join certDb 55516 55517 55518 r55516 r55517)) (OptReplay.join certDb 55518 55520 55522 (OptReplay.join certDb 55518 55519 55520 r55518 r55519) (OptReplay.join certDb 55520 55521 55522 r55520 r55521)))))) (OptReplay.join certDb 55522 55549 55577 (OptReplay.join certDb 55522 55535 55549 (OptReplay.join certDb 55522 55528 55535 (OptReplay.join certDb 55522 55525 55528 (OptReplay.join certDb 55522 55523 55525 r55522 (OptReplay.join certDb 55523 55524 55525 r55523 r55524)) (OptReplay.join certDb 55525 55526 55528 r55525 (OptReplay.join certDb 55526 55527 55528 r55526 r55527))) (OptReplay.join certDb 55528 55531 55535 (OptReplay.join certDb 55528 55529 55531 r55528 (OptReplay.join certDb 55529 55530 55531 r55529 r55530)) (OptReplay.join certDb 55531 55533 55535 (OptReplay.join certDb 55531 55532 55533 r55531 r55532) (OptReplay.join certDb 55533 55534 55535 r55533 r55534)))) (OptReplay.join certDb 55535 55542 55549 (OptReplay.join certDb 55535 55538 55542 (OptReplay.join certDb 55535 55536 55538 r55535 (OptReplay.join certDb 55536 55537 55538 r55536 r55537)) (OptReplay.join certDb 55538 55540 55542 (OptReplay.join certDb 55538 55539 55540 r55538 r55539) (OptReplay.join certDb 55540 55541 55542 r55540 r55541))) (OptReplay.join certDb 55542 55545 55549 (OptReplay.join certDb 55542 55543 55545 r55542 (OptReplay.join certDb 55543 55544 55545 r55543 r55544)) (OptReplay.join certDb 55545 55547 55549 (OptReplay.join certDb 55545 55546 55547 r55545 r55546) (OptReplay.join certDb 55547 55548 55549 r55547 r55548))))) (OptReplay.join certDb 55549 55563 55577 (OptReplay.join certDb 55549 55556 55563 (OptReplay.join certDb 55549 55552 55556 (OptReplay.join certDb 55549 55550 55552 r55549 (OptReplay.join certDb 55550 55551 55552 r55550 r55551)) (OptReplay.join certDb 55552 55554 55556 (OptReplay.join certDb 55552 55553 55554 r55552 r55553) (OptReplay.join certDb 55554 55555 55556 r55554 r55555))) (OptReplay.join certDb 55556 55559 55563 (OptReplay.join certDb 55556 55557 55559 r55556 (OptReplay.join certDb 55557 55558 55559 r55557 r55558)) (OptReplay.join certDb 55559 55561 55563 (OptReplay.join certDb 55559 55560 55561 r55559 r55560) (OptReplay.join certDb 55561 55562 55563 r55561 r55562)))) (OptReplay.join certDb 55563 55570 55577 (OptReplay.join certDb 55563 55566 55570 (OptReplay.join certDb 55563 55564 55566 r55563 (OptReplay.join certDb 55564 55565 55566 r55564 r55565)) (OptReplay.join certDb 55566 55568 55570 (OptReplay.join certDb 55566 55567 55568 r55566 r55567) (OptReplay.join certDb 55568 55569 55570 r55568 r55569))) (OptReplay.join certDb 55570 55573 55577 (OptReplay.join certDb 55570 55571 55573 r55570 (OptReplay.join certDb 55571 55572 55573 r55571 r55572)) (OptReplay.join certDb 55573 55575 55577 (OptReplay.join certDb 55573 55574 55575 r55573 r55574) (OptReplay.join certDb 55575 55576 55577 r55575 r55576)))))))) (OptReplay.join certDb 55577 55687 55797 (OptReplay.join certDb 55577 55632 55687 (OptReplay.join certDb 55577 55604 55632 (OptReplay.join certDb 55577 55590 55604 (OptReplay.join certDb 55577 55583 55590 (OptReplay.join certDb 55577 55580 55583 (OptReplay.join certDb 55577 55578 55580 r55577 (OptReplay.join certDb 55578 55579 55580 r55578 r55579)) (OptReplay.join certDb 55580 55581 55583 r55580 (OptReplay.join certDb 55581 55582 55583 r55581 r55582))) (OptReplay.join certDb 55583 55586 55590 (OptReplay.join certDb 55583 55584 55586 r55583 (OptReplay.join certDb 55584 55585 55586 r55584 r55585)) (OptReplay.join certDb 55586 55588 55590 (OptReplay.join certDb 55586 55587 55588 r55586 r55587) (OptReplay.join certDb 55588 55589 55590 r55588 r55589)))) (OptReplay.join certDb 55590 55597 55604 (OptReplay.join certDb 55590 55593 55597 (OptReplay.join certDb 55590 55591 55593 r55590 (OptReplay.join certDb 55591 55592 55593 r55591 r55592)) (OptReplay.join certDb 55593 55595 55597 (OptReplay.join certDb 55593 55594 55595 r55593 r55594) (OptReplay.join certDb 55595 55596 55597 r55595 r55596))) (OptReplay.join certDb 55597 55600 55604 (OptReplay.join certDb 55597 55598 55600 r55597 (OptReplay.join certDb 55598 55599 55600 r55598 r55599)) (OptReplay.join certDb 55600 55602 55604 (OptReplay.join certDb 55600 55601 55602 r55600 r55601) (OptReplay.join certDb 55602 55603 55604 r55602 r55603))))) (OptReplay.join certDb 55604 55618 55632 (OptReplay.join certDb 55604 55611 55618 (OptReplay.join certDb 55604 55607 55611 (OptReplay.join certDb 55604 55605 55607 r55604 (OptReplay.join certDb 55605 55606 55607 r55605 r55606)) (OptReplay.join certDb 55607 55609 55611 (OptReplay.join certDb 55607 55608 55609 r55607 r55608) (OptReplay.join certDb 55609 55610 55611 r55609 r55610))) (OptReplay.join certDb 55611 55614 55618 (OptReplay.join certDb 55611 55612 55614 r55611 (OptReplay.join certDb 55612 55613 55614 r55612 r55613)) (OptReplay.join certDb 55614 55616 55618 (OptReplay.join certDb 55614 55615 55616 r55614 r55615) (OptReplay.join certDb 55616 55617 55618 r55616 r55617)))) (OptReplay.join certDb 55618 55625 55632 (OptReplay.join certDb 55618 55621 55625 (OptReplay.join certDb 55618 55619 55621 r55618 (OptReplay.join certDb 55619 55620 55621 r55619 r55620)) (OptReplay.join certDb 55621 55623 55625 (OptReplay.join certDb 55621 55622 55623 r55621 r55622) (OptReplay.join certDb 55623 55624 55625 r55623 r55624))) (OptReplay.join certDb 55625 55628 55632 (OptReplay.join certDb 55625 55626 55628 r55625 (OptReplay.join certDb 55626 55627 55628 r55626 r55627)) (OptReplay.join certDb 55628 55630 55632 (OptReplay.join certDb 55628 55629 55630 r55628 r55629) (OptReplay.join certDb 55630 55631 55632 r55630 r55631)))))) (OptReplay.join certDb 55632 55659 55687 (OptReplay.join certDb 55632 55645 55659 (OptReplay.join certDb 55632 55638 55645 (OptReplay.join certDb 55632 55635 55638 (OptReplay.join certDb 55632 55633 55635 r55632 (OptReplay.join certDb 55633 55634 55635 r55633 r55634)) (OptReplay.join certDb 55635 55636 55638 r55635 (OptReplay.join certDb 55636 55637 55638 r55636 r55637))) (OptReplay.join certDb 55638 55641 55645 (OptReplay.join certDb 55638 55639 55641 r55638 (OptReplay.join certDb 55639 55640 55641 r55639 r55640)) (OptReplay.join certDb 55641 55643 55645 (OptReplay.join certDb 55641 55642 55643 r55641 r55642) (OptReplay.join certDb 55643 55644 55645 r55643 r55644)))) (OptReplay.join certDb 55645 55652 55659 (OptReplay.join certDb 55645 55648 55652 (OptReplay.join certDb 55645 55646 55648 r55645 (OptReplay.join certDb 55646 55647 55648 r55646 r55647)) (OptReplay.join certDb 55648 55650 55652 (OptReplay.join certDb 55648 55649 55650 r55648 r55649) (OptReplay.join certDb 55650 55651 55652 r55650 r55651))) (OptReplay.join certDb 55652 55655 55659 (OptReplay.join certDb 55652 55653 55655 r55652 (OptReplay.join certDb 55653 55654 55655 r55653 r55654)) (OptReplay.join certDb 55655 55657 55659 (OptReplay.join certDb 55655 55656 55657 r55655 r55656) (OptReplay.join certDb 55657 55658 55659 r55657 r55658))))) (OptReplay.join certDb 55659 55673 55687 (OptReplay.join certDb 55659 55666 55673 (OptReplay.join certDb 55659 55662 55666 (OptReplay.join certDb 55659 55660 55662 r55659 (OptReplay.join certDb 55660 55661 55662 r55660 r55661)) (OptReplay.join certDb 55662 55664 55666 (OptReplay.join certDb 55662 55663 55664 r55662 r55663) (OptReplay.join certDb 55664 55665 55666 r55664 r55665))) (OptReplay.join certDb 55666 55669 55673 (OptReplay.join certDb 55666 55667 55669 r55666 (OptReplay.join certDb 55667 55668 55669 r55667 r55668)) (OptReplay.join certDb 55669 55671 55673 (OptReplay.join certDb 55669 55670 55671 r55669 r55670) (OptReplay.join certDb 55671 55672 55673 r55671 r55672)))) (OptReplay.join certDb 55673 55680 55687 (OptReplay.join certDb 55673 55676 55680 (OptReplay.join certDb 55673 55674 55676 r55673 (OptReplay.join certDb 55674 55675 55676 r55674 r55675)) (OptReplay.join certDb 55676 55678 55680 (OptReplay.join certDb 55676 55677 55678 r55676 r55677) (OptReplay.join certDb 55678 55679 55680 r55678 r55679))) (OptReplay.join certDb 55680 55683 55687 (OptReplay.join certDb 55680 55681 55683 r55680 (OptReplay.join certDb 55681 55682 55683 r55681 r55682)) (OptReplay.join certDb 55683 55685 55687 (OptReplay.join certDb 55683 55684 55685 r55683 r55684) (OptReplay.join certDb 55685 55686 55687 r55685 r55686))))))) (OptReplay.join certDb 55687 55742 55797 (OptReplay.join certDb 55687 55714 55742 (OptReplay.join certDb 55687 55700 55714 (OptReplay.join certDb 55687 55693 55700 (OptReplay.join certDb 55687 55690 55693 (OptReplay.join certDb 55687 55688 55690 r55687 (OptReplay.join certDb 55688 55689 55690 r55688 r55689)) (OptReplay.join certDb 55690 55691 55693 r55690 (OptReplay.join certDb 55691 55692 55693 r55691 r55692))) (OptReplay.join certDb 55693 55696 55700 (OptReplay.join certDb 55693 55694 55696 r55693 (OptReplay.join certDb 55694 55695 55696 r55694 r55695)) (OptReplay.join certDb 55696 55698 55700 (OptReplay.join certDb 55696 55697 55698 r55696 r55697) (OptReplay.join certDb 55698 55699 55700 r55698 r55699)))) (OptReplay.join certDb 55700 55707 55714 (OptReplay.join certDb 55700 55703 55707 (OptReplay.join certDb 55700 55701 55703 r55700 (OptReplay.join certDb 55701 55702 55703 r55701 r55702)) (OptReplay.join certDb 55703 55705 55707 (OptReplay.join certDb 55703 55704 55705 r55703 r55704) (OptReplay.join certDb 55705 55706 55707 r55705 r55706))) (OptReplay.join certDb 55707 55710 55714 (OptReplay.join certDb 55707 55708 55710 r55707 (OptReplay.join certDb 55708 55709 55710 r55708 r55709)) (OptReplay.join certDb 55710 55712 55714 (OptReplay.join certDb 55710 55711 55712 r55710 r55711) (OptReplay.join certDb 55712 55713 55714 r55712 r55713))))) (OptReplay.join certDb 55714 55728 55742 (OptReplay.join certDb 55714 55721 55728 (OptReplay.join certDb 55714 55717 55721 (OptReplay.join certDb 55714 55715 55717 r55714 (OptReplay.join certDb 55715 55716 55717 r55715 r55716)) (OptReplay.join certDb 55717 55719 55721 (OptReplay.join certDb 55717 55718 55719 r55717 r55718) (OptReplay.join certDb 55719 55720 55721 r55719 r55720))) (OptReplay.join certDb 55721 55724 55728 (OptReplay.join certDb 55721 55722 55724 r55721 (OptReplay.join certDb 55722 55723 55724 r55722 r55723)) (OptReplay.join certDb 55724 55726 55728 (OptReplay.join certDb 55724 55725 55726 r55724 r55725) (OptReplay.join certDb 55726 55727 55728 r55726 r55727)))) (OptReplay.join certDb 55728 55735 55742 (OptReplay.join certDb 55728 55731 55735 (OptReplay.join certDb 55728 55729 55731 r55728 (OptReplay.join certDb 55729 55730 55731 r55729 r55730)) (OptReplay.join certDb 55731 55733 55735 (OptReplay.join certDb 55731 55732 55733 r55731 r55732) (OptReplay.join certDb 55733 55734 55735 r55733 r55734))) (OptReplay.join certDb 55735 55738 55742 (OptReplay.join certDb 55735 55736 55738 r55735 (OptReplay.join certDb 55736 55737 55738 r55736 r55737)) (OptReplay.join certDb 55738 55740 55742 (OptReplay.join certDb 55738 55739 55740 r55738 r55739) (OptReplay.join certDb 55740 55741 55742 r55740 r55741)))))) (OptReplay.join certDb 55742 55769 55797 (OptReplay.join certDb 55742 55755 55769 (OptReplay.join certDb 55742 55748 55755 (OptReplay.join certDb 55742 55745 55748 (OptReplay.join certDb 55742 55743 55745 r55742 (OptReplay.join certDb 55743 55744 55745 r55743 r55744)) (OptReplay.join certDb 55745 55746 55748 r55745 (OptReplay.join certDb 55746 55747 55748 r55746 r55747))) (OptReplay.join certDb 55748 55751 55755 (OptReplay.join certDb 55748 55749 55751 r55748 (OptReplay.join certDb 55749 55750 55751 r55749 r55750)) (OptReplay.join certDb 55751 55753 55755 (OptReplay.join certDb 55751 55752 55753 r55751 r55752) (OptReplay.join certDb 55753 55754 55755 r55753 r55754)))) (OptReplay.join certDb 55755 55762 55769 (OptReplay.join certDb 55755 55758 55762 (OptReplay.join certDb 55755 55756 55758 r55755 (OptReplay.join certDb 55756 55757 55758 r55756 r55757)) (OptReplay.join certDb 55758 55760 55762 (OptReplay.join certDb 55758 55759 55760 r55758 r55759) (OptReplay.join certDb 55760 55761 55762 r55760 r55761))) (OptReplay.join certDb 55762 55765 55769 (OptReplay.join certDb 55762 55763 55765 r55762 (OptReplay.join certDb 55763 55764 55765 r55763 r55764)) (OptReplay.join certDb 55765 55767 55769 (OptReplay.join certDb 55765 55766 55767 r55765 r55766) (OptReplay.join certDb 55767 55768 55769 r55767 r55768))))) (OptReplay.join certDb 55769 55783 55797 (OptReplay.join certDb 55769 55776 55783 (OptReplay.join certDb 55769 55772 55776 (OptReplay.join certDb 55769 55770 55772 r55769 (OptReplay.join certDb 55770 55771 55772 r55770 r55771)) (OptReplay.join certDb 55772 55774 55776 (OptReplay.join certDb 55772 55773 55774 r55772 r55773) (OptReplay.join certDb 55774 55775 55776 r55774 r55775))) (OptReplay.join certDb 55776 55779 55783 (OptReplay.join certDb 55776 55777 55779 r55776 (OptReplay.join certDb 55777 55778 55779 r55777 r55778)) (OptReplay.join certDb 55779 55781 55783 (OptReplay.join certDb 55779 55780 55781 r55779 r55780) (OptReplay.join certDb 55781 55782 55783 r55781 r55782)))) (OptReplay.join certDb 55783 55790 55797 (OptReplay.join certDb 55783 55786 55790 (OptReplay.join certDb 55783 55784 55786 r55783 (OptReplay.join certDb 55784 55785 55786 r55784 r55785)) (OptReplay.join certDb 55786 55788 55790 (OptReplay.join certDb 55786 55787 55788 r55786 r55787) (OptReplay.join certDb 55788 55789 55790 r55788 r55789))) (OptReplay.join certDb 55790 55793 55797 (OptReplay.join certDb 55790 55791 55793 r55790 (OptReplay.join certDb 55791 55792 55793 r55791 r55792)) (OptReplay.join certDb 55793 55795 55797 (OptReplay.join certDb 55793 55794 55795 r55793 r55794) (OptReplay.join certDb 55795 55796 55797 r55795 r55796))))))))) (OptReplay.join certDb 55797 56017 56237 (OptReplay.join certDb 55797 55907 56017 (OptReplay.join certDb 55797 55852 55907 (OptReplay.join certDb 55797 55824 55852 (OptReplay.join certDb 55797 55810 55824 (OptReplay.join certDb 55797 55803 55810 (OptReplay.join certDb 55797 55800 55803 (OptReplay.join certDb 55797 55798 55800 r55797 (OptReplay.join certDb 55798 55799 55800 r55798 r55799)) (OptReplay.join certDb 55800 55801 55803 r55800 (OptReplay.join certDb 55801 55802 55803 r55801 r55802))) (OptReplay.join certDb 55803 55806 55810 (OptReplay.join certDb 55803 55804 55806 r55803 (OptReplay.join certDb 55804 55805 55806 r55804 r55805)) (OptReplay.join certDb 55806 55808 55810 (OptReplay.join certDb 55806 55807 55808 r55806 r55807) (OptReplay.join certDb 55808 55809 55810 r55808 r55809)))) (OptReplay.join certDb 55810 55817 55824 (OptReplay.join certDb 55810 55813 55817 (OptReplay.join certDb 55810 55811 55813 r55810 (OptReplay.join certDb 55811 55812 55813 r55811 r55812)) (OptReplay.join certDb 55813 55815 55817 (OptReplay.join certDb 55813 55814 55815 r55813 r55814) (OptReplay.join certDb 55815 55816 55817 r55815 r55816))) (OptReplay.join certDb 55817 55820 55824 (OptReplay.join certDb 55817 55818 55820 r55817 (OptReplay.join certDb 55818 55819 55820 r55818 r55819)) (OptReplay.join certDb 55820 55822 55824 (OptReplay.join certDb 55820 55821 55822 r55820 r55821) (OptReplay.join certDb 55822 55823 55824 r55822 r55823))))) (OptReplay.join certDb 55824 55838 55852 (OptReplay.join certDb 55824 55831 55838 (OptReplay.join certDb 55824 55827 55831 (OptReplay.join certDb 55824 55825 55827 r55824 (OptReplay.join certDb 55825 55826 55827 r55825 r55826)) (OptReplay.join certDb 55827 55829 55831 (OptReplay.join certDb 55827 55828 55829 r55827 r55828) (OptReplay.join certDb 55829 55830 55831 r55829 r55830))) (OptReplay.join certDb 55831 55834 55838 (OptReplay.join certDb 55831 55832 55834 r55831 (OptReplay.join certDb 55832 55833 55834 r55832 r55833)) (OptReplay.join certDb 55834 55836 55838 (OptReplay.join certDb 55834 55835 55836 r55834 r55835) (OptReplay.join certDb 55836 55837 55838 r55836 r55837)))) (OptReplay.join certDb 55838 55845 55852 (OptReplay.join certDb 55838 55841 55845 (OptReplay.join certDb 55838 55839 55841 r55838 (OptReplay.join certDb 55839 55840 55841 r55839 r55840)) (OptReplay.join certDb 55841 55843 55845 (OptReplay.join certDb 55841 55842 55843 r55841 r55842) (OptReplay.join certDb 55843 55844 55845 r55843 r55844))) (OptReplay.join certDb 55845 55848 55852 (OptReplay.join certDb 55845 55846 55848 r55845 (OptReplay.join certDb 55846 55847 55848 r55846 r55847)) (OptReplay.join certDb 55848 55850 55852 (OptReplay.join certDb 55848 55849 55850 r55848 r55849) (OptReplay.join certDb 55850 55851 55852 r55850 r55851)))))) (OptReplay.join certDb 55852 55879 55907 (OptReplay.join certDb 55852 55865 55879 (OptReplay.join certDb 55852 55858 55865 (OptReplay.join certDb 55852 55855 55858 (OptReplay.join certDb 55852 55853 55855 r55852 (OptReplay.join certDb 55853 55854 55855 r55853 r55854)) (OptReplay.join certDb 55855 55856 55858 r55855 (OptReplay.join certDb 55856 55857 55858 r55856 r55857))) (OptReplay.join certDb 55858 55861 55865 (OptReplay.join certDb 55858 55859 55861 r55858 (OptReplay.join certDb 55859 55860 55861 r55859 r55860)) (OptReplay.join certDb 55861 55863 55865 (OptReplay.join certDb 55861 55862 55863 r55861 r55862) (OptReplay.join certDb 55863 55864 55865 r55863 r55864)))) (OptReplay.join certDb 55865 55872 55879 (OptReplay.join certDb 55865 55868 55872 (OptReplay.join certDb 55865 55866 55868 r55865 (OptReplay.join certDb 55866 55867 55868 r55866 r55867)) (OptReplay.join certDb 55868 55870 55872 (OptReplay.join certDb 55868 55869 55870 r55868 r55869) (OptReplay.join certDb 55870 55871 55872 r55870 r55871))) (OptReplay.join certDb 55872 55875 55879 (OptReplay.join certDb 55872 55873 55875 r55872 (OptReplay.join certDb 55873 55874 55875 r55873 r55874)) (OptReplay.join certDb 55875 55877 55879 (OptReplay.join certDb 55875 55876 55877 r55875 r55876) (OptReplay.join certDb 55877 55878 55879 r55877 r55878))))) (OptReplay.join certDb 55879 55893 55907 (OptReplay.join certDb 55879 55886 55893 (OptReplay.join certDb 55879 55882 55886 (OptReplay.join certDb 55879 55880 55882 r55879 (OptReplay.join certDb 55880 55881 55882 r55880 r55881)) (OptReplay.join certDb 55882 55884 55886 (OptReplay.join certDb 55882 55883 55884 r55882 r55883) (OptReplay.join certDb 55884 55885 55886 r55884 r55885))) (OptReplay.join certDb 55886 55889 55893 (OptReplay.join certDb 55886 55887 55889 r55886 (OptReplay.join certDb 55887 55888 55889 r55887 r55888)) (OptReplay.join certDb 55889 55891 55893 (OptReplay.join certDb 55889 55890 55891 r55889 r55890) (OptReplay.join certDb 55891 55892 55893 r55891 r55892)))) (OptReplay.join certDb 55893 55900 55907 (OptReplay.join certDb 55893 55896 55900 (OptReplay.join certDb 55893 55894 55896 r55893 (OptReplay.join certDb 55894 55895 55896 r55894 r55895)) (OptReplay.join certDb 55896 55898 55900 (OptReplay.join certDb 55896 55897 55898 r55896 r55897) (OptReplay.join certDb 55898 55899 55900 r55898 r55899))) (OptReplay.join certDb 55900 55903 55907 (OptReplay.join certDb 55900 55901 55903 r55900 (OptReplay.join certDb 55901 55902 55903 r55901 r55902)) (OptReplay.join certDb 55903 55905 55907 (OptReplay.join certDb 55903 55904 55905 r55903 r55904) (OptReplay.join certDb 55905 55906 55907 r55905 r55906))))))) (OptReplay.join certDb 55907 55962 56017 (OptReplay.join certDb 55907 55934 55962 (OptReplay.join certDb 55907 55920 55934 (OptReplay.join certDb 55907 55913 55920 (OptReplay.join certDb 55907 55910 55913 (OptReplay.join certDb 55907 55908 55910 r55907 (OptReplay.join certDb 55908 55909 55910 r55908 r55909)) (OptReplay.join certDb 55910 55911 55913 r55910 (OptReplay.join certDb 55911 55912 55913 r55911 r55912))) (OptReplay.join certDb 55913 55916 55920 (OptReplay.join certDb 55913 55914 55916 r55913 (OptReplay.join certDb 55914 55915 55916 r55914 r55915)) (OptReplay.join certDb 55916 55918 55920 (OptReplay.join certDb 55916 55917 55918 r55916 r55917) (OptReplay.join certDb 55918 55919 55920 r55918 r55919)))) (OptReplay.join certDb 55920 55927 55934 (OptReplay.join certDb 55920 55923 55927 (OptReplay.join certDb 55920 55921 55923 r55920 (OptReplay.join certDb 55921 55922 55923 r55921 r55922)) (OptReplay.join certDb 55923 55925 55927 (OptReplay.join certDb 55923 55924 55925 r55923 r55924) (OptReplay.join certDb 55925 55926 55927 r55925 r55926))) (OptReplay.join certDb 55927 55930 55934 (OptReplay.join certDb 55927 55928 55930 r55927 (OptReplay.join certDb 55928 55929 55930 r55928 r55929)) (OptReplay.join certDb 55930 55932 55934 (OptReplay.join certDb 55930 55931 55932 r55930 r55931) (OptReplay.join certDb 55932 55933 55934 r55932 r55933))))) (OptReplay.join certDb 55934 55948 55962 (OptReplay.join certDb 55934 55941 55948 (OptReplay.join certDb 55934 55937 55941 (OptReplay.join certDb 55934 55935 55937 r55934 (OptReplay.join certDb 55935 55936 55937 r55935 r55936)) (OptReplay.join certDb 55937 55939 55941 (OptReplay.join certDb 55937 55938 55939 r55937 r55938) (OptReplay.join certDb 55939 55940 55941 r55939 r55940))) (OptReplay.join certDb 55941 55944 55948 (OptReplay.join certDb 55941 55942 55944 r55941 (OptReplay.join certDb 55942 55943 55944 r55942 r55943)) (OptReplay.join certDb 55944 55946 55948 (OptReplay.join certDb 55944 55945 55946 r55944 r55945) (OptReplay.join certDb 55946 55947 55948 r55946 r55947)))) (OptReplay.join certDb 55948 55955 55962 (OptReplay.join certDb 55948 55951 55955 (OptReplay.join certDb 55948 55949 55951 r55948 (OptReplay.join certDb 55949 55950 55951 r55949 r55950)) (OptReplay.join certDb 55951 55953 55955 (OptReplay.join certDb 55951 55952 55953 r55951 r55952) (OptReplay.join certDb 55953 55954 55955 r55953 r55954))) (OptReplay.join certDb 55955 55958 55962 (OptReplay.join certDb 55955 55956 55958 r55955 (OptReplay.join certDb 55956 55957 55958 r55956 r55957)) (OptReplay.join certDb 55958 55960 55962 (OptReplay.join certDb 55958 55959 55960 r55958 r55959) (OptReplay.join certDb 55960 55961 55962 r55960 r55961)))))) (OptReplay.join certDb 55962 55989 56017 (OptReplay.join certDb 55962 55975 55989 (OptReplay.join certDb 55962 55968 55975 (OptReplay.join certDb 55962 55965 55968 (OptReplay.join certDb 55962 55963 55965 r55962 (OptReplay.join certDb 55963 55964 55965 r55963 r55964)) (OptReplay.join certDb 55965 55966 55968 r55965 (OptReplay.join certDb 55966 55967 55968 r55966 r55967))) (OptReplay.join certDb 55968 55971 55975 (OptReplay.join certDb 55968 55969 55971 r55968 (OptReplay.join certDb 55969 55970 55971 r55969 r55970)) (OptReplay.join certDb 55971 55973 55975 (OptReplay.join certDb 55971 55972 55973 r55971 r55972) (OptReplay.join certDb 55973 55974 55975 r55973 r55974)))) (OptReplay.join certDb 55975 55982 55989 (OptReplay.join certDb 55975 55978 55982 (OptReplay.join certDb 55975 55976 55978 r55975 (OptReplay.join certDb 55976 55977 55978 r55976 r55977)) (OptReplay.join certDb 55978 55980 55982 (OptReplay.join certDb 55978 55979 55980 r55978 r55979) (OptReplay.join certDb 55980 55981 55982 r55980 r55981))) (OptReplay.join certDb 55982 55985 55989 (OptReplay.join certDb 55982 55983 55985 r55982 (OptReplay.join certDb 55983 55984 55985 r55983 r55984)) (OptReplay.join certDb 55985 55987 55989 (OptReplay.join certDb 55985 55986 55987 r55985 r55986) (OptReplay.join certDb 55987 55988 55989 r55987 r55988))))) (OptReplay.join certDb 55989 56003 56017 (OptReplay.join certDb 55989 55996 56003 (OptReplay.join certDb 55989 55992 55996 (OptReplay.join certDb 55989 55990 55992 r55989 (OptReplay.join certDb 55990 55991 55992 r55990 r55991)) (OptReplay.join certDb 55992 55994 55996 (OptReplay.join certDb 55992 55993 55994 r55992 r55993) (OptReplay.join certDb 55994 55995 55996 r55994 r55995))) (OptReplay.join certDb 55996 55999 56003 (OptReplay.join certDb 55996 55997 55999 r55996 (OptReplay.join certDb 55997 55998 55999 r55997 r55998)) (OptReplay.join certDb 55999 56001 56003 (OptReplay.join certDb 55999 56000 56001 r55999 r56000) (OptReplay.join certDb 56001 56002 56003 r56001 r56002)))) (OptReplay.join certDb 56003 56010 56017 (OptReplay.join certDb 56003 56006 56010 (OptReplay.join certDb 56003 56004 56006 r56003 (OptReplay.join certDb 56004 56005 56006 r56004 r56005)) (OptReplay.join certDb 56006 56008 56010 (OptReplay.join certDb 56006 56007 56008 r56006 r56007) (OptReplay.join certDb 56008 56009 56010 r56008 r56009))) (OptReplay.join certDb 56010 56013 56017 (OptReplay.join certDb 56010 56011 56013 r56010 (OptReplay.join certDb 56011 56012 56013 r56011 r56012)) (OptReplay.join certDb 56013 56015 56017 (OptReplay.join certDb 56013 56014 56015 r56013 r56014) (OptReplay.join certDb 56015 56016 56017 r56015 r56016)))))))) (OptReplay.join certDb 56017 56127 56237 (OptReplay.join certDb 56017 56072 56127 (OptReplay.join certDb 56017 56044 56072 (OptReplay.join certDb 56017 56030 56044 (OptReplay.join certDb 56017 56023 56030 (OptReplay.join certDb 56017 56020 56023 (OptReplay.join certDb 56017 56018 56020 r56017 (OptReplay.join certDb 56018 56019 56020 r56018 r56019)) (OptReplay.join certDb 56020 56021 56023 r56020 (OptReplay.join certDb 56021 56022 56023 r56021 r56022))) (OptReplay.join certDb 56023 56026 56030 (OptReplay.join certDb 56023 56024 56026 r56023 (OptReplay.join certDb 56024 56025 56026 r56024 r56025)) (OptReplay.join certDb 56026 56028 56030 (OptReplay.join certDb 56026 56027 56028 r56026 r56027) (OptReplay.join certDb 56028 56029 56030 r56028 r56029)))) (OptReplay.join certDb 56030 56037 56044 (OptReplay.join certDb 56030 56033 56037 (OptReplay.join certDb 56030 56031 56033 r56030 (OptReplay.join certDb 56031 56032 56033 r56031 r56032)) (OptReplay.join certDb 56033 56035 56037 (OptReplay.join certDb 56033 56034 56035 r56033 r56034) (OptReplay.join certDb 56035 56036 56037 r56035 r56036))) (OptReplay.join certDb 56037 56040 56044 (OptReplay.join certDb 56037 56038 56040 r56037 (OptReplay.join certDb 56038 56039 56040 r56038 r56039)) (OptReplay.join certDb 56040 56042 56044 (OptReplay.join certDb 56040 56041 56042 r56040 r56041) (OptReplay.join certDb 56042 56043 56044 r56042 r56043))))) (OptReplay.join certDb 56044 56058 56072 (OptReplay.join certDb 56044 56051 56058 (OptReplay.join certDb 56044 56047 56051 (OptReplay.join certDb 56044 56045 56047 r56044 (OptReplay.join certDb 56045 56046 56047 r56045 r56046)) (OptReplay.join certDb 56047 56049 56051 (OptReplay.join certDb 56047 56048 56049 r56047 r56048) (OptReplay.join certDb 56049 56050 56051 r56049 r56050))) (OptReplay.join certDb 56051 56054 56058 (OptReplay.join certDb 56051 56052 56054 r56051 (OptReplay.join certDb 56052 56053 56054 r56052 r56053)) (OptReplay.join certDb 56054 56056 56058 (OptReplay.join certDb 56054 56055 56056 r56054 r56055) (OptReplay.join certDb 56056 56057 56058 r56056 r56057)))) (OptReplay.join certDb 56058 56065 56072 (OptReplay.join certDb 56058 56061 56065 (OptReplay.join certDb 56058 56059 56061 r56058 (OptReplay.join certDb 56059 56060 56061 r56059 r56060)) (OptReplay.join certDb 56061 56063 56065 (OptReplay.join certDb 56061 56062 56063 r56061 r56062) (OptReplay.join certDb 56063 56064 56065 r56063 r56064))) (OptReplay.join certDb 56065 56068 56072 (OptReplay.join certDb 56065 56066 56068 r56065 (OptReplay.join certDb 56066 56067 56068 r56066 r56067)) (OptReplay.join certDb 56068 56070 56072 (OptReplay.join certDb 56068 56069 56070 r56068 r56069) (OptReplay.join certDb 56070 56071 56072 r56070 r56071)))))) (OptReplay.join certDb 56072 56099 56127 (OptReplay.join certDb 56072 56085 56099 (OptReplay.join certDb 56072 56078 56085 (OptReplay.join certDb 56072 56075 56078 (OptReplay.join certDb 56072 56073 56075 r56072 (OptReplay.join certDb 56073 56074 56075 r56073 r56074)) (OptReplay.join certDb 56075 56076 56078 r56075 (OptReplay.join certDb 56076 56077 56078 r56076 r56077))) (OptReplay.join certDb 56078 56081 56085 (OptReplay.join certDb 56078 56079 56081 r56078 (OptReplay.join certDb 56079 56080 56081 r56079 r56080)) (OptReplay.join certDb 56081 56083 56085 (OptReplay.join certDb 56081 56082 56083 r56081 r56082) (OptReplay.join certDb 56083 56084 56085 r56083 r56084)))) (OptReplay.join certDb 56085 56092 56099 (OptReplay.join certDb 56085 56088 56092 (OptReplay.join certDb 56085 56086 56088 r56085 (OptReplay.join certDb 56086 56087 56088 r56086 r56087)) (OptReplay.join certDb 56088 56090 56092 (OptReplay.join certDb 56088 56089 56090 r56088 r56089) (OptReplay.join certDb 56090 56091 56092 r56090 r56091))) (OptReplay.join certDb 56092 56095 56099 (OptReplay.join certDb 56092 56093 56095 r56092 (OptReplay.join certDb 56093 56094 56095 r56093 r56094)) (OptReplay.join certDb 56095 56097 56099 (OptReplay.join certDb 56095 56096 56097 r56095 r56096) (OptReplay.join certDb 56097 56098 56099 r56097 r56098))))) (OptReplay.join certDb 56099 56113 56127 (OptReplay.join certDb 56099 56106 56113 (OptReplay.join certDb 56099 56102 56106 (OptReplay.join certDb 56099 56100 56102 r56099 (OptReplay.join certDb 56100 56101 56102 r56100 r56101)) (OptReplay.join certDb 56102 56104 56106 (OptReplay.join certDb 56102 56103 56104 r56102 r56103) (OptReplay.join certDb 56104 56105 56106 r56104 r56105))) (OptReplay.join certDb 56106 56109 56113 (OptReplay.join certDb 56106 56107 56109 r56106 (OptReplay.join certDb 56107 56108 56109 r56107 r56108)) (OptReplay.join certDb 56109 56111 56113 (OptReplay.join certDb 56109 56110 56111 r56109 r56110) (OptReplay.join certDb 56111 56112 56113 r56111 r56112)))) (OptReplay.join certDb 56113 56120 56127 (OptReplay.join certDb 56113 56116 56120 (OptReplay.join certDb 56113 56114 56116 r56113 (OptReplay.join certDb 56114 56115 56116 r56114 r56115)) (OptReplay.join certDb 56116 56118 56120 (OptReplay.join certDb 56116 56117 56118 r56116 r56117) (OptReplay.join certDb 56118 56119 56120 r56118 r56119))) (OptReplay.join certDb 56120 56123 56127 (OptReplay.join certDb 56120 56121 56123 r56120 (OptReplay.join certDb 56121 56122 56123 r56121 r56122)) (OptReplay.join certDb 56123 56125 56127 (OptReplay.join certDb 56123 56124 56125 r56123 r56124) (OptReplay.join certDb 56125 56126 56127 r56125 r56126))))))) (OptReplay.join certDb 56127 56182 56237 (OptReplay.join certDb 56127 56154 56182 (OptReplay.join certDb 56127 56140 56154 (OptReplay.join certDb 56127 56133 56140 (OptReplay.join certDb 56127 56130 56133 (OptReplay.join certDb 56127 56128 56130 r56127 (OptReplay.join certDb 56128 56129 56130 r56128 r56129)) (OptReplay.join certDb 56130 56131 56133 r56130 (OptReplay.join certDb 56131 56132 56133 r56131 r56132))) (OptReplay.join certDb 56133 56136 56140 (OptReplay.join certDb 56133 56134 56136 r56133 (OptReplay.join certDb 56134 56135 56136 r56134 r56135)) (OptReplay.join certDb 56136 56138 56140 (OptReplay.join certDb 56136 56137 56138 r56136 r56137) (OptReplay.join certDb 56138 56139 56140 r56138 r56139)))) (OptReplay.join certDb 56140 56147 56154 (OptReplay.join certDb 56140 56143 56147 (OptReplay.join certDb 56140 56141 56143 r56140 (OptReplay.join certDb 56141 56142 56143 r56141 r56142)) (OptReplay.join certDb 56143 56145 56147 (OptReplay.join certDb 56143 56144 56145 r56143 r56144) (OptReplay.join certDb 56145 56146 56147 r56145 r56146))) (OptReplay.join certDb 56147 56150 56154 (OptReplay.join certDb 56147 56148 56150 r56147 (OptReplay.join certDb 56148 56149 56150 r56148 r56149)) (OptReplay.join certDb 56150 56152 56154 (OptReplay.join certDb 56150 56151 56152 r56150 r56151) (OptReplay.join certDb 56152 56153 56154 r56152 r56153))))) (OptReplay.join certDb 56154 56168 56182 (OptReplay.join certDb 56154 56161 56168 (OptReplay.join certDb 56154 56157 56161 (OptReplay.join certDb 56154 56155 56157 r56154 (OptReplay.join certDb 56155 56156 56157 r56155 r56156)) (OptReplay.join certDb 56157 56159 56161 (OptReplay.join certDb 56157 56158 56159 r56157 r56158) (OptReplay.join certDb 56159 56160 56161 r56159 r56160))) (OptReplay.join certDb 56161 56164 56168 (OptReplay.join certDb 56161 56162 56164 r56161 (OptReplay.join certDb 56162 56163 56164 r56162 r56163)) (OptReplay.join certDb 56164 56166 56168 (OptReplay.join certDb 56164 56165 56166 r56164 r56165) (OptReplay.join certDb 56166 56167 56168 r56166 r56167)))) (OptReplay.join certDb 56168 56175 56182 (OptReplay.join certDb 56168 56171 56175 (OptReplay.join certDb 56168 56169 56171 r56168 (OptReplay.join certDb 56169 56170 56171 r56169 r56170)) (OptReplay.join certDb 56171 56173 56175 (OptReplay.join certDb 56171 56172 56173 r56171 r56172) (OptReplay.join certDb 56173 56174 56175 r56173 r56174))) (OptReplay.join certDb 56175 56178 56182 (OptReplay.join certDb 56175 56176 56178 r56175 (OptReplay.join certDb 56176 56177 56178 r56176 r56177)) (OptReplay.join certDb 56178 56180 56182 (OptReplay.join certDb 56178 56179 56180 r56178 r56179) (OptReplay.join certDb 56180 56181 56182 r56180 r56181)))))) (OptReplay.join certDb 56182 56209 56237 (OptReplay.join certDb 56182 56195 56209 (OptReplay.join certDb 56182 56188 56195 (OptReplay.join certDb 56182 56185 56188 (OptReplay.join certDb 56182 56183 56185 r56182 (OptReplay.join certDb 56183 56184 56185 r56183 r56184)) (OptReplay.join certDb 56185 56186 56188 r56185 (OptReplay.join certDb 56186 56187 56188 r56186 r56187))) (OptReplay.join certDb 56188 56191 56195 (OptReplay.join certDb 56188 56189 56191 r56188 (OptReplay.join certDb 56189 56190 56191 r56189 r56190)) (OptReplay.join certDb 56191 56193 56195 (OptReplay.join certDb 56191 56192 56193 r56191 r56192) (OptReplay.join certDb 56193 56194 56195 r56193 r56194)))) (OptReplay.join certDb 56195 56202 56209 (OptReplay.join certDb 56195 56198 56202 (OptReplay.join certDb 56195 56196 56198 r56195 (OptReplay.join certDb 56196 56197 56198 r56196 r56197)) (OptReplay.join certDb 56198 56200 56202 (OptReplay.join certDb 56198 56199 56200 r56198 r56199) (OptReplay.join certDb 56200 56201 56202 r56200 r56201))) (OptReplay.join certDb 56202 56205 56209 (OptReplay.join certDb 56202 56203 56205 r56202 (OptReplay.join certDb 56203 56204 56205 r56203 r56204)) (OptReplay.join certDb 56205 56207 56209 (OptReplay.join certDb 56205 56206 56207 r56205 r56206) (OptReplay.join certDb 56207 56208 56209 r56207 r56208))))) (OptReplay.join certDb 56209 56223 56237 (OptReplay.join certDb 56209 56216 56223 (OptReplay.join certDb 56209 56212 56216 (OptReplay.join certDb 56209 56210 56212 r56209 (OptReplay.join certDb 56210 56211 56212 r56210 r56211)) (OptReplay.join certDb 56212 56214 56216 (OptReplay.join certDb 56212 56213 56214 r56212 r56213) (OptReplay.join certDb 56214 56215 56216 r56214 r56215))) (OptReplay.join certDb 56216 56219 56223 (OptReplay.join certDb 56216 56217 56219 r56216 (OptReplay.join certDb 56217 56218 56219 r56217 r56218)) (OptReplay.join certDb 56219 56221 56223 (OptReplay.join certDb 56219 56220 56221 r56219 r56220) (OptReplay.join certDb 56221 56222 56223 r56221 r56222)))) (OptReplay.join certDb 56223 56230 56237 (OptReplay.join certDb 56223 56226 56230 (OptReplay.join certDb 56223 56224 56226 r56223 (OptReplay.join certDb 56224 56225 56226 r56224 r56225)) (OptReplay.join certDb 56226 56228 56230 (OptReplay.join certDb 56226 56227 56228 r56226 r56227) (OptReplay.join certDb 56228 56229 56230 r56228 r56229))) (OptReplay.join certDb 56230 56233 56237 (OptReplay.join certDb 56230 56231 56233 r56230 (OptReplay.join certDb 56231 56232 56233 r56231 r56232)) (OptReplay.join certDb 56233 56235 56237 (OptReplay.join certDb 56233 56234 56235 r56233 r56234) (OptReplay.join certDb 56235 56236 56237 r56235 r56236))))))))))) (OptReplay.join certDb 56237 57117 57997 (OptReplay.join certDb 56237 56677 57117 (OptReplay.join certDb 56237 56457 56677 (OptReplay.join certDb 56237 56347 56457 (OptReplay.join certDb 56237 56292 56347 (OptReplay.join certDb 56237 56264 56292 (OptReplay.join certDb 56237 56250 56264 (OptReplay.join certDb 56237 56243 56250 (OptReplay.join certDb 56237 56240 56243 (OptReplay.join certDb 56237 56238 56240 r56237 (OptReplay.join certDb 56238 56239 56240 r56238 r56239)) (OptReplay.join certDb 56240 56241 56243 r56240 (OptReplay.join certDb 56241 56242 56243 r56241 r56242))) (OptReplay.join certDb 56243 56246 56250 (OptReplay.join certDb 56243 56244 56246 r56243 (OptReplay.join certDb 56244 56245 56246 r56244 r56245)) (OptReplay.join certDb 56246 56248 56250 (OptReplay.join certDb 56246 56247 56248 r56246 r56247) (OptReplay.join certDb 56248 56249 56250 r56248 r56249)))) (OptReplay.join certDb 56250 56257 56264 (OptReplay.join certDb 56250 56253 56257 (OptReplay.join certDb 56250 56251 56253 r56250 (OptReplay.join certDb 56251 56252 56253 r56251 r56252)) (OptReplay.join certDb 56253 56255 56257 (OptReplay.join certDb 56253 56254 56255 r56253 r56254) (OptReplay.join certDb 56255 56256 56257 r56255 r56256))) (OptReplay.join certDb 56257 56260 56264 (OptReplay.join certDb 56257 56258 56260 r56257 (OptReplay.join certDb 56258 56259 56260 r56258 r56259)) (OptReplay.join certDb 56260 56262 56264 (OptReplay.join certDb 56260 56261 56262 r56260 r56261) (OptReplay.join certDb 56262 56263 56264 r56262 r56263))))) (OptReplay.join certDb 56264 56278 56292 (OptReplay.join certDb 56264 56271 56278 (OptReplay.join certDb 56264 56267 56271 (OptReplay.join certDb 56264 56265 56267 r56264 (OptReplay.join certDb 56265 56266 56267 r56265 r56266)) (OptReplay.join certDb 56267 56269 56271 (OptReplay.join certDb 56267 56268 56269 r56267 r56268) (OptReplay.join certDb 56269 56270 56271 r56269 r56270))) (OptReplay.join certDb 56271 56274 56278 (OptReplay.join certDb 56271 56272 56274 r56271 (OptReplay.join certDb 56272 56273 56274 r56272 r56273)) (OptReplay.join certDb 56274 56276 56278 (OptReplay.join certDb 56274 56275 56276 r56274 r56275) (OptReplay.join certDb 56276 56277 56278 r56276 r56277)))) (OptReplay.join certDb 56278 56285 56292 (OptReplay.join certDb 56278 56281 56285 (OptReplay.join certDb 56278 56279 56281 r56278 (OptReplay.join certDb 56279 56280 56281 r56279 r56280)) (OptReplay.join certDb 56281 56283 56285 (OptReplay.join certDb 56281 56282 56283 r56281 r56282) (OptReplay.join certDb 56283 56284 56285 r56283 r56284))) (OptReplay.join certDb 56285 56288 56292 (OptReplay.join certDb 56285 56286 56288 r56285 (OptReplay.join certDb 56286 56287 56288 r56286 r56287)) (OptReplay.join certDb 56288 56290 56292 (OptReplay.join certDb 56288 56289 56290 r56288 r56289) (OptReplay.join certDb 56290 56291 56292 r56290 r56291)))))) (OptReplay.join certDb 56292 56319 56347 (OptReplay.join certDb 56292 56305 56319 (OptReplay.join certDb 56292 56298 56305 (OptReplay.join certDb 56292 56295 56298 (OptReplay.join certDb 56292 56293 56295 r56292 (OptReplay.join certDb 56293 56294 56295 r56293 r56294)) (OptReplay.join certDb 56295 56296 56298 r56295 (OptReplay.join certDb 56296 56297 56298 r56296 r56297))) (OptReplay.join certDb 56298 56301 56305 (OptReplay.join certDb 56298 56299 56301 r56298 (OptReplay.join certDb 56299 56300 56301 r56299 r56300)) (OptReplay.join certDb 56301 56303 56305 (OptReplay.join certDb 56301 56302 56303 r56301 r56302) (OptReplay.join certDb 56303 56304 56305 r56303 r56304)))) (OptReplay.join certDb 56305 56312 56319 (OptReplay.join certDb 56305 56308 56312 (OptReplay.join certDb 56305 56306 56308 r56305 (OptReplay.join certDb 56306 56307 56308 r56306 r56307)) (OptReplay.join certDb 56308 56310 56312 (OptReplay.join certDb 56308 56309 56310 r56308 r56309) (OptReplay.join certDb 56310 56311 56312 r56310 r56311))) (OptReplay.join certDb 56312 56315 56319 (OptReplay.join certDb 56312 56313 56315 r56312 (OptReplay.join certDb 56313 56314 56315 r56313 r56314)) (OptReplay.join certDb 56315 56317 56319 (OptReplay.join certDb 56315 56316 56317 r56315 r56316) (OptReplay.join certDb 56317 56318 56319 r56317 r56318))))) (OptReplay.join certDb 56319 56333 56347 (OptReplay.join certDb 56319 56326 56333 (OptReplay.join certDb 56319 56322 56326 (OptReplay.join certDb 56319 56320 56322 r56319 (OptReplay.join certDb 56320 56321 56322 r56320 r56321)) (OptReplay.join certDb 56322 56324 56326 (OptReplay.join certDb 56322 56323 56324 r56322 r56323) (OptReplay.join certDb 56324 56325 56326 r56324 r56325))) (OptReplay.join certDb 56326 56329 56333 (OptReplay.join certDb 56326 56327 56329 r56326 (OptReplay.join certDb 56327 56328 56329 r56327 r56328)) (OptReplay.join certDb 56329 56331 56333 (OptReplay.join certDb 56329 56330 56331 r56329 r56330) (OptReplay.join certDb 56331 56332 56333 r56331 r56332)))) (OptReplay.join certDb 56333 56340 56347 (OptReplay.join certDb 56333 56336 56340 (OptReplay.join certDb 56333 56334 56336 r56333 (OptReplay.join certDb 56334 56335 56336 r56334 r56335)) (OptReplay.join certDb 56336 56338 56340 (OptReplay.join certDb 56336 56337 56338 r56336 r56337) (OptReplay.join certDb 56338 56339 56340 r56338 r56339))) (OptReplay.join certDb 56340 56343 56347 (OptReplay.join certDb 56340 56341 56343 r56340 (OptReplay.join certDb 56341 56342 56343 r56341 r56342)) (OptReplay.join certDb 56343 56345 56347 (OptReplay.join certDb 56343 56344 56345 r56343 r56344) (OptReplay.join certDb 56345 56346 56347 r56345 r56346))))))) (OptReplay.join certDb 56347 56402 56457 (OptReplay.join certDb 56347 56374 56402 (OptReplay.join certDb 56347 56360 56374 (OptReplay.join certDb 56347 56353 56360 (OptReplay.join certDb 56347 56350 56353 (OptReplay.join certDb 56347 56348 56350 r56347 (OptReplay.join certDb 56348 56349 56350 r56348 r56349)) (OptReplay.join certDb 56350 56351 56353 r56350 (OptReplay.join certDb 56351 56352 56353 r56351 r56352))) (OptReplay.join certDb 56353 56356 56360 (OptReplay.join certDb 56353 56354 56356 r56353 (OptReplay.join certDb 56354 56355 56356 r56354 r56355)) (OptReplay.join certDb 56356 56358 56360 (OptReplay.join certDb 56356 56357 56358 r56356 r56357) (OptReplay.join certDb 56358 56359 56360 r56358 r56359)))) (OptReplay.join certDb 56360 56367 56374 (OptReplay.join certDb 56360 56363 56367 (OptReplay.join certDb 56360 56361 56363 r56360 (OptReplay.join certDb 56361 56362 56363 r56361 r56362)) (OptReplay.join certDb 56363 56365 56367 (OptReplay.join certDb 56363 56364 56365 r56363 r56364) (OptReplay.join certDb 56365 56366 56367 r56365 r56366))) (OptReplay.join certDb 56367 56370 56374 (OptReplay.join certDb 56367 56368 56370 r56367 (OptReplay.join certDb 56368 56369 56370 r56368 r56369)) (OptReplay.join certDb 56370 56372 56374 (OptReplay.join certDb 56370 56371 56372 r56370 r56371) (OptReplay.join certDb 56372 56373 56374 r56372 r56373))))) (OptReplay.join certDb 56374 56388 56402 (OptReplay.join certDb 56374 56381 56388 (OptReplay.join certDb 56374 56377 56381 (OptReplay.join certDb 56374 56375 56377 r56374 (OptReplay.join certDb 56375 56376 56377 r56375 r56376)) (OptReplay.join certDb 56377 56379 56381 (OptReplay.join certDb 56377 56378 56379 r56377 r56378) (OptReplay.join certDb 56379 56380 56381 r56379 r56380))) (OptReplay.join certDb 56381 56384 56388 (OptReplay.join certDb 56381 56382 56384 r56381 (OptReplay.join certDb 56382 56383 56384 r56382 r56383)) (OptReplay.join certDb 56384 56386 56388 (OptReplay.join certDb 56384 56385 56386 r56384 r56385) (OptReplay.join certDb 56386 56387 56388 r56386 r56387)))) (OptReplay.join certDb 56388 56395 56402 (OptReplay.join certDb 56388 56391 56395 (OptReplay.join certDb 56388 56389 56391 r56388 (OptReplay.join certDb 56389 56390 56391 r56389 r56390)) (OptReplay.join certDb 56391 56393 56395 (OptReplay.join certDb 56391 56392 56393 r56391 r56392) (OptReplay.join certDb 56393 56394 56395 r56393 r56394))) (OptReplay.join certDb 56395 56398 56402 (OptReplay.join certDb 56395 56396 56398 r56395 (OptReplay.join certDb 56396 56397 56398 r56396 r56397)) (OptReplay.join certDb 56398 56400 56402 (OptReplay.join certDb 56398 56399 56400 r56398 r56399) (OptReplay.join certDb 56400 56401 56402 r56400 r56401)))))) (OptReplay.join certDb 56402 56429 56457 (OptReplay.join certDb 56402 56415 56429 (OptReplay.join certDb 56402 56408 56415 (OptReplay.join certDb 56402 56405 56408 (OptReplay.join certDb 56402 56403 56405 r56402 (OptReplay.join certDb 56403 56404 56405 r56403 r56404)) (OptReplay.join certDb 56405 56406 56408 r56405 (OptReplay.join certDb 56406 56407 56408 r56406 r56407))) (OptReplay.join certDb 56408 56411 56415 (OptReplay.join certDb 56408 56409 56411 r56408 (OptReplay.join certDb 56409 56410 56411 r56409 r56410)) (OptReplay.join certDb 56411 56413 56415 (OptReplay.join certDb 56411 56412 56413 r56411 r56412) (OptReplay.join certDb 56413 56414 56415 r56413 r56414)))) (OptReplay.join certDb 56415 56422 56429 (OptReplay.join certDb 56415 56418 56422 (OptReplay.join certDb 56415 56416 56418 r56415 (OptReplay.join certDb 56416 56417 56418 r56416 r56417)) (OptReplay.join certDb 56418 56420 56422 (OptReplay.join certDb 56418 56419 56420 r56418 r56419) (OptReplay.join certDb 56420 56421 56422 r56420 r56421))) (OptReplay.join certDb 56422 56425 56429 (OptReplay.join certDb 56422 56423 56425 r56422 (OptReplay.join certDb 56423 56424 56425 r56423 r56424)) (OptReplay.join certDb 56425 56427 56429 (OptReplay.join certDb 56425 56426 56427 r56425 r56426) (OptReplay.join certDb 56427 56428 56429 r56427 r56428))))) (OptReplay.join certDb 56429 56443 56457 (OptReplay.join certDb 56429 56436 56443 (OptReplay.join certDb 56429 56432 56436 (OptReplay.join certDb 56429 56430 56432 r56429 (OptReplay.join certDb 56430 56431 56432 r56430 r56431)) (OptReplay.join certDb 56432 56434 56436 (OptReplay.join certDb 56432 56433 56434 r56432 r56433) (OptReplay.join certDb 56434 56435 56436 r56434 r56435))) (OptReplay.join certDb 56436 56439 56443 (OptReplay.join certDb 56436 56437 56439 r56436 (OptReplay.join certDb 56437 56438 56439 r56437 r56438)) (OptReplay.join certDb 56439 56441 56443 (OptReplay.join certDb 56439 56440 56441 r56439 r56440) (OptReplay.join certDb 56441 56442 56443 r56441 r56442)))) (OptReplay.join certDb 56443 56450 56457 (OptReplay.join certDb 56443 56446 56450 (OptReplay.join certDb 56443 56444 56446 r56443 (OptReplay.join certDb 56444 56445 56446 r56444 r56445)) (OptReplay.join certDb 56446 56448 56450 (OptReplay.join certDb 56446 56447 56448 r56446 r56447) (OptReplay.join certDb 56448 56449 56450 r56448 r56449))) (OptReplay.join certDb 56450 56453 56457 (OptReplay.join certDb 56450 56451 56453 r56450 (OptReplay.join certDb 56451 56452 56453 r56451 r56452)) (OptReplay.join certDb 56453 56455 56457 (OptReplay.join certDb 56453 56454 56455 r56453 r56454) (OptReplay.join certDb 56455 56456 56457 r56455 r56456)))))))) (OptReplay.join certDb 56457 56567 56677 (OptReplay.join certDb 56457 56512 56567 (OptReplay.join certDb 56457 56484 56512 (OptReplay.join certDb 56457 56470 56484 (OptReplay.join certDb 56457 56463 56470 (OptReplay.join certDb 56457 56460 56463 (OptReplay.join certDb 56457 56458 56460 r56457 (OptReplay.join certDb 56458 56459 56460 r56458 r56459)) (OptReplay.join certDb 56460 56461 56463 r56460 (OptReplay.join certDb 56461 56462 56463 r56461 r56462))) (OptReplay.join certDb 56463 56466 56470 (OptReplay.join certDb 56463 56464 56466 r56463 (OptReplay.join certDb 56464 56465 56466 r56464 r56465)) (OptReplay.join certDb 56466 56468 56470 (OptReplay.join certDb 56466 56467 56468 r56466 r56467) (OptReplay.join certDb 56468 56469 56470 r56468 r56469)))) (OptReplay.join certDb 56470 56477 56484 (OptReplay.join certDb 56470 56473 56477 (OptReplay.join certDb 56470 56471 56473 r56470 (OptReplay.join certDb 56471 56472 56473 r56471 r56472)) (OptReplay.join certDb 56473 56475 56477 (OptReplay.join certDb 56473 56474 56475 r56473 r56474) (OptReplay.join certDb 56475 56476 56477 r56475 r56476))) (OptReplay.join certDb 56477 56480 56484 (OptReplay.join certDb 56477 56478 56480 r56477 (OptReplay.join certDb 56478 56479 56480 r56478 r56479)) (OptReplay.join certDb 56480 56482 56484 (OptReplay.join certDb 56480 56481 56482 r56480 r56481) (OptReplay.join certDb 56482 56483 56484 r56482 r56483))))) (OptReplay.join certDb 56484 56498 56512 (OptReplay.join certDb 56484 56491 56498 (OptReplay.join certDb 56484 56487 56491 (OptReplay.join certDb 56484 56485 56487 r56484 (OptReplay.join certDb 56485 56486 56487 r56485 r56486)) (OptReplay.join certDb 56487 56489 56491 (OptReplay.join certDb 56487 56488 56489 r56487 r56488) (OptReplay.join certDb 56489 56490 56491 r56489 r56490))) (OptReplay.join certDb 56491 56494 56498 (OptReplay.join certDb 56491 56492 56494 r56491 (OptReplay.join certDb 56492 56493 56494 r56492 r56493)) (OptReplay.join certDb 56494 56496 56498 (OptReplay.join certDb 56494 56495 56496 r56494 r56495) (OptReplay.join certDb 56496 56497 56498 r56496 r56497)))) (OptReplay.join certDb 56498 56505 56512 (OptReplay.join certDb 56498 56501 56505 (OptReplay.join certDb 56498 56499 56501 r56498 (OptReplay.join certDb 56499 56500 56501 r56499 r56500)) (OptReplay.join certDb 56501 56503 56505 (OptReplay.join certDb 56501 56502 56503 r56501 r56502) (OptReplay.join certDb 56503 56504 56505 r56503 r56504))) (OptReplay.join certDb 56505 56508 56512 (OptReplay.join certDb 56505 56506 56508 r56505 (OptReplay.join certDb 56506 56507 56508 r56506 r56507)) (OptReplay.join certDb 56508 56510 56512 (OptReplay.join certDb 56508 56509 56510 r56508 r56509) (OptReplay.join certDb 56510 56511 56512 r56510 r56511)))))) (OptReplay.join certDb 56512 56539 56567 (OptReplay.join certDb 56512 56525 56539 (OptReplay.join certDb 56512 56518 56525 (OptReplay.join certDb 56512 56515 56518 (OptReplay.join certDb 56512 56513 56515 r56512 (OptReplay.join certDb 56513 56514 56515 r56513 r56514)) (OptReplay.join certDb 56515 56516 56518 r56515 (OptReplay.join certDb 56516 56517 56518 r56516 r56517))) (OptReplay.join certDb 56518 56521 56525 (OptReplay.join certDb 56518 56519 56521 r56518 (OptReplay.join certDb 56519 56520 56521 r56519 r56520)) (OptReplay.join certDb 56521 56523 56525 (OptReplay.join certDb 56521 56522 56523 r56521 r56522) (OptReplay.join certDb 56523 56524 56525 r56523 r56524)))) (OptReplay.join certDb 56525 56532 56539 (OptReplay.join certDb 56525 56528 56532 (OptReplay.join certDb 56525 56526 56528 r56525 (OptReplay.join certDb 56526 56527 56528 r56526 r56527)) (OptReplay.join certDb 56528 56530 56532 (OptReplay.join certDb 56528 56529 56530 r56528 r56529) (OptReplay.join certDb 56530 56531 56532 r56530 r56531))) (OptReplay.join certDb 56532 56535 56539 (OptReplay.join certDb 56532 56533 56535 r56532 (OptReplay.join certDb 56533 56534 56535 r56533 r56534)) (OptReplay.join certDb 56535 56537 56539 (OptReplay.join certDb 56535 56536 56537 r56535 r56536) (OptReplay.join certDb 56537 56538 56539 r56537 r56538))))) (OptReplay.join certDb 56539 56553 56567 (OptReplay.join certDb 56539 56546 56553 (OptReplay.join certDb 56539 56542 56546 (OptReplay.join certDb 56539 56540 56542 r56539 (OptReplay.join certDb 56540 56541 56542 r56540 r56541)) (OptReplay.join certDb 56542 56544 56546 (OptReplay.join certDb 56542 56543 56544 r56542 r56543) (OptReplay.join certDb 56544 56545 56546 r56544 r56545))) (OptReplay.join certDb 56546 56549 56553 (OptReplay.join certDb 56546 56547 56549 r56546 (OptReplay.join certDb 56547 56548 56549 r56547 r56548)) (OptReplay.join certDb 56549 56551 56553 (OptReplay.join certDb 56549 56550 56551 r56549 r56550) (OptReplay.join certDb 56551 56552 56553 r56551 r56552)))) (OptReplay.join certDb 56553 56560 56567 (OptReplay.join certDb 56553 56556 56560 (OptReplay.join certDb 56553 56554 56556 r56553 (OptReplay.join certDb 56554 56555 56556 r56554 r56555)) (OptReplay.join certDb 56556 56558 56560 (OptReplay.join certDb 56556 56557 56558 r56556 r56557) (OptReplay.join certDb 56558 56559 56560 r56558 r56559))) (OptReplay.join certDb 56560 56563 56567 (OptReplay.join certDb 56560 56561 56563 r56560 (OptReplay.join certDb 56561 56562 56563 r56561 r56562)) (OptReplay.join certDb 56563 56565 56567 (OptReplay.join certDb 56563 56564 56565 r56563 r56564) (OptReplay.join certDb 56565 56566 56567 r56565 r56566))))))) (OptReplay.join certDb 56567 56622 56677 (OptReplay.join certDb 56567 56594 56622 (OptReplay.join certDb 56567 56580 56594 (OptReplay.join certDb 56567 56573 56580 (OptReplay.join certDb 56567 56570 56573 (OptReplay.join certDb 56567 56568 56570 r56567 (OptReplay.join certDb 56568 56569 56570 r56568 r56569)) (OptReplay.join certDb 56570 56571 56573 r56570 (OptReplay.join certDb 56571 56572 56573 r56571 r56572))) (OptReplay.join certDb 56573 56576 56580 (OptReplay.join certDb 56573 56574 56576 r56573 (OptReplay.join certDb 56574 56575 56576 r56574 r56575)) (OptReplay.join certDb 56576 56578 56580 (OptReplay.join certDb 56576 56577 56578 r56576 r56577) (OptReplay.join certDb 56578 56579 56580 r56578 r56579)))) (OptReplay.join certDb 56580 56587 56594 (OptReplay.join certDb 56580 56583 56587 (OptReplay.join certDb 56580 56581 56583 r56580 (OptReplay.join certDb 56581 56582 56583 r56581 r56582)) (OptReplay.join certDb 56583 56585 56587 (OptReplay.join certDb 56583 56584 56585 r56583 r56584) (OptReplay.join certDb 56585 56586 56587 r56585 r56586))) (OptReplay.join certDb 56587 56590 56594 (OptReplay.join certDb 56587 56588 56590 r56587 (OptReplay.join certDb 56588 56589 56590 r56588 r56589)) (OptReplay.join certDb 56590 56592 56594 (OptReplay.join certDb 56590 56591 56592 r56590 r56591) (OptReplay.join certDb 56592 56593 56594 r56592 r56593))))) (OptReplay.join certDb 56594 56608 56622 (OptReplay.join certDb 56594 56601 56608 (OptReplay.join certDb 56594 56597 56601 (OptReplay.join certDb 56594 56595 56597 r56594 (OptReplay.join certDb 56595 56596 56597 r56595 r56596)) (OptReplay.join certDb 56597 56599 56601 (OptReplay.join certDb 56597 56598 56599 r56597 r56598) (OptReplay.join certDb 56599 56600 56601 r56599 r56600))) (OptReplay.join certDb 56601 56604 56608 (OptReplay.join certDb 56601 56602 56604 r56601 (OptReplay.join certDb 56602 56603 56604 r56602 r56603)) (OptReplay.join certDb 56604 56606 56608 (OptReplay.join certDb 56604 56605 56606 r56604 r56605) (OptReplay.join certDb 56606 56607 56608 r56606 r56607)))) (OptReplay.join certDb 56608 56615 56622 (OptReplay.join certDb 56608 56611 56615 (OptReplay.join certDb 56608 56609 56611 r56608 (OptReplay.join certDb 56609 56610 56611 r56609 r56610)) (OptReplay.join certDb 56611 56613 56615 (OptReplay.join certDb 56611 56612 56613 r56611 r56612) (OptReplay.join certDb 56613 56614 56615 r56613 r56614))) (OptReplay.join certDb 56615 56618 56622 (OptReplay.join certDb 56615 56616 56618 r56615 (OptReplay.join certDb 56616 56617 56618 r56616 r56617)) (OptReplay.join certDb 56618 56620 56622 (OptReplay.join certDb 56618 56619 56620 r56618 r56619) (OptReplay.join certDb 56620 56621 56622 r56620 r56621)))))) (OptReplay.join certDb 56622 56649 56677 (OptReplay.join certDb 56622 56635 56649 (OptReplay.join certDb 56622 56628 56635 (OptReplay.join certDb 56622 56625 56628 (OptReplay.join certDb 56622 56623 56625 r56622 (OptReplay.join certDb 56623 56624 56625 r56623 r56624)) (OptReplay.join certDb 56625 56626 56628 r56625 (OptReplay.join certDb 56626 56627 56628 r56626 r56627))) (OptReplay.join certDb 56628 56631 56635 (OptReplay.join certDb 56628 56629 56631 r56628 (OptReplay.join certDb 56629 56630 56631 r56629 r56630)) (OptReplay.join certDb 56631 56633 56635 (OptReplay.join certDb 56631 56632 56633 r56631 r56632) (OptReplay.join certDb 56633 56634 56635 r56633 r56634)))) (OptReplay.join certDb 56635 56642 56649 (OptReplay.join certDb 56635 56638 56642 (OptReplay.join certDb 56635 56636 56638 r56635 (OptReplay.join certDb 56636 56637 56638 r56636 r56637)) (OptReplay.join certDb 56638 56640 56642 (OptReplay.join certDb 56638 56639 56640 r56638 r56639) (OptReplay.join certDb 56640 56641 56642 r56640 r56641))) (OptReplay.join certDb 56642 56645 56649 (OptReplay.join certDb 56642 56643 56645 r56642 (OptReplay.join certDb 56643 56644 56645 r56643 r56644)) (OptReplay.join certDb 56645 56647 56649 (OptReplay.join certDb 56645 56646 56647 r56645 r56646) (OptReplay.join certDb 56647 56648 56649 r56647 r56648))))) (OptReplay.join certDb 56649 56663 56677 (OptReplay.join certDb 56649 56656 56663 (OptReplay.join certDb 56649 56652 56656 (OptReplay.join certDb 56649 56650 56652 r56649 (OptReplay.join certDb 56650 56651 56652 r56650 r56651)) (OptReplay.join certDb 56652 56654 56656 (OptReplay.join certDb 56652 56653 56654 r56652 r56653) (OptReplay.join certDb 56654 56655 56656 r56654 r56655))) (OptReplay.join certDb 56656 56659 56663 (OptReplay.join certDb 56656 56657 56659 r56656 (OptReplay.join certDb 56657 56658 56659 r56657 r56658)) (OptReplay.join certDb 56659 56661 56663 (OptReplay.join certDb 56659 56660 56661 r56659 r56660) (OptReplay.join certDb 56661 56662 56663 r56661 r56662)))) (OptReplay.join certDb 56663 56670 56677 (OptReplay.join certDb 56663 56666 56670 (OptReplay.join certDb 56663 56664 56666 r56663 (OptReplay.join certDb 56664 56665 56666 r56664 r56665)) (OptReplay.join certDb 56666 56668 56670 (OptReplay.join certDb 56666 56667 56668 r56666 r56667) (OptReplay.join certDb 56668 56669 56670 r56668 r56669))) (OptReplay.join certDb 56670 56673 56677 (OptReplay.join certDb 56670 56671 56673 r56670 (OptReplay.join certDb 56671 56672 56673 r56671 r56672)) (OptReplay.join certDb 56673 56675 56677 (OptReplay.join certDb 56673 56674 56675 r56673 r56674) (OptReplay.join certDb 56675 56676 56677 r56675 r56676))))))))) (OptReplay.join certDb 56677 56897 57117 (OptReplay.join certDb 56677 56787 56897 (OptReplay.join certDb 56677 56732 56787 (OptReplay.join certDb 56677 56704 56732 (OptReplay.join certDb 56677 56690 56704 (OptReplay.join certDb 56677 56683 56690 (OptReplay.join certDb 56677 56680 56683 (OptReplay.join certDb 56677 56678 56680 r56677 (OptReplay.join certDb 56678 56679 56680 r56678 r56679)) (OptReplay.join certDb 56680 56681 56683 r56680 (OptReplay.join certDb 56681 56682 56683 r56681 r56682))) (OptReplay.join certDb 56683 56686 56690 (OptReplay.join certDb 56683 56684 56686 r56683 (OptReplay.join certDb 56684 56685 56686 r56684 r56685)) (OptReplay.join certDb 56686 56688 56690 (OptReplay.join certDb 56686 56687 56688 r56686 r56687) (OptReplay.join certDb 56688 56689 56690 r56688 r56689)))) (OptReplay.join certDb 56690 56697 56704 (OptReplay.join certDb 56690 56693 56697 (OptReplay.join certDb 56690 56691 56693 r56690 (OptReplay.join certDb 56691 56692 56693 r56691 r56692)) (OptReplay.join certDb 56693 56695 56697 (OptReplay.join certDb 56693 56694 56695 r56693 r56694) (OptReplay.join certDb 56695 56696 56697 r56695 r56696))) (OptReplay.join certDb 56697 56700 56704 (OptReplay.join certDb 56697 56698 56700 r56697 (OptReplay.join certDb 56698 56699 56700 r56698 r56699)) (OptReplay.join certDb 56700 56702 56704 (OptReplay.join certDb 56700 56701 56702 r56700 r56701) (OptReplay.join certDb 56702 56703 56704 r56702 r56703))))) (OptReplay.join certDb 56704 56718 56732 (OptReplay.join certDb 56704 56711 56718 (OptReplay.join certDb 56704 56707 56711 (OptReplay.join certDb 56704 56705 56707 r56704 (OptReplay.join certDb 56705 56706 56707 r56705 r56706)) (OptReplay.join certDb 56707 56709 56711 (OptReplay.join certDb 56707 56708 56709 r56707 r56708) (OptReplay.join certDb 56709 56710 56711 r56709 r56710))) (OptReplay.join certDb 56711 56714 56718 (OptReplay.join certDb 56711 56712 56714 r56711 (OptReplay.join certDb 56712 56713 56714 r56712 r56713)) (OptReplay.join certDb 56714 56716 56718 (OptReplay.join certDb 56714 56715 56716 r56714 r56715) (OptReplay.join certDb 56716 56717 56718 r56716 r56717)))) (OptReplay.join certDb 56718 56725 56732 (OptReplay.join certDb 56718 56721 56725 (OptReplay.join certDb 56718 56719 56721 r56718 (OptReplay.join certDb 56719 56720 56721 r56719 r56720)) (OptReplay.join certDb 56721 56723 56725 (OptReplay.join certDb 56721 56722 56723 r56721 r56722) (OptReplay.join certDb 56723 56724 56725 r56723 r56724))) (OptReplay.join certDb 56725 56728 56732 (OptReplay.join certDb 56725 56726 56728 r56725 (OptReplay.join certDb 56726 56727 56728 r56726 r56727)) (OptReplay.join certDb 56728 56730 56732 (OptReplay.join certDb 56728 56729 56730 r56728 r56729) (OptReplay.join certDb 56730 56731 56732 r56730 r56731)))))) (OptReplay.join certDb 56732 56759 56787 (OptReplay.join certDb 56732 56745 56759 (OptReplay.join certDb 56732 56738 56745 (OptReplay.join certDb 56732 56735 56738 (OptReplay.join certDb 56732 56733 56735 r56732 (OptReplay.join certDb 56733 56734 56735 r56733 r56734)) (OptReplay.join certDb 56735 56736 56738 r56735 (OptReplay.join certDb 56736 56737 56738 r56736 r56737))) (OptReplay.join certDb 56738 56741 56745 (OptReplay.join certDb 56738 56739 56741 r56738 (OptReplay.join certDb 56739 56740 56741 r56739 r56740)) (OptReplay.join certDb 56741 56743 56745 (OptReplay.join certDb 56741 56742 56743 r56741 r56742) (OptReplay.join certDb 56743 56744 56745 r56743 r56744)))) (OptReplay.join certDb 56745 56752 56759 (OptReplay.join certDb 56745 56748 56752 (OptReplay.join certDb 56745 56746 56748 r56745 (OptReplay.join certDb 56746 56747 56748 r56746 r56747)) (OptReplay.join certDb 56748 56750 56752 (OptReplay.join certDb 56748 56749 56750 r56748 r56749) (OptReplay.join certDb 56750 56751 56752 r56750 r56751))) (OptReplay.join certDb 56752 56755 56759 (OptReplay.join certDb 56752 56753 56755 r56752 (OptReplay.join certDb 56753 56754 56755 r56753 r56754)) (OptReplay.join certDb 56755 56757 56759 (OptReplay.join certDb 56755 56756 56757 r56755 r56756) (OptReplay.join certDb 56757 56758 56759 r56757 r56758))))) (OptReplay.join certDb 56759 56773 56787 (OptReplay.join certDb 56759 56766 56773 (OptReplay.join certDb 56759 56762 56766 (OptReplay.join certDb 56759 56760 56762 r56759 (OptReplay.join certDb 56760 56761 56762 r56760 r56761)) (OptReplay.join certDb 56762 56764 56766 (OptReplay.join certDb 56762 56763 56764 r56762 r56763) (OptReplay.join certDb 56764 56765 56766 r56764 r56765))) (OptReplay.join certDb 56766 56769 56773 (OptReplay.join certDb 56766 56767 56769 r56766 (OptReplay.join certDb 56767 56768 56769 r56767 r56768)) (OptReplay.join certDb 56769 56771 56773 (OptReplay.join certDb 56769 56770 56771 r56769 r56770) (OptReplay.join certDb 56771 56772 56773 r56771 r56772)))) (OptReplay.join certDb 56773 56780 56787 (OptReplay.join certDb 56773 56776 56780 (OptReplay.join certDb 56773 56774 56776 r56773 (OptReplay.join certDb 56774 56775 56776 r56774 r56775)) (OptReplay.join certDb 56776 56778 56780 (OptReplay.join certDb 56776 56777 56778 r56776 r56777) (OptReplay.join certDb 56778 56779 56780 r56778 r56779))) (OptReplay.join certDb 56780 56783 56787 (OptReplay.join certDb 56780 56781 56783 r56780 (OptReplay.join certDb 56781 56782 56783 r56781 r56782)) (OptReplay.join certDb 56783 56785 56787 (OptReplay.join certDb 56783 56784 56785 r56783 r56784) (OptReplay.join certDb 56785 56786 56787 r56785 r56786))))))) (OptReplay.join certDb 56787 56842 56897 (OptReplay.join certDb 56787 56814 56842 (OptReplay.join certDb 56787 56800 56814 (OptReplay.join certDb 56787 56793 56800 (OptReplay.join certDb 56787 56790 56793 (OptReplay.join certDb 56787 56788 56790 r56787 (OptReplay.join certDb 56788 56789 56790 r56788 r56789)) (OptReplay.join certDb 56790 56791 56793 r56790 (OptReplay.join certDb 56791 56792 56793 r56791 r56792))) (OptReplay.join certDb 56793 56796 56800 (OptReplay.join certDb 56793 56794 56796 r56793 (OptReplay.join certDb 56794 56795 56796 r56794 r56795)) (OptReplay.join certDb 56796 56798 56800 (OptReplay.join certDb 56796 56797 56798 r56796 r56797) (OptReplay.join certDb 56798 56799 56800 r56798 r56799)))) (OptReplay.join certDb 56800 56807 56814 (OptReplay.join certDb 56800 56803 56807 (OptReplay.join certDb 56800 56801 56803 r56800 (OptReplay.join certDb 56801 56802 56803 r56801 r56802)) (OptReplay.join certDb 56803 56805 56807 (OptReplay.join certDb 56803 56804 56805 r56803 r56804) (OptReplay.join certDb 56805 56806 56807 r56805 r56806))) (OptReplay.join certDb 56807 56810 56814 (OptReplay.join certDb 56807 56808 56810 r56807 (OptReplay.join certDb 56808 56809 56810 r56808 r56809)) (OptReplay.join certDb 56810 56812 56814 (OptReplay.join certDb 56810 56811 56812 r56810 r56811) (OptReplay.join certDb 56812 56813 56814 r56812 r56813))))) (OptReplay.join certDb 56814 56828 56842 (OptReplay.join certDb 56814 56821 56828 (OptReplay.join certDb 56814 56817 56821 (OptReplay.join certDb 56814 56815 56817 r56814 (OptReplay.join certDb 56815 56816 56817 r56815 r56816)) (OptReplay.join certDb 56817 56819 56821 (OptReplay.join certDb 56817 56818 56819 r56817 r56818) (OptReplay.join certDb 56819 56820 56821 r56819 r56820))) (OptReplay.join certDb 56821 56824 56828 (OptReplay.join certDb 56821 56822 56824 r56821 (OptReplay.join certDb 56822 56823 56824 r56822 r56823)) (OptReplay.join certDb 56824 56826 56828 (OptReplay.join certDb 56824 56825 56826 r56824 r56825) (OptReplay.join certDb 56826 56827 56828 r56826 r56827)))) (OptReplay.join certDb 56828 56835 56842 (OptReplay.join certDb 56828 56831 56835 (OptReplay.join certDb 56828 56829 56831 r56828 (OptReplay.join certDb 56829 56830 56831 r56829 r56830)) (OptReplay.join certDb 56831 56833 56835 (OptReplay.join certDb 56831 56832 56833 r56831 r56832) (OptReplay.join certDb 56833 56834 56835 r56833 r56834))) (OptReplay.join certDb 56835 56838 56842 (OptReplay.join certDb 56835 56836 56838 r56835 (OptReplay.join certDb 56836 56837 56838 r56836 r56837)) (OptReplay.join certDb 56838 56840 56842 (OptReplay.join certDb 56838 56839 56840 r56838 r56839) (OptReplay.join certDb 56840 56841 56842 r56840 r56841)))))) (OptReplay.join certDb 56842 56869 56897 (OptReplay.join certDb 56842 56855 56869 (OptReplay.join certDb 56842 56848 56855 (OptReplay.join certDb 56842 56845 56848 (OptReplay.join certDb 56842 56843 56845 r56842 (OptReplay.join certDb 56843 56844 56845 r56843 r56844)) (OptReplay.join certDb 56845 56846 56848 r56845 (OptReplay.join certDb 56846 56847 56848 r56846 r56847))) (OptReplay.join certDb 56848 56851 56855 (OptReplay.join certDb 56848 56849 56851 r56848 (OptReplay.join certDb 56849 56850 56851 r56849 r56850)) (OptReplay.join certDb 56851 56853 56855 (OptReplay.join certDb 56851 56852 56853 r56851 r56852) (OptReplay.join certDb 56853 56854 56855 r56853 r56854)))) (OptReplay.join certDb 56855 56862 56869 (OptReplay.join certDb 56855 56858 56862 (OptReplay.join certDb 56855 56856 56858 r56855 (OptReplay.join certDb 56856 56857 56858 r56856 r56857)) (OptReplay.join certDb 56858 56860 56862 (OptReplay.join certDb 56858 56859 56860 r56858 r56859) (OptReplay.join certDb 56860 56861 56862 r56860 r56861))) (OptReplay.join certDb 56862 56865 56869 (OptReplay.join certDb 56862 56863 56865 r56862 (OptReplay.join certDb 56863 56864 56865 r56863 r56864)) (OptReplay.join certDb 56865 56867 56869 (OptReplay.join certDb 56865 56866 56867 r56865 r56866) (OptReplay.join certDb 56867 56868 56869 r56867 r56868))))) (OptReplay.join certDb 56869 56883 56897 (OptReplay.join certDb 56869 56876 56883 (OptReplay.join certDb 56869 56872 56876 (OptReplay.join certDb 56869 56870 56872 r56869 (OptReplay.join certDb 56870 56871 56872 r56870 r56871)) (OptReplay.join certDb 56872 56874 56876 (OptReplay.join certDb 56872 56873 56874 r56872 r56873) (OptReplay.join certDb 56874 56875 56876 r56874 r56875))) (OptReplay.join certDb 56876 56879 56883 (OptReplay.join certDb 56876 56877 56879 r56876 (OptReplay.join certDb 56877 56878 56879 r56877 r56878)) (OptReplay.join certDb 56879 56881 56883 (OptReplay.join certDb 56879 56880 56881 r56879 r56880) (OptReplay.join certDb 56881 56882 56883 r56881 r56882)))) (OptReplay.join certDb 56883 56890 56897 (OptReplay.join certDb 56883 56886 56890 (OptReplay.join certDb 56883 56884 56886 r56883 (OptReplay.join certDb 56884 56885 56886 r56884 r56885)) (OptReplay.join certDb 56886 56888 56890 (OptReplay.join certDb 56886 56887 56888 r56886 r56887) (OptReplay.join certDb 56888 56889 56890 r56888 r56889))) (OptReplay.join certDb 56890 56893 56897 (OptReplay.join certDb 56890 56891 56893 r56890 (OptReplay.join certDb 56891 56892 56893 r56891 r56892)) (OptReplay.join certDb 56893 56895 56897 (OptReplay.join certDb 56893 56894 56895 r56893 r56894) (OptReplay.join certDb 56895 56896 56897 r56895 r56896)))))))) (OptReplay.join certDb 56897 57007 57117 (OptReplay.join certDb 56897 56952 57007 (OptReplay.join certDb 56897 56924 56952 (OptReplay.join certDb 56897 56910 56924 (OptReplay.join certDb 56897 56903 56910 (OptReplay.join certDb 56897 56900 56903 (OptReplay.join certDb 56897 56898 56900 r56897 (OptReplay.join certDb 56898 56899 56900 r56898 r56899)) (OptReplay.join certDb 56900 56901 56903 r56900 (OptReplay.join certDb 56901 56902 56903 r56901 r56902))) (OptReplay.join certDb 56903 56906 56910 (OptReplay.join certDb 56903 56904 56906 r56903 (OptReplay.join certDb 56904 56905 56906 r56904 r56905)) (OptReplay.join certDb 56906 56908 56910 (OptReplay.join certDb 56906 56907 56908 r56906 r56907) (OptReplay.join certDb 56908 56909 56910 r56908 r56909)))) (OptReplay.join certDb 56910 56917 56924 (OptReplay.join certDb 56910 56913 56917 (OptReplay.join certDb 56910 56911 56913 r56910 (OptReplay.join certDb 56911 56912 56913 r56911 r56912)) (OptReplay.join certDb 56913 56915 56917 (OptReplay.join certDb 56913 56914 56915 r56913 r56914) (OptReplay.join certDb 56915 56916 56917 r56915 r56916))) (OptReplay.join certDb 56917 56920 56924 (OptReplay.join certDb 56917 56918 56920 r56917 (OptReplay.join certDb 56918 56919 56920 r56918 r56919)) (OptReplay.join certDb 56920 56922 56924 (OptReplay.join certDb 56920 56921 56922 r56920 r56921) (OptReplay.join certDb 56922 56923 56924 r56922 r56923))))) (OptReplay.join certDb 56924 56938 56952 (OptReplay.join certDb 56924 56931 56938 (OptReplay.join certDb 56924 56927 56931 (OptReplay.join certDb 56924 56925 56927 r56924 (OptReplay.join certDb 56925 56926 56927 r56925 r56926)) (OptReplay.join certDb 56927 56929 56931 (OptReplay.join certDb 56927 56928 56929 r56927 r56928) (OptReplay.join certDb 56929 56930 56931 r56929 r56930))) (OptReplay.join certDb 56931 56934 56938 (OptReplay.join certDb 56931 56932 56934 r56931 (OptReplay.join certDb 56932 56933 56934 r56932 r56933)) (OptReplay.join certDb 56934 56936 56938 (OptReplay.join certDb 56934 56935 56936 r56934 r56935) (OptReplay.join certDb 56936 56937 56938 r56936 r56937)))) (OptReplay.join certDb 56938 56945 56952 (OptReplay.join certDb 56938 56941 56945 (OptReplay.join certDb 56938 56939 56941 r56938 (OptReplay.join certDb 56939 56940 56941 r56939 r56940)) (OptReplay.join certDb 56941 56943 56945 (OptReplay.join certDb 56941 56942 56943 r56941 r56942) (OptReplay.join certDb 56943 56944 56945 r56943 r56944))) (OptReplay.join certDb 56945 56948 56952 (OptReplay.join certDb 56945 56946 56948 r56945 (OptReplay.join certDb 56946 56947 56948 r56946 r56947)) (OptReplay.join certDb 56948 56950 56952 (OptReplay.join certDb 56948 56949 56950 r56948 r56949) (OptReplay.join certDb 56950 56951 56952 r56950 r56951)))))) (OptReplay.join certDb 56952 56979 57007 (OptReplay.join certDb 56952 56965 56979 (OptReplay.join certDb 56952 56958 56965 (OptReplay.join certDb 56952 56955 56958 (OptReplay.join certDb 56952 56953 56955 r56952 (OptReplay.join certDb 56953 56954 56955 r56953 r56954)) (OptReplay.join certDb 56955 56956 56958 r56955 (OptReplay.join certDb 56956 56957 56958 r56956 r56957))) (OptReplay.join certDb 56958 56961 56965 (OptReplay.join certDb 56958 56959 56961 r56958 (OptReplay.join certDb 56959 56960 56961 r56959 r56960)) (OptReplay.join certDb 56961 56963 56965 (OptReplay.join certDb 56961 56962 56963 r56961 r56962) (OptReplay.join certDb 56963 56964 56965 r56963 r56964)))) (OptReplay.join certDb 56965 56972 56979 (OptReplay.join certDb 56965 56968 56972 (OptReplay.join certDb 56965 56966 56968 r56965 (OptReplay.join certDb 56966 56967 56968 r56966 r56967)) (OptReplay.join certDb 56968 56970 56972 (OptReplay.join certDb 56968 56969 56970 r56968 r56969) (OptReplay.join certDb 56970 56971 56972 r56970 r56971))) (OptReplay.join certDb 56972 56975 56979 (OptReplay.join certDb 56972 56973 56975 r56972 (OptReplay.join certDb 56973 56974 56975 r56973 r56974)) (OptReplay.join certDb 56975 56977 56979 (OptReplay.join certDb 56975 56976 56977 r56975 r56976) (OptReplay.join certDb 56977 56978 56979 r56977 r56978))))) (OptReplay.join certDb 56979 56993 57007 (OptReplay.join certDb 56979 56986 56993 (OptReplay.join certDb 56979 56982 56986 (OptReplay.join certDb 56979 56980 56982 r56979 (OptReplay.join certDb 56980 56981 56982 r56980 r56981)) (OptReplay.join certDb 56982 56984 56986 (OptReplay.join certDb 56982 56983 56984 r56982 r56983) (OptReplay.join certDb 56984 56985 56986 r56984 r56985))) (OptReplay.join certDb 56986 56989 56993 (OptReplay.join certDb 56986 56987 56989 r56986 (OptReplay.join certDb 56987 56988 56989 r56987 r56988)) (OptReplay.join certDb 56989 56991 56993 (OptReplay.join certDb 56989 56990 56991 r56989 r56990) (OptReplay.join certDb 56991 56992 56993 r56991 r56992)))) (OptReplay.join certDb 56993 57000 57007 (OptReplay.join certDb 56993 56996 57000 (OptReplay.join certDb 56993 56994 56996 r56993 (OptReplay.join certDb 56994 56995 56996 r56994 r56995)) (OptReplay.join certDb 56996 56998 57000 (OptReplay.join certDb 56996 56997 56998 r56996 r56997) (OptReplay.join certDb 56998 56999 57000 r56998 r56999))) (OptReplay.join certDb 57000 57003 57007 (OptReplay.join certDb 57000 57001 57003 r57000 (OptReplay.join certDb 57001 57002 57003 r57001 r57002)) (OptReplay.join certDb 57003 57005 57007 (OptReplay.join certDb 57003 57004 57005 r57003 r57004) (OptReplay.join certDb 57005 57006 57007 r57005 r57006))))))) (OptReplay.join certDb 57007 57062 57117 (OptReplay.join certDb 57007 57034 57062 (OptReplay.join certDb 57007 57020 57034 (OptReplay.join certDb 57007 57013 57020 (OptReplay.join certDb 57007 57010 57013 (OptReplay.join certDb 57007 57008 57010 r57007 (OptReplay.join certDb 57008 57009 57010 r57008 r57009)) (OptReplay.join certDb 57010 57011 57013 r57010 (OptReplay.join certDb 57011 57012 57013 r57011 r57012))) (OptReplay.join certDb 57013 57016 57020 (OptReplay.join certDb 57013 57014 57016 r57013 (OptReplay.join certDb 57014 57015 57016 r57014 r57015)) (OptReplay.join certDb 57016 57018 57020 (OptReplay.join certDb 57016 57017 57018 r57016 r57017) (OptReplay.join certDb 57018 57019 57020 r57018 r57019)))) (OptReplay.join certDb 57020 57027 57034 (OptReplay.join certDb 57020 57023 57027 (OptReplay.join certDb 57020 57021 57023 r57020 (OptReplay.join certDb 57021 57022 57023 r57021 r57022)) (OptReplay.join certDb 57023 57025 57027 (OptReplay.join certDb 57023 57024 57025 r57023 r57024) (OptReplay.join certDb 57025 57026 57027 r57025 r57026))) (OptReplay.join certDb 57027 57030 57034 (OptReplay.join certDb 57027 57028 57030 r57027 (OptReplay.join certDb 57028 57029 57030 r57028 r57029)) (OptReplay.join certDb 57030 57032 57034 (OptReplay.join certDb 57030 57031 57032 r57030 r57031) (OptReplay.join certDb 57032 57033 57034 r57032 r57033))))) (OptReplay.join certDb 57034 57048 57062 (OptReplay.join certDb 57034 57041 57048 (OptReplay.join certDb 57034 57037 57041 (OptReplay.join certDb 57034 57035 57037 r57034 (OptReplay.join certDb 57035 57036 57037 r57035 r57036)) (OptReplay.join certDb 57037 57039 57041 (OptReplay.join certDb 57037 57038 57039 r57037 r57038) (OptReplay.join certDb 57039 57040 57041 r57039 r57040))) (OptReplay.join certDb 57041 57044 57048 (OptReplay.join certDb 57041 57042 57044 r57041 (OptReplay.join certDb 57042 57043 57044 r57042 r57043)) (OptReplay.join certDb 57044 57046 57048 (OptReplay.join certDb 57044 57045 57046 r57044 r57045) (OptReplay.join certDb 57046 57047 57048 r57046 r57047)))) (OptReplay.join certDb 57048 57055 57062 (OptReplay.join certDb 57048 57051 57055 (OptReplay.join certDb 57048 57049 57051 r57048 (OptReplay.join certDb 57049 57050 57051 r57049 r57050)) (OptReplay.join certDb 57051 57053 57055 (OptReplay.join certDb 57051 57052 57053 r57051 r57052) (OptReplay.join certDb 57053 57054 57055 r57053 r57054))) (OptReplay.join certDb 57055 57058 57062 (OptReplay.join certDb 57055 57056 57058 r57055 (OptReplay.join certDb 57056 57057 57058 r57056 r57057)) (OptReplay.join certDb 57058 57060 57062 (OptReplay.join certDb 57058 57059 57060 r57058 r57059) (OptReplay.join certDb 57060 57061 57062 r57060 r57061)))))) (OptReplay.join certDb 57062 57089 57117 (OptReplay.join certDb 57062 57075 57089 (OptReplay.join certDb 57062 57068 57075 (OptReplay.join certDb 57062 57065 57068 (OptReplay.join certDb 57062 57063 57065 r57062 (OptReplay.join certDb 57063 57064 57065 r57063 r57064)) (OptReplay.join certDb 57065 57066 57068 r57065 (OptReplay.join certDb 57066 57067 57068 r57066 r57067))) (OptReplay.join certDb 57068 57071 57075 (OptReplay.join certDb 57068 57069 57071 r57068 (OptReplay.join certDb 57069 57070 57071 r57069 r57070)) (OptReplay.join certDb 57071 57073 57075 (OptReplay.join certDb 57071 57072 57073 r57071 r57072) (OptReplay.join certDb 57073 57074 57075 r57073 r57074)))) (OptReplay.join certDb 57075 57082 57089 (OptReplay.join certDb 57075 57078 57082 (OptReplay.join certDb 57075 57076 57078 r57075 (OptReplay.join certDb 57076 57077 57078 r57076 r57077)) (OptReplay.join certDb 57078 57080 57082 (OptReplay.join certDb 57078 57079 57080 r57078 r57079) (OptReplay.join certDb 57080 57081 57082 r57080 r57081))) (OptReplay.join certDb 57082 57085 57089 (OptReplay.join certDb 57082 57083 57085 r57082 (OptReplay.join certDb 57083 57084 57085 r57083 r57084)) (OptReplay.join certDb 57085 57087 57089 (OptReplay.join certDb 57085 57086 57087 r57085 r57086) (OptReplay.join certDb 57087 57088 57089 r57087 r57088))))) (OptReplay.join certDb 57089 57103 57117 (OptReplay.join certDb 57089 57096 57103 (OptReplay.join certDb 57089 57092 57096 (OptReplay.join certDb 57089 57090 57092 r57089 (OptReplay.join certDb 57090 57091 57092 r57090 r57091)) (OptReplay.join certDb 57092 57094 57096 (OptReplay.join certDb 57092 57093 57094 r57092 r57093) (OptReplay.join certDb 57094 57095 57096 r57094 r57095))) (OptReplay.join certDb 57096 57099 57103 (OptReplay.join certDb 57096 57097 57099 r57096 (OptReplay.join certDb 57097 57098 57099 r57097 r57098)) (OptReplay.join certDb 57099 57101 57103 (OptReplay.join certDb 57099 57100 57101 r57099 r57100) (OptReplay.join certDb 57101 57102 57103 r57101 r57102)))) (OptReplay.join certDb 57103 57110 57117 (OptReplay.join certDb 57103 57106 57110 (OptReplay.join certDb 57103 57104 57106 r57103 (OptReplay.join certDb 57104 57105 57106 r57104 r57105)) (OptReplay.join certDb 57106 57108 57110 (OptReplay.join certDb 57106 57107 57108 r57106 r57107) (OptReplay.join certDb 57108 57109 57110 r57108 r57109))) (OptReplay.join certDb 57110 57113 57117 (OptReplay.join certDb 57110 57111 57113 r57110 (OptReplay.join certDb 57111 57112 57113 r57111 r57112)) (OptReplay.join certDb 57113 57115 57117 (OptReplay.join certDb 57113 57114 57115 r57113 r57114) (OptReplay.join certDb 57115 57116 57117 r57115 r57116)))))))))) (OptReplay.join certDb 57117 57557 57997 (OptReplay.join certDb 57117 57337 57557 (OptReplay.join certDb 57117 57227 57337 (OptReplay.join certDb 57117 57172 57227 (OptReplay.join certDb 57117 57144 57172 (OptReplay.join certDb 57117 57130 57144 (OptReplay.join certDb 57117 57123 57130 (OptReplay.join certDb 57117 57120 57123 (OptReplay.join certDb 57117 57118 57120 r57117 (OptReplay.join certDb 57118 57119 57120 r57118 r57119)) (OptReplay.join certDb 57120 57121 57123 r57120 (OptReplay.join certDb 57121 57122 57123 r57121 r57122))) (OptReplay.join certDb 57123 57126 57130 (OptReplay.join certDb 57123 57124 57126 r57123 (OptReplay.join certDb 57124 57125 57126 r57124 r57125)) (OptReplay.join certDb 57126 57128 57130 (OptReplay.join certDb 57126 57127 57128 r57126 r57127) (OptReplay.join certDb 57128 57129 57130 r57128 r57129)))) (OptReplay.join certDb 57130 57137 57144 (OptReplay.join certDb 57130 57133 57137 (OptReplay.join certDb 57130 57131 57133 r57130 (OptReplay.join certDb 57131 57132 57133 r57131 r57132)) (OptReplay.join certDb 57133 57135 57137 (OptReplay.join certDb 57133 57134 57135 r57133 r57134) (OptReplay.join certDb 57135 57136 57137 r57135 r57136))) (OptReplay.join certDb 57137 57140 57144 (OptReplay.join certDb 57137 57138 57140 r57137 (OptReplay.join certDb 57138 57139 57140 r57138 r57139)) (OptReplay.join certDb 57140 57142 57144 (OptReplay.join certDb 57140 57141 57142 r57140 r57141) (OptReplay.join certDb 57142 57143 57144 r57142 r57143))))) (OptReplay.join certDb 57144 57158 57172 (OptReplay.join certDb 57144 57151 57158 (OptReplay.join certDb 57144 57147 57151 (OptReplay.join certDb 57144 57145 57147 r57144 (OptReplay.join certDb 57145 57146 57147 r57145 r57146)) (OptReplay.join certDb 57147 57149 57151 (OptReplay.join certDb 57147 57148 57149 r57147 r57148) (OptReplay.join certDb 57149 57150 57151 r57149 r57150))) (OptReplay.join certDb 57151 57154 57158 (OptReplay.join certDb 57151 57152 57154 r57151 (OptReplay.join certDb 57152 57153 57154 r57152 r57153)) (OptReplay.join certDb 57154 57156 57158 (OptReplay.join certDb 57154 57155 57156 r57154 r57155) (OptReplay.join certDb 57156 57157 57158 r57156 r57157)))) (OptReplay.join certDb 57158 57165 57172 (OptReplay.join certDb 57158 57161 57165 (OptReplay.join certDb 57158 57159 57161 r57158 (OptReplay.join certDb 57159 57160 57161 r57159 r57160)) (OptReplay.join certDb 57161 57163 57165 (OptReplay.join certDb 57161 57162 57163 r57161 r57162) (OptReplay.join certDb 57163 57164 57165 r57163 r57164))) (OptReplay.join certDb 57165 57168 57172 (OptReplay.join certDb 57165 57166 57168 r57165 (OptReplay.join certDb 57166 57167 57168 r57166 r57167)) (OptReplay.join certDb 57168 57170 57172 (OptReplay.join certDb 57168 57169 57170 r57168 r57169) (OptReplay.join certDb 57170 57171 57172 r57170 r57171)))))) (OptReplay.join certDb 57172 57199 57227 (OptReplay.join certDb 57172 57185 57199 (OptReplay.join certDb 57172 57178 57185 (OptReplay.join certDb 57172 57175 57178 (OptReplay.join certDb 57172 57173 57175 r57172 (OptReplay.join certDb 57173 57174 57175 r57173 r57174)) (OptReplay.join certDb 57175 57176 57178 r57175 (OptReplay.join certDb 57176 57177 57178 r57176 r57177))) (OptReplay.join certDb 57178 57181 57185 (OptReplay.join certDb 57178 57179 57181 r57178 (OptReplay.join certDb 57179 57180 57181 r57179 r57180)) (OptReplay.join certDb 57181 57183 57185 (OptReplay.join certDb 57181 57182 57183 r57181 r57182) (OptReplay.join certDb 57183 57184 57185 r57183 r57184)))) (OptReplay.join certDb 57185 57192 57199 (OptReplay.join certDb 57185 57188 57192 (OptReplay.join certDb 57185 57186 57188 r57185 (OptReplay.join certDb 57186 57187 57188 r57186 r57187)) (OptReplay.join certDb 57188 57190 57192 (OptReplay.join certDb 57188 57189 57190 r57188 r57189) (OptReplay.join certDb 57190 57191 57192 r57190 r57191))) (OptReplay.join certDb 57192 57195 57199 (OptReplay.join certDb 57192 57193 57195 r57192 (OptReplay.join certDb 57193 57194 57195 r57193 r57194)) (OptReplay.join certDb 57195 57197 57199 (OptReplay.join certDb 57195 57196 57197 r57195 r57196) (OptReplay.join certDb 57197 57198 57199 r57197 r57198))))) (OptReplay.join certDb 57199 57213 57227 (OptReplay.join certDb 57199 57206 57213 (OptReplay.join certDb 57199 57202 57206 (OptReplay.join certDb 57199 57200 57202 r57199 (OptReplay.join certDb 57200 57201 57202 r57200 r57201)) (OptReplay.join certDb 57202 57204 57206 (OptReplay.join certDb 57202 57203 57204 r57202 r57203) (OptReplay.join certDb 57204 57205 57206 r57204 r57205))) (OptReplay.join certDb 57206 57209 57213 (OptReplay.join certDb 57206 57207 57209 r57206 (OptReplay.join certDb 57207 57208 57209 r57207 r57208)) (OptReplay.join certDb 57209 57211 57213 (OptReplay.join certDb 57209 57210 57211 r57209 r57210) (OptReplay.join certDb 57211 57212 57213 r57211 r57212)))) (OptReplay.join certDb 57213 57220 57227 (OptReplay.join certDb 57213 57216 57220 (OptReplay.join certDb 57213 57214 57216 r57213 (OptReplay.join certDb 57214 57215 57216 r57214 r57215)) (OptReplay.join certDb 57216 57218 57220 (OptReplay.join certDb 57216 57217 57218 r57216 r57217) (OptReplay.join certDb 57218 57219 57220 r57218 r57219))) (OptReplay.join certDb 57220 57223 57227 (OptReplay.join certDb 57220 57221 57223 r57220 (OptReplay.join certDb 57221 57222 57223 r57221 r57222)) (OptReplay.join certDb 57223 57225 57227 (OptReplay.join certDb 57223 57224 57225 r57223 r57224) (OptReplay.join certDb 57225 57226 57227 r57225 r57226))))))) (OptReplay.join certDb 57227 57282 57337 (OptReplay.join certDb 57227 57254 57282 (OptReplay.join certDb 57227 57240 57254 (OptReplay.join certDb 57227 57233 57240 (OptReplay.join certDb 57227 57230 57233 (OptReplay.join certDb 57227 57228 57230 r57227 (OptReplay.join certDb 57228 57229 57230 r57228 r57229)) (OptReplay.join certDb 57230 57231 57233 r57230 (OptReplay.join certDb 57231 57232 57233 r57231 r57232))) (OptReplay.join certDb 57233 57236 57240 (OptReplay.join certDb 57233 57234 57236 r57233 (OptReplay.join certDb 57234 57235 57236 r57234 r57235)) (OptReplay.join certDb 57236 57238 57240 (OptReplay.join certDb 57236 57237 57238 r57236 r57237) (OptReplay.join certDb 57238 57239 57240 r57238 r57239)))) (OptReplay.join certDb 57240 57247 57254 (OptReplay.join certDb 57240 57243 57247 (OptReplay.join certDb 57240 57241 57243 r57240 (OptReplay.join certDb 57241 57242 57243 r57241 r57242)) (OptReplay.join certDb 57243 57245 57247 (OptReplay.join certDb 57243 57244 57245 r57243 r57244) (OptReplay.join certDb 57245 57246 57247 r57245 r57246))) (OptReplay.join certDb 57247 57250 57254 (OptReplay.join certDb 57247 57248 57250 r57247 (OptReplay.join certDb 57248 57249 57250 r57248 r57249)) (OptReplay.join certDb 57250 57252 57254 (OptReplay.join certDb 57250 57251 57252 r57250 r57251) (OptReplay.join certDb 57252 57253 57254 r57252 r57253))))) (OptReplay.join certDb 57254 57268 57282 (OptReplay.join certDb 57254 57261 57268 (OptReplay.join certDb 57254 57257 57261 (OptReplay.join certDb 57254 57255 57257 r57254 (OptReplay.join certDb 57255 57256 57257 r57255 r57256)) (OptReplay.join certDb 57257 57259 57261 (OptReplay.join certDb 57257 57258 57259 r57257 r57258) (OptReplay.join certDb 57259 57260 57261 r57259 r57260))) (OptReplay.join certDb 57261 57264 57268 (OptReplay.join certDb 57261 57262 57264 r57261 (OptReplay.join certDb 57262 57263 57264 r57262 r57263)) (OptReplay.join certDb 57264 57266 57268 (OptReplay.join certDb 57264 57265 57266 r57264 r57265) (OptReplay.join certDb 57266 57267 57268 r57266 r57267)))) (OptReplay.join certDb 57268 57275 57282 (OptReplay.join certDb 57268 57271 57275 (OptReplay.join certDb 57268 57269 57271 r57268 (OptReplay.join certDb 57269 57270 57271 r57269 r57270)) (OptReplay.join certDb 57271 57273 57275 (OptReplay.join certDb 57271 57272 57273 r57271 r57272) (OptReplay.join certDb 57273 57274 57275 r57273 r57274))) (OptReplay.join certDb 57275 57278 57282 (OptReplay.join certDb 57275 57276 57278 r57275 (OptReplay.join certDb 57276 57277 57278 r57276 r57277)) (OptReplay.join certDb 57278 57280 57282 (OptReplay.join certDb 57278 57279 57280 r57278 r57279) (OptReplay.join certDb 57280 57281 57282 r57280 r57281)))))) (OptReplay.join certDb 57282 57309 57337 (OptReplay.join certDb 57282 57295 57309 (OptReplay.join certDb 57282 57288 57295 (OptReplay.join certDb 57282 57285 57288 (OptReplay.join certDb 57282 57283 57285 r57282 (OptReplay.join certDb 57283 57284 57285 r57283 r57284)) (OptReplay.join certDb 57285 57286 57288 r57285 (OptReplay.join certDb 57286 57287 57288 r57286 r57287))) (OptReplay.join certDb 57288 57291 57295 (OptReplay.join certDb 57288 57289 57291 r57288 (OptReplay.join certDb 57289 57290 57291 r57289 r57290)) (OptReplay.join certDb 57291 57293 57295 (OptReplay.join certDb 57291 57292 57293 r57291 r57292) (OptReplay.join certDb 57293 57294 57295 r57293 r57294)))) (OptReplay.join certDb 57295 57302 57309 (OptReplay.join certDb 57295 57298 57302 (OptReplay.join certDb 57295 57296 57298 r57295 (OptReplay.join certDb 57296 57297 57298 r57296 r57297)) (OptReplay.join certDb 57298 57300 57302 (OptReplay.join certDb 57298 57299 57300 r57298 r57299) (OptReplay.join certDb 57300 57301 57302 r57300 r57301))) (OptReplay.join certDb 57302 57305 57309 (OptReplay.join certDb 57302 57303 57305 r57302 (OptReplay.join certDb 57303 57304 57305 r57303 r57304)) (OptReplay.join certDb 57305 57307 57309 (OptReplay.join certDb 57305 57306 57307 r57305 r57306) (OptReplay.join certDb 57307 57308 57309 r57307 r57308))))) (OptReplay.join certDb 57309 57323 57337 (OptReplay.join certDb 57309 57316 57323 (OptReplay.join certDb 57309 57312 57316 (OptReplay.join certDb 57309 57310 57312 r57309 (OptReplay.join certDb 57310 57311 57312 r57310 r57311)) (OptReplay.join certDb 57312 57314 57316 (OptReplay.join certDb 57312 57313 57314 r57312 r57313) (OptReplay.join certDb 57314 57315 57316 r57314 r57315))) (OptReplay.join certDb 57316 57319 57323 (OptReplay.join certDb 57316 57317 57319 r57316 (OptReplay.join certDb 57317 57318 57319 r57317 r57318)) (OptReplay.join certDb 57319 57321 57323 (OptReplay.join certDb 57319 57320 57321 r57319 r57320) (OptReplay.join certDb 57321 57322 57323 r57321 r57322)))) (OptReplay.join certDb 57323 57330 57337 (OptReplay.join certDb 57323 57326 57330 (OptReplay.join certDb 57323 57324 57326 r57323 (OptReplay.join certDb 57324 57325 57326 r57324 r57325)) (OptReplay.join certDb 57326 57328 57330 (OptReplay.join certDb 57326 57327 57328 r57326 r57327) (OptReplay.join certDb 57328 57329 57330 r57328 r57329))) (OptReplay.join certDb 57330 57333 57337 (OptReplay.join certDb 57330 57331 57333 r57330 (OptReplay.join certDb 57331 57332 57333 r57331 r57332)) (OptReplay.join certDb 57333 57335 57337 (OptReplay.join certDb 57333 57334 57335 r57333 r57334) (OptReplay.join certDb 57335 57336 57337 r57335 r57336)))))))) (OptReplay.join certDb 57337 57447 57557 (OptReplay.join certDb 57337 57392 57447 (OptReplay.join certDb 57337 57364 57392 (OptReplay.join certDb 57337 57350 57364 (OptReplay.join certDb 57337 57343 57350 (OptReplay.join certDb 57337 57340 57343 (OptReplay.join certDb 57337 57338 57340 r57337 (OptReplay.join certDb 57338 57339 57340 r57338 r57339)) (OptReplay.join certDb 57340 57341 57343 r57340 (OptReplay.join certDb 57341 57342 57343 r57341 r57342))) (OptReplay.join certDb 57343 57346 57350 (OptReplay.join certDb 57343 57344 57346 r57343 (OptReplay.join certDb 57344 57345 57346 r57344 r57345)) (OptReplay.join certDb 57346 57348 57350 (OptReplay.join certDb 57346 57347 57348 r57346 r57347) (OptReplay.join certDb 57348 57349 57350 r57348 r57349)))) (OptReplay.join certDb 57350 57357 57364 (OptReplay.join certDb 57350 57353 57357 (OptReplay.join certDb 57350 57351 57353 r57350 (OptReplay.join certDb 57351 57352 57353 r57351 r57352)) (OptReplay.join certDb 57353 57355 57357 (OptReplay.join certDb 57353 57354 57355 r57353 r57354) (OptReplay.join certDb 57355 57356 57357 r57355 r57356))) (OptReplay.join certDb 57357 57360 57364 (OptReplay.join certDb 57357 57358 57360 r57357 (OptReplay.join certDb 57358 57359 57360 r57358 r57359)) (OptReplay.join certDb 57360 57362 57364 (OptReplay.join certDb 57360 57361 57362 r57360 r57361) (OptReplay.join certDb 57362 57363 57364 r57362 r57363))))) (OptReplay.join certDb 57364 57378 57392 (OptReplay.join certDb 57364 57371 57378 (OptReplay.join certDb 57364 57367 57371 (OptReplay.join certDb 57364 57365 57367 r57364 (OptReplay.join certDb 57365 57366 57367 r57365 r57366)) (OptReplay.join certDb 57367 57369 57371 (OptReplay.join certDb 57367 57368 57369 r57367 r57368) (OptReplay.join certDb 57369 57370 57371 r57369 r57370))) (OptReplay.join certDb 57371 57374 57378 (OptReplay.join certDb 57371 57372 57374 r57371 (OptReplay.join certDb 57372 57373 57374 r57372 r57373)) (OptReplay.join certDb 57374 57376 57378 (OptReplay.join certDb 57374 57375 57376 r57374 r57375) (OptReplay.join certDb 57376 57377 57378 r57376 r57377)))) (OptReplay.join certDb 57378 57385 57392 (OptReplay.join certDb 57378 57381 57385 (OptReplay.join certDb 57378 57379 57381 r57378 (OptReplay.join certDb 57379 57380 57381 r57379 r57380)) (OptReplay.join certDb 57381 57383 57385 (OptReplay.join certDb 57381 57382 57383 r57381 r57382) (OptReplay.join certDb 57383 57384 57385 r57383 r57384))) (OptReplay.join certDb 57385 57388 57392 (OptReplay.join certDb 57385 57386 57388 r57385 (OptReplay.join certDb 57386 57387 57388 r57386 r57387)) (OptReplay.join certDb 57388 57390 57392 (OptReplay.join certDb 57388 57389 57390 r57388 r57389) (OptReplay.join certDb 57390 57391 57392 r57390 r57391)))))) (OptReplay.join certDb 57392 57419 57447 (OptReplay.join certDb 57392 57405 57419 (OptReplay.join certDb 57392 57398 57405 (OptReplay.join certDb 57392 57395 57398 (OptReplay.join certDb 57392 57393 57395 r57392 (OptReplay.join certDb 57393 57394 57395 r57393 r57394)) (OptReplay.join certDb 57395 57396 57398 r57395 (OptReplay.join certDb 57396 57397 57398 r57396 r57397))) (OptReplay.join certDb 57398 57401 57405 (OptReplay.join certDb 57398 57399 57401 r57398 (OptReplay.join certDb 57399 57400 57401 r57399 r57400)) (OptReplay.join certDb 57401 57403 57405 (OptReplay.join certDb 57401 57402 57403 r57401 r57402) (OptReplay.join certDb 57403 57404 57405 r57403 r57404)))) (OptReplay.join certDb 57405 57412 57419 (OptReplay.join certDb 57405 57408 57412 (OptReplay.join certDb 57405 57406 57408 r57405 (OptReplay.join certDb 57406 57407 57408 r57406 r57407)) (OptReplay.join certDb 57408 57410 57412 (OptReplay.join certDb 57408 57409 57410 r57408 r57409) (OptReplay.join certDb 57410 57411 57412 r57410 r57411))) (OptReplay.join certDb 57412 57415 57419 (OptReplay.join certDb 57412 57413 57415 r57412 (OptReplay.join certDb 57413 57414 57415 r57413 r57414)) (OptReplay.join certDb 57415 57417 57419 (OptReplay.join certDb 57415 57416 57417 r57415 r57416) (OptReplay.join certDb 57417 57418 57419 r57417 r57418))))) (OptReplay.join certDb 57419 57433 57447 (OptReplay.join certDb 57419 57426 57433 (OptReplay.join certDb 57419 57422 57426 (OptReplay.join certDb 57419 57420 57422 r57419 (OptReplay.join certDb 57420 57421 57422 r57420 r57421)) (OptReplay.join certDb 57422 57424 57426 (OptReplay.join certDb 57422 57423 57424 r57422 r57423) (OptReplay.join certDb 57424 57425 57426 r57424 r57425))) (OptReplay.join certDb 57426 57429 57433 (OptReplay.join certDb 57426 57427 57429 r57426 (OptReplay.join certDb 57427 57428 57429 r57427 r57428)) (OptReplay.join certDb 57429 57431 57433 (OptReplay.join certDb 57429 57430 57431 r57429 r57430) (OptReplay.join certDb 57431 57432 57433 r57431 r57432)))) (OptReplay.join certDb 57433 57440 57447 (OptReplay.join certDb 57433 57436 57440 (OptReplay.join certDb 57433 57434 57436 r57433 (OptReplay.join certDb 57434 57435 57436 r57434 r57435)) (OptReplay.join certDb 57436 57438 57440 (OptReplay.join certDb 57436 57437 57438 r57436 r57437) (OptReplay.join certDb 57438 57439 57440 r57438 r57439))) (OptReplay.join certDb 57440 57443 57447 (OptReplay.join certDb 57440 57441 57443 r57440 (OptReplay.join certDb 57441 57442 57443 r57441 r57442)) (OptReplay.join certDb 57443 57445 57447 (OptReplay.join certDb 57443 57444 57445 r57443 r57444) (OptReplay.join certDb 57445 57446 57447 r57445 r57446))))))) (OptReplay.join certDb 57447 57502 57557 (OptReplay.join certDb 57447 57474 57502 (OptReplay.join certDb 57447 57460 57474 (OptReplay.join certDb 57447 57453 57460 (OptReplay.join certDb 57447 57450 57453 (OptReplay.join certDb 57447 57448 57450 r57447 (OptReplay.join certDb 57448 57449 57450 r57448 r57449)) (OptReplay.join certDb 57450 57451 57453 r57450 (OptReplay.join certDb 57451 57452 57453 r57451 r57452))) (OptReplay.join certDb 57453 57456 57460 (OptReplay.join certDb 57453 57454 57456 r57453 (OptReplay.join certDb 57454 57455 57456 r57454 r57455)) (OptReplay.join certDb 57456 57458 57460 (OptReplay.join certDb 57456 57457 57458 r57456 r57457) (OptReplay.join certDb 57458 57459 57460 r57458 r57459)))) (OptReplay.join certDb 57460 57467 57474 (OptReplay.join certDb 57460 57463 57467 (OptReplay.join certDb 57460 57461 57463 r57460 (OptReplay.join certDb 57461 57462 57463 r57461 r57462)) (OptReplay.join certDb 57463 57465 57467 (OptReplay.join certDb 57463 57464 57465 r57463 r57464) (OptReplay.join certDb 57465 57466 57467 r57465 r57466))) (OptReplay.join certDb 57467 57470 57474 (OptReplay.join certDb 57467 57468 57470 r57467 (OptReplay.join certDb 57468 57469 57470 r57468 r57469)) (OptReplay.join certDb 57470 57472 57474 (OptReplay.join certDb 57470 57471 57472 r57470 r57471) (OptReplay.join certDb 57472 57473 57474 r57472 r57473))))) (OptReplay.join certDb 57474 57488 57502 (OptReplay.join certDb 57474 57481 57488 (OptReplay.join certDb 57474 57477 57481 (OptReplay.join certDb 57474 57475 57477 r57474 (OptReplay.join certDb 57475 57476 57477 r57475 r57476)) (OptReplay.join certDb 57477 57479 57481 (OptReplay.join certDb 57477 57478 57479 r57477 r57478) (OptReplay.join certDb 57479 57480 57481 r57479 r57480))) (OptReplay.join certDb 57481 57484 57488 (OptReplay.join certDb 57481 57482 57484 r57481 (OptReplay.join certDb 57482 57483 57484 r57482 r57483)) (OptReplay.join certDb 57484 57486 57488 (OptReplay.join certDb 57484 57485 57486 r57484 r57485) (OptReplay.join certDb 57486 57487 57488 r57486 r57487)))) (OptReplay.join certDb 57488 57495 57502 (OptReplay.join certDb 57488 57491 57495 (OptReplay.join certDb 57488 57489 57491 r57488 (OptReplay.join certDb 57489 57490 57491 r57489 r57490)) (OptReplay.join certDb 57491 57493 57495 (OptReplay.join certDb 57491 57492 57493 r57491 r57492) (OptReplay.join certDb 57493 57494 57495 r57493 r57494))) (OptReplay.join certDb 57495 57498 57502 (OptReplay.join certDb 57495 57496 57498 r57495 (OptReplay.join certDb 57496 57497 57498 r57496 r57497)) (OptReplay.join certDb 57498 57500 57502 (OptReplay.join certDb 57498 57499 57500 r57498 r57499) (OptReplay.join certDb 57500 57501 57502 r57500 r57501)))))) (OptReplay.join certDb 57502 57529 57557 (OptReplay.join certDb 57502 57515 57529 (OptReplay.join certDb 57502 57508 57515 (OptReplay.join certDb 57502 57505 57508 (OptReplay.join certDb 57502 57503 57505 r57502 (OptReplay.join certDb 57503 57504 57505 r57503 r57504)) (OptReplay.join certDb 57505 57506 57508 r57505 (OptReplay.join certDb 57506 57507 57508 r57506 r57507))) (OptReplay.join certDb 57508 57511 57515 (OptReplay.join certDb 57508 57509 57511 r57508 (OptReplay.join certDb 57509 57510 57511 r57509 r57510)) (OptReplay.join certDb 57511 57513 57515 (OptReplay.join certDb 57511 57512 57513 r57511 r57512) (OptReplay.join certDb 57513 57514 57515 r57513 r57514)))) (OptReplay.join certDb 57515 57522 57529 (OptReplay.join certDb 57515 57518 57522 (OptReplay.join certDb 57515 57516 57518 r57515 (OptReplay.join certDb 57516 57517 57518 r57516 r57517)) (OptReplay.join certDb 57518 57520 57522 (OptReplay.join certDb 57518 57519 57520 r57518 r57519) (OptReplay.join certDb 57520 57521 57522 r57520 r57521))) (OptReplay.join certDb 57522 57525 57529 (OptReplay.join certDb 57522 57523 57525 r57522 (OptReplay.join certDb 57523 57524 57525 r57523 r57524)) (OptReplay.join certDb 57525 57527 57529 (OptReplay.join certDb 57525 57526 57527 r57525 r57526) (OptReplay.join certDb 57527 57528 57529 r57527 r57528))))) (OptReplay.join certDb 57529 57543 57557 (OptReplay.join certDb 57529 57536 57543 (OptReplay.join certDb 57529 57532 57536 (OptReplay.join certDb 57529 57530 57532 r57529 (OptReplay.join certDb 57530 57531 57532 r57530 r57531)) (OptReplay.join certDb 57532 57534 57536 (OptReplay.join certDb 57532 57533 57534 r57532 r57533) (OptReplay.join certDb 57534 57535 57536 r57534 r57535))) (OptReplay.join certDb 57536 57539 57543 (OptReplay.join certDb 57536 57537 57539 r57536 (OptReplay.join certDb 57537 57538 57539 r57537 r57538)) (OptReplay.join certDb 57539 57541 57543 (OptReplay.join certDb 57539 57540 57541 r57539 r57540) (OptReplay.join certDb 57541 57542 57543 r57541 r57542)))) (OptReplay.join certDb 57543 57550 57557 (OptReplay.join certDb 57543 57546 57550 (OptReplay.join certDb 57543 57544 57546 r57543 (OptReplay.join certDb 57544 57545 57546 r57544 r57545)) (OptReplay.join certDb 57546 57548 57550 (OptReplay.join certDb 57546 57547 57548 r57546 r57547) (OptReplay.join certDb 57548 57549 57550 r57548 r57549))) (OptReplay.join certDb 57550 57553 57557 (OptReplay.join certDb 57550 57551 57553 r57550 (OptReplay.join certDb 57551 57552 57553 r57551 r57552)) (OptReplay.join certDb 57553 57555 57557 (OptReplay.join certDb 57553 57554 57555 r57553 r57554) (OptReplay.join certDb 57555 57556 57557 r57555 r57556))))))))) (OptReplay.join certDb 57557 57777 57997 (OptReplay.join certDb 57557 57667 57777 (OptReplay.join certDb 57557 57612 57667 (OptReplay.join certDb 57557 57584 57612 (OptReplay.join certDb 57557 57570 57584 (OptReplay.join certDb 57557 57563 57570 (OptReplay.join certDb 57557 57560 57563 (OptReplay.join certDb 57557 57558 57560 r57557 (OptReplay.join certDb 57558 57559 57560 r57558 r57559)) (OptReplay.join certDb 57560 57561 57563 r57560 (OptReplay.join certDb 57561 57562 57563 r57561 r57562))) (OptReplay.join certDb 57563 57566 57570 (OptReplay.join certDb 57563 57564 57566 r57563 (OptReplay.join certDb 57564 57565 57566 r57564 r57565)) (OptReplay.join certDb 57566 57568 57570 (OptReplay.join certDb 57566 57567 57568 r57566 r57567) (OptReplay.join certDb 57568 57569 57570 r57568 r57569)))) (OptReplay.join certDb 57570 57577 57584 (OptReplay.join certDb 57570 57573 57577 (OptReplay.join certDb 57570 57571 57573 r57570 (OptReplay.join certDb 57571 57572 57573 r57571 r57572)) (OptReplay.join certDb 57573 57575 57577 (OptReplay.join certDb 57573 57574 57575 r57573 r57574) (OptReplay.join certDb 57575 57576 57577 r57575 r57576))) (OptReplay.join certDb 57577 57580 57584 (OptReplay.join certDb 57577 57578 57580 r57577 (OptReplay.join certDb 57578 57579 57580 r57578 r57579)) (OptReplay.join certDb 57580 57582 57584 (OptReplay.join certDb 57580 57581 57582 r57580 r57581) (OptReplay.join certDb 57582 57583 57584 r57582 r57583))))) (OptReplay.join certDb 57584 57598 57612 (OptReplay.join certDb 57584 57591 57598 (OptReplay.join certDb 57584 57587 57591 (OptReplay.join certDb 57584 57585 57587 r57584 (OptReplay.join certDb 57585 57586 57587 r57585 r57586)) (OptReplay.join certDb 57587 57589 57591 (OptReplay.join certDb 57587 57588 57589 r57587 r57588) (OptReplay.join certDb 57589 57590 57591 r57589 r57590))) (OptReplay.join certDb 57591 57594 57598 (OptReplay.join certDb 57591 57592 57594 r57591 (OptReplay.join certDb 57592 57593 57594 r57592 r57593)) (OptReplay.join certDb 57594 57596 57598 (OptReplay.join certDb 57594 57595 57596 r57594 r57595) (OptReplay.join certDb 57596 57597 57598 r57596 r57597)))) (OptReplay.join certDb 57598 57605 57612 (OptReplay.join certDb 57598 57601 57605 (OptReplay.join certDb 57598 57599 57601 r57598 (OptReplay.join certDb 57599 57600 57601 r57599 r57600)) (OptReplay.join certDb 57601 57603 57605 (OptReplay.join certDb 57601 57602 57603 r57601 r57602) (OptReplay.join certDb 57603 57604 57605 r57603 r57604))) (OptReplay.join certDb 57605 57608 57612 (OptReplay.join certDb 57605 57606 57608 r57605 (OptReplay.join certDb 57606 57607 57608 r57606 r57607)) (OptReplay.join certDb 57608 57610 57612 (OptReplay.join certDb 57608 57609 57610 r57608 r57609) (OptReplay.join certDb 57610 57611 57612 r57610 r57611)))))) (OptReplay.join certDb 57612 57639 57667 (OptReplay.join certDb 57612 57625 57639 (OptReplay.join certDb 57612 57618 57625 (OptReplay.join certDb 57612 57615 57618 (OptReplay.join certDb 57612 57613 57615 r57612 (OptReplay.join certDb 57613 57614 57615 r57613 r57614)) (OptReplay.join certDb 57615 57616 57618 r57615 (OptReplay.join certDb 57616 57617 57618 r57616 r57617))) (OptReplay.join certDb 57618 57621 57625 (OptReplay.join certDb 57618 57619 57621 r57618 (OptReplay.join certDb 57619 57620 57621 r57619 r57620)) (OptReplay.join certDb 57621 57623 57625 (OptReplay.join certDb 57621 57622 57623 r57621 r57622) (OptReplay.join certDb 57623 57624 57625 r57623 r57624)))) (OptReplay.join certDb 57625 57632 57639 (OptReplay.join certDb 57625 57628 57632 (OptReplay.join certDb 57625 57626 57628 r57625 (OptReplay.join certDb 57626 57627 57628 r57626 r57627)) (OptReplay.join certDb 57628 57630 57632 (OptReplay.join certDb 57628 57629 57630 r57628 r57629) (OptReplay.join certDb 57630 57631 57632 r57630 r57631))) (OptReplay.join certDb 57632 57635 57639 (OptReplay.join certDb 57632 57633 57635 r57632 (OptReplay.join certDb 57633 57634 57635 r57633 r57634)) (OptReplay.join certDb 57635 57637 57639 (OptReplay.join certDb 57635 57636 57637 r57635 r57636) (OptReplay.join certDb 57637 57638 57639 r57637 r57638))))) (OptReplay.join certDb 57639 57653 57667 (OptReplay.join certDb 57639 57646 57653 (OptReplay.join certDb 57639 57642 57646 (OptReplay.join certDb 57639 57640 57642 r57639 (OptReplay.join certDb 57640 57641 57642 r57640 r57641)) (OptReplay.join certDb 57642 57644 57646 (OptReplay.join certDb 57642 57643 57644 r57642 r57643) (OptReplay.join certDb 57644 57645 57646 r57644 r57645))) (OptReplay.join certDb 57646 57649 57653 (OptReplay.join certDb 57646 57647 57649 r57646 (OptReplay.join certDb 57647 57648 57649 r57647 r57648)) (OptReplay.join certDb 57649 57651 57653 (OptReplay.join certDb 57649 57650 57651 r57649 r57650) (OptReplay.join certDb 57651 57652 57653 r57651 r57652)))) (OptReplay.join certDb 57653 57660 57667 (OptReplay.join certDb 57653 57656 57660 (OptReplay.join certDb 57653 57654 57656 r57653 (OptReplay.join certDb 57654 57655 57656 r57654 r57655)) (OptReplay.join certDb 57656 57658 57660 (OptReplay.join certDb 57656 57657 57658 r57656 r57657) (OptReplay.join certDb 57658 57659 57660 r57658 r57659))) (OptReplay.join certDb 57660 57663 57667 (OptReplay.join certDb 57660 57661 57663 r57660 (OptReplay.join certDb 57661 57662 57663 r57661 r57662)) (OptReplay.join certDb 57663 57665 57667 (OptReplay.join certDb 57663 57664 57665 r57663 r57664) (OptReplay.join certDb 57665 57666 57667 r57665 r57666))))))) (OptReplay.join certDb 57667 57722 57777 (OptReplay.join certDb 57667 57694 57722 (OptReplay.join certDb 57667 57680 57694 (OptReplay.join certDb 57667 57673 57680 (OptReplay.join certDb 57667 57670 57673 (OptReplay.join certDb 57667 57668 57670 r57667 (OptReplay.join certDb 57668 57669 57670 r57668 r57669)) (OptReplay.join certDb 57670 57671 57673 r57670 (OptReplay.join certDb 57671 57672 57673 r57671 r57672))) (OptReplay.join certDb 57673 57676 57680 (OptReplay.join certDb 57673 57674 57676 r57673 (OptReplay.join certDb 57674 57675 57676 r57674 r57675)) (OptReplay.join certDb 57676 57678 57680 (OptReplay.join certDb 57676 57677 57678 r57676 r57677) (OptReplay.join certDb 57678 57679 57680 r57678 r57679)))) (OptReplay.join certDb 57680 57687 57694 (OptReplay.join certDb 57680 57683 57687 (OptReplay.join certDb 57680 57681 57683 r57680 (OptReplay.join certDb 57681 57682 57683 r57681 r57682)) (OptReplay.join certDb 57683 57685 57687 (OptReplay.join certDb 57683 57684 57685 r57683 r57684) (OptReplay.join certDb 57685 57686 57687 r57685 r57686))) (OptReplay.join certDb 57687 57690 57694 (OptReplay.join certDb 57687 57688 57690 r57687 (OptReplay.join certDb 57688 57689 57690 r57688 r57689)) (OptReplay.join certDb 57690 57692 57694 (OptReplay.join certDb 57690 57691 57692 r57690 r57691) (OptReplay.join certDb 57692 57693 57694 r57692 r57693))))) (OptReplay.join certDb 57694 57708 57722 (OptReplay.join certDb 57694 57701 57708 (OptReplay.join certDb 57694 57697 57701 (OptReplay.join certDb 57694 57695 57697 r57694 (OptReplay.join certDb 57695 57696 57697 r57695 r57696)) (OptReplay.join certDb 57697 57699 57701 (OptReplay.join certDb 57697 57698 57699 r57697 r57698) (OptReplay.join certDb 57699 57700 57701 r57699 r57700))) (OptReplay.join certDb 57701 57704 57708 (OptReplay.join certDb 57701 57702 57704 r57701 (OptReplay.join certDb 57702 57703 57704 r57702 r57703)) (OptReplay.join certDb 57704 57706 57708 (OptReplay.join certDb 57704 57705 57706 r57704 r57705) (OptReplay.join certDb 57706 57707 57708 r57706 r57707)))) (OptReplay.join certDb 57708 57715 57722 (OptReplay.join certDb 57708 57711 57715 (OptReplay.join certDb 57708 57709 57711 r57708 (OptReplay.join certDb 57709 57710 57711 r57709 r57710)) (OptReplay.join certDb 57711 57713 57715 (OptReplay.join certDb 57711 57712 57713 r57711 r57712) (OptReplay.join certDb 57713 57714 57715 r57713 r57714))) (OptReplay.join certDb 57715 57718 57722 (OptReplay.join certDb 57715 57716 57718 r57715 (OptReplay.join certDb 57716 57717 57718 r57716 r57717)) (OptReplay.join certDb 57718 57720 57722 (OptReplay.join certDb 57718 57719 57720 r57718 r57719) (OptReplay.join certDb 57720 57721 57722 r57720 r57721)))))) (OptReplay.join certDb 57722 57749 57777 (OptReplay.join certDb 57722 57735 57749 (OptReplay.join certDb 57722 57728 57735 (OptReplay.join certDb 57722 57725 57728 (OptReplay.join certDb 57722 57723 57725 r57722 (OptReplay.join certDb 57723 57724 57725 r57723 r57724)) (OptReplay.join certDb 57725 57726 57728 r57725 (OptReplay.join certDb 57726 57727 57728 r57726 r57727))) (OptReplay.join certDb 57728 57731 57735 (OptReplay.join certDb 57728 57729 57731 r57728 (OptReplay.join certDb 57729 57730 57731 r57729 r57730)) (OptReplay.join certDb 57731 57733 57735 (OptReplay.join certDb 57731 57732 57733 r57731 r57732) (OptReplay.join certDb 57733 57734 57735 r57733 r57734)))) (OptReplay.join certDb 57735 57742 57749 (OptReplay.join certDb 57735 57738 57742 (OptReplay.join certDb 57735 57736 57738 r57735 (OptReplay.join certDb 57736 57737 57738 r57736 r57737)) (OptReplay.join certDb 57738 57740 57742 (OptReplay.join certDb 57738 57739 57740 r57738 r57739) (OptReplay.join certDb 57740 57741 57742 r57740 r57741))) (OptReplay.join certDb 57742 57745 57749 (OptReplay.join certDb 57742 57743 57745 r57742 (OptReplay.join certDb 57743 57744 57745 r57743 r57744)) (OptReplay.join certDb 57745 57747 57749 (OptReplay.join certDb 57745 57746 57747 r57745 r57746) (OptReplay.join certDb 57747 57748 57749 r57747 r57748))))) (OptReplay.join certDb 57749 57763 57777 (OptReplay.join certDb 57749 57756 57763 (OptReplay.join certDb 57749 57752 57756 (OptReplay.join certDb 57749 57750 57752 r57749 (OptReplay.join certDb 57750 57751 57752 r57750 r57751)) (OptReplay.join certDb 57752 57754 57756 (OptReplay.join certDb 57752 57753 57754 r57752 r57753) (OptReplay.join certDb 57754 57755 57756 r57754 r57755))) (OptReplay.join certDb 57756 57759 57763 (OptReplay.join certDb 57756 57757 57759 r57756 (OptReplay.join certDb 57757 57758 57759 r57757 r57758)) (OptReplay.join certDb 57759 57761 57763 (OptReplay.join certDb 57759 57760 57761 r57759 r57760) (OptReplay.join certDb 57761 57762 57763 r57761 r57762)))) (OptReplay.join certDb 57763 57770 57777 (OptReplay.join certDb 57763 57766 57770 (OptReplay.join certDb 57763 57764 57766 r57763 (OptReplay.join certDb 57764 57765 57766 r57764 r57765)) (OptReplay.join certDb 57766 57768 57770 (OptReplay.join certDb 57766 57767 57768 r57766 r57767) (OptReplay.join certDb 57768 57769 57770 r57768 r57769))) (OptReplay.join certDb 57770 57773 57777 (OptReplay.join certDb 57770 57771 57773 r57770 (OptReplay.join certDb 57771 57772 57773 r57771 r57772)) (OptReplay.join certDb 57773 57775 57777 (OptReplay.join certDb 57773 57774 57775 r57773 r57774) (OptReplay.join certDb 57775 57776 57777 r57775 r57776)))))))) (OptReplay.join certDb 57777 57887 57997 (OptReplay.join certDb 57777 57832 57887 (OptReplay.join certDb 57777 57804 57832 (OptReplay.join certDb 57777 57790 57804 (OptReplay.join certDb 57777 57783 57790 (OptReplay.join certDb 57777 57780 57783 (OptReplay.join certDb 57777 57778 57780 r57777 (OptReplay.join certDb 57778 57779 57780 r57778 r57779)) (OptReplay.join certDb 57780 57781 57783 r57780 (OptReplay.join certDb 57781 57782 57783 r57781 r57782))) (OptReplay.join certDb 57783 57786 57790 (OptReplay.join certDb 57783 57784 57786 r57783 (OptReplay.join certDb 57784 57785 57786 r57784 r57785)) (OptReplay.join certDb 57786 57788 57790 (OptReplay.join certDb 57786 57787 57788 r57786 r57787) (OptReplay.join certDb 57788 57789 57790 r57788 r57789)))) (OptReplay.join certDb 57790 57797 57804 (OptReplay.join certDb 57790 57793 57797 (OptReplay.join certDb 57790 57791 57793 r57790 (OptReplay.join certDb 57791 57792 57793 r57791 r57792)) (OptReplay.join certDb 57793 57795 57797 (OptReplay.join certDb 57793 57794 57795 r57793 r57794) (OptReplay.join certDb 57795 57796 57797 r57795 r57796))) (OptReplay.join certDb 57797 57800 57804 (OptReplay.join certDb 57797 57798 57800 r57797 (OptReplay.join certDb 57798 57799 57800 r57798 r57799)) (OptReplay.join certDb 57800 57802 57804 (OptReplay.join certDb 57800 57801 57802 r57800 r57801) (OptReplay.join certDb 57802 57803 57804 r57802 r57803))))) (OptReplay.join certDb 57804 57818 57832 (OptReplay.join certDb 57804 57811 57818 (OptReplay.join certDb 57804 57807 57811 (OptReplay.join certDb 57804 57805 57807 r57804 (OptReplay.join certDb 57805 57806 57807 r57805 r57806)) (OptReplay.join certDb 57807 57809 57811 (OptReplay.join certDb 57807 57808 57809 r57807 r57808) (OptReplay.join certDb 57809 57810 57811 r57809 r57810))) (OptReplay.join certDb 57811 57814 57818 (OptReplay.join certDb 57811 57812 57814 r57811 (OptReplay.join certDb 57812 57813 57814 r57812 r57813)) (OptReplay.join certDb 57814 57816 57818 (OptReplay.join certDb 57814 57815 57816 r57814 r57815) (OptReplay.join certDb 57816 57817 57818 r57816 r57817)))) (OptReplay.join certDb 57818 57825 57832 (OptReplay.join certDb 57818 57821 57825 (OptReplay.join certDb 57818 57819 57821 r57818 (OptReplay.join certDb 57819 57820 57821 r57819 r57820)) (OptReplay.join certDb 57821 57823 57825 (OptReplay.join certDb 57821 57822 57823 r57821 r57822) (OptReplay.join certDb 57823 57824 57825 r57823 r57824))) (OptReplay.join certDb 57825 57828 57832 (OptReplay.join certDb 57825 57826 57828 r57825 (OptReplay.join certDb 57826 57827 57828 r57826 r57827)) (OptReplay.join certDb 57828 57830 57832 (OptReplay.join certDb 57828 57829 57830 r57828 r57829) (OptReplay.join certDb 57830 57831 57832 r57830 r57831)))))) (OptReplay.join certDb 57832 57859 57887 (OptReplay.join certDb 57832 57845 57859 (OptReplay.join certDb 57832 57838 57845 (OptReplay.join certDb 57832 57835 57838 (OptReplay.join certDb 57832 57833 57835 r57832 (OptReplay.join certDb 57833 57834 57835 r57833 r57834)) (OptReplay.join certDb 57835 57836 57838 r57835 (OptReplay.join certDb 57836 57837 57838 r57836 r57837))) (OptReplay.join certDb 57838 57841 57845 (OptReplay.join certDb 57838 57839 57841 r57838 (OptReplay.join certDb 57839 57840 57841 r57839 r57840)) (OptReplay.join certDb 57841 57843 57845 (OptReplay.join certDb 57841 57842 57843 r57841 r57842) (OptReplay.join certDb 57843 57844 57845 r57843 r57844)))) (OptReplay.join certDb 57845 57852 57859 (OptReplay.join certDb 57845 57848 57852 (OptReplay.join certDb 57845 57846 57848 r57845 (OptReplay.join certDb 57846 57847 57848 r57846 r57847)) (OptReplay.join certDb 57848 57850 57852 (OptReplay.join certDb 57848 57849 57850 r57848 r57849) (OptReplay.join certDb 57850 57851 57852 r57850 r57851))) (OptReplay.join certDb 57852 57855 57859 (OptReplay.join certDb 57852 57853 57855 r57852 (OptReplay.join certDb 57853 57854 57855 r57853 r57854)) (OptReplay.join certDb 57855 57857 57859 (OptReplay.join certDb 57855 57856 57857 r57855 r57856) (OptReplay.join certDb 57857 57858 57859 r57857 r57858))))) (OptReplay.join certDb 57859 57873 57887 (OptReplay.join certDb 57859 57866 57873 (OptReplay.join certDb 57859 57862 57866 (OptReplay.join certDb 57859 57860 57862 r57859 (OptReplay.join certDb 57860 57861 57862 r57860 r57861)) (OptReplay.join certDb 57862 57864 57866 (OptReplay.join certDb 57862 57863 57864 r57862 r57863) (OptReplay.join certDb 57864 57865 57866 r57864 r57865))) (OptReplay.join certDb 57866 57869 57873 (OptReplay.join certDb 57866 57867 57869 r57866 (OptReplay.join certDb 57867 57868 57869 r57867 r57868)) (OptReplay.join certDb 57869 57871 57873 (OptReplay.join certDb 57869 57870 57871 r57869 r57870) (OptReplay.join certDb 57871 57872 57873 r57871 r57872)))) (OptReplay.join certDb 57873 57880 57887 (OptReplay.join certDb 57873 57876 57880 (OptReplay.join certDb 57873 57874 57876 r57873 (OptReplay.join certDb 57874 57875 57876 r57874 r57875)) (OptReplay.join certDb 57876 57878 57880 (OptReplay.join certDb 57876 57877 57878 r57876 r57877) (OptReplay.join certDb 57878 57879 57880 r57878 r57879))) (OptReplay.join certDb 57880 57883 57887 (OptReplay.join certDb 57880 57881 57883 r57880 (OptReplay.join certDb 57881 57882 57883 r57881 r57882)) (OptReplay.join certDb 57883 57885 57887 (OptReplay.join certDb 57883 57884 57885 r57883 r57884) (OptReplay.join certDb 57885 57886 57887 r57885 r57886))))))) (OptReplay.join certDb 57887 57942 57997 (OptReplay.join certDb 57887 57914 57942 (OptReplay.join certDb 57887 57900 57914 (OptReplay.join certDb 57887 57893 57900 (OptReplay.join certDb 57887 57890 57893 (OptReplay.join certDb 57887 57888 57890 r57887 (OptReplay.join certDb 57888 57889 57890 r57888 r57889)) (OptReplay.join certDb 57890 57891 57893 r57890 (OptReplay.join certDb 57891 57892 57893 r57891 r57892))) (OptReplay.join certDb 57893 57896 57900 (OptReplay.join certDb 57893 57894 57896 r57893 (OptReplay.join certDb 57894 57895 57896 r57894 r57895)) (OptReplay.join certDb 57896 57898 57900 (OptReplay.join certDb 57896 57897 57898 r57896 r57897) (OptReplay.join certDb 57898 57899 57900 r57898 r57899)))) (OptReplay.join certDb 57900 57907 57914 (OptReplay.join certDb 57900 57903 57907 (OptReplay.join certDb 57900 57901 57903 r57900 (OptReplay.join certDb 57901 57902 57903 r57901 r57902)) (OptReplay.join certDb 57903 57905 57907 (OptReplay.join certDb 57903 57904 57905 r57903 r57904) (OptReplay.join certDb 57905 57906 57907 r57905 r57906))) (OptReplay.join certDb 57907 57910 57914 (OptReplay.join certDb 57907 57908 57910 r57907 (OptReplay.join certDb 57908 57909 57910 r57908 r57909)) (OptReplay.join certDb 57910 57912 57914 (OptReplay.join certDb 57910 57911 57912 r57910 r57911) (OptReplay.join certDb 57912 57913 57914 r57912 r57913))))) (OptReplay.join certDb 57914 57928 57942 (OptReplay.join certDb 57914 57921 57928 (OptReplay.join certDb 57914 57917 57921 (OptReplay.join certDb 57914 57915 57917 r57914 (OptReplay.join certDb 57915 57916 57917 r57915 r57916)) (OptReplay.join certDb 57917 57919 57921 (OptReplay.join certDb 57917 57918 57919 r57917 r57918) (OptReplay.join certDb 57919 57920 57921 r57919 r57920))) (OptReplay.join certDb 57921 57924 57928 (OptReplay.join certDb 57921 57922 57924 r57921 (OptReplay.join certDb 57922 57923 57924 r57922 r57923)) (OptReplay.join certDb 57924 57926 57928 (OptReplay.join certDb 57924 57925 57926 r57924 r57925) (OptReplay.join certDb 57926 57927 57928 r57926 r57927)))) (OptReplay.join certDb 57928 57935 57942 (OptReplay.join certDb 57928 57931 57935 (OptReplay.join certDb 57928 57929 57931 r57928 (OptReplay.join certDb 57929 57930 57931 r57929 r57930)) (OptReplay.join certDb 57931 57933 57935 (OptReplay.join certDb 57931 57932 57933 r57931 r57932) (OptReplay.join certDb 57933 57934 57935 r57933 r57934))) (OptReplay.join certDb 57935 57938 57942 (OptReplay.join certDb 57935 57936 57938 r57935 (OptReplay.join certDb 57936 57937 57938 r57936 r57937)) (OptReplay.join certDb 57938 57940 57942 (OptReplay.join certDb 57938 57939 57940 r57938 r57939) (OptReplay.join certDb 57940 57941 57942 r57940 r57941)))))) (OptReplay.join certDb 57942 57969 57997 (OptReplay.join certDb 57942 57955 57969 (OptReplay.join certDb 57942 57948 57955 (OptReplay.join certDb 57942 57945 57948 (OptReplay.join certDb 57942 57943 57945 r57942 (OptReplay.join certDb 57943 57944 57945 r57943 r57944)) (OptReplay.join certDb 57945 57946 57948 r57945 (OptReplay.join certDb 57946 57947 57948 r57946 r57947))) (OptReplay.join certDb 57948 57951 57955 (OptReplay.join certDb 57948 57949 57951 r57948 (OptReplay.join certDb 57949 57950 57951 r57949 r57950)) (OptReplay.join certDb 57951 57953 57955 (OptReplay.join certDb 57951 57952 57953 r57951 r57952) (OptReplay.join certDb 57953 57954 57955 r57953 r57954)))) (OptReplay.join certDb 57955 57962 57969 (OptReplay.join certDb 57955 57958 57962 (OptReplay.join certDb 57955 57956 57958 r57955 (OptReplay.join certDb 57956 57957 57958 r57956 r57957)) (OptReplay.join certDb 57958 57960 57962 (OptReplay.join certDb 57958 57959 57960 r57958 r57959) (OptReplay.join certDb 57960 57961 57962 r57960 r57961))) (OptReplay.join certDb 57962 57965 57969 (OptReplay.join certDb 57962 57963 57965 r57962 (OptReplay.join certDb 57963 57964 57965 r57963 r57964)) (OptReplay.join certDb 57965 57967 57969 (OptReplay.join certDb 57965 57966 57967 r57965 r57966) (OptReplay.join certDb 57967 57968 57969 r57967 r57968))))) (OptReplay.join certDb 57969 57983 57997 (OptReplay.join certDb 57969 57976 57983 (OptReplay.join certDb 57969 57972 57976 (OptReplay.join certDb 57969 57970 57972 r57969 (OptReplay.join certDb 57970 57971 57972 r57970 r57971)) (OptReplay.join certDb 57972 57974 57976 (OptReplay.join certDb 57972 57973 57974 r57972 r57973) (OptReplay.join certDb 57974 57975 57976 r57974 r57975))) (OptReplay.join certDb 57976 57979 57983 (OptReplay.join certDb 57976 57977 57979 r57976 (OptReplay.join certDb 57977 57978 57979 r57977 r57978)) (OptReplay.join certDb 57979 57981 57983 (OptReplay.join certDb 57979 57980 57981 r57979 r57980) (OptReplay.join certDb 57981 57982 57983 r57981 r57982)))) (OptReplay.join certDb 57983 57990 57997 (OptReplay.join certDb 57983 57986 57990 (OptReplay.join certDb 57983 57984 57986 r57983 (OptReplay.join certDb 57984 57985 57986 r57984 r57985)) (OptReplay.join certDb 57986 57988 57990 (OptReplay.join certDb 57986 57987 57988 r57986 r57987) (OptReplay.join certDb 57988 57989 57990 r57988 r57989))) (OptReplay.join certDb 57990 57993 57997 (OptReplay.join certDb 57990 57991 57993 r57990 (OptReplay.join certDb 57991 57992 57993 r57991 r57992)) (OptReplay.join certDb 57993 57995 57997 (OptReplay.join certDb 57993 57994 57995 r57993 r57994) (OptReplay.join certDb 57995 57996 57997 r57995 r57996))))))))))))

example : OptReplay.Span certDb 54477 57997 := @solution

#print axioms solution
